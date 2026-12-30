/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.RedFSAuthBody  -- proof-setup: allow-public-import isWireOnly, noOpExpr, and exprFitsW_of_isWireOnly appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RouterSubstExt  -- proof-setup: allow-public-import SubstOK and SessOK.liftReE_pair appear in exported signatures
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits

/-!
# Shared Wire-Substitution & Real-to-Slot Transfer Engine (`Session/AutoSessRestRouter`)

**Not trusted.** Shard-internal reusable engine for `WR-SESS-REST`:
1. **§1 Wire-Substitution Commutation (`substComp`, `liftE`/`liftC`/`liftReE`/`liftReC`):**
   Proves `liftReE` and `liftReC` commute syntactically with `substExpr`/`substComp` for any
   `isWireOnly` substitution `σ`, yielding zero-overhead `SessOK.liftReE_substWire` and
   `SessOK.liftReC_substWire`.
2. **§2 Zero-Overhead Real-to-Slot Transfer (`castCoinToSlot`, `substOK_of_real_coinComp`):**
   Transfers any `real`-mode `SessOK` certificate on a `coinOnlyBaseIface` computation directly to
   its `slot`-mode `SubstOK` mirror at **zero** dynamic-work overhead.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (FsG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec)
open ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var atomicFig8Ops atomicFsOps atomicSessionOps
  atomicSig coinOnlyBaseIface fsaeadHeaderIface iterM foldML liftRen slotOtccaTargetIface)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.AutoSessRestRouter

open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.OpQuery (OpQ OpQTbl SampQTbl TEmbed guardQ liftC liftE qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (evalEnvMap evalEnvMap_liftEnv1
  evalEnvMap_liftEnv2 evalEnvMap_liftEnvFst exprWk1 liftBaseSamp liftEnv1 liftEnv2 liftEnvFst
  liftFsCoinComp liftFsExpr liftFsSlotComp substExpr substExpr_eval substNoQueryComp substQueryComp)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC inlOpsC inlOpsE isSamplePt
  noSamp noSamplePt_liftC ptStbl sessBaseIface sessPtIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.RedFSAuthBody (exprFitsW_of_isWireOnly
  exprWork_of_noOpExpr isWireOnly isWireOnly_liftEnv1 isWireOnly_liftEnvFst isWireOnly_renameM
  noOpExpr_of_isWireOnly)
open Computational.Proofs.WordRAM.Session.RouterSessOK (SubstOK)

/-! ## §1. Wire-Substitution Commutation (`substComp`, `liftE`, `liftC`, `liftReE`, `liftReC`) -/

section SubstWire

variable {S : Sig} {O : Ops S}

/-- Substitute every `Expr` leaf of a `Comp` along `σ` (lifting `σ` under binders via `liftEnv1`). -/
@[expose] def substComp {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    {Γ Δ : List (Ty S)} → {t : Ty S} → (∀ ⦃u⦄, Var Γ u → Expr O Δ u) → Comp O I Γ t → Comp O I Δ t
  | _, _, _, σ, .ret e => .ret (substExpr σ e)
  | _, _, _, σ, .sample s e => .sample s (substExpr σ e)
  | _, _, _, σ, .query g e => .query g (substExpr σ e)
  | _, _, _, σ, .bind c k => .bind (substComp σ c) (substComp (liftEnv1 σ) k)
  | _, _, _, σ, .ite b c d => .ite (substExpr σ b) (substComp σ c) (substComp σ d)
  | _, _, _, σ, .caseOpt e n s => .caseOpt (substExpr σ e) (substComp σ n) (substComp (liftEnv1 σ) s)
  | _, _, _, σ, .caseSum e l r => .caseSum (substExpr σ e) (substComp (liftEnv1 σ) l) (substComp (liftEnv1 σ) r)
  | _, _, _, σ, .iter n e body => .iter n (substExpr σ e) (substComp (liftEnv1 σ) body)
  | _, _, _, σ, .findM K l p => .findM K (substExpr σ l) (substComp (liftEnv1 σ) p)
  | _, _, _, σ, .anyM K l p => .anyM K (substExpr σ l) (substComp (liftEnv1 σ) p)
  | _, _, _, σ, .mapM K l f => .mapM K (substExpr σ l) (substComp (liftEnv1 σ) f)
  | _, _, _, σ, .consumeFirstM K l p mk => .consumeFirstM K (substExpr σ l) (substComp (liftEnv1 σ) p) (substExpr (liftEnv1 σ) mk)
  | _, _, _, σ, .foldM K l z f => .foldM K (substExpr σ l) (substExpr σ z) (substComp (liftEnv2 σ) f)

theorem isWireOnly_liftEnv2 {a b : Ty S} {Γ Δ : List (Ty S)} {σ : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
    (hσ : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (σ v) = true) :
    ∀ ⦃u⦄ (v : Var (a :: b :: Γ) u), isWireOnly (liftEnv2 σ v) = true
  | _, .zero | _, .succ .zero => rfl
  | _, .succ (.succ v) => (isWireOnly_renameM _ _).trans ((isWireOnly_renameM _ _).trans (hσ v))

theorem envFitsW_evalEnvMap_of_wire (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) :
    ∀ {Γ Δ : List (Ty S)} (σ : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (ρ' : Env Δ),
      (∀ ⦃u⦄ (v : Var Γ u), isWireOnly (σ v) = true) → EnvFitsW w enc ρ' → EnvFitsW w enc (evalEnvMap σ ρ')
  | [], _, _, _, _, _ => trivial
  | _ :: _, _, σ, ρ', hσ, hρ' =>
    ⟨exprFitsW_val w enc (σ .zero) ρ' hρ' (exprFitsW_of_isWireOnly w enc (σ .zero) (hσ .zero) ρ'),
      envFitsW_evalEnvMap_of_wire w enc (fun _ v => σ (.succ v)) ρ' (fun _ v => hσ (.succ v)) hρ'⟩

theorem exprFitsW_substExpr_iff_of_wire (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool)
    {Γ Δ : List (Ty S)} {t : Ty S} (σ : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (e : Expr O Γ t) (ρ' : Env Δ)
    (hσ : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (σ v) = true) :
    exprFitsW w enc (substExpr σ e) ρ' ↔ exprFitsW w enc e (evalEnvMap σ ρ') := by
  induction e generalizing Δ with
  | var v => exact ⟨fun _ => trivial, fun _ => exprFitsW_of_isWireOnly w enc (σ v) (hσ v) ρ'⟩
  | ite c _ _ ihc iha ihb =>
    simp only [substExpr, exprFitsW, substExpr_eval, ihc σ ρ' hσ]
    cases c.eval (evalEnvMap σ ρ') <;> simp [iha σ ρ' hσ, ihb σ ρ' hσ]
  | caseOpt e _ _ ihe ihn ihs =>
    simp only [substExpr, exprFitsW, substExpr_eval, ihe σ ρ' hσ]
    cases e.eval (evalEnvMap σ ρ') with
    | none => simp [ihn σ ρ' hσ]
    | some x => have h := ihs (liftEnv1 σ) (.cons x ρ') (isWireOnly_liftEnv1 hσ); rw [evalEnvMap_liftEnv1] at h; simp [h]
  | caseSum e _ _ ihe ihl ihr =>
    simp only [substExpr, exprFitsW, substExpr_eval, ihe σ ρ' hσ]
    cases e.eval (evalEnvMap σ ρ') with
    | inl x => have h := ihl (liftEnv1 σ) (.cons x ρ') (isWireOnly_liftEnv1 hσ); rw [evalEnvMap_liftEnv1] at h; simp [h]
    | inr y => have h := ihr (liftEnv1 σ) (.cons y ρ') (isWireOnly_liftEnv1 hσ); rw [evalEnvMap_liftEnv1] at h; simp [h]
  | letE e _ ihe ihb =>
    have hb := ihb (liftEnv1 σ) (.cons (e.eval (evalEnvMap σ ρ')) ρ') (isWireOnly_liftEnv1 hσ)
    rw [evalEnvMap_liftEnv1] at hb; simp only [substExpr, exprFitsW, substExpr_eval, ihe σ ρ' hσ, hb]
  | findB _ _ _ ihl ihp | anyB _ _ _ ihl ihp | mapB _ _ _ ihl ihp =>
    simp only [substExpr, exprFitsW, substExpr_eval, ihl σ ρ' hσ]
    exact and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun x _ => by
      have hp := ihp (liftEnv1 σ) (.cons x ρ') (isWireOnly_liftEnv1 hσ); rwa [evalEnvMap_liftEnv1] at hp
  | foldrB K l z f ihl ihz ihf =>
    let step := fun y acc => f.eval (.cons y (.cons acc (evalEnvMap σ ρ')))
    have hf : (fun y acc => (substExpr (liftEnv2 σ) f).eval (.cons y (.cons acc ρ'))) = step :=
      funext fun y => funext fun acc => by rw [substExpr_eval, evalEnvMap_liftEnv2]
    dsimp only [substExpr, exprFitsW]; rw [substExpr_eval, substExpr_eval, hf, ihl σ ρ' hσ, ihz σ ρ' hσ]
    exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun idx => forall_congr' fun x => imp_congr_right fun _ => by
        let acc := List.foldr step (z.eval (evalEnvMap σ ρ')) (((l.eval (evalEnvMap σ ρ')).take K).drop (idx + 1))
        have h := ihf (liftEnv2 σ) (.cons x (.cons acc ρ')) (isWireOnly_liftEnv2 hσ); rwa [evalEnvMap_liftEnv2] at h
  | unit | bool _ | nat _ | none | nil => simp only [substExpr, exprFitsW]
  | op _ _ iha | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha
  | inl _ iha | inr _ iha | some _ iha | len _ iha | tconst _ iha =>
    simp only [substExpr, exprFitsW, substExpr_eval, iha σ ρ' hσ]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb | tget _ _ iha ihb =>
    simp only [substExpr, exprFitsW, substExpr_eval, iha σ ρ' hσ, ihb σ ρ' hσ]
  | tset _ _ _ iha ihb ihc => simp only [substExpr, exprFitsW, iha σ ρ' hσ, ihb σ ρ' hσ, ihc σ ρ' hσ]

theorem wireEval_substComp {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ Δ : List (Ty S)} {t : Ty S} (σ : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (c : Comp O I Γ t) (ρ' : Env Δ) :
    wireEval (substComp σ c) ρ' = wireEval c (evalEnvMap σ ρ') := by
  induction c generalizing Δ with
  | ret _ | sample _ _ | query _ _ => dsimp only [substComp, wireEval]; rw [substExpr_eval]
  | bind _ _ ihc ihk =>
    simp only [substComp, wireEval, ihc σ ρ']
    exact bind_congr fun x => (ihk (liftEnv1 σ) (.cons x ρ')).trans (by rw [evalEnvMap_liftEnv1])
  | ite _ _ _ ihc ihd => simp only [substComp, wireEval, substExpr_eval, ihc σ ρ', ihd σ ρ']
  | caseOpt e _ _ ihn ihs =>
    simp only [substComp, wireEval, substExpr_eval]
    cases e.eval (evalEnvMap σ ρ') with
    | none => exact ihn σ ρ'
    | some x => exact (ihs (liftEnv1 σ) (.cons x ρ')).trans (by rw [evalEnvMap_liftEnv1])
  | caseSum e _ _ ihl ihr =>
    simp only [substComp, wireEval, substExpr_eval]
    cases e.eval (evalEnvMap σ ρ') with
    | inl x => exact (ihl (liftEnv1 σ) (.cons x ρ')).trans (by rw [evalEnvMap_liftEnv1])
    | inr y => exact (ihr (liftEnv1 σ) (.cons y ρ')).trans (by rw [evalEnvMap_liftEnv1])
  | iter _ _ _ ihb | findM _ _ _ ihb | anyM _ _ _ ihb | mapM _ _ _ ihb =>
    have hb : (fun x => wireEval (substComp (liftEnv1 σ) _) (.cons x ρ')) =
        (fun x => wireEval _ (.cons x (evalEnvMap σ ρ'))) :=
      funext fun x => (ihb (liftEnv1 σ) (.cons x ρ')).trans (by rw [evalEnvMap_liftEnv1])
    simp only [substComp, wireEval, substExpr_eval, hb]
  | consumeFirstM _ _ _ mk ihp =>
    have hp : (fun x => wireEval (substComp (liftEnv1 σ) _) (.cons x ρ')) =
        (fun x => wireEval _ (.cons x (evalEnvMap σ ρ'))) :=
      funext fun x => (ihp (liftEnv1 σ) (.cons x ρ')).trans (by rw [evalEnvMap_liftEnv1])
    have hmk : (fun x => (substExpr (liftEnv1 σ) mk).eval (.cons x ρ')) =
        (fun x => mk.eval (.cons x (evalEnvMap σ ρ'))) :=
      funext fun x => by rw [substExpr_eval, evalEnvMap_liftEnv1]
    dsimp only [substComp, wireEval]; rw [substExpr_eval, hp, hmk]
  | foldM _ _ _ _ ihf =>
    have hf : (fun x acc => wireEval (substComp (liftEnv2 σ) _) (.cons x (.cons acc ρ'))) =
        (fun x acc => wireEval _ (.cons x (.cons acc (evalEnvMap σ ρ')))) :=
      funext fun x => funext fun acc => (ihf (liftEnv2 σ) (.cons x (.cons acc ρ'))).trans (by rw [evalEnvMap_liftEnv2])
    simp only [substComp, wireEval, substExpr_eval, hf]

theorem compFitsW_substComp_of_wire {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    {Γ Δ : List (Ty S)} {t : Ty S} (σ : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (c : Comp O I Γ t) (ρ' : Env Δ)
    (hσ : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (σ v) = true) :
    compFitsW w enc A (substComp σ c) ρ' ↔ compFitsW w enc A c (evalEnvMap σ ρ') := by
  induction c generalizing Δ with
  | ret e => exact exprFitsW_substExpr_iff_of_wire w enc σ e ρ' hσ
  | sample _ e | query _ e =>
    simp only [substComp, compFitsW, substExpr_eval, exprFitsW_substExpr_iff_of_wire w enc σ e ρ' hσ]
  | bind c _ ihc ihk =>
    simp only [substComp, compFitsW, wireEval_substComp σ c ρ', ihc σ ρ' hσ]
    exact and_congr_right fun _ => forall₂_congr fun x _ => and_congr_right fun _ => by
      have hk := ihk (liftEnv1 σ) (.cons x ρ') (isWireOnly_liftEnv1 hσ); rwa [evalEnvMap_liftEnv1] at hk
  | ite b _ _ ihc ihd =>
    simp only [substComp, compFitsW, substExpr_eval, exprFitsW_substExpr_iff_of_wire w enc σ b ρ' hσ]
    cases b.eval (evalEnvMap σ ρ') <;> simp [ihc σ ρ' hσ, ihd σ ρ' hσ]
  | caseOpt e _ _ ihn ihs =>
    simp only [substComp, compFitsW, substExpr_eval, exprFitsW_substExpr_iff_of_wire w enc σ e ρ' hσ]
    cases e.eval (evalEnvMap σ ρ') with
    | none => simp [ihn σ ρ' hσ]
    | some x => have h := ihs (liftEnv1 σ) (.cons x ρ') (isWireOnly_liftEnv1 hσ); rw [evalEnvMap_liftEnv1] at h; simp [h]
  | caseSum e _ _ ihl ihr =>
    simp only [substComp, compFitsW, substExpr_eval, exprFitsW_substExpr_iff_of_wire w enc σ e ρ' hσ]
    cases e.eval (evalEnvMap σ ρ') with
    | inl x => have h := ihl (liftEnv1 σ) (.cons x ρ') (isWireOnly_liftEnv1 hσ); rw [evalEnvMap_liftEnv1] at h; simp [h]
    | inr y => have h := ihr (liftEnv1 σ) (.cons y ρ') (isWireOnly_liftEnv1 hσ); rw [evalEnvMap_liftEnv1] at h; simp [h]
  | iter _ e body ihb =>
    have hb : (fun a => wireEval (substComp (liftEnv1 σ) body) (.cons a ρ')) =
        (fun a => wireEval body (.cons a (evalEnvMap σ ρ'))) :=
      funext fun a => (wireEval_substComp (liftEnv1 σ) body (.cons a ρ')).trans (by rw [evalEnvMap_liftEnv1])
    simp only [substComp, compFitsW, substExpr_eval, hb, exprFitsW_substExpr_iff_of_wire w enc σ e ρ' hσ]
    exact and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun _ _ =>
      forall₂_congr fun a _ => and_congr_right fun _ => by
        have h := ihb (liftEnv1 σ) (.cons a ρ') (isWireOnly_liftEnv1 hσ); rwa [evalEnvMap_liftEnv1] at h
  | findM _ l _ ihp | anyM _ l _ ihp | mapM _ l _ ihp =>
    simp only [substComp, compFitsW, substExpr_eval, exprFitsW_substExpr_iff_of_wire w enc σ l ρ' hσ]
    exact and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun x _ => by
      have hp := ihp (liftEnv1 σ) (.cons x ρ') (isWireOnly_liftEnv1 hσ); rwa [evalEnvMap_liftEnv1] at hp
  | consumeFirstM _ l _ mk ihp =>
    simp only [substComp, compFitsW, substExpr_eval, exprFitsW_substExpr_iff_of_wire w enc σ l ρ' hσ]
    exact and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun x _ => by
      have hp := ihp (liftEnv1 σ) (.cons x ρ') (isWireOnly_liftEnv1 hσ)
      have hmk := exprFitsW_substExpr_iff_of_wire w enc (liftEnv1 σ) mk (.cons x ρ') (isWireOnly_liftEnv1 hσ)
      rw [evalEnvMap_liftEnv1] at hp hmk; exact and_congr hp hmk
  | foldM _ l z f ihf =>
    have hf : (fun x acc => wireEval (substComp (liftEnv2 σ) f) (.cons x (.cons acc ρ'))) =
        (fun x acc => wireEval f (.cons x (.cons acc (evalEnvMap σ ρ')))) :=
      funext fun x => funext fun acc => (wireEval_substComp (liftEnv2 σ) f (.cons x (.cons acc ρ'))).trans (by rw [evalEnvMap_liftEnv2])
    simp only [substComp, compFitsW, substExpr_eval, hf,
      exprFitsW_substExpr_iff_of_wire w enc σ l ρ' hσ, exprFitsW_substExpr_iff_of_wire w enc σ z ρ' hσ]
    exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      forall₂_congr fun _ _ => forall_congr' fun x => imp_congr_right fun _ =>
        forall₂_congr fun acc _ => and_congr_right fun _ => by
          have h := ihf (liftEnv2 σ) (.cons x (.cons acc ρ')) (isWireOnly_liftEnv2 hσ); rwa [evalEnvMap_liftEnv2] at h

theorem exprWork_substExpr_of_wire (wf : (o : O.Op) → (O.dom o).denote → ℕ)
    {Γ Δ : List (Ty S)} {t : Ty S} (σ : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (e : Expr O Γ t) (ρ' : Env Δ)
    (hσ : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (σ v) = true) :
    exprWork wf (substExpr σ e) ρ' = exprWork wf e (evalEnvMap σ ρ') := by
  induction e generalizing Δ with
  | var v => exact exprWork_of_noOpExpr wf (σ v) (noOpExpr_of_isWireOnly (σ v) (hσ v)) ρ'
  | caseOpt e _ _ ihe ihn ihs =>
    simp only [substExpr, exprWork, substExpr_eval, ihe σ ρ' hσ]
    cases e.eval (evalEnvMap σ ρ') with
    | none => simp [ihn σ ρ' hσ]
    | some x => have h := ihs (liftEnv1 σ) (.cons x ρ') (isWireOnly_liftEnv1 hσ); rw [evalEnvMap_liftEnv1] at h; simp [h]
  | caseSum e _ _ ihe ihl ihr =>
    simp only [substExpr, exprWork, substExpr_eval, ihe σ ρ' hσ]
    cases e.eval (evalEnvMap σ ρ') with
    | inl x => have h := ihl (liftEnv1 σ) (.cons x ρ') (isWireOnly_liftEnv1 hσ); rw [evalEnvMap_liftEnv1] at h; simp [h]
    | inr y => have h := ihr (liftEnv1 σ) (.cons y ρ') (isWireOnly_liftEnv1 hσ); rw [evalEnvMap_liftEnv1] at h; simp [h]
  | letE e _ ihe ihb =>
    have hb := ihb (liftEnv1 σ) (.cons (e.eval (evalEnvMap σ ρ')) ρ') (isWireOnly_liftEnv1 hσ)
    rw [evalEnvMap_liftEnv1] at hb; simp only [substExpr, exprWork, substExpr_eval, ihe σ ρ' hσ, hb]
  | findB _ _ p ihl ihp | anyB _ _ p ihl ihp | mapB _ _ p ihl ihp =>
    have hp : (fun x => exprWork wf (substExpr (liftEnv1 σ) p) (.cons x ρ')) =
        (fun x => exprWork wf p (.cons x (evalEnvMap σ ρ'))) :=
      funext fun x => (ihp (liftEnv1 σ) (.cons x ρ') (isWireOnly_liftEnv1 hσ)).trans (by rw [evalEnvMap_liftEnv1])
    simp only [substExpr, exprWork, substExpr_eval, ihl σ ρ' hσ, hp]
  | foldrB _ _ _ f ihl ihz ihf =>
    have hfE : (fun y acc => (substExpr (liftEnv2 σ) f).eval (.cons y (.cons acc ρ'))) =
        (fun y acc => f.eval (.cons y (.cons acc (evalEnvMap σ ρ')))) :=
      funext fun y => funext fun acc => by rw [substExpr_eval, evalEnvMap_liftEnv2]
    have hfW : (fun y acc => exprWork wf (substExpr (liftEnv2 σ) f) (.cons y (.cons acc ρ'))) =
        (fun y acc => exprWork wf f (.cons y (.cons acc (evalEnvMap σ ρ')))) :=
      funext fun y => funext fun acc => (ihf (liftEnv2 σ) (.cons y (.cons acc ρ')) (isWireOnly_liftEnv2 hσ)).trans (by rw [evalEnvMap_liftEnv2])
    dsimp only [substExpr, exprWork]; rw [ihl σ ρ' hσ, ihz σ ρ' hσ, substExpr_eval, substExpr_eval, hfE, hfW]
  | unit | bool _ | nat _ | none | nil => simp only [substExpr, exprWork]
  | op _ _ iha => simp only [substExpr, exprWork, substExpr_eval, iha σ ρ' hσ]
  | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha
  | inl _ iha | inr _ iha | some _ iha | len _ iha | tconst _ iha => simp only [substExpr, exprWork, iha σ ρ' hσ]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb | tget _ _ iha ihb =>
    simp only [substExpr, exprWork, iha σ ρ' hσ, ihb σ ρ' hσ]
  | ite _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc => simp only [substExpr, exprWork, iha σ ρ' hσ, ihb σ ρ' hσ, ihc σ ρ' hσ]

theorem dynX_substComp_of_wire {ι : Type} {T : OracleSpec ι} {I : Iface S T} (A : AnsPred I) (W : SiteD O I)
    {Γ Δ : List (Ty S)} {t : Ty S} (σ : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (c : Comp O I Γ t) (ρ' : Env Δ)
    (hσ : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (σ v) = true) :
    dynX A W (substComp σ c) ρ' = dynX A W c (evalEnvMap σ ρ') := by
  induction c generalizing Δ with
  | ret e => exact exprWork_substExpr_of_wire W.f σ e ρ' hσ
  | sample _ e | query _ e => simp only [substComp, dynX, substExpr_eval, exprWork_substExpr_of_wire W.f σ e ρ' hσ]
  | bind c k ihc ihk =>
    have hk : (fun x => dynX A W (substComp (liftEnv1 σ) k) (.cons x ρ')) = (fun x => dynX A W k (.cons x (evalEnvMap σ ρ'))) :=
      funext fun x => (ihk (liftEnv1 σ) (.cons x ρ') (isWireOnly_liftEnv1 hσ)).trans (by rw [evalEnvMap_liftEnv1])
    simp only [substComp, dynX, wireEval_substComp σ c ρ', ihc σ ρ' hσ, hk]
  | ite b _ _ ihc ihd => simp only [substComp, dynX, substExpr_eval, exprWork_substExpr_of_wire W.f σ b ρ' hσ, ihc σ ρ' hσ, ihd σ ρ' hσ]
  | caseOpt e _ _ ihn ihs =>
    simp only [substComp, dynX, substExpr_eval, exprWork_substExpr_of_wire W.f σ e ρ' hσ]
    cases e.eval (evalEnvMap σ ρ') with
    | none => simp [ihn σ ρ' hσ]
    | some x => have h := ihs (liftEnv1 σ) (.cons x ρ') (isWireOnly_liftEnv1 hσ); rw [evalEnvMap_liftEnv1] at h; simp [h]
  | caseSum e _ _ ihl ihr =>
    simp only [substComp, dynX, substExpr_eval, exprWork_substExpr_of_wire W.f σ e ρ' hσ]
    cases e.eval (evalEnvMap σ ρ') with
    | inl x => have h := ihl (liftEnv1 σ) (.cons x ρ') (isWireOnly_liftEnv1 hσ); rw [evalEnvMap_liftEnv1] at h; simp [h]
    | inr y => have h := ihr (liftEnv1 σ) (.cons y ρ') (isWireOnly_liftEnv1 hσ); rw [evalEnvMap_liftEnv1] at h; simp [h]
  | iter n e body ihb =>
    have hbW : (fun a => wireEval (substComp (liftEnv1 σ) body) (.cons a ρ')) = (fun a => wireEval body (.cons a (evalEnvMap σ ρ'))) :=
      funext fun a => (wireEval_substComp (liftEnv1 σ) body (.cons a ρ')).trans (by rw [evalEnvMap_liftEnv1])
    dsimp only [substComp, dynX]; rw [exprWork_substExpr_of_wire W.f σ e ρ' hσ, substExpr_eval, hbW]
    refine congrArg (exprWork W.f e (evalEnvMap σ ρ') + ·) (congrArg (n * ·) (congrArg sSup (Set.ext fun _ => ?_)))
    exact exists_congr fun _ => and_congr_right fun _ => exists_congr fun a => and_congr_right fun _ => by
      rw [(ihb (liftEnv1 σ) (.cons a ρ') (isWireOnly_liftEnv1 hσ)).trans (by rw [evalEnvMap_liftEnv1])]
  | findM _ l p ihp | anyM _ l p ihp | mapM _ l p ihp =>
    have hp : (fun x => dynX A W (substComp (liftEnv1 σ) p) (.cons x ρ')) = (fun x => dynX A W p (.cons x (evalEnvMap σ ρ'))) :=
      funext fun x => (ihp (liftEnv1 σ) (.cons x ρ') (isWireOnly_liftEnv1 hσ)).trans (by rw [evalEnvMap_liftEnv1])
    simp only [substComp, dynX, substExpr_eval, exprWork_substExpr_of_wire W.f σ l ρ' hσ, hp]
  | consumeFirstM _ l p mk ihp =>
    have hp : (fun x => dynX A W (substComp (liftEnv1 σ) p) (.cons x ρ') + exprWork W.f (substExpr (liftEnv1 σ) mk) (.cons x ρ')) =
        (fun x => dynX A W p (.cons x (evalEnvMap σ ρ')) + exprWork W.f mk (.cons x (evalEnvMap σ ρ'))) :=
      funext fun x => by
        rw [(ihp (liftEnv1 σ) (.cons x ρ') (isWireOnly_liftEnv1 hσ)).trans (by rw [evalEnvMap_liftEnv1]),
          (exprWork_substExpr_of_wire W.f (liftEnv1 σ) mk (.cons x ρ') (isWireOnly_liftEnv1 hσ)).trans (by rw [evalEnvMap_liftEnv1])]
    simp only [substComp, dynX, substExpr_eval, exprWork_substExpr_of_wire W.f σ l ρ' hσ, hp]
  | foldM K l z f ihf =>
    have hfW : (fun x acc => wireEval (substComp (liftEnv2 σ) f) (.cons x (.cons acc ρ'))) =
        (fun x acc => wireEval f (.cons x (.cons acc (evalEnvMap σ ρ')))) :=
      funext fun x => funext fun acc => (wireEval_substComp (liftEnv2 σ) f (.cons x (.cons acc ρ'))).trans (by rw [evalEnvMap_liftEnv2])
    dsimp only [substComp, dynX]
    rw [exprWork_substExpr_of_wire W.f σ l ρ' hσ, exprWork_substExpr_of_wire W.f σ z ρ' hσ, substExpr_eval, substExpr_eval, hfW]
    refine congrArg (exprWork W.f l (evalEnvMap σ ρ') + exprWork W.f z (evalEnvMap σ ρ') + ·)
      (congrArg (K * ·) (congrArg sSup (Set.ext fun _ => ?_)))
    exact exists_congr fun _ => and_congr_right fun _ => exists_congr fun x =>
      and_congr_right fun _ => exists_congr fun acc => and_congr_right fun _ => by
        rw [(ihf (liftEnv2 σ) (.cons x (.cons acc ρ')) (isWireOnly_liftEnv2 hσ)).trans (by rw [evalEnvMap_liftEnv2])]

theorem SessOK.substComp_wire {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {W : SiteD O I}
    {Γ Δ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop} {cm : Comp O I Γ t} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (σ : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (hσ : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (σ v) = true) (h : SessOK w enc A W P cm Q B) :
    SessOK w enc A W (fun ρ' => P (evalEnvMap σ ρ')) (substComp σ cm) (fun ρ' y => Q (evalEnvMap σ ρ') y) B where
  fits ρ' hp' hρ' := (compFitsW_substComp_of_wire w enc A σ cm ρ' hσ).mpr (h.fits _ hp' (envFitsW_evalEnvMap_of_wire w enc σ ρ' hσ hρ'))
  post ρ' hp' hρ' y hy := by rw [wireEval_substComp σ cm ρ'] at hy; exact h.post _ hp' (envFitsW_evalEnvMap_of_wire w enc σ ρ' hσ hρ') y hy
  dyn ρ' hp' hρ' := by rw [dynX_substComp_of_wire A W σ cm ρ' hσ]; exact h.dyn _ hp' (envFitsW_evalEnvMap_of_wire w enc σ ρ' hσ hρ')

theorem qFree_of_isWireOnly {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T')
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (h : isWireOnly e = true) : qFree tbl e = true := by
  induction e <;> simp_all [isWireOnly, qFree]

theorem liftE_of_isWireOnly {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    {Γ : List (Ty S)} {t : Ty S} (d : Expr O Γ t) (hd : isWireOnly d = true) :
    liftE I E tbl stbl d = .ret d := by
  have hq : qFree tbl d = true := qFree_of_isWireOnly tbl d hd
  cases d <;> try (cases hd)
  all_goals simp [liftE, guardQ, hq]

theorem qFree_substExpr_of_wire {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T')
    {Γ Δ : List (Ty S)} {t : Ty S} (σ : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (e : Expr O Γ t)
    (hσ : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (σ v) = true) : qFree tbl (substExpr σ e) = qFree tbl e := by
  induction e generalizing Δ with
  | var v => exact qFree_of_isWireOnly tbl (σ v) (hσ v)
  | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb | letE _ _ iha ihb =>
    simp [substExpr, qFree, iha σ hσ, ihb (liftEnv1 σ) (isWireOnly_liftEnv1 hσ)]
  | caseOpt _ _ _ iha ihb ihc => simp [substExpr, qFree, iha σ hσ, ihb σ hσ, ihc (liftEnv1 σ) (isWireOnly_liftEnv1 hσ)]
  | caseSum _ _ _ iha ihb ihc => simp [substExpr, qFree, iha σ hσ, ihb (liftEnv1 σ) (isWireOnly_liftEnv1 hσ), ihc (liftEnv1 σ) (isWireOnly_liftEnv1 hσ)]
  | foldrB _ _ _ _ iha ihb ihc => simp [substExpr, qFree, iha σ hσ, ihb σ hσ, ihc (liftEnv2 σ) (isWireOnly_liftEnv2 hσ)]
  | unit | bool _ | nat _ | none | nil => rfl
  | op _ _ iha | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha
  | inl _ iha | inr _ iha | some _ iha | len _ iha | tconst _ iha => simp only [substExpr, qFree, iha σ hσ]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb | tget _ _ iha ihb =>
    simp only [substExpr, qFree, iha σ hσ, ihb σ hσ]
  | ite _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc => simp only [substExpr, qFree, iha σ hσ, ihb σ hσ, ihc σ hσ]

theorem guardQ_substExpr_of_wire {ι' ι₀ : Type} {T' : OracleSpec ι'} {T₀ : OracleSpec ι₀} {I' : Iface S T₀}
    (tbl : OpQTbl O T') {Γ Δ : List (Ty S)} {t : Ty S} (σ : ∀ ⦃u⦄, Var Γ u → Expr O Δ u)
    (hσ : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (σ v) = true) (e : Expr O Γ t) (c₁ : Comp O I' Δ t) (c₂ : Comp O I' Γ t)
    (hc : c₁ = substComp σ c₂) : guardQ tbl (substExpr σ e) c₁ = substComp σ (guardQ tbl e c₂) := by
  dsimp only [guardQ]; rw [qFree_substExpr_of_wire tbl σ e hσ, hc]; split_ifs <;> rfl

private theorem guardQ_subst_eq {ι' ι₀ : Type} {T' : OracleSpec ι'} {T₀ : OracleSpec ι₀} {I' : Iface S T₀}
    {tbl : OpQTbl O T'} {Γ Δ : List (Ty S)} {t : Ty S} {σ : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
    {e' : Expr O Δ t} {e : Expr O Γ t} {c₁ : Comp O I' Δ t} {c₂ : Comp O I' Γ t}
    (he : e' = substExpr σ e) (hσ : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (σ v) = true) (hc : c₁ = substComp σ c₂) :
    guardQ tbl e' c₁ = substComp σ (guardQ tbl e c₂) := by subst he; exact guardQ_substExpr_of_wire tbl σ hσ e c₁ c₂ hc

theorem substExpr_congr {Γ Δ : List (Ty S)} {t : Ty S} {σ₁ σ₂ : ∀ ⦃u⦄, Var Γ u → Expr O Δ u} (e : Expr O Γ t)
    (h : ∀ ⦃u⦄ (v : Var Γ u), σ₁ v = σ₂ v) : substExpr σ₁ e = substExpr σ₂ e :=
  congrArg (substExpr · e) (by funext u v; exact h v)

theorem substComp_congr {ι : Type} {T : OracleSpec ι} {I : Iface S T} {Γ Δ : List (Ty S)} {t : Ty S}
    {σ₁ σ₂ : ∀ ⦃u⦄, Var Γ u → Expr O Δ u} (c : Comp O I Γ t) (h : ∀ ⦃u⦄ (v : Var Γ u), σ₁ v = σ₂ v) :
    substComp σ₁ c = substComp σ₂ c := congrArg (substComp · c) (by funext u v; exact h v)

theorem expr_renameM_renameM {Γ Δ Ε : List (Ty S)} {t : Ty S} (ξ₁ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (ξ₂ : ∀ ⦃u⦄, Var Δ u → Var Ε u) (e : Expr O Γ t) :
    (e.renameM ξ₁).renameM ξ₂ = e.renameM (fun ⦃_⦄ v => ξ₂ (ξ₁ v)) := by
  induction e generalizing Δ Ε with
  | letE _ b iha ihb | findB _ _ b iha ihb | anyB _ _ b iha ihb | mapB _ _ b iha ihb =>
    dsimp only [Expr.renameM]; rw [iha ξ₁ ξ₂, ihb (liftRen ξ₁) (liftRen ξ₂)]
    exact congrArg _ (congrArg (Expr.renameM · b) (by funext u v; cases v <;> rfl))
  | caseOpt _ _ c iha ihb ihc =>
    dsimp only [Expr.renameM]; rw [iha ξ₁ ξ₂, ihb ξ₁ ξ₂, ihc (liftRen ξ₁) (liftRen ξ₂)]
    exact congrArg _ (congrArg (Expr.renameM · c) (by funext u v; cases v <;> rfl))
  | caseSum _ b c iha ihb ihc =>
    dsimp only [Expr.renameM]; rw [iha ξ₁ ξ₂, ihb (liftRen ξ₁) (liftRen ξ₂), ihc (liftRen ξ₁) (liftRen ξ₂)]
    congr 1 <;> exact congrArg (Expr.renameM · _) (by funext u v; cases v <;> rfl)
  | foldrB _ _ _ c iha ihb ihc =>
    dsimp only [Expr.renameM]; rw [iha ξ₁ ξ₂, ihb ξ₁ ξ₂, ihc (liftRen (liftRen ξ₁)) (liftRen (liftRen ξ₂))]
    exact congrArg _ (congrArg (Expr.renameM · c) (by funext u v; rcases v with _ | (_ | v) <;> rfl))
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op _ _ iha | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha
  | inl _ iha | inr _ iha | some _ iha | len _ iha | tconst _ iha => simp only [Expr.renameM, iha ξ₁ ξ₂]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb | tget _ _ iha ihb =>
    simp only [Expr.renameM, iha ξ₁ ξ₂, ihb ξ₁ ξ₂]
  | ite _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc => simp only [Expr.renameM, iha ξ₁ ξ₂, ihb ξ₁ ξ₂, ihc ξ₁ ξ₂]

theorem substExpr_var_renameM {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t) :
    substExpr (fun ⦃_⦄ v => Expr.var (ξ v)) e = e.renameM ξ := by
  induction e generalizing Δ with
  | letE _ b iha ihb | findB _ _ b iha ihb | anyB _ _ b iha ihb | mapB _ _ b iha ihb =>
    dsimp only [substExpr, Expr.renameM]; rw [iha ξ, ← ihb (liftRen ξ)]; exact congrArg _ (substExpr_congr b fun _ v => by cases v <;> rfl)
  | caseOpt _ _ c iha ihb ihc =>
    dsimp only [substExpr, Expr.renameM]; rw [iha ξ, ihb ξ, ← ihc (liftRen ξ)]; exact congrArg _ (substExpr_congr c fun _ v => by cases v <;> rfl)
  | caseSum _ _ _ iha ihb ihc =>
    dsimp only [substExpr, Expr.renameM]; rw [iha ξ, ← ihb (liftRen ξ), ← ihc (liftRen ξ)]; congr 1 <;> exact substExpr_congr _ fun _ v => by cases v <;> rfl
  | foldrB _ _ _ c iha ihb ihc =>
    dsimp only [substExpr, Expr.renameM]; rw [iha ξ, ihb ξ, ← ihc (liftRen (liftRen ξ))]
    exact congrArg _ (substExpr_congr c fun _ v => by rcases v with _ | (_ | v) <;> rfl)
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op _ _ iha | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha
  | inl _ iha | inr _ iha | some _ iha | len _ iha | tconst _ iha => simp only [substExpr, Expr.renameM, iha ξ]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb | tget _ _ iha ihb =>
    simp only [substExpr, Expr.renameM, iha ξ, ihb ξ]
  | ite _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc => simp only [substExpr, Expr.renameM, iha ξ, ihb ξ, ihc ξ]

theorem substExpr_renameM_eq {Γ Γ' Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Γ' u)
    (σ : ∀ ⦃u⦄, Var Γ' u → Expr O Δ u) (e : Expr O Γ t) :
    substExpr σ (e.renameM ξ) = substExpr (fun ⦃_⦄ v => σ (ξ v)) e := by
  induction e generalizing Γ' Δ with
  | letE _ b iha ihb | findB _ _ b iha ihb | anyB _ _ b iha ihb | mapB _ _ b iha ihb =>
    dsimp only [Expr.renameM, substExpr]; rw [iha ξ σ, ihb (liftRen ξ) (liftEnv1 σ)]
    exact congrArg _ (substExpr_congr b fun _ v => by cases v <;> rfl)
  | caseOpt _ _ c iha ihb ihc =>
    dsimp only [Expr.renameM, substExpr]; rw [iha ξ σ, ihb ξ σ, ihc (liftRen ξ) (liftEnv1 σ)]
    exact congrArg _ (substExpr_congr c fun _ v => by cases v <;> rfl)
  | caseSum _ _ _ iha ihb ihc =>
    dsimp only [Expr.renameM, substExpr]; rw [iha ξ σ, ihb (liftRen ξ) (liftEnv1 σ), ihc (liftRen ξ) (liftEnv1 σ)]
    congr 1 <;> exact substExpr_congr _ fun _ v => by cases v <;> rfl
  | foldrB _ _ _ c iha ihb ihc =>
    dsimp only [Expr.renameM, substExpr]; rw [iha ξ σ, ihb ξ σ, ihc (liftRen (liftRen ξ)) (liftEnv2 σ)]
    exact congrArg _ (substExpr_congr c fun _ v => by rcases v with _ | (_ | v) <;> rfl)
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op _ _ iha | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha
  | inl _ iha | inr _ iha | some _ iha | len _ iha | tconst _ iha => simp only [Expr.renameM, substExpr, iha ξ σ]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb | tget _ _ iha ihb =>
    simp only [Expr.renameM, substExpr, iha ξ σ, ihb ξ σ]
  | ite _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc => simp only [Expr.renameM, substExpr, iha ξ σ, ihb ξ σ, ihc ξ σ]

private theorem renameM_liftEnv1_comm {Γ Δ Δ' : List (Ty S)} {a : Ty S}
    (σ : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (ξ : ∀ ⦃u⦄, Var Δ u → Var Δ' u) ⦃u⦄ (v : Var (a :: Γ) u) :
    (liftEnv1 (a := a) σ v).renameM (liftRen (a := a) ξ) = liftEnv1 (a := a) (fun ⦃_⦄ x => (σ x).renameM ξ) v := by
  cases v with | zero => rfl | succ v => simp only [liftEnv1, exprWk1, expr_renameM_renameM]; rfl

private theorem renameM_liftEnv2_comm {Γ Δ Δ' : List (Ty S)} {a b : Ty S}
    (σ : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (ξ : ∀ ⦃u⦄, Var Δ u → Var Δ' u) ⦃u⦄ (v : Var (a :: b :: Γ) u) :
    (liftEnv2 (a := a) (b := b) σ v).renameM (liftRen (liftRen ξ)) = liftEnv2 (a := a) (b := b) (fun ⦃_⦄ x => (σ x).renameM ξ) v := by
  rcases v with _ | (_ | v) <;> first | rfl | (simp only [liftEnv2, exprWk1, expr_renameM_renameM]; rfl)

theorem renameM_substExpr_eq {Γ Δ Δ' : List (Ty S)} {t : Ty S} (σ : ∀ ⦃u⦄, Var Γ u → Expr O Δ u)
    (ξ : ∀ ⦃u⦄, Var Δ u → Var Δ' u) (e : Expr O Γ t) :
    (substExpr σ e).renameM ξ = substExpr (fun ⦃_⦄ v => (σ v).renameM ξ) e := by
  induction e generalizing Δ Δ' with
  | letE _ b iha ihb | findB _ _ b iha ihb | anyB _ _ b iha ihb | mapB _ _ b iha ihb =>
    dsimp only [substExpr, Expr.renameM]; rw [iha σ ξ, ihb (liftEnv1 σ) (liftRen ξ)]
    exact congrArg _ (substExpr_congr b (renameM_liftEnv1_comm σ ξ))
  | caseOpt _ _ c iha ihb ihc =>
    dsimp only [substExpr, Expr.renameM]; rw [iha σ ξ, ihb σ ξ, ihc (liftEnv1 σ) (liftRen ξ)]
    exact congrArg _ (substExpr_congr c (renameM_liftEnv1_comm σ ξ))
  | caseSum _ _ _ iha ihb ihc =>
    dsimp only [substExpr, Expr.renameM]; rw [iha σ ξ, ihb (liftEnv1 σ) (liftRen ξ), ihc (liftEnv1 σ) (liftRen ξ)]
    congr 1 <;> exact substExpr_congr _ (renameM_liftEnv1_comm σ ξ)
  | foldrB _ _ _ c iha ihb ihc =>
    dsimp only [substExpr, Expr.renameM]; rw [iha σ ξ, ihb σ ξ, ihc (liftEnv2 σ) (liftRen (liftRen ξ))]
    exact congrArg _ (substExpr_congr c (renameM_liftEnv2_comm σ ξ))
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op _ _ iha | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha
  | inl _ iha | inr _ iha | some _ iha | len _ iha | tconst _ iha => simp only [substExpr, Expr.renameM, iha σ ξ]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb | tget _ _ iha ihb =>
    simp only [substExpr, Expr.renameM, iha σ ξ, ihb σ ξ]
  | ite _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc => simp only [substExpr, Expr.renameM, iha σ ξ, ihb σ ξ, ihc σ ξ]

theorem substComp_renameM_eq {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ Γ' Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Γ' u) (σ : ∀ ⦃u⦄, Var Γ' u → Expr O Δ u) (c : Comp O I Γ t) :
    substComp σ (c.renameM ξ) = substComp (fun ⦃_⦄ v => σ (ξ v)) c := by
  induction c generalizing Γ' Δ with
  | ret _ | sample _ _ | query _ _ => simp [Comp.renameM, substComp, substExpr_renameM_eq]
  | bind _ k ihc ihk => dsimp only [Comp.renameM, substComp]; rw [ihc ξ σ, ihk (liftRen ξ) (liftEnv1 σ)]; exact congrArg _ (substComp_congr k fun _ v => by cases v <;> rfl)
  | ite _ _ _ ihc ihd => dsimp only [Comp.renameM, substComp]; rw [substExpr_renameM_eq, ihc ξ σ, ihd ξ σ]
  | caseOpt _ _ s ihn ihs => dsimp only [Comp.renameM, substComp]; rw [substExpr_renameM_eq, ihn ξ σ, ihs (liftRen ξ) (liftEnv1 σ)]; exact congrArg _ (substComp_congr s fun _ v => by cases v <;> rfl)
  | caseSum _ _ _ ihl ihr => dsimp only [Comp.renameM, substComp]; rw [substExpr_renameM_eq, ihl (liftRen ξ) (liftEnv1 σ), ihr (liftRen ξ) (liftEnv1 σ)]; congr 1 <;> exact substComp_congr _ fun _ v => by cases v <;> rfl
  | iter _ _ b ihb | findM _ _ b ihb | anyM _ _ b ihb | mapM _ _ b ihb =>
    dsimp only [Comp.renameM, substComp]; rw [substExpr_renameM_eq, ihb (liftRen ξ) (liftEnv1 σ)]; exact congrArg _ (substComp_congr b fun _ v => by cases v <;> rfl)
  | consumeFirstM _ _ p mk ihp =>
    dsimp only [Comp.renameM, substComp]; rw [substExpr_renameM_eq, ihp (liftRen ξ) (liftEnv1 σ), substExpr_renameM_eq]
    congr 1; · exact substComp_congr p fun _ v => by cases v <;> rfl
    · exact substExpr_congr mk fun _ v => by cases v <;> rfl
  | foldM _ _ _ f ihf =>
    dsimp only [Comp.renameM, substComp]; rw [substExpr_renameM_eq, substExpr_renameM_eq, ihf (liftRen (liftRen ξ)) (liftEnv2 σ)]
    exact congrArg _ (substComp_congr f fun _ v => by rcases v with _ | (_ | v) <;> rfl)

theorem renameM_substComp_eq {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ Δ Δ' : List (Ty S)} {t : Ty S} (σ : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (ξ : ∀ ⦃u⦄, Var Δ u → Var Δ' u) (c : Comp O I Γ t) :
    (substComp σ c).renameM ξ = substComp (fun ⦃_⦄ v => (σ v).renameM ξ) c := by
  induction c generalizing Δ Δ' with
  | ret _ | sample _ _ | query _ _ => simp [substComp, Comp.renameM, renameM_substExpr_eq]
  | bind _ k ihc ihk => dsimp only [substComp, Comp.renameM]; rw [ihc σ ξ, ihk (liftEnv1 σ) (liftRen ξ)]; exact congrArg _ (substComp_congr k (renameM_liftEnv1_comm σ ξ))
  | ite _ _ _ ihc ihd => dsimp only [substComp, Comp.renameM]; rw [renameM_substExpr_eq, ihc σ ξ, ihd σ ξ]
  | caseOpt _ _ s ihn ihs => dsimp only [substComp, Comp.renameM]; rw [renameM_substExpr_eq, ihn σ ξ, ihs (liftEnv1 σ) (liftRen ξ)]; exact congrArg _ (substComp_congr s (renameM_liftEnv1_comm σ ξ))
  | caseSum _ _ _ ihl ihr => dsimp only [substComp, Comp.renameM]; rw [renameM_substExpr_eq, ihl (liftEnv1 σ) (liftRen ξ), ihr (liftEnv1 σ) (liftRen ξ)]; congr 1 <;> exact substComp_congr _ (renameM_liftEnv1_comm σ ξ)
  | iter _ _ b ihb | findM _ _ b ihb | anyM _ _ b ihb | mapM _ _ b ihb =>
    dsimp only [substComp, Comp.renameM]; rw [renameM_substExpr_eq, ihb (liftEnv1 σ) (liftRen ξ)]; exact congrArg _ (substComp_congr b (renameM_liftEnv1_comm σ ξ))
  | consumeFirstM _ _ p mk ihp =>
    dsimp only [substComp, Comp.renameM]; rw [renameM_substExpr_eq, ihp (liftEnv1 σ) (liftRen ξ), renameM_substExpr_eq]
    congr 1; · exact substComp_congr p (renameM_liftEnv1_comm σ ξ)
    · exact substExpr_congr mk (renameM_liftEnv1_comm σ ξ)
  | foldM _ _ _ f ihf =>
    dsimp only [substComp, Comp.renameM]; rw [renameM_substExpr_eq, renameM_substExpr_eq, ihf (liftEnv2 σ) (liftRen (liftRen ξ))]
    exact congrArg _ (substComp_congr f (renameM_liftEnv2_comm σ ξ))

theorem wk1_substComp {ι : Type} {T : OracleSpec ι} {I : Iface S T} {Γ Δ : List (Ty S)} {a t : Ty S}
    (σ : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (c : Comp O I Γ t) :
    substComp (liftEnv1 (a := a) σ) c.wk1 = (substComp σ c).wk1 := by
  dsimp only [Comp.wk1]; rw [substComp_renameM_eq, renameM_substComp_eq]; rfl

theorem wk2_substComp {ι : Type} {T : OracleSpec ι} {I : Iface S T} {Γ Δ : List (Ty S)} {a b t : Ty S}
    (σ : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (c : Comp O I Γ t) :
    substComp (liftEnv1 (a := a) (liftEnv1 (a := b) σ)) (Comp.wk2 c) = Comp.wk2 (substComp σ c) := by
  dsimp only [Comp.wk2]; rw [substComp_renameM_eq, renameM_substComp_eq]
  exact substComp_congr c fun _ v => expr_renameM_renameM _ _ (σ v)

theorem liftRen_succ_substComp {ι : Type} {T : OracleSpec ι} {I : Iface S T} {Γ Δ : List (Ty S)} {a b t : Ty S}
    (σ : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (c : Comp O I (a :: Γ) t) :
    substComp (liftEnv1 (a := a) (liftEnv1 (a := b) σ)) (c.renameM (liftRen (fun ⦃_⦄ v => Var.succ (u := b) v))) =
      (substComp (liftEnv1 (a := a) σ) c).renameM (liftRen (fun ⦃_⦄ v => Var.succ (u := b) v)) := by
  rw [substComp_renameM_eq, renameM_substComp_eq]
  refine substComp_congr c fun _ v => ?_
  cases v with
  | zero => rfl
  | succ v => change ((σ v).renameM _).renameM _ = ((σ v).renameM _).renameM _; rw [expr_renameM_renameM, expr_renameM_renameM]; rfl

theorem postE_substExpr_liftEnv2 {ι' : Type} {T' : OracleSpec ι'} {o : O.Op} (io : OpQ O T' o)
    {Γ Δ : List (Ty S)} (σ : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) :
    substExpr (liftEnv1 (liftEnv1 σ)) (io.postE Γ) = io.postE Δ := by
  dsimp only [OpQ.postE]; rw [substExpr_renameM_eq, ← substExpr_var_renameM ReductionDsl.top2Ren io.post]
  exact substExpr_congr io.post fun _ v => by rcases v with _ | (_ | v) <;> first | rfl | exact nomatch v

theorem liftE_substExpr_of_wire {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    {Γ Δ : List (Ty S)} {t : Ty S} (σ : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (e : Expr O Γ t)
    (hσ : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (σ v) = true) :
    liftE I E tbl stbl (substExpr σ e) = substComp σ (liftE I E tbl stbl e) := by
  induction e generalizing Δ with
  | var v => exact liftE_of_isWireOnly I E tbl stbl (σ v) (hσ v)
  | unit | bool _ | nat _ | none | nil => rfl
  | op o a iha =>
    dsimp only [substExpr, liftE]; split_ifs with h
    · dsimp only [substComp]; rw [iha σ hσ, ← postE_substExpr_liftEnv2 ((tbl o).get h) σ]; rfl
    · exact guardQ_substExpr_of_wire tbl σ hσ (.op o a) _ _ (by simp only [substComp, substExpr, liftEnv1]; rw [iha σ hσ])
  | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha
  | inl _ iha | inr _ iha | some _ iha | len _ iha | tconst _ iha =>
    dsimp only [substExpr, liftE]; refine guardQ_subst_eq rfl hσ ?_; simp only [substComp, substExpr, liftEnv1]; rw [iha σ hσ]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb | tget _ _ iha ihb =>
    dsimp only [substExpr, liftE]; refine guardQ_subst_eq rfl hσ ?_
    simp only [substComp, substExpr, liftEnv1, exprWk1, Expr.renameM]; rw [iha σ hσ, ihb σ hσ, wk1_substComp]
  | letE a b iha ihb => exact guardQ_substExpr_of_wire tbl σ hσ (.letE a b) _ _ (by dsimp only [substComp]; rw [iha σ hσ, ihb (liftEnv1 σ) (isWireOnly_liftEnv1 hσ)])
  | ite a b c iha ihb ihc =>
    exact guardQ_substExpr_of_wire tbl σ hσ (.ite a b c) _ _ (by simp only [substComp, substExpr, liftEnv1]; rw [iha σ hσ, ihb σ hσ, ihc σ hσ, wk1_substComp, wk1_substComp])
  | tset a b c iha ihb ihc =>
    exact guardQ_substExpr_of_wire tbl σ hσ (.tset a b c) _ _ (by simp only [substComp, substExpr, liftEnv1, exprWk1, Expr.renameM]; rw [iha σ hσ, ihb σ hσ, ihc σ hσ, wk1_substComp, wk2_substComp])
  | caseOpt a b c iha ihb ihc =>
    exact guardQ_substExpr_of_wire tbl σ hσ (.caseOpt a b c) _ _ (by simp only [substComp, substExpr, liftEnv1]; rw [iha σ hσ, ihb σ hσ, ihc (liftEnv1 σ) (isWireOnly_liftEnv1 hσ), wk1_substComp, liftRen_succ_substComp])
  | caseSum a b c iha ihb ihc =>
    exact guardQ_substExpr_of_wire tbl σ hσ (.caseSum a b c) _ _ (by simp only [substComp, substExpr, liftEnv1]; rw [iha σ hσ, ihb (liftEnv1 σ) (isWireOnly_liftEnv1 hσ), ihc (liftEnv1 σ) (isWireOnly_liftEnv1 hσ), liftRen_succ_substComp, liftRen_succ_substComp])
  | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb =>
    dsimp only [substExpr, liftE]; refine guardQ_subst_eq rfl hσ ?_
    simp only [substComp, substExpr, liftEnv1]; rw [iha σ hσ, ihb (liftEnv1 σ) (isWireOnly_liftEnv1 hσ), liftRen_succ_substComp]
  | foldrB K a b c iha ihb ihc =>
    exact guardQ_substExpr_of_wire tbl σ hσ (.foldrB K a b c) _ _ (by
      simp only [substComp, substExpr, liftEnv1, liftEnv2, exprWk1, Expr.renameM]
      rw [iha σ hσ, ihb σ hσ, ihc (liftEnv2 σ) (isWireOnly_liftEnv2 hσ), wk2_substComp, substComp_renameM_eq, renameM_substComp_eq]
      refine congrArg (Comp.bind _) (congrArg (Comp.bind _) (congrArg (Comp.bind _) (congrArg (Comp.foldM K _ _) (substComp_congr _ fun _ v => ?_))))
      rcases v with _ | (_ | v) <;> first | rfl | simp only [liftEnv1, liftEnv2, exprWk1, liftRen, expr_renameM_renameM])

theorem liftC_substComp_of_wire {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    {Γ Δ : List (Ty S)} {t : Ty S} (σ : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (c : Comp O I Γ t)
    (hσ : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (σ v) = true) :
    liftC I E tbl stbl (substComp σ c) = substComp σ (liftC I E tbl stbl c) := by
  induction c generalizing Δ with
  | ret e => exact liftE_substExpr_of_wire I E tbl stbl σ e hσ
  | bind _ _ ihc ihk => dsimp only [substComp, liftC]; rw [ihc σ hσ, ihk (liftEnv1 σ) (isWireOnly_liftEnv1 hσ)]
  | ite b _ _ ihc ihd =>
    dsimp only [substComp, liftC]; rw [qFree_substExpr_of_wire tbl σ b hσ]; split_ifs
    · dsimp only [substComp]; rw [ihc σ hσ, ihd σ hσ]
    · simp only [substComp, substExpr, liftEnv1]; rw [liftE_substExpr_of_wire I E tbl stbl σ b hσ, ihc σ hσ, ihd σ hσ, wk1_substComp, wk1_substComp]
  | caseOpt e _ _ ihn ihs =>
    dsimp only [substComp, liftC]; rw [qFree_substExpr_of_wire tbl σ e hσ]; split_ifs
    · dsimp only [substComp]; rw [ihn σ hσ, ihs (liftEnv1 σ) (isWireOnly_liftEnv1 hσ)]
    · simp only [substComp, substExpr, liftEnv1]; rw [liftE_substExpr_of_wire I E tbl stbl σ e hσ, ihn σ hσ, ihs (liftEnv1 σ) (isWireOnly_liftEnv1 hσ), wk1_substComp, liftRen_succ_substComp]
  | caseSum e _ _ ihl ihr =>
    dsimp only [substComp, liftC]; rw [qFree_substExpr_of_wire tbl σ e hσ]; split_ifs
    · dsimp only [substComp]; rw [ihl (liftEnv1 σ) (isWireOnly_liftEnv1 hσ), ihr (liftEnv1 σ) (isWireOnly_liftEnv1 hσ)]
    · simp only [substComp, substExpr, liftEnv1]; rw [liftE_substExpr_of_wire I E tbl stbl σ e hσ, ihl (liftEnv1 σ) (isWireOnly_liftEnv1 hσ), ihr (liftEnv1 σ) (isWireOnly_liftEnv1 hσ), liftRen_succ_substComp, liftRen_succ_substComp]
  | sample s e =>
    dsimp only [substComp, liftC]; rw [qFree_substExpr_of_wire tbl σ e hσ]
    by_cases hs : (stbl s).isSome = true <;> by_cases hq : qFree tbl e = true <;>
      simp only [hs, hq, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, substComp, substExpr, liftEnv1, liftE_substExpr_of_wire I E tbl stbl σ e hσ] <;> rfl
  | query _ e =>
    dsimp only [substComp, liftC]; rw [qFree_substExpr_of_wire tbl σ e hσ]
    by_cases hq : qFree tbl e = true <;>
      simp only [hq, Bool.false_eq_true, ↓reduceIte, substComp, substExpr, liftEnv1, liftE_substExpr_of_wire I E tbl stbl σ e hσ] <;> rfl
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
    dsimp only [substComp, liftC]; rw [qFree_substExpr_of_wire tbl σ e hσ]; split_ifs
    · dsimp only [substComp]; rw [ih (liftEnv1 σ) (isWireOnly_liftEnv1 hσ)]
    · simp only [substComp, substExpr, liftEnv1]; rw [liftE_substExpr_of_wire I E tbl stbl σ e hσ, ih (liftEnv1 σ) (isWireOnly_liftEnv1 hσ), liftRen_succ_substComp]
  | consumeFirstM _ l _ mk ihp =>
    dsimp only [substComp, liftC]; rw [qFree_substExpr_of_wire tbl σ l hσ, qFree_substExpr_of_wire tbl (liftEnv1 σ) mk (isWireOnly_liftEnv1 hσ)]
    split_ifs
    · dsimp only [substComp]; rw [ihp (liftEnv1 σ) (isWireOnly_liftEnv1 hσ)]
    · simp only [substComp, substExpr, liftEnv1, exprWk1, Expr.renameM]
      rw [liftE_substExpr_of_wire I E tbl stbl σ l hσ, liftE_substExpr_of_wire I E tbl stbl (liftEnv1 σ) mk (isWireOnly_liftEnv1 hσ), ihp (liftEnv1 σ) (isWireOnly_liftEnv1 hσ), liftRen_succ_substComp]
      congr 1; congr 1; congr 1; congr 1; congr 1; rw [substComp_renameM_eq, renameM_substComp_eq]
      exact substComp_congr _ fun _ v => by cases v with | zero => rfl | succ v => simp only [liftEnv1, exprWk1, liftRen, expr_renameM_renameM]
  | foldM K l z _ ihf =>
    dsimp only [substComp, liftC]; rw [qFree_substExpr_of_wire tbl σ l hσ, qFree_substExpr_of_wire tbl σ z hσ]; split_ifs
    · dsimp only [substComp]; rw [ihf (liftEnv2 σ) (isWireOnly_liftEnv2 hσ)]
    · simp only [substComp, substExpr, liftEnv1, exprWk1, Expr.renameM]
      rw [liftE_substExpr_of_wire I E tbl stbl σ l hσ, liftE_substExpr_of_wire I E tbl stbl σ z hσ, ihf (liftEnv2 σ) (isWireOnly_liftEnv2 hσ), wk1_substComp, substComp_renameM_eq, renameM_substComp_eq]
      refine congrArg (Comp.bind _) (congrArg (Comp.bind _) (congrArg (Comp.foldM K _ _) (substComp_congr _ fun _ v => ?_)))
      rcases v with _ | (_ | v) <;> first | rfl | simp only [liftEnv1, liftEnv2, exprWk1, liftRen, expr_renameM_renameM]

end SubstWire

section InlOps

variable {S : Sig} {O₁ O₂ : Ops S}

theorem inlOpsE_renameM {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O₁ Γ t) :
    inlOpsE (O₂ := O₂) (e.renameM ξ) = (inlOpsE (O₂ := O₂) e).renameM ξ := by
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o _ iha => exact congrArg (Expr.op (O := Ops.sum O₁ O₂) (Sum.inl o)) (iha ξ)
  | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha
  | inl _ iha | inr _ iha | some _ iha | len _ iha | tconst _ iha => simp only [Expr.renameM, inlOpsE, iha ξ]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb | tget _ _ iha ihb =>
    simp only [Expr.renameM, inlOpsE, iha ξ, ihb ξ]
  | letE _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb =>
    simp only [Expr.renameM, inlOpsE, iha ξ, ihb (liftRen ξ)]
  | ite _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc => simp only [Expr.renameM, inlOpsE, iha ξ, ihb ξ, ihc ξ]
  | caseOpt _ _ _ iha ihb ihc => simp only [Expr.renameM, inlOpsE, iha ξ, ihb ξ, ihc (liftRen ξ)]
  | caseSum _ _ _ iha ihb ihc => simp only [Expr.renameM, inlOpsE, iha ξ, ihb (liftRen ξ), ihc (liftRen ξ)]
  | foldrB _ _ _ _ iha ihb ihc => simp only [Expr.renameM, inlOpsE, iha ξ, ihb ξ, ihc (liftRen (liftRen ξ))]

private theorem inlOpsE_liftEnv1 {Γ Δ : List (Ty S)} {a : Ty S} (σ : ∀ ⦃u⦄, Var Γ u → Expr O₁ Δ u) ⦃u⦄ (v : Var (a :: Γ) u) :
    inlOpsE (O₂ := O₂) (liftEnv1 (a := a) σ v) = liftEnv1 (a := a) (fun ⦃_⦄ x => inlOpsE (σ x)) v := by
  cases v with | zero => rfl | succ v => exact inlOpsE_renameM _ (σ v)

private theorem inlOpsE_liftEnv2 {Γ Δ : List (Ty S)} {a b : Ty S} (σ : ∀ ⦃u⦄, Var Γ u → Expr O₁ Δ u) ⦃u⦄ (v : Var (a :: b :: Γ) u) :
    inlOpsE (O₂ := O₂) (liftEnv2 (a := a) (b := b) σ v) = liftEnv2 (a := a) (b := b) (fun ⦃_⦄ x => inlOpsE (σ x)) v := by
  rcases v with _ | (_ | v) <;> first | rfl | (change inlOpsE (((σ v).renameM _).renameM _) = ((inlOpsE (σ v)).renameM _).renameM _; rw [inlOpsE_renameM, inlOpsE_renameM])

theorem inlOpsE_substExpr {Γ Δ : List (Ty S)} {t : Ty S} (σ : ∀ ⦃u⦄, Var Γ u → Expr O₁ Δ u) (e : Expr O₁ Γ t) :
    inlOpsE (O₂ := O₂) (substExpr σ e) = substExpr (fun ⦃_⦄ v => inlOpsE (σ v)) (inlOpsE e) := by
  induction e generalizing Δ with
  | letE _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb =>
    dsimp only [substExpr, inlOpsE]; rw [iha σ, ihb (liftEnv1 σ)]; exact congrArg _ (substExpr_congr _ (inlOpsE_liftEnv1 σ))
  | caseOpt _ _ _ iha ihb ihc =>
    dsimp only [substExpr, inlOpsE]; rw [iha σ, ihb σ, ihc (liftEnv1 σ)]; exact congrArg _ (substExpr_congr _ (inlOpsE_liftEnv1 σ))
  | caseSum _ _ _ iha ihb ihc =>
    dsimp only [substExpr, inlOpsE]; rw [iha σ, ihb (liftEnv1 σ), ihc (liftEnv1 σ)]; congr 1 <;> exact substExpr_congr _ (inlOpsE_liftEnv1 σ)
  | foldrB _ _ _ _ iha ihb ihc =>
    dsimp only [substExpr, inlOpsE]; rw [iha σ, ihb σ, ihc (liftEnv2 σ)]; exact congrArg _ (substExpr_congr _ (inlOpsE_liftEnv2 σ))
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o _ iha => exact congrArg (Expr.op (O := Ops.sum O₁ O₂) (Sum.inl o)) (iha σ)
  | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha
  | inl _ iha | inr _ iha | some _ iha | len _ iha | tconst _ iha => simp only [substExpr, inlOpsE, iha σ]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb | tget _ _ iha ihb =>
    simp only [substExpr, inlOpsE, iha σ, ihb σ]
  | ite _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc => simp only [substExpr, inlOpsE, iha σ, ihb σ, ihc σ]

theorem inlOpsC_substComp {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ Δ : List (Ty S)} {t : Ty S} (σ : ∀ ⦃u⦄, Var Γ u → Expr O₁ Δ u) (c : Comp O₁ I Γ t) :
    inlOpsC (O₂ := O₂) (substComp σ c) = substComp (fun ⦃_⦄ v => inlOpsE (σ v)) (inlOpsC c) := by
  induction c generalizing Δ with
  | ret _ | sample _ _ | query _ _ => simp [substComp, inlOpsC, inlOpsE_substExpr]
  | bind _ _ ihc ihk => dsimp only [substComp, inlOpsC]; rw [ihc σ, ihk (liftEnv1 σ)]; exact congrArg _ (substComp_congr _ (inlOpsE_liftEnv1 σ))
  | ite _ _ _ ihc ihd => dsimp only [substComp, inlOpsC]; rw [inlOpsE_substExpr, ihc σ, ihd σ]
  | caseOpt _ _ _ ihn ihs => dsimp only [substComp, inlOpsC]; rw [inlOpsE_substExpr, ihn σ, ihs (liftEnv1 σ)]; exact congrArg _ (substComp_congr _ (inlOpsE_liftEnv1 σ))
  | caseSum _ _ _ ihl ihr => dsimp only [substComp, inlOpsC]; rw [inlOpsE_substExpr, ihl (liftEnv1 σ), ihr (liftEnv1 σ)]; congr 1 <;> exact substComp_congr _ (inlOpsE_liftEnv1 σ)
  | iter _ _ _ ihb | findM _ _ _ ihb | anyM _ _ _ ihb | mapM _ _ _ ihb =>
    dsimp only [substComp, inlOpsC]; rw [inlOpsE_substExpr, ihb (liftEnv1 σ)]; exact congrArg _ (substComp_congr _ (inlOpsE_liftEnv1 σ))
  | consumeFirstM _ _ _ _ ihp =>
    dsimp only [substComp, inlOpsC]; rw [inlOpsE_substExpr, ihp (liftEnv1 σ), inlOpsE_substExpr]
    congr 1; · exact substComp_congr _ (inlOpsE_liftEnv1 σ)
    · exact substExpr_congr _ (inlOpsE_liftEnv1 σ)
  | foldM _ _ _ _ ihf => dsimp only [substComp, inlOpsC]; rw [inlOpsE_substExpr, inlOpsE_substExpr, ihf (liftEnv2 σ)]; exact congrArg _ (substComp_congr _ (inlOpsE_liftEnv2 σ))

theorem isWireOnly_inlOpsE {Γ : List (Ty S)} {t : Ty S} (e : Expr O₁ Γ t) :
    isWireOnly (inlOpsE (O₂ := O₂) e) = isWireOnly e := by induction e <;> simp_all [inlOpsE, isWireOnly]

theorem inlOpsE_eval_eq {Γ : List (Ty S)} {t : Ty S} (e : Expr O₁ Γ t) (ρ : Env Γ) :
    (inlOpsE (O₂ := O₂) e).eval ρ = e.eval ρ := Fig8Compile.inlOpsE_eval e ρ

theorem evalEnvMap_inlOpsE :
    ∀ {Γ Δ : List (Ty S)} (σ : ∀ ⦃u⦄, Var Γ u → Expr O₁ Δ u) (ρ' : Env Δ),
      evalEnvMap (fun ⦃_⦄ v => inlOpsE (O₂ := O₂) (σ v)) ρ' = evalEnvMap σ ρ'
  | [], _, _, _ => rfl
  | _ :: _, _, σ, ρ' => congrArg₂ Env.cons (inlOpsE_eval_eq (σ .zero) ρ') (evalEnvMap_inlOpsE (fun _ v => σ (.succ v)) ρ')

end InlOps

section LiftReWire

theorem dropSamplePtC_substComp {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (σ : ∀ ⦃u⦄, Var Γ u → Expr O Δ u)
    (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true) (h' : noSamp isSamplePt (substComp σ c) = true) :
    dropSamplePtC (substComp σ c) h' = substComp σ (dropSamplePtC c h) := by
  induction c generalizing Δ with
  | ret _ | query _ _ => rfl
  | sample s _ => rcases s with _ | _ | (_ | _ | _ | _) <;> first | rfl | exact nomatch h
  | bind _ _ ih1 ih2 => exact congrArg₂ Comp.bind (ih1 σ _ _) (ih2 (liftEnv1 σ) _ _)
  | ite _ _ _ ih1 ih2 => exact congrArg₂ (Comp.ite _) (ih1 σ _ _) (ih2 σ _ _)
  | caseOpt _ _ _ ih1 ih2 => exact congrArg₂ (Comp.caseOpt _) (ih1 σ _ _) (ih2 (liftEnv1 σ) _ _)
  | caseSum _ _ _ ih1 ih2 => exact congrArg₂ (Comp.caseSum _) (ih1 (liftEnv1 σ) _ _) (ih2 (liftEnv1 σ) _ _)
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih => exact congrArg _ (ih (liftEnv1 σ) _ _)
  | consumeFirstM K _ _ _ ih => exact congrArg (fun p' => Comp.consumeFirstM K _ p' _) (ih (liftEnv1 σ) _ _)
  | foldM K _ _ _ ih => exact congrArg (Comp.foldM K _ _) (ih (liftEnv2 σ) _ _)

theorem reSampC_substComp {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (f : SampFn I) {Γ Δ : List (Ty S)} {t : Ty S} (σ : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (c : Comp O I Γ t) :
    reSampC f (substComp σ c) = substComp σ (reSampC f c) := by
  induction c generalizing Δ with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 => exact congrArg₂ Comp.bind (ih1 σ) (ih2 (liftEnv1 σ))
  | ite _ _ _ ih1 ih2 => exact congrArg₂ (Comp.ite _) (ih1 σ) (ih2 σ)
  | caseOpt _ _ _ ih1 ih2 => exact congrArg₂ (Comp.caseOpt _) (ih1 σ) (ih2 (liftEnv1 σ))
  | caseSum _ _ _ ih1 ih2 => exact congrArg₂ (Comp.caseSum _) (ih1 (liftEnv1 σ)) (ih2 (liftEnv1 σ))
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih => exact congrArg _ (ih (liftEnv1 σ))
  | consumeFirstM K _ _ _ ih => exact congrArg (fun p' => Comp.consumeFirstM K _ p' _) (ih (liftEnv1 σ))
  | foldM K _ _ _ ih => exact congrArg (Comp.foldM K _ _) (ih (liftEnv2 σ))

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}

private theorem dropReSamp_congr (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {d₁ d₂ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)) Δ t}
    (hd : d₁ = d₂) (h₁ : noSamp isSamplePt d₁ = true) (h₂ : noSamp isSamplePt d₂ = true) :
    reSampC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0) (dropSamplePtC d₁ h₁) =
      reSampC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0) (dropSamplePtC d₂ h₂) := by subst hd; rfl

theorem liftReC_substComp_of_wire (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (σ : ∀ ⦃u⦄, Var Γ u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (hσ : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (σ v) = true)
    (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t) :
    liftReC C K Dh encPt encT decT lam I hw0 (substComp σ c) =
      substComp (fun ⦃_⦄ v => inlOpsE (inlOpsE (σ v))) (liftReC C K Dh encPt encT decT lam I hw0 c) := by
  let σ' : ∀ ⦃u⦄, Var Γ u → Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Δ u := fun ⦃_⦄ v => inlOpsE (inlOpsE (σ v))
  have hσ' : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (σ' v) = true := fun _ v => by dsimp only [σ']; rw [isWireOnly_inlOpsE, isWireOnly_inlOpsE]; exact hσ v
  have hinl : inlOpsC (O₂ := _) (inlOpsC (O₂ := _) (substComp σ c)) = substComp σ' (inlOpsC (inlOpsC c)) := by rw [inlOpsC_substComp, inlOpsC_substComp]
  let c₁ := liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) (inlOpsC (inlOpsC (substComp σ c)))
  let c₂ := liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) (inlOpsC (inlOpsC c))
  have hlift : c₁ = substComp σ' c₂ := by change liftC _ _ _ _ (inlOpsC (inlOpsC (substComp σ c))) = _; rw [hinl]; exact liftC_substComp_of_wire _ _ _ _ σ' _ hσ'
  have h1 := noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (inlOpsC (inlOpsC (substComp σ c)))
  have h2 := noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (inlOpsC (inlOpsC c))
  exact (dropReSamp_congr C K Dh encPt encT decT lam I hw0 hlift h1 (hlift ▸ h1)).trans
    ((congrArg (reSampC _) (dropSamplePtC_substComp (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) σ' c₂ h2 (hlift ▸ h1))).trans
      (reSampC_substComp _ σ' _))

theorem liftReE_substExpr_of_wire (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (σ : ∀ ⦃u⦄, Var Γ u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (hσ : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (σ v) = true)
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t) :
    liftReE C K Dh encPt encT decT lam I hw0 (substExpr σ e) =
      substComp (fun ⦃_⦄ v => inlOpsE (inlOpsE (σ v))) (liftReE C K Dh encPt encT decT lam I hw0 e) :=
  liftReC_substComp_of_wire C K Dh encPt encT decT lam I hw0 σ hσ (.ret e)

theorem SessOK.liftReC_substWire {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P₀ : Env Γ → Prop} {Q₀ : Env Γ → t.denote → Prop} {P : Env Δ → Prop} {Q : Env Δ → t.denote → Prop} {B : ℕ}
    (σ : ∀ ⦃u⦄, Var Γ u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (hσ : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (σ v) = true)
    {c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t}
    (hc : SessOK w enc A Wd P₀ (liftReC C K Dh encPt encT decT lam I hw0 c) Q₀ B)
    (hP : ∀ ρ', P ρ' → P₀ (evalEnvMap σ ρ')) (hQ : ∀ ρ' y, P ρ' → Q₀ (evalEnvMap σ ρ') y → Q ρ' y) :
    SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 (substComp σ c)) Q B := by
  rw [liftReC_substComp_of_wire C K Dh encPt encT decT lam I hw0 σ hσ c]
  let σS : ∀ ⦃u⦄, Var Γ u → Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Δ u := fun ⦃_⦄ v => inlOpsE (O₂ := _) (inlOpsE (O₂ := _) (σ v))
  have hσ' : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (σS v) = true := fun _ v => by dsimp only [σS]; rw [isWireOnly_inlOpsE, isWireOnly_inlOpsE]; exact hσ v
  have hev : ∀ ρ', evalEnvMap σS ρ' = evalEnvMap σ ρ' := fun ρ' => by dsimp only [σS]; rw [evalEnvMap_inlOpsE, evalEnvMap_inlOpsE]
  exact (SessOK.substComp_wire σS hσ' hc).conseq (fun ρ' hp' => by rw [hev]; exact hP ρ' hp') (fun ρ' y hp' hq => by rw [hev] at hq; exact hQ ρ' y hp' hq) le_rfl

theorem SessOK.liftReE_substWire {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P₀ : Env Γ → Prop} {Q₀ : Env Γ → t.denote → Prop} {P : Env Δ → Prop} {Q : Env Δ → t.denote → Prop} {B : ℕ}
    (σ : ∀ ⦃u⦄, Var Γ u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (hσ : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (σ v) = true)
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t}
    (he : SessOK w enc A Wd P₀ (liftReE C K Dh encPt encT decT lam I hw0 e) Q₀ B)
    (hP : ∀ ρ', P ρ' → P₀ (evalEnvMap σ ρ')) (hQ : ∀ ρ' y, P ρ' → Q₀ (evalEnvMap σ ρ') y → Q ρ' y) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (substExpr σ e)) Q B :=
  SessOK.liftReC_substWire σ hσ he hP hQ

end LiftReWire

/-! ## §2. Zero-Overhead Real-to-Slot Transfer (`castCoinToSlot`, `substOK_of_real_coinComp`) -/

section RealToSlot

/-- Embed any query-free `coinOnlyBaseIface` computation into `slotOtccaTargetIface` verbatim. -/
@[expose] def castCoinToSlot {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {encT : Pt → PublicKey} :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
      Comp (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) Γ t →
      Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t
  | _, _, .ret e => .ret e
  | _, _, .bind c k => .bind (castCoinToSlot c) (castCoinToSlot k)
  | _, _, .ite b c d => .ite b (castCoinToSlot c) (castCoinToSlot d)
  | _, _, .caseOpt e n s => .caseOpt e (castCoinToSlot n) (castCoinToSlot s)
  | _, _, .caseSum e l r => .caseSum e (castCoinToSlot l) (castCoinToSlot r)
  | _, _, .sample s e => Comp.sample (O := atomicFsOps ℓ Pt C encT) (I := slotOtccaTargetIface ℓ Pt) s e
  | _, _, .query g _ => nomatch g
  | _, _, .iter n e body => .iter n e (castCoinToSlot body)
  | _, _, .findM K l p => .findM K l (castCoinToSlot p)
  | _, _, .anyM K l p => .anyM K l (castCoinToSlot p)
  | _, _, .mapM K l f => .mapM K l (castCoinToSlot f)
  | _, _, .consumeFirstM K l p mk => .consumeFirstM K l (castCoinToSlot p) mk
  | _, _, .foldM K l z f => .foldM K l z (castCoinToSlot f)

/-- True when `c` contains no zero-iteration loops (where `substNoQueryComp` replaces the loop body
with a dummy return). Always `true` for all `HybridCosted` subroutines (`rfl`). -/
@[expose] def noZeroLoop {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => true
  | _, _, .bind c k => noZeroLoop c && noZeroLoop k
  | _, _, .ite _ c d => noZeroLoop c && noZeroLoop d
  | _, _, .caseOpt _ n s => noZeroLoop n && noZeroLoop s
  | _, _, .caseSum _ l r => noZeroLoop l && noZeroLoop r
  | _, _, .iter 0 _ _ | _, _, .foldM 0 _ _ _ | _, _, .findM 0 _ _ | _, _, .anyM 0 _ _
  | _, _, .mapM 0 _ _ | _, _, .consumeFirstM 0 _ _ _ => false
  | _, _, .iter (_ + 1) _ b | _, _, .foldM (_ + 1) _ _ b | _, _, .findM (_ + 1) _ b
  | _, _, .anyM (_ + 1) _ b | _, _, .mapM (_ + 1) _ b | _, _, .consumeFirstM (_ + 1) _ b _ => noZeroLoop b

private theorem castCoinToSlot_queries_zero {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {lam : Pt} {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) Γ t) :
    (liftFsSlotComp (Dh := Dh) (encPt := encPt) (lam := lam) (castCoinToSlot c)).queries (fun _ => 1) (fun _ => 0) = 0 := by
  induction c with | query g _ => exact nomatch g | _ => simp_all [castCoinToSlot, liftFsSlotComp, Comp.queries]

private theorem iterM_thread {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type}
    (f : α → m α) (g : α × β → m (α × β)) (r : β) (hg : ∀ a, g (a, r) = f a >>= fun a' => pure (a', r)) :
    ∀ n a, iterM g n (a, r) = iterM f n a >>= fun a' => pure (a', r)
  | 0, _ => by simp [iterM]
  | n + 1, a => by simp only [iterM, hg, bind_assoc, pure_bind]; exact bind_congr fun a' => iterM_thread f g r hg n a'

private theorem foldML_thread {m : Type → Type} [Monad m] [LawfulMonad m] {α β γ : Type}
    (f : α → β → m β) (g : α → β × γ → m (β × γ)) (r : γ) (hg : ∀ x b, g x (b, r) = f x b >>= fun b' => pure (b', r)) :
    ∀ xs b, foldML g (b, r) xs = foldML f b xs >>= fun b' => pure (b', r)
  | [], _ => by simp [foldML]
  | x :: xs, b => by simp only [foldML, hg, bind_assoc, pure_bind]; exact bind_congr fun b' => foldML_thread f g r hg xs b'

section GenericHelpers

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

private theorem mem_gsupp_bind_pair_iff {A : AnsPred I} {α β : Type}
    {oa : OracleComp (unifSpec + wireSpec I) α} {r : β} {p : α × β} :
    p ∈ gsupp I A (oa >>= fun v => pure (v, r)) ↔ p.1 ∈ gsupp I A oa ∧ p.2 = r := by
  refine ⟨fun hp => by obtain ⟨v, hv, hp'⟩ := mem_gsupp_bind hp; cases mem_gsupp_pure hp'; exact ⟨hv, rfl⟩,
    fun ⟨h1, h2⟩ => ?_⟩
  simp only [gsupp, Set.mem_ofPred_eq, simulateQ_bind, OptionT.run_bind, Option.elimM, mem_support_bind_iff]
  exact ⟨some p.1, h1, by rcases p with ⟨a, b⟩; dsimp only at h2; subst h2; simp⟩

private theorem substComp_var_renameM {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t) :
    substComp (fun ⦃_⦄ v => Expr.var (ξ v)) c = c.renameM ξ := by
  induction c generalizing Δ with
  | ret _ | sample _ _ | query _ _ => simp [substComp, Comp.renameM, substExpr_var_renameM]
  | bind _ _ ih1 ih2 => dsimp only [substComp, Comp.renameM]; rw [ih1 ξ, ← ih2 (liftRen ξ)]; exact congrArg _ (substComp_congr _ fun _ v => by cases v <;> rfl)
  | ite _ _ _ ih1 ih2 => dsimp only [substComp, Comp.renameM]; rw [substExpr_var_renameM, ih1 ξ, ih2 ξ]
  | caseOpt _ _ _ ih1 ih2 => dsimp only [substComp, Comp.renameM]; rw [substExpr_var_renameM, ih1 ξ, ← ih2 (liftRen ξ)]; exact congrArg _ (substComp_congr _ fun _ v => by cases v <;> rfl)
  | caseSum _ _ _ ih1 ih2 => dsimp only [substComp, Comp.renameM]; rw [substExpr_var_renameM, ← ih1 (liftRen ξ), ← ih2 (liftRen ξ)]; congr 1 <;> exact substComp_congr _ fun _ v => by cases v <;> rfl
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
    dsimp only [substComp, Comp.renameM]; rw [substExpr_var_renameM, ← ih (liftRen ξ)]; exact congrArg _ (substComp_congr _ fun _ v => by cases v <;> rfl)
  | consumeFirstM _ _ _ _ ih =>
    dsimp only [substComp, Comp.renameM]; rw [substExpr_var_renameM, ← ih (liftRen ξ), ← substExpr_var_renameM (liftRen ξ)]
    congr 1; · exact substComp_congr _ fun _ v => by cases v <;> rfl
    · exact substExpr_congr _ fun _ v => by cases v <;> rfl
  | foldM _ _ _ _ ih =>
    dsimp only [substComp, Comp.renameM]; rw [substExpr_var_renameM, substExpr_var_renameM, ← ih (liftRen (liftRen ξ))]
    exact congrArg _ (substComp_congr _ fun _ v => by rcases v with _ | (_ | v) <;> rfl)

private structure ThreadRel (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I) (Wd : SiteD O I)
    {Γ Δ : List (Ty S)} {t rStTy : Ty S} (σ : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (rExpr : Expr O Δ rStTy)
    (c_L : Comp O I Γ t) (c_R : Comp O I Δ (.prod t rStTy)) : Prop where
  eval : ∀ ρ : Env Δ, wireEval c_R ρ = (wireEval c_L (evalEnvMap σ ρ) >>= fun v => pure (v, rExpr.eval ρ))
  fits : ∀ ρ : Env Δ, EnvFitsW w enc ρ → compFitsW w enc A c_L (evalEnvMap σ ρ) → compFitsW w enc A c_R ρ
  dyn : ∀ ρ : Env Δ, dynX A Wd c_R ρ = dynX A Wd c_L (evalEnvMap σ ρ)

private theorem evalEnvMap_var_id :
    ∀ {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ρ' : Env Δ) (ρ : Env Γ),
      (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) → evalEnvMap (fun ⦃_⦄ v => (Expr.var (ξ v) : Expr O Δ _)) ρ' = ρ
  | [], _, _, _, .nil, _ => rfl
  | _ :: _, _, ξ, ρ', .cons _ ρ, hξ => congrArg₂ Env.cons (hξ .zero) (evalEnvMap_var_id (fun _ v => ξ (.succ v)) ρ' ρ (fun _ v => hξ (.succ v)))

private theorem exprWk1_eval {Γ : List (Ty S)} {a t : Ty S} (e : Expr O Γ t) (x : a.denote) (ρ : Env Γ) :
    (exprWk1 (a := a) e).eval (.cons x ρ) = e.eval ρ := by
  dsimp only [exprWk1]; rw [← substExpr_var_renameM, substExpr_eval, evalEnvMap_var_id (fun ⦃_⦄ v => Var.succ (u := a) v) (.cons x ρ) ρ (fun _ _ => rfl)]

private theorem isWireOnly_liftEnvFold {a u rStTy : Ty S} {Γ Δ : List (Ty S)} {σ : ∀ ⦃v⦄, Var Γ v → Expr O Δ v}
    (hσ : ∀ ⦃v⦄ (x : Var Γ v), isWireOnly (σ x) = true) :
    ∀ ⦃v⦄ (x : Var (a :: u :: Γ) v), isWireOnly (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.liftEnvFold (rStTy := rStTy) σ x) = true
  | _, .zero | _, .succ .zero => rfl
  | _, .succ (.succ x) => (isWireOnly_renameM _ _).trans ((isWireOnly_renameM _ _).trans (hσ x))

private theorem evalEnvMap_wk2 {a b : Ty S} {Δ : List (Ty S)} :
    ∀ {Γ : List (Ty S)} (σ : ∀ ⦃v⦄, Var Γ v → Expr O Δ v) (x : a.denote) (y : b.denote) (ρ : Env Δ),
      evalEnvMap (fun ⦃_⦄ v => exprWk1 (a := a) (exprWk1 (a := b) (σ v))) (.cons x (.cons y ρ)) = evalEnvMap σ ρ
  | [], _, _, _, _ => rfl
  | _ :: _, σ, x, y, ρ => congrArg₂ Env.cons (by rw [exprWk1_eval, exprWk1_eval]) (evalEnvMap_wk2 (fun _ v => σ (.succ v)) x y ρ)

private theorem evalEnvMap_liftEnvFold {a u rStTy : Ty S} {Γ Δ : List (Ty S)}
    (σ : ∀ ⦃v⦄, Var Γ v → Expr O Δ v) (x : a.denote) (p : u.denote × rStTy.denote) (ρ : Env Δ) :
    evalEnvMap (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.liftEnvFold (rStTy := rStTy) σ) (.cons x (.cons p ρ)) =
      .cons x (.cons p.1 (evalEnvMap σ ρ)) :=
  congrArg (Env.cons (t := a) x) (congrArg (Env.cons (t := u) p.1) (evalEnvMap_wk2 (a := a) (b := .prod u rStTy) σ x p ρ))

private theorem wireEval_wk1 {Γ : List (Ty S)} {a t : Ty S} {c : Comp O I Γ t} {x : a.denote} {ρ : Env Γ} :
    wireEval (c.wk1 (a := a)) (.cons x ρ) = wireEval c ρ := Fig8LiftSOK.wireEval_renameM c _ ρ (.cons x ρ) (fun _ _ => rfl)

private theorem compFitsW_wk1 {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S)} {a t : Ty S} {c : Comp O I Γ t} {x : a.denote} {ρ : Env Γ} :
    compFitsW w enc A (c.wk1 (a := a)) (.cons x ρ) ↔ compFitsW w enc A c ρ := Fig8LiftSOK.compFitsW_renameM w enc A c _ ρ (.cons x ρ) (fun _ _ => rfl)

private theorem dynX_wk1 {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)} {a t : Ty S}
    {c : Comp O I Γ t} {x : a.denote} {ρ : Env Γ} :
    dynX A W (c.wk1 (a := a)) (.cons x ρ) = dynX A W c ρ := Fig8LiftSOK.dynX_renameM A W c _ ρ (.cons x ρ) (fun _ _ => rfl)

private theorem wireEval_renLift1 {Γ : List (Ty S)} {a b t : Ty S} {c : Comp O I (a :: Γ) t}
    {x : a.denote} {y : b.denote} {ρ : Env Γ} :
    wireEval (c.renameM (liftRen (a := a) (fun ⦃_⦄ v => Var.succ (u := b) v))) (.cons x (.cons y ρ)) = wireEval c (.cons x ρ) :=
  Fig8LiftSOK.wireEval_renameM c _ (.cons x ρ) (.cons x (.cons y ρ)) (fun _ v => by cases v <;> rfl)

private theorem compFitsW_renLift1 {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S)} {a b t : Ty S} {c : Comp O I (a :: Γ) t} {x : a.denote} {y : b.denote} {ρ : Env Γ} :
    compFitsW w enc A (c.renameM (liftRen (a := a) (fun ⦃_⦄ v => Var.succ (u := b) v))) (.cons x (.cons y ρ)) ↔ compFitsW w enc A c (.cons x ρ) :=
  Fig8LiftSOK.compFitsW_renameM w enc A c _ (.cons x ρ) (.cons x (.cons y ρ)) (fun _ v => by cases v <;> rfl)

private theorem dynX_renLift1 {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)} {a b t : Ty S}
    {c : Comp O I (a :: Γ) t} {x : a.denote} {y : b.denote} {ρ : Env Γ} :
    dynX A W (c.renameM (liftRen (a := a) (fun ⦃_⦄ v => Var.succ (u := b) v))) (.cons x (.cons y ρ)) = dynX A W c (.cons x ρ) :=
  Fig8LiftSOK.dynX_renameM A W c _ (.cons x ρ) (.cons x (.cons y ρ)) (fun _ v => by cases v <;> rfl)

private theorem wireEval_renLift2 {Γ : List (Ty S)} {a u b c_ty t : Ty S} {f : Comp O I (a :: u :: Γ) t}
    {x : a.denote} {p : u.denote} {y : b.denote} {z : c_ty.denote} {ρ : Env Γ} :
    wireEval (f.renameM (liftRen (a := a) (liftRen (a := u) (fun ⦃_⦄ v => Var.succ (u := b) (Var.succ (u := c_ty) v)))))
      (.cons x (.cons p (.cons y (.cons z ρ)))) = wireEval f (.cons x (.cons p ρ)) :=
  Fig8LiftSOK.wireEval_renameM f _ (.cons x (.cons p ρ)) (.cons x (.cons p (.cons y (.cons z ρ)))) (fun _ v => by rcases v with _ | (_ | v) <;> rfl)

private theorem compFitsW_renLift2 {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S)} {a u b c_ty t : Ty S} {f : Comp O I (a :: u :: Γ) t} {x : a.denote} {p : u.denote} {y : b.denote} {z : c_ty.denote} {ρ : Env Γ} :
    compFitsW w enc A (f.renameM (liftRen (a := a) (liftRen (a := u) (fun ⦃_⦄ v => Var.succ (u := b) (Var.succ (u := c_ty) v)))))
      (.cons x (.cons p (.cons y (.cons z ρ)))) ↔ compFitsW w enc A f (.cons x (.cons p ρ)) :=
  Fig8LiftSOK.compFitsW_renameM w enc A f _ (.cons x (.cons p ρ)) (.cons x (.cons p (.cons y (.cons z ρ)))) (fun _ v => by rcases v with _ | (_ | v) <;> rfl)

private theorem dynX_renLift2 {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)} {a u b c_ty t : Ty S}
    {f : Comp O I (a :: u :: Γ) t} {x : a.denote} {p : u.denote} {y : b.denote} {z : c_ty.denote} {ρ : Env Γ} :
    dynX A W (f.renameM (liftRen (a := a) (liftRen (a := u) (fun ⦃_⦄ v => Var.succ (u := b) (Var.succ (u := c_ty) v)))))
      (.cons x (.cons p (.cons y (.cons z ρ)))) = dynX A W f (.cons x (.cons p ρ)) :=
  Fig8LiftSOK.dynX_renameM A W f _ (.cons x (.cons p ρ)) (.cons x (.cons p (.cons y (.cons z ρ)))) (fun _ v => by rcases v with _ | (_ | v) <;> rfl)

private theorem foldM_dynX_set_eq {Af : AnsPred I} {Wdf : SiteD O I} {Γ Δ : List (Ty S)} {a u rStTy : Ty S}
    (fR : Comp O I (a :: .prod u rStTy :: Δ) (.prod u rStTy)) (fL : Comp O I (a :: u :: Γ) u)
    (Kc : ℕ) (xs : List a.denote) (ρ : Env Δ) (ρL : Env Γ) (z0 : u.denote) (rv : rStTy.denote)
    (hFold : ∀ l' : List a.denote, foldML (fun x p => wireEval fR (.cons x (.cons p ρ))) (z0, rv) l' =
      foldML (fun x acc => wireEval fL (.cons x (.cons acc ρL))) z0 l' >>= fun v => pure (v, rv))
    (hDyn : ∀ (x : a.denote) (p : u.denote × rStTy.denote), dynX Af Wdf fR (.cons x (.cons p ρ)) = dynX Af Wdf fL (.cons x (.cons p.1 ρL))) :
    { k | ∃ i < Kc + 1, ∃ x ∈ xs.take (Kc + 1),
      ∃ p ∈ gsupp _ Af (foldML (fun y q => wireEval (fR.renameM (liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ v)))))
        (.cons y (.cons q (.cons (t := .prod u rStTy) (z0, rv) (.cons (t := .list a) xs ρ))))) (z0, rv) (xs.take i)),
      k = dynX Af Wdf (fR.renameM (liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ v)))))
        (.cons x (.cons p (.cons (t := .prod u rStTy) (z0, rv) (.cons (t := .list a) xs ρ)))) } =
    { k | ∃ i < Kc + 1, ∃ x ∈ xs.take (Kc + 1),
      ∃ acc ∈ gsupp _ Af (foldML (fun y q => wireEval (fL.renameM (liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ v)))))
        (.cons y (.cons q (.cons z0 (.cons (t := .list a) xs ρL))))) z0 (xs.take i)),
      k = dynX Af Wdf (fL.renameM (liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ v)))))
        (.cons x (.cons acc (.cons z0 (.cons (t := .list a) xs ρL)))) } := by
  have hR : (fun y q => wireEval (fR.renameM (liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ v)))))
      (.cons y (.cons q (.cons (t := .prod u rStTy) (z0, rv) (.cons (t := .list a) xs ρ))))) = (fun y q => wireEval fR (.cons y (.cons q ρ))) :=
    funext fun _ => funext fun _ => wireEval_renLift2
  have hL : (fun y q => wireEval (fL.renameM (liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ v)))))
      (.cons y (.cons q (.cons z0 (.cons (t := .list a) xs ρL))))) = (fun y q => wireEval fL (.cons y (.cons q ρL))) :=
    funext fun _ => funext fun _ => wireEval_renLift2
  ext k; refine ⟨fun ⟨i, hi, x, hx, p, hp, hk⟩ => ?_, fun ⟨i, hi, x, hx, acc, hacc, hk⟩ => ?_⟩
  · rw [hR, hFold, mem_gsupp_bind_pair_iff] at hp
    exact ⟨i, hi, x, hx, p.1, by rw [hL]; exact hp.1, by rw [hk, dynX_renLift2, dynX_renLift2, hDyn]⟩
  · rw [hL] at hacc
    exact ⟨i, hi, x, hx, (acc, rv), by rw [hR, hFold, mem_gsupp_bind_pair_iff]; exact ⟨hacc, rfl⟩, by rw [hk, dynX_renLift2, dynX_renLift2, hDyn]⟩

private theorem threadRel_foldM_else_aux {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {Af : AnsPred I} {Wdf : SiteD O I}
    {Γ Δ : List (Ty S)} {a u rStTy : Ty S} (σS : ∀ ⦃v⦄, Var Γ v → Expr O Δ v) (hσS : ∀ ⦃v⦄ (x : Var Γ v), isWireOnly (σS x) = true)
    (rS : Expr O Δ rStTy) (hrS : isWireOnly rS = true) (Kc : ℕ)
    (lC : Comp O I Γ (.list a)) (zL : Comp O I Γ u) (zR : Comp O I Δ (.prod u rStTy))
    (fL : Comp O I (a :: u :: Γ) u) (fR : Comp O I (a :: .prod u rStTy :: Δ) (.prod u rStTy))
    (hzPair : ThreadRel w enc Af Wdf σS rS zL zR)
    (hFoldEval : ∀ ρ xs b (rv : rStTy.denote), foldML (fun x p => wireEval fR (.cons x (.cons p ρ))) (b, rv) xs =
      foldML (fun x acc => wireEval fL (.cons x (.cons acc (evalEnvMap σS ρ)))) b xs >>= fun b' => pure (b', rv))
    (hfFits : ∀ ρ (x : a.denote) (p : u.denote × rStTy.denote), EnvFitsW w enc (.cons x (.cons (t := .prod u rStTy) p ρ)) →
      compFitsW w enc Af fL (.cons x (.cons p.1 (evalEnvMap σS ρ))) → compFitsW w enc Af fR (.cons x (.cons (t := .prod u rStTy) p ρ)))
    (hfDyn : ∀ ρ (x : a.denote) (p : u.denote × rStTy.denote), dynX Af Wdf fR (.cons x (.cons p ρ)) = dynX Af Wdf fL (.cons x (.cons p.1 (evalEnvMap σS ρ)))) :
    ThreadRel w enc Af Wdf σS rS
      (.bind lC (.bind zL.wk1 (.foldM (Kc + 1) (.var (.succ .zero)) (.var .zero) (fL.renameM (liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ v))))))))
      (.bind (substComp σS lC) (.bind zR.wk1 (.foldM (Kc + 1) (.var (.succ .zero)) (.var .zero) (fR.renameM (liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ v)))))))) := by
  have hRenF1 : ∀ (xs : List a.denote) (z0 : u.denote × rStTy.denote) (ρ : Env Δ),
      (fun x p => wireEval (fR.renameM (liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ v))))) (.cons x (.cons p (.cons (t := .prod u rStTy) z0 (.cons (t := .list a) xs ρ))))) =
      (fun x p => wireEval fR (.cons x (.cons p ρ))) := fun _ _ _ => funext fun _ => funext fun _ => wireEval_renLift2
  have hRenF2 : ∀ (xs : List a.denote) (z0 : u.denote) (ρ : Env Δ),
      (fun x acc => wireEval (fL.renameM (liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ v))))) (.cons x (.cons acc (.cons z0 (.cons (t := .list a) xs (evalEnvMap σS ρ)))))) =
      (fun x acc => wireEval fL (.cons x (.cons acc (evalEnvMap σS ρ)))) := fun _ _ _ => funext fun _ => funext fun _ => wireEval_renLift2
  refine ⟨fun ρ => ?_, fun ρ hρ hfL => ?_, fun ρ => ?_⟩
  · simp only [wireEval, wireEval_substComp σS, bind_assoc]
    exact bind_congr fun xs => by
      rw [wireEval_wk1, wireEval_wk1, hzPair.eval ρ, bind_assoc]
      exact bind_congr fun z0 => by simp only [pure_bind, Expr.eval, Env.get, hRenF1, hRenF2]; exact hFoldEval ρ (xs.take (Kc + 1)) z0 (rS.eval ρ)
  · obtain ⟨hfl, hfk1⟩ := hfL; have hflR := (compFitsW_substComp_of_wire w enc Af σS lC ρ hσS).mpr hfl
    refine ⟨hflR, fun xs hxs => ?_⟩
    rw [wireEval_substComp σS] at hxs
    have hfxs := compFitsW_val w enc Af _ ρ hρ hflR xs (by rwa [wireEval_substComp σS])
    obtain ⟨_, hfzL, hfk2⟩ := hfk1 xs hxs
    refine ⟨hfxs, (compFitsW_wk1 (a := .list a) (x := xs)).mpr (hzPair.fits ρ hρ (compFitsW_wk1.mp hfzL)), fun p₀ hp₀ => ?_⟩
    have hp₀w := hp₀; rw [wireEval_wk1, hzPair.eval ρ, mem_gsupp_bind_pair_iff] at hp₀w; obtain ⟨hz₀, hr₀⟩ := hp₀w
    obtain ⟨hfp₀1, hfK, _, _, hfStep⟩ := hfk2 p₀.1 (by rwa [wireEval_wk1])
    have hfp₀ : ValFitsW w enc (.prod u rStTy) p₀ := ⟨hfp₀1, hr₀ ▸ exprFitsW_val w enc rS ρ hρ (exprFitsW_of_isWireOnly w enc rS hrS ρ)⟩
    refine ⟨hfp₀, hfK, trivial, trivial, fun i hi x hx p hp => ?_⟩
    simp only [Expr.eval, Env.get] at hx hp hfStep
    have hpEq : p₀ = (p₀.1, rS.eval ρ) := Prod.ext rfl hr₀
    rw [hRenF1, hpEq, hFoldEval, mem_gsupp_bind_pair_iff] at hp; obtain ⟨hacc, hpr⟩ := hp; rw [hRenF2] at hfStep
    have hfx : ValFitsW w enc _ x := hfxs.2 x (List.mem_of_getElem? hx)
    have hfp : ValFitsW w enc (.prod _ rStTy) p := ⟨(hfStep i hi x hx p.1 hacc).1, hpr ▸ exprFitsW_val w enc rS ρ hρ (exprFitsW_of_isWireOnly w enc rS hrS ρ)⟩
    exact ⟨hfp, compFitsW_renLift2.mpr (hfFits ρ x p ⟨hfx, hfp, hρ⟩ (compFitsW_renLift2.mp (hfStep i hi x hx p.1 hacc).2))⟩
  · simp only [dynX, wireEval_substComp σS, dynX_substComp_of_wire Af Wdf σS lC ρ hσS]
    refine congrArg (_ + ·) (congrArg sSup (Set.image_congr fun xs _ => ?_))
    rw [dynX_wk1, dynX_wk1, hzPair.dyn ρ, wireEval_wk1, wireEval_wk1, hzPair.eval ρ]
    refine congrArg (_ + ·) (congrArg sSup (Set.ext fun m' => ?_))
    simp only [Expr.eval, Env.get]
    refine ⟨fun ⟨⟨z0, rv'⟩, hp₀, hm⟩ => ?_, fun ⟨z0, hz0, hm⟩ => ?_⟩
    · rw [mem_gsupp_bind_pair_iff] at hp₀; rcases hp₀ with ⟨hz0, rfl⟩
      exact ⟨z0, hz0, by rw [← hm]; simp only [exprWork]; exact congrArg (0 + 0 + (Kc + 1) * ·) (congrArg sSup (foldM_dynX_set_eq fR fL Kc xs ρ (evalEnvMap σS ρ) z0 (rS.eval ρ) (fun l' => hFoldEval ρ l' z0 (rS.eval ρ)) (hfDyn ρ)).symm)⟩
    · exact ⟨(z0, rS.eval ρ), mem_gsupp_bind_pair_iff.mpr ⟨hz0, rfl⟩, by rw [← hm]; simp only [exprWork]; exact congrArg (0 + 0 + (Kc + 1) * ·) (congrArg sSup (foldM_dynX_set_eq fR fL Kc xs ρ (evalEnvMap σS ρ) z0 (rS.eval ρ) (fun l' => hFoldEval ρ l' z0 (rS.eval ρ)) (hfDyn ρ)))⟩

private theorem threadRel_ite_else_aux {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {Af : AnsPred I} {Wdf : SiteD O I}
    {Γ Δ : List (Ty S)} {t rStTy : Ty S} (σS : ∀ ⦃v⦄, Var Γ v → Expr O Δ v) (hσS : ∀ ⦃v⦄ (x : Var Γ v), isWireOnly (σS x) = true)
    (rS : Expr O Δ rStTy) (bC : Comp O I Γ .bool) (cL dL : Comp O I Γ t) (cR dR : Comp O I Δ (.prod t rStTy))
    (hc : ThreadRel w enc Af Wdf σS rS cL cR) (hd : ThreadRel w enc Af Wdf σS rS dL dR) :
    ThreadRel w enc Af Wdf σS rS (.bind bC (.ite (.var .zero) cL.wk1 dL.wk1)) (.bind (substComp σS bC) (.ite (.var .zero) cR.wk1 dR.wk1)) := by
  refine ⟨fun ρ => ?_, fun ρ hρ hfL => ?_, fun ρ => ?_⟩
  · simp only [wireEval, wireEval_substComp σS, bind_assoc]
    exact bind_congr fun v => by simp only [Expr.eval, Env.get, wireEval_wk1]; cases v <;> [exact hd.eval ρ; exact hc.eval ρ]
  · obtain ⟨hfb, hfk⟩ := hfL; have hfbR := (compFitsW_substComp_of_wire w enc Af σS bC ρ hσS).mpr hfb
    refine ⟨hfbR, fun v hv => ?_⟩; rw [wireEval_substComp σS] at hv
    refine ⟨compFitsW_val w enc Af _ ρ hρ hfbR v (by rwa [wireEval_substComp σS]), trivial, ?_⟩
    have hk0 := (hfk v hv).2.2; cases v <;> simp only [Expr.eval, Env.get, Bool.false_eq_true, ↓reduceIte, compFitsW_wk1] at hk0 ⊢
    · exact hd.fits ρ hρ hk0
    · exact hc.fits ρ hρ hk0
  · simp only [dynX, wireEval_substComp σS, dynX_substComp_of_wire Af Wdf σS bC ρ hσS]
    refine congrArg (_ + ·) (congrArg sSup (Set.image_congr fun v _ => ?_))
    cases v <;> simp only [exprWork, Nat.zero_add, Expr.eval, Env.get, Bool.false_eq_true, ↓reduceIte, dynX_wk1]
    · exact hd.dyn ρ
    · exact hc.dyn ρ

private theorem iter_dynX_set_eq {Af : AnsPred I} {Wdf : SiteD O I} {Γ Δ : List (Ty S)} {t rStTy : Ty S}
    (bodyR : Comp O I (.prod t rStTy :: Δ) (.prod t rStTy)) (bodyL : Comp O I (t :: Γ) t)
    (n : ℕ) (ρ : Env Δ) (ρL : Env Γ) (a : t.denote) (rv : rStTy.denote)
    (hIter : ∀ k : ℕ, iterM (fun p => wireEval bodyR (.cons p ρ)) k (a, rv) =
      iterM (fun x => wireEval bodyL (.cons x ρL)) k a >>= fun v => pure (v, rv))
    (hDyn : ∀ p : t.denote × rStTy.denote, dynX Af Wdf bodyR (.cons p ρ) = dynX Af Wdf bodyL (.cons p.1 ρL)) :
    { k | ∃ j < n + 1, ∃ p ∈ gsupp _ Af (iterM (fun q => wireEval (bodyR.renameM (liftRen (fun ⦃_⦄ v => .succ v)))
        (.cons q (.cons (t := .prod t rStTy) (a, rv) ρ))) j (a, rv)),
      k = dynX Af Wdf (bodyR.renameM (liftRen (fun ⦃_⦄ v => .succ v))) (.cons p (.cons (t := .prod t rStTy) (a, rv) ρ)) } =
    { k | ∃ j < n + 1, ∃ x ∈ gsupp _ Af (iterM (fun y => wireEval (bodyL.renameM (liftRen (fun ⦃_⦄ v => .succ v)))
        (.cons y (.cons a ρL))) j a),
      k = dynX Af Wdf (bodyL.renameM (liftRen (fun ⦃_⦄ v => .succ v))) (.cons x (.cons a ρL)) } := by
  have hR : (fun q => wireEval (bodyR.renameM (liftRen (fun ⦃_⦄ v => .succ v))) (.cons q (.cons (t := .prod t rStTy) (a, rv) ρ))) =
      (fun q => wireEval bodyR (.cons q ρ)) := funext fun _ => wireEval_renLift1
  have hL : (fun y => wireEval (bodyL.renameM (liftRen (fun ⦃_⦄ v => .succ v))) (.cons y (.cons a ρL))) =
      (fun y => wireEval bodyL (.cons y ρL)) := funext fun _ => wireEval_renLift1
  ext k; refine ⟨fun ⟨j, hj, p, hp, hk⟩ => ?_, fun ⟨j, hj, x, hx, hk⟩ => ?_⟩
  · rw [hR, hIter, mem_gsupp_bind_pair_iff] at hp
    exact ⟨j, hj, p.1, by rw [hL]; exact hp.1, by rw [hk, dynX_renLift1, dynX_renLift1, hDyn]⟩
  · rw [hL] at hx
    exact ⟨j, hj, (x, rv), by rw [hR, hIter, mem_gsupp_bind_pair_iff]; exact ⟨hx, rfl⟩, by rw [hk, dynX_renLift1, dynX_renLift1, hDyn]⟩

private theorem threadRel_iter_else_aux {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {Af : AnsPred I} {Wdf : SiteD O I}
    {Γ Δ : List (Ty S)} {t rStTy : Ty S} (σS : ∀ ⦃v⦄, Var Γ v → Expr O Δ v) (rS : Expr O Δ rStTy) (hrS : isWireOnly rS = true) (n : ℕ)
    (eL : Comp O I Γ t) (eR : Comp O I Δ (.prod t rStTy)) (bodyL : Comp O I (t :: Γ) t) (bodyR : Comp O I (.prod t rStTy :: Δ) (.prod t rStTy))
    (hePair : ThreadRel w enc Af Wdf σS rS eL eR)
    (hIterEval : ∀ ρ a (rv : rStTy.denote) (k : ℕ), iterM (fun p => wireEval bodyR (.cons p ρ)) k (a, rv) =
      iterM (fun x => wireEval bodyL (.cons x (evalEnvMap σS ρ))) k a >>= fun a' => pure (a', rv))
    (hbFits : ∀ ρ (p : t.denote × rStTy.denote), EnvFitsW w enc (.cons (t := .prod t rStTy) p ρ) →
      compFitsW w enc Af bodyL (.cons p.1 (evalEnvMap σS ρ)) → compFitsW w enc Af bodyR (.cons (t := .prod t rStTy) p ρ))
    (hbDyn : ∀ ρ (p : t.denote × rStTy.denote), dynX Af Wdf bodyR (.cons p ρ) = dynX Af Wdf bodyL (.cons p.1 (evalEnvMap σS ρ))) :
    ThreadRel w enc Af Wdf σS rS
      (.bind eL (.iter (n + 1) (.var .zero) (bodyL.renameM (liftRen (fun ⦃_⦄ v => .succ v)))))
      (.bind eR (.iter (n + 1) (.var .zero) (bodyR.renameM (liftRen (fun ⦃_⦄ v => .succ v))))) := by
  have hR1 : ∀ (p₀ : t.denote × rStTy.denote) (ρ : Env Δ), (fun q => wireEval (bodyR.renameM (liftRen (fun ⦃_⦄ v => .succ v))) (.cons q (.cons (t := .prod t rStTy) p₀ ρ))) = (fun q => wireEval bodyR (.cons q ρ)) :=
    fun _ _ => funext fun _ => wireEval_renLift1
  have hL1 : ∀ (a : t.denote) (ρ : Env Δ), (fun x => wireEval (bodyL.renameM (liftRen (fun ⦃_⦄ v => .succ v))) (.cons x (.cons a (evalEnvMap σS ρ)))) = (fun x => wireEval bodyL (.cons x (evalEnvMap σS ρ))) :=
    fun _ _ => funext fun _ => wireEval_renLift1
  refine ⟨fun ρ => ?_, fun ρ hρ hfL => ?_, fun ρ => ?_⟩
  · simp only [wireEval, hePair.eval ρ, bind_assoc, pure_bind]
    exact bind_congr fun a => by simp only [Expr.eval, Env.get, hR1, hL1]; exact hIterEval ρ a (rS.eval ρ) (n + 1)
  · obtain ⟨hfe, hfk⟩ := hfL; have hfeR := hePair.fits ρ hρ hfe
    refine ⟨hfeR, fun p₀ hp₀ => ?_⟩
    have hp₀' := hp₀; rw [hePair.eval ρ, mem_gsupp_bind_pair_iff] at hp₀'; obtain ⟨ha₀, hr₀⟩ := hp₀'
    obtain ⟨_, hfn, _, hfIter⟩ := hfk p₀.1 ha₀
    refine ⟨compFitsW_val w enc Af _ ρ hρ hfeR p₀ hp₀, hfn, trivial, fun j hj p hp => ?_⟩
    simp only [Expr.eval, Env.get] at hp hfIter
    have hpEq : p₀ = (p₀.1, rS.eval ρ) := Prod.ext rfl hr₀
    rw [hR1, hpEq, hIterEval, mem_gsupp_bind_pair_iff] at hp; obtain ⟨hxa, hpr⟩ := hp; rw [hL1] at hfIter
    have hfp : ValFitsW w enc (.prod _ rStTy) p := ⟨(hfIter j hj p.1 hxa).1, hpr ▸ exprFitsW_val w enc rS ρ hρ (exprFitsW_of_isWireOnly w enc rS hrS ρ)⟩
    exact ⟨hfp, compFitsW_renLift1.mpr (hbFits ρ p ⟨hfp, hρ⟩ (compFitsW_renLift1.mp (hfIter j hj p.1 hxa).2))⟩
  · simp only [dynX, hePair.dyn ρ, hePair.eval ρ]; refine congrArg (_ + ·) (congrArg sSup (Set.ext fun m => ?_))
    simp only [Expr.eval, Env.get]
    refine ⟨fun ⟨⟨a, rv'⟩, hp₀, hm⟩ => ?_, fun ⟨a, ha, hm⟩ => ?_⟩
    · rw [mem_gsupp_bind_pair_iff] at hp₀; rcases hp₀ with ⟨ha, rfl⟩
      exact ⟨a, ha, by rw [← hm]; simp only [exprWork]; exact congrArg (0 + (n + 1) * ·) (congrArg sSup (iter_dynX_set_eq bodyR bodyL n ρ (evalEnvMap σS ρ) a (rS.eval ρ) (hIterEval ρ a (rS.eval ρ)) (hbDyn ρ)).symm)⟩
    · exact ⟨(a, rS.eval ρ), mem_gsupp_bind_pair_iff.mpr ⟨ha, rfl⟩, by rw [← hm]; simp only [exprWork]; exact congrArg (0 + (n + 1) * ·) (congrArg sSup (iter_dynX_set_eq bodyR bodyL n ρ (evalEnvMap σS ρ) a (rS.eval ρ) (hIterEval ρ a (rS.eval ρ)) (hbDyn ρ)))⟩

private theorem threadRel_bind_pair_aux {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {Af : AnsPred I} {Wdf : SiteD O I}
    {Γ Δ : List (Ty S)} {t rStTy : Ty S} (σS : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (hσS : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (σS v) = true)
    (rS : Expr O Δ rStTy) (rW : Expr O (t :: Δ) rStTy) (hrW : isWireOnly rW = true)
    (hrEval : ∀ (ρ : Env Δ) (x : t.denote), rW.eval (.cons x ρ) = rS.eval ρ)
    (cL : Comp O I Γ t) :
    ThreadRel w enc Af Wdf σS rS cL (.bind (substComp σS cL) (.ret (.pair (.var .zero) rW))) := by
  refine ⟨fun ρ => ?_, fun ρ hρ hfL => ?_, fun ρ => ?_⟩
  · simp only [wireEval, wireEval_substComp σS]; exact bind_congr fun x => by simp [Expr.eval, hrEval]
  · have hfMid := (compFitsW_substComp_of_wire w enc Af σS cL ρ hσS).mpr hfL
    exact ⟨hfMid, fun x hx => ⟨compFitsW_val w enc Af _ ρ hρ hfMid x hx, trivial, exprFitsW_of_isWireOnly w enc rW hrW (.cons x ρ)⟩⟩
  · dsimp only [dynX]
    have hs0 : sSup ((fun x => exprWork Wdf.f (.pair (.var (t := t) .zero) rW) (.cons x ρ)) '' gsupp _ Af (wireEval (substComp σS cL) ρ)) = 0 :=
      Nat.eq_zero_of_le_zero (csSup_le' fun _ ⟨x, _, hx⟩ => hx ▸ (by change 0 + exprWork Wdf.f rW (.cons x ρ) ≤ 0; rw [Nat.zero_add, exprWork_of_noOpExpr Wdf.f rW (noOpExpr_of_isWireOnly rW hrW)]))
    rw [hs0, Nat.add_zero, dynX_substComp_of_wire Af Wdf σS cL ρ hσS]

private theorem threadRel_ret_pair_aux {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {Af : AnsPred I} {Wdf : SiteD O I}
    {Γ Δ : List (Ty S)} {t rStTy : Ty S} (σS : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (hσS : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (σS v) = true)
    (rS : Expr O Δ rStTy) (hrS : isWireOnly rS = true) (eS : Expr O Δ t) (cL : Comp O I Γ t)
    (hSub : Comp.ret eS = substComp σS cL) :
    ThreadRel w enc Af Wdf σS rS cL (.ret (.pair eS rS)) := by
  refine ⟨fun ρ => ?_, fun ρ _ hfL => ?_, fun ρ => ?_⟩
  · have hwE := (congrArg (fun c => wireEval c ρ) hSub).trans (wireEval_substComp σS cL ρ)
    simp only [wireEval, Expr.eval] at hwE ⊢; rw [← hwE]; rfl
  · have hfE : compFitsW w enc Af (.ret eS) ρ := by rw [hSub]; exact (compFitsW_substComp_of_wire w enc Af σS cL ρ hσS).mpr hfL
    exact ⟨hfE, exprFitsW_of_isWireOnly w enc rS hrS ρ⟩
  · have hdE := (congrArg (fun c => dynX Af Wdf c ρ) hSub).trans (dynX_substComp_of_wire Af Wdf σS cL ρ hσS)
    dsimp only [dynX, exprWork]; rw [exprWork_of_noOpExpr Wdf.f rS (noOpExpr_of_isWireOnly rS hrS), Nat.add_zero]; exact hdE

private theorem threadRel_bind_ret_pair_aux {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {Af : AnsPred I} {Wdf : SiteD O I}
    {Γ Δ : List (Ty S)} {t rStTy : Ty S} (σS : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (hσS : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (σS v) = true)
    (rS : Expr O Δ rStTy) (hrS : isWireOnly rS = true) (cL : Comp O I Γ t) :
    ThreadRel w enc Af Wdf σS rS cL (.bind (substComp σS cL) (.bind (.ret (exprWk1 (a := t) rS)) (.ret (.pair (.var (.succ .zero)) (.var .zero))))) := by
  let rSW := exprWk1 (a := t) rS
  have hrWk : isWireOnly rSW = true := by dsimp only [rSW, exprWk1]; rw [isWireOnly_renameM]; exact hrS
  refine ⟨fun ρ => ?_, fun ρ hρ hfL => ?_, fun ρ => ?_⟩
  · simp only [wireEval, wireEval_substComp σS]; exact bind_congr fun x => by simp [Expr.eval, exprWk1_eval]
  · have hfMid := (compFitsW_substComp_of_wire w enc Af σS cL ρ hσS).mpr hfL
    refine ⟨hfMid, fun x hx => ⟨compFitsW_val w enc Af _ ρ hρ hfMid x hx, exprFitsW_of_isWireOnly w enc rSW hrWk (.cons x ρ), fun y hy => ?_⟩⟩
    cases mem_gsupp_pure hy
    exact ⟨exprFitsW_val w enc rSW (.cons x ρ) ⟨compFitsW_val w enc Af _ ρ hρ hfMid x hx, hρ⟩ (exprFitsW_of_isWireOnly w enc rSW hrWk (.cons x ρ)), trivial, trivial⟩
  · dsimp only [dynX]
    have hs0 : sSup ((fun x : t.denote => exprWork Wdf.f rSW (.cons x ρ) +
          sSup ((fun y => exprWork Wdf.f (.pair (.var (t := t) (.succ .zero)) (.var (t := rStTy) .zero)) (.cons y (.cons x ρ))) ''
            gsupp _ Af (wireEval (.ret rSW : Comp O I (t :: Δ) rStTy) (.cons x ρ)))) '' gsupp _ Af (wireEval (substComp σS cL) ρ)) = 0 :=
      Nat.eq_zero_of_le_zero (csSup_le' fun _ ⟨x, _, h⟩ => by
        dsimp only at h
        rw [← h, exprWork_of_noOpExpr Wdf.f rSW (noOpExpr_of_isWireOnly _ hrWk), Nat.zero_add]
        exact csSup_le' fun _ ⟨_, _, h'⟩ => h' ▸ le_rfl)
    rw [hs0, Nat.add_zero, dynX_substComp_of_wire Af Wdf σS cL ρ hσS]

private theorem threadRel_ite_then_aux {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {Af : AnsPred I} {Wdf : SiteD O I}
    {Γ Δ : List (Ty S)} {t rStTy : Ty S} (σS : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (hσS : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (σS v) = true)
    (rS : Expr O Δ rStTy) (bL : Expr O Γ .bool) (bR : Expr O Δ .bool) (hbSub : bR = substExpr σS bL)
    (cL dL : Comp O I Γ t) (cR dR : Comp O I Δ (.prod t rStTy))
    (hc : ThreadRel w enc Af Wdf σS rS cL cR) (hd : ThreadRel w enc Af Wdf σS rS dL dR) :
    ThreadRel w enc Af Wdf σS rS (.ite bL cL dL) (.ite bR cR dR) := by
  refine ⟨fun ρ => ?_, fun ρ hρ hfL => ?_, fun ρ => ?_⟩
  · simp only [wireEval, hbSub, substExpr_eval]; cases bL.eval (evalEnvMap σS ρ) <;> [exact hd.eval ρ; exact hc.eval ρ]
  · simp only [compFitsW, hbSub, substExpr_eval, exprFitsW_substExpr_iff_of_wire w enc σS bL ρ hσS]; refine ⟨hfL.1, ?_⟩
    cases hb : bL.eval (evalEnvMap σS ρ) <;> simp only [compFitsW, hb] at hfL
    · exact hd.fits ρ hρ hfL.2
    · exact hc.fits ρ hρ hfL.2
  · simp only [dynX, hbSub, substExpr_eval, exprWork_substExpr_of_wire Wdf.f σS bL ρ hσS]
    cases bL.eval (evalEnvMap σS ρ) <;> simp [hc.dyn ρ, hd.dyn ρ]

private theorem threadRel_caseOpt_then_aux {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {Af : AnsPred I} {Wdf : SiteD O I}
    {Γ Δ : List (Ty S)} {a t rStTy : Ty S}
    (σS : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (hσS : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (σS v) = true)
    (σS1 : ∀ ⦃u⦄, Var (a :: Γ) u → Expr O (a :: Δ) u)
    (hev1 : ∀ (x : a.denote) (ρ : Env Δ), evalEnvMap σS1 (.cons x ρ) = .cons x (evalEnvMap σS ρ))
    (rS : Expr O Δ rStTy) (rS1 : Expr O (a :: Δ) rStTy)
    (hrWk : ∀ (x : a.denote) (ρ : Env Δ), rS1.eval (.cons x ρ) = rS.eval ρ)
    (eL : Expr O Γ (.opt a)) (eR : Expr O Δ (.opt a)) (heSub : eR = substExpr σS eL)
    (nL : Comp O I Γ t) (nR : Comp O I Δ (.prod t rStTy))
    (sL : Comp O I (a :: Γ) t) (sR : Comp O I (a :: Δ) (.prod t rStTy))
    (hn : ThreadRel w enc Af Wdf σS rS nL nR) (hs : ThreadRel w enc Af Wdf σS1 rS1 sL sR) :
    ThreadRel w enc Af Wdf σS rS (.caseOpt eL nL sL) (.caseOpt eR nR sR) := by
  refine ⟨fun ρ => ?_, fun ρ hρ hfL => ?_, fun ρ => ?_⟩
  · simp only [wireEval, heSub, substExpr_eval]
    cases eL.eval (evalEnvMap σS ρ) with | none => exact hn.eval ρ | some x => dsimp only; rw [hs.eval (.cons x ρ), hev1, hrWk]
  · simp only [compFitsW, heSub, substExpr_eval, exprFitsW_substExpr_iff_of_wire w enc σS eL ρ hσS]; refine ⟨hfL.1, ?_⟩
    have hfx := exprFitsW_val w enc eL (evalEnvMap σS ρ) (envFitsW_evalEnvMap_of_wire w enc σS ρ hσS hρ) hfL.1
    cases he : eL.eval (evalEnvMap σS ρ) with
    | none => simp only [compFitsW, he] at hfL; exact hn.fits ρ hρ hfL.2
    | some x => simp only [compFitsW, he] at hfL; rw [he] at hfx; exact hs.fits (.cons x ρ) ⟨hfx, hρ⟩ (by rw [hev1]; exact hfL.2)
  · simp only [dynX, heSub, substExpr_eval, exprWork_substExpr_of_wire Wdf.f σS eL ρ hσS]
    cases eL.eval (evalEnvMap σS ρ) with | none => simp [hn.dyn ρ] | some x => simp [hs.dyn (.cons x ρ), hev1]

private theorem threadRel_caseOpt_else_aux {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {Af : AnsPred I} {Wdf : SiteD O I}
    {Γ Δ : List (Ty S)} {a t rStTy : Ty S}
    (σS : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (hσS : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (σS v) = true)
    (σS1 : ∀ ⦃u⦄, Var (a :: Γ) u → Expr O (a :: Δ) u)
    (hev1 : ∀ (x : a.denote) (ρ : Env Δ), evalEnvMap σS1 (.cons x ρ) = .cons x (evalEnvMap σS ρ))
    (rS : Expr O Δ rStTy) (rS1 : Expr O (a :: Δ) rStTy)
    (hrWk : ∀ (x : a.denote) (ρ : Env Δ), rS1.eval (.cons x ρ) = rS.eval ρ)
    (eC : Comp O I Γ (.opt a))
    (nL : Comp O I Γ t) (nR : Comp O I Δ (.prod t rStTy))
    (sL : Comp O I (a :: Γ) t) (sR : Comp O I (a :: Δ) (.prod t rStTy))
    (hn : ThreadRel w enc Af Wdf σS rS nL nR) (hs : ThreadRel w enc Af Wdf σS1 rS1 sL sR) :
    ThreadRel w enc Af Wdf σS rS
      (.bind eC (.caseOpt (.var .zero) nL.wk1 (sL.renameM (liftRen (fun ⦃_⦄ v => .succ v)))))
      (.bind (substComp σS eC) (.caseOpt (.var .zero) nR.wk1 (sR.renameM (liftRen (fun ⦃_⦄ v => .succ v))))) := by
  refine ⟨fun ρ => ?_, fun ρ hρ hfL => ?_, fun ρ => ?_⟩
  · simp only [wireEval, wireEval_substComp σS, bind_assoc]
    exact bind_congr fun v => by cases v with | none => simp only [Expr.eval, Env.get, wireEval_wk1]; exact hn.eval ρ | some x => simp only [Expr.eval, Env.get, wireEval_renLift1]; rw [hs.eval (.cons x ρ), hev1, hrWk]
  · obtain ⟨hfe, hfk⟩ := hfL; have hfeR := (compFitsW_substComp_of_wire w enc Af σS eC ρ hσS).mpr hfe
    refine ⟨hfeR, fun v hv => ?_⟩; rw [wireEval_substComp σS] at hv
    have hfv := compFitsW_val w enc Af _ ρ hρ hfeR v (by rwa [wireEval_substComp σS])
    refine ⟨hfv, trivial, ?_⟩; have hk0 := (hfk v hv).2.2
    cases v with
    | none => simp only [Expr.eval, Env.get, compFitsW_wk1] at hk0 ⊢; exact hn.fits ρ hρ hk0
    | some x => simp only [Expr.eval, Env.get, compFitsW_renLift1] at hk0 ⊢; exact hs.fits (.cons x ρ) ⟨hfv, hρ⟩ (by rw [hev1]; exact hk0)
  · simp only [dynX, wireEval_substComp σS, dynX_substComp_of_wire Af Wdf σS eC ρ hσS]
    refine congrArg (_ + ·) (congrArg sSup (congrArg (· '' _) (funext fun v => ?_)))
    cases v with | none => simp only [exprWork, Nat.zero_add, Expr.eval, Env.get, Option.elim, dynX_wk1]; exact hn.dyn ρ | some x => simp only [exprWork, Nat.zero_add, Expr.eval, Env.get, Option.elim, dynX_renLift1]; rw [hs.dyn (.cons x ρ), hev1]

private theorem threadRel_caseSum_then_aux {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {Af : AnsPred I} {Wdf : SiteD O I}
    {Γ Δ : List (Ty S)} {a b t rStTy : Ty S}
    (σS : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (hσS : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (σS v) = true)
    (σSa : ∀ ⦃u⦄, Var (a :: Γ) u → Expr O (a :: Δ) u) (σSb : ∀ ⦃u⦄, Var (b :: Γ) u → Expr O (b :: Δ) u)
    (heva : ∀ (x : a.denote) (ρ : Env Δ), evalEnvMap σSa (.cons x ρ) = .cons x (evalEnvMap σS ρ))
    (hevb : ∀ (y : b.denote) (ρ : Env Δ), evalEnvMap σSb (.cons y ρ) = .cons y (evalEnvMap σS ρ))
    (rS : Expr O Δ rStTy) (rSa : Expr O (a :: Δ) rStTy) (rSb : Expr O (b :: Δ) rStTy)
    (hrWka : ∀ (x : a.denote) (ρ : Env Δ), rSa.eval (.cons x ρ) = rS.eval ρ)
    (hrWkb : ∀ (y : b.denote) (ρ : Env Δ), rSb.eval (.cons y ρ) = rS.eval ρ)
    (eL : Expr O Γ (.sum a b)) (eR : Expr O Δ (.sum a b)) (heSub : eR = substExpr σS eL)
    (lL : Comp O I (a :: Γ) t) (lR : Comp O I (a :: Δ) (.prod t rStTy))
    (rL : Comp O I (b :: Γ) t) (rR : Comp O I (b :: Δ) (.prod t rStTy))
    (hl : ThreadRel w enc Af Wdf σSa rSa lL lR) (hr' : ThreadRel w enc Af Wdf σSb rSb rL rR) :
    ThreadRel w enc Af Wdf σS rS (.caseSum eL lL rL) (.caseSum eR lR rR) := by
  refine ⟨fun ρ => ?_, fun ρ hρ hfL => ?_, fun ρ => ?_⟩
  · simp only [wireEval, heSub, substExpr_eval]
    cases eL.eval (evalEnvMap σS ρ) with | inl x => dsimp only; rw [hl.eval (.cons x ρ), heva, hrWka] | inr y => dsimp only; rw [hr'.eval (.cons y ρ), hevb, hrWkb]
  · simp only [compFitsW, heSub, substExpr_eval, exprFitsW_substExpr_iff_of_wire w enc σS eL ρ hσS]; refine ⟨hfL.1, ?_⟩
    have hfx := exprFitsW_val w enc eL (evalEnvMap σS ρ) (envFitsW_evalEnvMap_of_wire w enc σS ρ hσS hρ) hfL.1
    cases he : eL.eval (evalEnvMap σS ρ) with
    | inl x => simp only [compFitsW, he] at hfL; rw [he] at hfx; exact hl.fits (.cons x ρ) ⟨hfx, hρ⟩ (by rw [heva]; exact hfL.2)
    | inr y => simp only [compFitsW, he] at hfL; rw [he] at hfx; exact hr'.fits (.cons y ρ) ⟨hfx, hρ⟩ (by rw [hevb]; exact hfL.2)
  · simp only [dynX, heSub, substExpr_eval, exprWork_substExpr_of_wire Wdf.f σS eL ρ hσS]
    cases eL.eval (evalEnvMap σS ρ) with | inl x => simp [hl.dyn (.cons x ρ), heva] | inr y => simp [hr'.dyn (.cons y ρ), hevb]

private theorem threadRel_caseSum_else_aux {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {Af : AnsPred I} {Wdf : SiteD O I}
    {Γ Δ : List (Ty S)} {a b t rStTy : Ty S}
    (σS : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (hσS : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (σS v) = true)
    (σSa : ∀ ⦃u⦄, Var (a :: Γ) u → Expr O (a :: Δ) u) (σSb : ∀ ⦃u⦄, Var (b :: Γ) u → Expr O (b :: Δ) u)
    (heva : ∀ (x : a.denote) (ρ : Env Δ), evalEnvMap σSa (.cons x ρ) = .cons x (evalEnvMap σS ρ))
    (hevb : ∀ (y : b.denote) (ρ : Env Δ), evalEnvMap σSb (.cons y ρ) = .cons y (evalEnvMap σS ρ))
    (rS : Expr O Δ rStTy) (rSa : Expr O (a :: Δ) rStTy) (rSb : Expr O (b :: Δ) rStTy)
    (hrWka : ∀ (x : a.denote) (ρ : Env Δ), rSa.eval (.cons x ρ) = rS.eval ρ)
    (hrWkb : ∀ (y : b.denote) (ρ : Env Δ), rSb.eval (.cons y ρ) = rS.eval ρ)
    (eC : Comp O I Γ (.sum a b))
    (lL : Comp O I (a :: Γ) t) (lR : Comp O I (a :: Δ) (.prod t rStTy))
    (rL : Comp O I (b :: Γ) t) (rR : Comp O I (b :: Δ) (.prod t rStTy))
    (hl : ThreadRel w enc Af Wdf σSa rSa lL lR) (hr' : ThreadRel w enc Af Wdf σSb rSb rL rR) :
    ThreadRel w enc Af Wdf σS rS
      (.bind eC (.caseSum (.var .zero) (lL.renameM (liftRen (fun ⦃_⦄ v => .succ v))) (rL.renameM (liftRen (fun ⦃_⦄ v => .succ v)))))
      (.bind (substComp σS eC) (.caseSum (.var .zero) (lR.renameM (liftRen (fun ⦃_⦄ v => .succ v))) (rR.renameM (liftRen (fun ⦃_⦄ v => .succ v))))) := by
  refine ⟨fun ρ => ?_, fun ρ hρ hfL => ?_, fun ρ => ?_⟩
  · simp only [wireEval, wireEval_substComp σS, bind_assoc]
    exact bind_congr fun v => by cases v with | inl x => simp only [Expr.eval, Env.get, wireEval_renLift1]; rw [hl.eval (.cons x ρ), heva, hrWka] | inr y => simp only [Expr.eval, Env.get, wireEval_renLift1]; rw [hr'.eval (.cons y ρ), hevb, hrWkb]
  · obtain ⟨hfe, hfk⟩ := hfL; have hfeR := (compFitsW_substComp_of_wire w enc Af σS eC ρ hσS).mpr hfe
    refine ⟨hfeR, fun v hv => ?_⟩; rw [wireEval_substComp σS] at hv
    have hfv := compFitsW_val w enc Af _ ρ hρ hfeR v (by rwa [wireEval_substComp σS])
    refine ⟨hfv, trivial, ?_⟩; have hk0 := (hfk v hv).2.2
    cases v with
    | inl x => simp only [Expr.eval, Env.get, compFitsW_renLift1] at hk0 ⊢; exact hl.fits (.cons x ρ) ⟨hfv, hρ⟩ (by rw [heva]; exact hk0)
    | inr y => simp only [Expr.eval, Env.get, compFitsW_renLift1] at hk0 ⊢; exact hr'.fits (.cons y ρ) ⟨hfv, hρ⟩ (by rw [hevb]; exact hk0)
  · simp only [dynX, wireEval_substComp σS, dynX_substComp_of_wire Af Wdf σS eC ρ hσS]
    refine congrArg (_ + ·) (congrArg sSup (congrArg (· '' _) (funext fun v => ?_)))
    cases v with | inl x => simp only [exprWork, Nat.zero_add, Expr.eval, Env.get, Sum.elim, dynX_renLift1]; rw [hl.dyn (.cons x ρ), heva] | inr y => simp only [exprWork, Nat.zero_add, Expr.eval, Env.get, Sum.elim, dynX_renLift1]; rw [hr'.dyn (.cons y ρ), hevb]

private theorem threadRel_iter_then_aux {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {Af : AnsPred I} {Wdf : SiteD O I}
    {Γ Δ : List (Ty S)} {t rStTy : Ty S}
    (σS : ∀ ⦃v⦄, Var Γ v → Expr O Δ v) (hσS : ∀ ⦃v⦄ (x : Var Γ v), isWireOnly (σS x) = true)
    (rS : Expr O Δ rStTy) (hrS : isWireOnly rS = true) (n : ℕ)
    (eL : Expr O Γ t) (eR : Expr O Δ t) (heSub : eR = substExpr σS eL)
    (bodyL : Comp O I (t :: Γ) t) (bodyR : Comp O I (.prod t rStTy :: Δ) (.prod t rStTy))
    (hIterEval : ∀ ρ a (rv : rStTy.denote) (k : ℕ), iterM (fun p => wireEval bodyR (.cons p ρ)) k (a, rv) =
      iterM (fun x => wireEval bodyL (.cons x (evalEnvMap σS ρ))) k a >>= fun a' => pure (a', rv))
    (hbFits : ∀ ρ (p : t.denote × rStTy.denote), EnvFitsW w enc (.cons (t := .prod t rStTy) p ρ) →
      compFitsW w enc Af bodyL (.cons p.1 (evalEnvMap σS ρ)) → compFitsW w enc Af bodyR (.cons (t := .prod t rStTy) p ρ))
    (hbDyn : ∀ ρ (p : t.denote × rStTy.denote), dynX Af Wdf bodyR (.cons p ρ) = dynX Af Wdf bodyL (.cons p.1 (evalEnvMap σS ρ))) :
    ThreadRel w enc Af Wdf σS rS (.iter (n + 1) eL bodyL) (.iter (n + 1) (.pair eR rS) bodyR) := by
  refine ⟨fun ρ => ?_, fun ρ hρ hfL => ?_, fun ρ => ?_⟩
  · simp only [wireEval, Expr.eval, heSub, substExpr_eval]; exact hIterEval ρ (eL.eval (evalEnvMap σS ρ)) (rS.eval ρ) (n + 1)
  · obtain ⟨hfn, hfe, hfIter⟩ := hfL
    refine ⟨hfn, ⟨heSub ▸ (exprFitsW_substExpr_iff_of_wire w enc σS eL ρ hσS).mpr hfe, exprFitsW_of_isWireOnly w enc rS hrS ρ⟩, fun j hj p hp => ?_⟩
    simp only [Expr.eval, heSub, substExpr_eval, hIterEval, mem_gsupp_bind_pair_iff] at hp; obtain ⟨hxa, hpr⟩ := hp
    have hfp : ValFitsW w enc (.prod _ rStTy) p := ⟨(hfIter j hj p.1 hxa).1, hpr ▸ exprFitsW_val w enc rS ρ hρ (exprFitsW_of_isWireOnly w enc rS hrS ρ)⟩
    exact ⟨hfp, hbFits ρ p ⟨hfp, hρ⟩ (hfIter j hj p.1 hxa).2⟩
  · simp only [dynX, exprWork, heSub, exprWork_substExpr_of_wire Wdf.f σS eL ρ hσS, exprWork_of_noOpExpr Wdf.f rS (noOpExpr_of_isWireOnly rS hrS), Nat.add_zero, Expr.eval, substExpr_eval]
    congr 1; congr 1; congr 1; ext m
    refine ⟨fun ⟨j, hj, p, hp, hm⟩ => ?_, fun ⟨j, hj, x, hx, hm⟩ => ?_⟩
    · rw [hIterEval, mem_gsupp_bind_pair_iff] at hp; exact ⟨j, hj, p.1, hp.1, hm ▸ hbDyn ρ p⟩
    · exact ⟨j, hj, (x, rS.eval ρ), by rw [hIterEval, mem_gsupp_bind_pair_iff]; exact ⟨hx, rfl⟩, hm ▸ (hbDyn ρ (x, rS.eval ρ)).symm⟩

private theorem threadRel_foldM_then_aux {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {Af : AnsPred I} {Wdf : SiteD O I}
    {Γ Δ : List (Ty S)} {a u rStTy : Ty S}
    (σS : ∀ ⦃v⦄, Var Γ v → Expr O Δ v) (hσS : ∀ ⦃v⦄ (x : Var Γ v), isWireOnly (σS x) = true)
    (rS : Expr O Δ rStTy) (hrS : isWireOnly rS = true) (Kc : ℕ)
    (lL : Expr O Γ (.list a)) (lR : Expr O Δ (.list a)) (hlSub : lR = substExpr σS lL)
    (zL : Expr O Γ u) (zR : Expr O Δ u) (hzSub : zR = substExpr σS zL)
    (fL : Comp O I (a :: u :: Γ) u) (fR : Comp O I (a :: .prod u rStTy :: Δ) (.prod u rStTy))
    (hFoldEval : ∀ ρ xs b (rv : rStTy.denote), foldML (fun x p => wireEval fR (.cons x (.cons p ρ))) (b, rv) xs =
      foldML (fun x acc => wireEval fL (.cons x (.cons acc (evalEnvMap σS ρ)))) b xs >>= fun b' => pure (b', rv))
    (hfFits : ∀ ρ (x : a.denote) (p : u.denote × rStTy.denote), EnvFitsW w enc (.cons x (.cons (t := .prod u rStTy) p ρ)) →
      compFitsW w enc Af fL (.cons x (.cons p.1 (evalEnvMap σS ρ))) → compFitsW w enc Af fR (.cons x (.cons (t := .prod u rStTy) p ρ)))
    (hfDyn : ∀ ρ (x : a.denote) (p : u.denote × rStTy.denote), dynX Af Wdf fR (.cons x (.cons p ρ)) = dynX Af Wdf fL (.cons x (.cons p.1 (evalEnvMap σS ρ)))) :
    ThreadRel w enc Af Wdf σS rS (.foldM (Kc + 1) lL zL fL) (.foldM (Kc + 1) lR (.pair zR rS) fR) := by
  refine ⟨fun ρ => ?_, fun ρ hρ hfL => ?_, fun ρ => ?_⟩
  · simp only [wireEval, Expr.eval, hlSub, hzSub, substExpr_eval]; exact hFoldEval ρ ((lL.eval (evalEnvMap σS ρ)).take (Kc + 1)) (zL.eval (evalEnvMap σS ρ)) (rS.eval ρ)
  · obtain ⟨hfK, hfl, hfz, hfStep⟩ := hfL
    refine ⟨hfK, hlSub ▸ (exprFitsW_substExpr_iff_of_wire w enc σS lL ρ hσS).mpr hfl,
      ⟨hzSub ▸ (exprFitsW_substExpr_iff_of_wire w enc σS zL ρ hσS).mpr hfz, exprFitsW_of_isWireOnly w enc rS hrS ρ⟩, fun i hi x hx p hp => ?_⟩
    simp only [Expr.eval, hlSub, hzSub, substExpr_eval] at hx hp; rw [hFoldEval, mem_gsupp_bind_pair_iff] at hp; obtain ⟨hacc, hpr⟩ := hp
    have hfx := (exprFitsW_val w enc lL (evalEnvMap σS ρ) (envFitsW_evalEnvMap_of_wire w enc σS ρ hσS hρ) hfl).2 x (List.mem_of_getElem? hx)
    have hfp : ValFitsW w enc (.prod _ rStTy) p := ⟨(hfStep i hi x hx p.1 hacc).1, hpr ▸ exprFitsW_val w enc rS ρ hρ (exprFitsW_of_isWireOnly w enc rS hrS ρ)⟩
    exact ⟨hfp, hfFits ρ x p ⟨hfx, hfp, hρ⟩ (hfStep i hi x hx p.1 hacc).2⟩
  · simp only [dynX, exprWork, hlSub, hzSub, exprWork_substExpr_of_wire Wdf.f σS lL ρ hσS, exprWork_substExpr_of_wire Wdf.f σS zL ρ hσS, exprWork_of_noOpExpr Wdf.f rS (noOpExpr_of_isWireOnly rS hrS), Nat.add_zero, Expr.eval, substExpr_eval]
    congr 1; congr 1; congr 1; ext m
    refine ⟨fun ⟨i, hi, x, hx, p, hp, hm⟩ => ?_, fun ⟨i, hi, x, hx, acc, hacc, hm⟩ => ?_⟩
    · rw [hFoldEval, mem_gsupp_bind_pair_iff] at hp; exact ⟨i, hi, x, hx, p.1, hp.1, hm ▸ hfDyn ρ x p⟩
    · exact ⟨i, hi, x, hx, (acc, rS.eval ρ), by rw [hFoldEval, mem_gsupp_bind_pair_iff]; exact ⟨hacc, rfl⟩, hm ▸ (hfDyn ρ x (acc, rS.eval ρ)).symm⟩

private theorem threadRel_bind_step_aux {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {Af : AnsPred I} {Wdf : SiteD O I}
    {Γ Δ : List (Ty S)} {a b rStTy : Ty S}
    (σS : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (σSF : ∀ ⦃u⦄, Var (a :: Γ) u → Expr O (.prod a rStTy :: Δ) u)
    (hevF : ∀ (p : a.denote × rStTy.denote) (ρ : Env Δ), evalEnvMap σSF (.cons p ρ) = .cons p.1 (evalEnvMap σS ρ))
    (rS : Expr O Δ rStTy) (rSF : Expr O (.prod a rStTy :: Δ) rStTy)
    (hrSF : ∀ (x : a.denote) (rv : rStTy.denote) (ρ : Env Δ), rSF.eval (.cons (x, rv) ρ) = rv)
    (cL : Comp O I Γ a) (cR : Comp O I Δ (.prod a rStTy))
    (kL : Comp O I (a :: Γ) b) (kR : Comp O I (.prod a rStTy :: Δ) (.prod b rStTy))
    (hc : ThreadRel w enc Af Wdf σS rS cL cR) (hk : ThreadRel w enc Af Wdf σSF rSF kL kR) :
    ThreadRel w enc Af Wdf σS rS (.bind cL kL) (.bind cR kR) := by
  refine ⟨fun ρ => ?_, fun ρ hρ hfL => ?_, fun ρ => ?_⟩
  · simp only [wireEval, hc.eval ρ, bind_assoc, pure_bind]; exact bind_congr fun x => by rw [hk.eval (.cons (x, _) ρ), hevF, hrSF]
  · obtain ⟨hfc, hfk⟩ := hfL; have hfcR := hc.fits ρ hρ hfc
    refine ⟨hfcR, fun p hp => ?_⟩; rw [hc.eval ρ, mem_gsupp_bind_pair_iff] at hp; obtain ⟨hx, hpr⟩ := hp
    have hfp := compFitsW_val w enc Af _ ρ hρ hfcR p (by rw [hc.eval ρ, mem_gsupp_bind_pair_iff]; exact ⟨hx, hpr⟩)
    exact ⟨hfp, hk.fits (.cons p ρ) ⟨hfp, hρ⟩ (by rw [hevF]; exact (hfk p.1 hx).2)⟩
  · simp only [dynX, hc.dyn ρ, hc.eval ρ]; congr 1; congr 1; ext n
    refine ⟨fun ⟨p, hp, hn⟩ => ?_, fun ⟨x, hx, hn⟩ => ⟨(x, rS.eval ρ), mem_gsupp_bind_pair_iff.mpr ⟨hx, rfl⟩, hn ▸ by dsimp only; rw [hk.dyn, hevF]⟩⟩
    rw [mem_gsupp_bind_pair_iff] at hp; exact ⟨p.1, hp.1, hn ▸ by dsimp only; rw [hk.dyn (.cons p ρ), hevF]⟩

end GenericHelpers

section ThreadCases

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {hw0 : 0 < w}

local notation "FOps" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "SOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "I0" => fsaeadHeaderIface ℓ Pt
local notation "Tbl" => sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
local notation "FRe" => reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam I0) (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam I0 w hw0)
local notation "LRc" c:max => liftReC C K Dh encPt encT decT lam I0 hw0 c
local notation "LRe" e:max => liftReE C K Dh encPt encT decT lam I0 hw0 e
local notation "Inl2" e:max => (inlOpsE (O₂ := _) (inlOpsE (O₂ := _) e) : Expr SOps _ _)

private theorem dropReSamp_renameM {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (c : Comp SOps (withAtomicSmp (sessPtIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam I0)) Γ t)
    (h₁ : noSamp isSamplePt (c.renameM ξ) = true) (h₂ : noSamp isSamplePt c = true) :
    reSampC (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam I0 w hw0) (dropSamplePtC (c.renameM ξ) h₁) =
      (reSampC (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam I0 w hw0) (dropSamplePtC c h₂)).renameM ξ := by
  let σ : ∀ ⦃u⦄, Var Γ u → Expr SOps Δ u := fun ⦃_⦄ v => .var (ξ v)
  have hsub : c.renameM ξ = substComp σ c := (substComp_var_renameM ξ c).symm
  exact (dropReSamp_congr C K Dh encPt encT decT lam I0 hw0 hsub h₁ (hsub ▸ h₁)).trans (by
    rw [dropSamplePtC_substComp σ c h₂ (hsub ▸ h₁), reSampC_substComp, substComp_var_renameM])

omit [BitCodec Pt] K decT in
private theorem substNoQueryComp_castCoinToSlot_eq {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (σ : ∀ ⦃u⦄, Var Γ u → Expr FOps Δ u) (c : Comp (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) Γ t)
    (hnz : noZeroLoop c = true) (hc0 : (liftFsSlotComp (Dh := Dh) (encPt := encPt) (lam := lam) (castCoinToSlot c)).queries (fun _ => 1) (fun _ => 0) = 0) :
    substNoQueryComp (fun s {_} e => liftBaseSamp s e) σ (liftFsSlotComp (Dh := Dh) (encPt := encPt) (lam := lam) (castCoinToSlot c)) hc0 =
      substComp σ (liftFsCoinComp (Dh := Dh) (encPt := encPt) (lam := lam) c) := by
  induction c generalizing Δ with
  | ret _ => rfl
  | sample s _ => rcases s with _ | _ | (_ | _ | _) <;> rfl
  | query g _ => exact nomatch g
  | bind _ _ ih1 ih2 => simp only [noZeroLoop, Bool.and_eq_true] at hnz; exact congrArg₂ Comp.bind (ih1 σ hnz.1 _) (ih2 (liftEnv1 σ) hnz.2 _)
  | ite _ _ _ ih1 ih2 => simp only [noZeroLoop, Bool.and_eq_true] at hnz; exact congrArg₂ (Comp.ite _) (ih1 σ hnz.1 _) (ih2 σ hnz.2 _)
  | caseOpt _ _ _ ih1 ih2 => simp only [noZeroLoop, Bool.and_eq_true] at hnz; exact congrArg₂ (Comp.caseOpt _) (ih1 σ hnz.1 _) (ih2 (liftEnv1 σ) hnz.2 _)
  | caseSum _ _ _ ih1 ih2 => simp only [noZeroLoop, Bool.and_eq_true] at hnz; exact congrArg₂ (Comp.caseSum _) (ih1 (liftEnv1 σ) hnz.1 _) (ih2 (liftEnv1 σ) hnz.2 _)
  | iter n _ _ ih | findM n _ _ ih | anyM n _ _ ih | mapM n _ _ ih =>
    cases n with | zero => cases hnz | succ n => exact congrArg _ (ih (liftEnv1 σ) hnz _)
  | consumeFirstM n _ _ _ ih =>
    cases n with | zero => cases hnz | succ n => exact congrArg (fun p' => Comp.consumeFirstM (n + 1) _ p' _) (ih (liftEnv1 σ) hnz _)
  | foldM n _ _ _ ih =>
    cases n with | zero => cases hnz | succ n => exact congrArg (Comp.foldM (n + 1) _ _) (ih (liftEnv2 σ) hnz _)

private theorem liftReC_ite_eq {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (b : Expr FOps Γ .bool) (c d : Comp FOps (withAtomicSmp I0) Γ t) :
    LRc (.ite b c d) = if qFree Tbl (Inl2 b) then .ite (Inl2 b) (LRc c) (LRc d) else .bind (LRe b) (.ite (.var .zero) (LRc c).wk1 (LRc d).wk1) := by
  split_ifs with hq
  · have hL : liftC (withAtomicSmp I0) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) Tbl (ptStbl ℓ Pt (FsG Pt ℓ) I0) (inlOpsC (inlOpsC (.ite b c d))) =
        .ite (Inl2 b) (liftC _ _ Tbl _ (inlOpsC (inlOpsC c))) (liftC _ _ Tbl _ (inlOpsC (inlOpsC d))) := by dsimp only [inlOpsC, liftC]; rw [ite_eq_left_iff]; exact fun h => absurd hq h
    exact (dropReSamp_congr C K Dh encPt encT decT lam I0 hw0 hL _ (hL ▸ noSamplePt_liftC _ _ _ _)).trans rfl
  · have hL : liftC (withAtomicSmp I0) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) Tbl (ptStbl ℓ Pt (FsG Pt ℓ) I0) (inlOpsC (inlOpsC (.ite b c d))) =
        .bind (liftE _ _ Tbl _ (Inl2 b)) (.ite (.var .zero) (liftC _ _ Tbl _ (inlOpsC (inlOpsC c))).wk1 (liftC _ _ Tbl _ (inlOpsC (inlOpsC d))).wk1) := by
      dsimp only [inlOpsC, liftC]; rw [ite_eq_right_iff]; exact fun h => absurd h hq
    refine (dropReSamp_congr C K Dh encPt encT decT lam I0 hw0 hL _ (hL ▸ noSamplePt_liftC _ _ _ _)).trans ?_
    dsimp only [dropSamplePtC, reSampC, liftReC, liftReE]; congr 1; congr 1 <;> exact dropReSamp_renameM _ _ _ _

private theorem liftReC_caseOpt_eq {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    (e : Expr FOps Γ (.opt a)) (n : Comp FOps (withAtomicSmp I0) Γ t) (s : Comp FOps (withAtomicSmp I0) (a :: Γ) t) :
    LRc (.caseOpt e n s) = if qFree Tbl (Inl2 e) then .caseOpt (Inl2 e) (LRc n) (LRc s)
      else .bind (LRe e) (.caseOpt (.var .zero) (LRc n).wk1 ((LRc s).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
  split_ifs with hq
  · have hL : liftC (withAtomicSmp I0) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) Tbl (ptStbl ℓ Pt (FsG Pt ℓ) I0) (inlOpsC (inlOpsC (.caseOpt e n s))) =
        .caseOpt (Inl2 e) (liftC _ _ Tbl _ (inlOpsC (inlOpsC n))) (liftC _ _ Tbl _ (inlOpsC (inlOpsC s))) := by dsimp only [inlOpsC, liftC]; rw [ite_eq_left_iff]; exact fun h => absurd hq h
    exact (dropReSamp_congr C K Dh encPt encT decT lam I0 hw0 hL _ (hL ▸ noSamplePt_liftC _ _ _ _)).trans rfl
  · have hL : liftC (withAtomicSmp I0) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) Tbl (ptStbl ℓ Pt (FsG Pt ℓ) I0) (inlOpsC (inlOpsC (.caseOpt e n s))) =
        .bind (liftE _ _ Tbl _ (Inl2 e)) (.caseOpt (.var .zero) (liftC _ _ Tbl _ (inlOpsC (inlOpsC n))).wk1 ((liftC _ _ Tbl _ (inlOpsC (inlOpsC s))).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
      dsimp only [inlOpsC, liftC]; rw [ite_eq_right_iff]; exact fun h => absurd h hq
    refine (dropReSamp_congr C K Dh encPt encT decT lam I0 hw0 hL _ (hL ▸ noSamplePt_liftC _ _ _ _)).trans ?_
    dsimp only [dropSamplePtC, reSampC, liftReC, liftReE]; congr 1; congr 1 <;> exact dropReSamp_renameM _ _ _ _

private theorem liftReC_caseSum_eq {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    (e : Expr FOps Γ (.sum a b)) (l : Comp FOps (withAtomicSmp I0) (a :: Γ) t) (r : Comp FOps (withAtomicSmp I0) (b :: Γ) t) :
    LRc (.caseSum e l r) = if qFree Tbl (Inl2 e) then .caseSum (Inl2 e) (LRc l) (LRc r)
      else .bind (LRe e) (.caseSum (.var .zero) ((LRc l).renameM (liftRen (fun ⦃_⦄ v => .succ v))) ((LRc r).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
  split_ifs with hq
  · have hL : liftC (withAtomicSmp I0) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) Tbl (ptStbl ℓ Pt (FsG Pt ℓ) I0) (inlOpsC (inlOpsC (.caseSum e l r))) =
        .caseSum (Inl2 e) (liftC _ _ Tbl _ (inlOpsC (inlOpsC l))) (liftC _ _ Tbl _ (inlOpsC (inlOpsC r))) := by dsimp only [inlOpsC, liftC]; rw [ite_eq_left_iff]; exact fun h => absurd hq h
    exact (dropReSamp_congr C K Dh encPt encT decT lam I0 hw0 hL _ (hL ▸ noSamplePt_liftC _ _ _ _)).trans rfl
  · have hL : liftC (withAtomicSmp I0) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) Tbl (ptStbl ℓ Pt (FsG Pt ℓ) I0) (inlOpsC (inlOpsC (.caseSum e l r))) =
        .bind (liftE _ _ Tbl _ (Inl2 e)) (.caseSum (.var .zero) ((liftC _ _ Tbl _ (inlOpsC (inlOpsC l))).renameM (liftRen (fun ⦃_⦄ v => .succ v))) ((liftC _ _ Tbl _ (inlOpsC (inlOpsC r))).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
      dsimp only [inlOpsC, liftC]; rw [ite_eq_right_iff]; exact fun h => absurd h hq
    refine (dropReSamp_congr C K Dh encPt encT decT lam I0 hw0 hL _ (hL ▸ noSamplePt_liftC _ _ _ _)).trans ?_
    dsimp only [dropSamplePtC, reSampC, liftReC, liftReE]; congr 1; congr 1 <;> exact dropReSamp_renameM _ _ _ _

private theorem liftReC_iter_eq {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (n : ℕ)
    (e : Expr FOps Γ t) (body : Comp FOps (withAtomicSmp I0) (t :: Γ) t) :
    LRc (.iter n e body) = if qFree Tbl (Inl2 e) then .iter n (Inl2 e) (LRc body)
      else .bind (LRe e) (.iter n (.var .zero) ((LRc body).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
  split_ifs with hq
  · have hL : liftC (withAtomicSmp I0) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) Tbl (ptStbl ℓ Pt (FsG Pt ℓ) I0) (inlOpsC (inlOpsC (.iter n e body))) =
        .iter n (Inl2 e) (liftC _ _ Tbl _ (inlOpsC (inlOpsC body))) := by dsimp only [inlOpsC, liftC]; rw [ite_eq_left_iff]; exact fun h => absurd hq h
    exact (dropReSamp_congr C K Dh encPt encT decT lam I0 hw0 hL _ (hL ▸ noSamplePt_liftC _ _ _ _)).trans rfl
  · have hL : liftC (withAtomicSmp I0) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) Tbl (ptStbl ℓ Pt (FsG Pt ℓ) I0) (inlOpsC (inlOpsC (.iter n e body))) =
        .bind (liftE _ _ Tbl _ (Inl2 e)) (.iter n (.var .zero) ((liftC _ _ Tbl _ (inlOpsC (inlOpsC body))).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
      dsimp only [inlOpsC, liftC]; rw [ite_eq_right_iff]; exact fun h => absurd h hq
    refine (dropReSamp_congr C K Dh encPt encT decT lam I0 hw0 hL _ (hL ▸ noSamplePt_liftC _ _ _ _)).trans ?_
    dsimp only [dropSamplePtC, reSampC, liftReC, liftReE]; congr 1; congr 1; exact dropReSamp_renameM _ _ _ _

private theorem liftReC_foldM_eq {Γ : List (Ty (atomicSig ℓ Pt))} {a u : Ty (atomicSig ℓ Pt)} (Kc : ℕ)
    (l : Expr FOps Γ (.list a)) (z : Expr FOps Γ u) (f : Comp FOps (withAtomicSmp I0) (a :: u :: Γ) u) :
    LRc (.foldM Kc l z f) = if qFree Tbl (Inl2 l) && qFree Tbl (Inl2 z) then .foldM Kc (Inl2 l) (Inl2 z) (LRc f)
      else .bind (LRe l) (.bind (LRe z).wk1 (.foldM Kc (.var (.succ .zero)) (.var .zero) ((LRc f).renameM (liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ v))))))) := by
  split_ifs with hq
  · have hL : liftC (withAtomicSmp I0) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) Tbl (ptStbl ℓ Pt (FsG Pt ℓ) I0) (inlOpsC (inlOpsC (.foldM Kc l z f))) =
        .foldM Kc (Inl2 l) (Inl2 z) (liftC _ _ Tbl _ (inlOpsC (inlOpsC f))) := by dsimp only [inlOpsC, liftC]; rw [ite_eq_left_iff]; exact fun h => absurd hq h
    exact (dropReSamp_congr C K Dh encPt encT decT lam I0 hw0 hL _ (hL ▸ noSamplePt_liftC _ _ _ _)).trans rfl
  · have hL : liftC (withAtomicSmp I0) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) Tbl (ptStbl ℓ Pt (FsG Pt ℓ) I0) (inlOpsC (inlOpsC (.foldM Kc l z f))) =
        .bind (liftE _ _ Tbl _ (Inl2 l)) (.bind (liftE _ _ Tbl _ (Inl2 z)).wk1 (.foldM Kc (.var (.succ .zero)) (.var .zero) ((liftC _ _ Tbl _ (inlOpsC (inlOpsC f))).renameM (liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ v))))))) := by
      dsimp only [inlOpsC, liftC]; rw [ite_eq_right_iff]; exact fun h => absurd h hq
    refine (dropReSamp_congr C K Dh encPt encT decT lam I0 hw0 hL _ (hL ▸ noSamplePt_liftC _ _ _ _)).trans ?_
    dsimp only [dropSamplePtC, reSampC, liftReC, liftReE]; congr 1; congr 1
    · exact dropReSamp_renameM _ _ _ _
    · congr 1; exact dropReSamp_renameM _ _ _ _

variable {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
  {Af : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
    (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
  {Wdf : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
  {rStTy : Ty (atomicSig ℓ Pt)}

private theorem threadRel_of_substComp_pair {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {σ : ∀ ⦃u⦄, Var Γ u → Expr FOps Δ u} (hσ : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (σ v) = true)
    {rExpr : Expr FOps Δ rStTy} (hr : isWireOnly rExpr = true) (c₀ : Comp FOps (withAtomicSmp I0) Γ t) :
    ThreadRel w enc Af Wdf (fun ⦃_⦄ v => Inl2 (σ v)) (Inl2 rExpr) (LRc c₀) (LRc (.bind (substComp σ c₀) (.ret (.pair (.var .zero) (exprWk1 rExpr))))) := by
  let σS : ∀ ⦃u⦄, Var Γ u → Expr SOps Δ u := fun ⦃_⦄ v => Inl2 (σ v)
  have hσS : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (σS v) = true := fun _ v => by dsimp only [σS]; rw [isWireOnly_inlOpsE, isWireOnly_inlOpsE]; exact hσ v
  let rW : Expr SOps (t :: Δ) rStTy := Inl2 (exprWk1 rExpr)
  have hrW : isWireOnly rW = true := by dsimp only [rW]; rw [isWireOnly_inlOpsE, isWireOnly_inlOpsE, exprWk1, isWireOnly_renameM]; exact hr
  have hPairEq : LRc (.bind (substComp σ c₀) (.ret (.pair (.var .zero) (exprWk1 rExpr)))) = .bind (substComp σS (LRc c₀)) (.ret (.pair (.var .zero) rW)) := by
    rw [LiftReC.liftReC_bind, liftReC_substComp_of_wire C K Dh encPt encT decT lam I0 hw0 σ hσ c₀]
    have hL := liftE_of_isWireOnly (withAtomicSmp I0) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) Tbl (ptStbl ℓ Pt (FsG Pt ℓ) I0) (.pair (.var (t := t) .zero) rW) (by simp [isWireOnly, hrW])
    exact congrArg (Comp.bind _) ((dropReSamp_congr C K Dh encPt encT decT lam I0 hw0 hL _ rfl).trans rfl)
  have hrEval : ∀ (ρ : Env Δ) (x : t.denote), rW.eval (.cons x ρ) = (Inl2 rExpr).eval ρ := fun ρ x => by
    dsimp only [rW]; rw [inlOpsE_eval_eq, inlOpsE_eval_eq, inlOpsE_eval_eq, inlOpsE_eval_eq, exprWk1_eval]
  rw [hPairEq]
  exact threadRel_bind_pair_aux σS hσS (Inl2 rExpr) rW hrW hrEval (LRc c₀)

private theorem threadRel_liftReE_pair {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (σ : ∀ ⦃u⦄, Var Γ u → Expr FOps Δ u) (hσ : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (σ v) = true)
    (rExpr : Expr FOps Δ rStTy) (hr : isWireOnly rExpr = true) (e : Expr FOps Γ t) :
    ThreadRel w enc Af Wdf (fun ⦃_⦄ v => Inl2 (σ v)) (Inl2 rExpr) (LRe e) (LRe (.pair (substExpr σ e) rExpr)) := by
  let σS : ∀ ⦃u⦄, Var Γ u → Expr SOps Δ u := fun ⦃_⦄ v => Inl2 (σ v)
  have hσS : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (σS v) = true := fun _ v => by dsimp only [σS]; rw [isWireOnly_inlOpsE, isWireOnly_inlOpsE]; exact hσ v
  let eS : Expr SOps Δ t := Inl2 (substExpr σ e); let rS : Expr SOps Δ rStTy := Inl2 rExpr
  have hrS : isWireOnly rS = true := by dsimp only [rS]; rw [isWireOnly_inlOpsE, isWireOnly_inlOpsE]; exact hr
  have hqr : qFree Tbl rS = true := qFree_of_isWireOnly Tbl rS hrS
  have hSub := liftReE_substExpr_of_wire C K Dh encPt encT decT lam I0 hw0 σ hσ e
  by_cases hqe : qFree Tbl eS = true
  · have hqP : qFree Tbl (.pair eS rS) = true := by simp [qFree, hqe, hqr]
    have hL1 : LRe (substExpr σ e) = .ret eS := by
      have h1 : liftE (withAtomicSmp I0) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) Tbl (ptStbl ℓ Pt (FsG Pt ℓ) I0) eS = .ret eS := by
        generalize eS = e0 at hqe ⊢
        cases e0 with
        | op o a => simp only [qFree, Bool.and_eq_true, Bool.not_eq_true'] at hqe; simp only [liftE, hqe.1, Bool.false_eq_true, ↓reduceDIte, guardQ, qFree, Bool.not_false, Bool.true_and, hqe.2, ↓reduceIte]
        | _ => simp [liftE, guardQ, hqe]
      exact (dropReSamp_congr C K Dh encPt encT decT lam I0 hw0 h1 _ rfl).trans rfl
    have hL2 : LRe (.pair (substExpr σ e) rExpr) = .ret (.pair eS rS) :=
      (dropReSamp_congr C K Dh encPt encT decT lam I0 hw0 (by simp [liftE, guardQ, hqP] : liftE (withAtomicSmp I0) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) Tbl (ptStbl ℓ Pt (FsG Pt ℓ) I0) (.pair eS rS) = .ret (.pair eS rS)) _ rfl).trans rfl
    rw [hL2]
    exact threadRel_ret_pair_aux σS hσS rS hrS eS (LRe e) (hL1.symm.trans hSub)
  · have hqP : qFree Tbl (.pair eS rS) = false := by simp [qFree, hqe]
    have hL2 : LRe (.pair (substExpr σ e) rExpr) = .bind (substComp σS (LRe e)) (.bind (.ret (exprWk1 (a := t) rS)) (.ret (.pair (.var (.succ .zero)) (.var .zero)))) := by
      rw [← hSub]
      have hrE := liftE_of_isWireOnly (withAtomicSmp I0) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) Tbl (ptStbl ℓ Pt (FsG Pt ℓ) I0) rS hrS
      have h2 : liftE (withAtomicSmp I0) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) Tbl (ptStbl ℓ Pt (FsG Pt ℓ) I0) (.pair eS rS) =
          .bind (liftE (withAtomicSmp I0) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) Tbl (ptStbl ℓ Pt (FsG Pt ℓ) I0) eS) (.bind (.ret (exprWk1 (a := t) rS)) (.ret (.pair (.var (.succ .zero)) (.var .zero)))) := by
        simp only [liftE, guardQ, hqP, Bool.false_eq_true, ↓reduceIte, hrE, Comp.wk1, Comp.renameM, exprWk1]
      exact (dropReSamp_congr C K Dh encPt encT decT lam I0 hw0 h2 _ (h2 ▸ noSamplePt_liftC (FsG Pt ℓ) I0 Tbl (inlOpsC (inlOpsC (.ret (.pair (substExpr σ e) rExpr)))))).trans rfl
    rw [hL2]
    exact threadRel_bind_ret_pair_aux σS hσS rS hrS (LRe e)

variable {qImpl : (g : ReductionDsl.OTCCATag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) [(slotOtccaTargetIface ℓ Pt).dom g, rStTy] (.prod ((slotOtccaTargetIface ℓ Pt).cod g) rStTy)}

local notation "SubQ" σ:max r:max c:max => substQueryComp (fun s {_} e => liftBaseSamp s e) qImpl σ r (liftFsSlotComp (castCoinToSlot c))

private theorem threadRel_ite_step {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (σ : ∀ ⦃u⦄, Var Γ u → Expr FOps Δ u) (hσ : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (σ v) = true) (rExpr : Expr FOps Δ rStTy)
    (b : Expr (atomicFsOps ℓ Pt C encT) Γ .bool) (c d : Comp (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) Γ t)
    (hc : ThreadRel w enc Af Wdf (fun ⦃_⦄ v => Inl2 (σ v)) (Inl2 rExpr) (LRc (liftFsCoinComp c)) (LRc (SubQ σ rExpr c)))
    (hd : ThreadRel w enc Af Wdf (fun ⦃_⦄ v => Inl2 (σ v)) (Inl2 rExpr) (LRc (liftFsCoinComp d)) (LRc (SubQ σ rExpr d))) :
    ThreadRel w enc Af Wdf (fun ⦃_⦄ v => Inl2 (σ v)) (Inl2 rExpr) (LRc (liftFsCoinComp (.ite b c d))) (LRc (SubQ σ rExpr (.ite b c d))) := by
  let σS : ∀ ⦃u⦄, Var _ u → Expr SOps Δ u := fun ⦃_⦄ v => Inl2 (σ v)
  have hσS : ∀ ⦃u⦄ (v : Var _ u), isWireOnly (σS v) = true := fun _ v => by dsimp only [σS]; rw [isWireOnly_inlOpsE, isWireOnly_inlOpsE]; exact hσ v
  let bL : Expr SOps _ .bool := Inl2 (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) b)
  let bR : Expr SOps Δ .bool := Inl2 (substExpr σ (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) b))
  have hbSub : bR = substExpr σS bL := by dsimp only [bR, bL, σS]; rw [inlOpsE_substExpr, inlOpsE_substExpr]
  change ThreadRel w enc Af Wdf σS (Inl2 rExpr)
    (LRc (.ite (liftFsExpr b) (liftFsCoinComp c) (liftFsCoinComp d)))
    (LRc (.ite (substExpr σ (liftFsExpr b)) (SubQ σ rExpr c) (SubQ σ rExpr d)))
  rw [liftReC_ite_eq, liftReC_ite_eq]
  have hqEq : qFree Tbl bR = qFree Tbl bL := by rw [hbSub]; exact qFree_substExpr_of_wire Tbl σS bL hσS
  change ThreadRel w enc Af Wdf σS (Inl2 rExpr) (if qFree Tbl bL then _ else _) (if qFree Tbl bR then _ else _)
  rw [hqEq]; split_ifs with hq
  · exact threadRel_ite_then_aux σS hσS (Inl2 rExpr) bL bR hbSub _ _ _ _ hc hd
  · rw [liftReE_substExpr_of_wire C K Dh encPt encT decT lam I0 hw0 σ hσ (liftFsExpr b)]
    exact threadRel_ite_else_aux σS hσS (Inl2 rExpr) _ _ _ _ _ hc hd

private theorem threadRel_caseOpt_step {Γ Δ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    (σ : ∀ ⦃u⦄, Var Γ u → Expr FOps Δ u) (hσ : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (σ v) = true) (rExpr : Expr FOps Δ rStTy)
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ (.opt a))
    (n : Comp (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) Γ t) (s : Comp (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) (a :: Γ) t)
    (hn : ThreadRel w enc Af Wdf (fun ⦃_⦄ v => Inl2 (σ v)) (Inl2 rExpr) (LRc (liftFsCoinComp n)) (LRc (SubQ σ rExpr n)))
    (hs : ThreadRel w enc Af Wdf (fun ⦃_⦄ v => Inl2 (liftEnv1 σ v)) (Inl2 (exprWk1 rExpr)) (LRc (liftFsCoinComp s)) (LRc (SubQ (liftEnv1 σ) (exprWk1 rExpr) s))) :
    ThreadRel w enc Af Wdf (fun ⦃_⦄ v => Inl2 (σ v)) (Inl2 rExpr) (LRc (liftFsCoinComp (.caseOpt e n s))) (LRc (SubQ σ rExpr (.caseOpt e n s))) := by
  let σS : ∀ ⦃u⦄, Var _ u → Expr SOps Δ u := fun ⦃_⦄ v => Inl2 (σ v)
  have hσS : ∀ ⦃u⦄ (v : Var _ u), isWireOnly (σS v) = true := fun _ v => by dsimp only [σS]; rw [isWireOnly_inlOpsE, isWireOnly_inlOpsE]; exact hσ v
  let eL : Expr SOps Γ (.opt a) := Inl2 (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) e)
  let eR : Expr SOps Δ (.opt a) := Inl2 (substExpr σ (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) e))
  have heSub : eR = substExpr σS eL := by dsimp only [eR, eL, σS]; rw [inlOpsE_substExpr, inlOpsE_substExpr]
  have hev1 : ∀ (x : a.denote) (ρ : Env Δ), evalEnvMap (fun ⦃_⦄ v => Inl2 (liftEnv1 (a := a) σ v)) (.cons x ρ) = .cons x (evalEnvMap σS ρ) :=
    fun x ρ => by dsimp only [σS]; rw [evalEnvMap_inlOpsE, evalEnvMap_inlOpsE, evalEnvMap_inlOpsE, evalEnvMap_inlOpsE, evalEnvMap_liftEnv1]
  have hrWk : ∀ (x : a.denote) (ρ : Env Δ), (Inl2 (exprWk1 (a := a) rExpr)).eval (.cons x ρ) = (Inl2 rExpr).eval ρ :=
    fun x ρ => by rw [inlOpsE_eval_eq, inlOpsE_eval_eq, inlOpsE_eval_eq, inlOpsE_eval_eq, exprWk1_eval]
  change ThreadRel w enc Af Wdf σS (Inl2 rExpr)
    (LRc (.caseOpt (liftFsExpr e) (liftFsCoinComp n) (liftFsCoinComp s)))
    (LRc (.caseOpt (substExpr σ (liftFsExpr e)) (SubQ σ rExpr n) (SubQ (liftEnv1 σ) (exprWk1 rExpr) s)))
  rw [liftReC_caseOpt_eq, liftReC_caseOpt_eq]
  have hqEq : qFree Tbl eR = qFree Tbl eL := by rw [heSub]; exact qFree_substExpr_of_wire Tbl σS eL hσS
  change ThreadRel w enc Af Wdf σS (Inl2 rExpr) (if qFree Tbl eL then _ else _) (if qFree Tbl eR then _ else _)
  rw [hqEq]; split_ifs with hq
  · exact threadRel_caseOpt_then_aux σS hσS _ hev1 (Inl2 rExpr) _ hrWk eL eR heSub _ _ _ _ hn hs
  · rw [liftReE_substExpr_of_wire C K Dh encPt encT decT lam I0 hw0 σ hσ (liftFsExpr e)]
    exact threadRel_caseOpt_else_aux σS hσS _ hev1 (Inl2 rExpr) _ hrWk _ _ _ _ _ hn hs

private theorem threadRel_caseSum_step {Γ Δ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    (σ : ∀ ⦃u⦄, Var Γ u → Expr FOps Δ u) (hσ : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (σ v) = true) (rExpr : Expr FOps Δ rStTy)
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ (.sum a b))
    (l : Comp (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) (a :: Γ) t) (r : Comp (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) (b :: Γ) t)
    (hl : ThreadRel w enc Af Wdf (fun ⦃_⦄ v => Inl2 (liftEnv1 σ v)) (Inl2 (exprWk1 rExpr)) (LRc (liftFsCoinComp l)) (LRc (SubQ (liftEnv1 σ) (exprWk1 rExpr) l)))
    (hr' : ThreadRel w enc Af Wdf (fun ⦃_⦄ v => Inl2 (liftEnv1 σ v)) (Inl2 (exprWk1 rExpr)) (LRc (liftFsCoinComp r)) (LRc (SubQ (liftEnv1 σ) (exprWk1 rExpr) r))) :
    ThreadRel w enc Af Wdf (fun ⦃_⦄ v => Inl2 (σ v)) (Inl2 rExpr) (LRc (liftFsCoinComp (.caseSum e l r))) (LRc (SubQ σ rExpr (.caseSum e l r))) := by
  let σS : ∀ ⦃u⦄, Var _ u → Expr SOps Δ u := fun ⦃_⦄ v => Inl2 (σ v)
  have hσS : ∀ ⦃u⦄ (v : Var _ u), isWireOnly (σS v) = true := fun _ v => by dsimp only [σS]; rw [isWireOnly_inlOpsE, isWireOnly_inlOpsE]; exact hσ v
  let eL : Expr SOps Γ (.sum a b) := Inl2 (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) e)
  let eR : Expr SOps Δ (.sum a b) := Inl2 (substExpr σ (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) e))
  have heSub : eR = substExpr σS eL := by dsimp only [eR, eL, σS]; rw [inlOpsE_substExpr, inlOpsE_substExpr]
  have hev1 : ∀ {c' : Ty (atomicSig ℓ Pt)} (x : c'.denote) (ρ : Env Δ), evalEnvMap (fun ⦃_⦄ v => Inl2 (liftEnv1 (a := c') σ v)) (.cons x ρ) = .cons x (evalEnvMap σS ρ) :=
    fun x ρ => by dsimp only [σS]; rw [evalEnvMap_inlOpsE, evalEnvMap_inlOpsE, evalEnvMap_inlOpsE, evalEnvMap_inlOpsE, evalEnvMap_liftEnv1]
  have hrWk : ∀ {c' : Ty (atomicSig ℓ Pt)} (x : c'.denote) (ρ : Env Δ), (Inl2 (exprWk1 (a := c') rExpr)).eval (.cons x ρ) = (Inl2 rExpr).eval ρ :=
    fun x ρ => by rw [inlOpsE_eval_eq, inlOpsE_eval_eq, inlOpsE_eval_eq, inlOpsE_eval_eq, exprWk1_eval]
  change ThreadRel w enc Af Wdf σS (Inl2 rExpr)
    (LRc (.caseSum (liftFsExpr e) (liftFsCoinComp l) (liftFsCoinComp r)))
    (LRc (.caseSum (substExpr σ (liftFsExpr e)) (SubQ (liftEnv1 σ) (exprWk1 rExpr) l) (SubQ (liftEnv1 σ) (exprWk1 rExpr) r)))
  rw [liftReC_caseSum_eq, liftReC_caseSum_eq]
  have hqEq : qFree Tbl eR = qFree Tbl eL := by rw [heSub]; exact qFree_substExpr_of_wire Tbl σS eL hσS
  change ThreadRel w enc Af Wdf σS (Inl2 rExpr) (if qFree Tbl eL then _ else _) (if qFree Tbl eR then _ else _)
  rw [hqEq]; split_ifs with hq
  · exact threadRel_caseSum_then_aux σS hσS _ _ hev1 hev1 (Inl2 rExpr) _ _ hrWk hrWk eL eR heSub _ _ _ _ hl hr'
  · rw [liftReE_substExpr_of_wire C K Dh encPt encT decT lam I0 hw0 σ hσ (liftFsExpr e)]
    exact threadRel_caseSum_else_aux σS hσS _ _ hev1 hev1 (Inl2 rExpr) _ _ hrWk hrWk _ _ _ _ _ hl hr'

private theorem threadRel_iter_step {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (σ : ∀ ⦃u⦄, Var Γ u → Expr FOps Δ u) (hσ : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (σ v) = true)
    (rExpr : Expr FOps Δ rStTy) (hr : isWireOnly rExpr = true) (n : ℕ)
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) (body : Comp (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) (t :: Γ) t)
    (hb : ThreadRel w enc Af Wdf (fun ⦃_⦄ v => Inl2 (liftEnvFst σ v)) (Inl2 (.snd (.var .zero))) (LRc (liftFsCoinComp body)) (LRc (SubQ (liftEnvFst σ) (.snd (.var .zero)) body))) :
    ThreadRel w enc Af Wdf (fun ⦃_⦄ v => Inl2 (σ v)) (Inl2 rExpr) (LRc (liftFsCoinComp (.iter (n + 1) e body))) (LRc (SubQ σ rExpr (.iter (n + 1) e body))) := by
  let σS : ∀ ⦃u⦄, Var _ u → Expr SOps Δ u := fun ⦃_⦄ v => Inl2 (σ v)
  have hσS : ∀ ⦃u⦄ (v : Var _ u), isWireOnly (σS v) = true := fun _ v => by dsimp only [σS]; rw [isWireOnly_inlOpsE, isWireOnly_inlOpsE]; exact hσ v
  let rS : Expr SOps Δ rStTy := Inl2 rExpr
  have hrS : isWireOnly rS = true := by dsimp only [rS]; rw [isWireOnly_inlOpsE, isWireOnly_inlOpsE]; exact hr
  let eL : Expr SOps Γ t := Inl2 (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) e)
  let eR : Expr SOps Δ t := Inl2 (substExpr σ (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) e))
  have heSub : eR = substExpr σS eL := by dsimp only [eR, eL, σS]; rw [inlOpsE_substExpr, inlOpsE_substExpr]
  have hqEq : qFree Tbl (.pair eR rS) = qFree Tbl eL := by simp only [qFree, heSub, qFree_substExpr_of_wire Tbl σS eL hσS, qFree_of_isWireOnly Tbl rS hrS, Bool.and_true]
  have hevF : ∀ p ρ, evalEnvMap (fun ⦃_⦄ v => Inl2 (liftEnvFst (a := t) (rStTy := rStTy) σ v)) (.cons p ρ) = .cons p.1 (evalEnvMap σS ρ) :=
    fun p ρ => by dsimp only [σS]; rw [evalEnvMap_inlOpsE, evalEnvMap_inlOpsE, evalEnvMap_inlOpsE, evalEnvMap_inlOpsE, evalEnvMap_liftEnvFst]
  let bodyR := LRc (SubQ (liftEnvFst σ) (.snd (.var .zero)) body); let bodyL := LRc (liftFsCoinComp body)
  have hIterEval : ∀ ρ a (rv : rStTy.denote) (k : ℕ), iterM (fun p => wireEval bodyR (.cons p ρ)) k (a, rv) =
      iterM (fun x => wireEval bodyL (.cons x (evalEnvMap σS ρ))) k a >>= fun a' => pure (a', rv) :=
    fun ρ a rv k => iterM_thread _ _ rv (fun x => by rw [hb.eval (.cons (x, rv) ρ), hevF]; rfl) k a
  change ThreadRel w enc Af Wdf σS rS
    (LRc (.iter (n + 1) (liftFsExpr e) (liftFsCoinComp body)))
    (LRc (.iter (n + 1) (.pair (substExpr σ (liftFsExpr e)) rExpr) (SubQ (liftEnvFst σ) (.snd (.var .zero)) body)))
  rw [liftReC_iter_eq, liftReC_iter_eq]
  change ThreadRel w enc Af Wdf σS rS
    (if qFree Tbl eL then .iter (n + 1) eL bodyL else .bind (LRe (liftFsExpr e)) (.iter (n + 1) (.var .zero) (bodyL.renameM (liftRen (fun ⦃_⦄ v => .succ v)))))
    (if qFree Tbl (.pair eR rS) then .iter (n + 1) (.pair eR rS) bodyR else .bind (LRe (.pair (substExpr σ (liftFsExpr e)) rExpr)) (.iter (n + 1) (.var .zero) (bodyR.renameM (liftRen (fun ⦃_⦄ v => .succ v)))))
  rw [hqEq]; split_ifs with hq
  · exact threadRel_iter_then_aux σS hσS rS hrS n eL eR heSub bodyL bodyR hIterEval
      (fun ρ p hfp hkL => hb.fits (.cons p ρ) hfp (by rw [hevF]; exact hkL)) (fun ρ p => by rw [hb.dyn (.cons p ρ), hevF])
  · exact threadRel_iter_else_aux σS rS hrS n _ _ bodyL bodyR
      (threadRel_liftReE_pair (Af := Af) (Wdf := Wdf) (enc := enc) σ hσ rExpr hr (liftFsExpr e))
      hIterEval (fun ρ p hfp hkL => hb.fits (.cons p ρ) hfp (by rw [hevF]; exact hkL)) (fun ρ p => by rw [hb.dyn (.cons p ρ), hevF])

private theorem threadRel_foldM_step {Γ Δ : List (Ty (atomicSig ℓ Pt))} {a u : Ty (atomicSig ℓ Pt)}
    (σ : ∀ ⦃v⦄, Var Γ v → Expr FOps Δ v) (hσ : ∀ ⦃v⦄ (x : Var Γ v), isWireOnly (σ x) = true)
    (rExpr : Expr FOps Δ rStTy) (hr : isWireOnly rExpr = true) (Kc : ℕ)
    (l : Expr (atomicFsOps ℓ Pt C encT) Γ (.list a)) (z : Expr (atomicFsOps ℓ Pt C encT) Γ u)
    (f : Comp (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) (a :: u :: Γ) u)
    (hf : ThreadRel w enc Af Wdf (fun ⦃_⦄ v => Inl2 (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.liftEnvFold σ v))
      (Inl2 (.snd (.var (.succ .zero)))) (LRc (liftFsCoinComp f))
      (LRc (SubQ (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.liftEnvFold σ) (.snd (.var (.succ .zero))) f))) :
    ThreadRel w enc Af Wdf (fun ⦃_⦄ v => Inl2 (σ v)) (Inl2 rExpr) (LRc (liftFsCoinComp (.foldM (Kc + 1) l z f))) (LRc (SubQ σ rExpr (.foldM (Kc + 1) l z f))) := by
  let σS : ∀ ⦃u⦄, Var _ u → Expr SOps Δ u := fun ⦃_⦄ v => Inl2 (σ v)
  have hσS : ∀ ⦃u⦄ (v : Var _ u), isWireOnly (σS v) = true := fun _ v => by dsimp only [σS]; rw [isWireOnly_inlOpsE, isWireOnly_inlOpsE]; exact hσ v
  let rS : Expr SOps Δ rStTy := Inl2 rExpr
  have hrS : isWireOnly rS = true := by dsimp only [rS]; rw [isWireOnly_inlOpsE, isWireOnly_inlOpsE]; exact hr
  let lL : Expr SOps Γ (.list a) := Inl2 (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) l)
  let lR : Expr SOps Δ (.list a) := Inl2 (substExpr σ (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) l))
  let zL : Expr SOps Γ u := Inl2 (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) z)
  let zR : Expr SOps Δ u := Inl2 (substExpr σ (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) z))
  have hlSub : lR = substExpr σS lL := by dsimp only [lR, lL, σS]; rw [inlOpsE_substExpr, inlOpsE_substExpr]
  have hzSub : zR = substExpr σS zL := by dsimp only [zR, zL, σS]; rw [inlOpsE_substExpr, inlOpsE_substExpr]
  have hqEq : (qFree Tbl lR && qFree Tbl (.pair zR rS)) = (qFree Tbl lL && qFree Tbl zL) := by
    simp only [qFree, hlSub, hzSub, qFree_substExpr_of_wire Tbl σS lL hσS, qFree_substExpr_of_wire Tbl σS zL hσS, qFree_of_isWireOnly Tbl rS hrS, Bool.and_true]
  have hevFold : ∀ (x : a.denote) (p : u.denote × rStTy.denote) (ρ : Env Δ),
      evalEnvMap (fun ⦃_⦄ v => Inl2 (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.liftEnvFold (a := a) (b := u) (rStTy := rStTy) σ v)) (.cons x (.cons (t := .prod u rStTy) p ρ)) =
        .cons x (.cons p.1 (evalEnvMap σS ρ)) := fun x p ρ => by
    dsimp only [σS]; rw [evalEnvMap_inlOpsE, evalEnvMap_inlOpsE, evalEnvMap_inlOpsE, evalEnvMap_inlOpsE, evalEnvMap_liftEnvFold]
  have hFoldEval : ∀ ρ xs b (rv : rStTy.denote),
      foldML (fun x p => wireEval (LRc (SubQ (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.liftEnvFold σ) (.snd (.var (.succ .zero))) f)) (.cons x (.cons p ρ))) (b, rv) xs =
      foldML (fun x acc => wireEval (LRc (liftFsCoinComp f)) (.cons x (.cons acc (evalEnvMap σS ρ)))) b xs >>= fun b' => pure (b', rv) :=
    fun ρ xs b rv => foldML_thread _ _ rv (fun x acc => by rw [hf.eval (.cons x (.cons (acc, rv) ρ)), hevFold]; rfl) xs b
  change ThreadRel w enc Af Wdf σS rS
    (LRc (.foldM (Kc + 1) (liftFsExpr l) (liftFsExpr z) (liftFsCoinComp f)))
    (LRc (.foldM (Kc + 1) (substExpr σ (liftFsExpr l)) (.pair (substExpr σ (liftFsExpr z)) rExpr)
      (SubQ (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.liftEnvFold σ) (.snd (.var (.succ .zero))) f)))
  rw [liftReC_foldM_eq, liftReC_foldM_eq]
  change ThreadRel w enc Af Wdf σS rS (if qFree Tbl lL && qFree Tbl zL then .foldM (Kc + 1) lL zL _ else _) (if qFree Tbl lR && qFree Tbl (.pair zR rS) then .foldM (Kc + 1) lR (.pair zR rS) _ else _)
  rw [hqEq]; split_ifs with hq
  · exact threadRel_foldM_then_aux σS hσS rS hrS Kc lL lR hlSub zL zR hzSub _ _ hFoldEval
      (fun ρ x p hxp hkL => hf.fits (.cons x (.cons p ρ)) hxp (by rw [hevFold]; exact hkL)) (fun ρ x p => by rw [hf.dyn (.cons x (.cons p ρ)), hevFold])
  · rw [liftReE_substExpr_of_wire C K Dh encPt encT decT lam I0 hw0 σ hσ (liftFsExpr l)]
    exact threadRel_foldM_else_aux σS hσS rS hrS Kc _ _ _ _ _ (threadRel_liftReE_pair (Af := Af) (Wdf := Wdf) (enc := enc) σ hσ rExpr hr (liftFsExpr z))
      hFoldEval (fun ρ x p hxp hkL => hf.fits (.cons x (.cons p ρ)) hxp (by rw [hevFold]; exact hkL)) (fun ρ x p => by rw [hf.dyn (.cons x (.cons p ρ)), hevFold])

private theorem threadRel_substQueryComp {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (σ : ∀ ⦃u⦄, Var Γ u → Expr FOps Δ u) (hσ : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (σ v) = true)
    (rExpr : Expr FOps Δ rStTy) (hr : isWireOnly rExpr = true)
    (c : Comp (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) Γ t) (hnz : noZeroLoop c = true) :
    ThreadRel w enc Af Wdf (fun ⦃_⦄ v => Inl2 (σ v)) (Inl2 rExpr) (LRc (liftFsCoinComp c)) (LRc (SubQ σ rExpr c)) := by
  induction c generalizing Δ with
  | ret e => exact threadRel_liftReE_pair σ hσ rExpr hr (liftFsExpr e)
  | query g _ => exact nomatch g
  | sample s e =>
    have hEq : liftBaseSamp (Dh := Dh) (encPt := encPt) (lam := lam) s (substExpr σ (liftFsExpr e)) = substComp σ (liftFsCoinComp (.sample s e)) := by rcases s with _ | _ | (_ | _ | _) <;> rfl
    simpa only [castCoinToSlot, liftFsSlotComp, substQueryComp, hEq] using threadRel_of_substComp_pair (Af := Af) (Wdf := Wdf) (enc := enc) hσ hr (liftFsCoinComp (.sample s e))
  | bind c k ihc ihk =>
    obtain ⟨hnz1, hnz2⟩ := Bool.and_eq_true_iff.1 hnz
    have hc := ihc σ hσ rExpr hr hnz1; have hk := ihk (liftEnvFst (rStTy := rStTy) σ) (isWireOnly_liftEnvFst hσ) (.snd (.var .zero)) rfl hnz2
    have hevF : ∀ {a' : Ty (atomicSig ℓ Pt)} (p : a'.denote × rStTy.denote) (ρ : Env Δ),
        evalEnvMap (fun ⦃_⦄ v => Inl2 (liftEnvFst (a := a') (rStTy := rStTy) σ v)) (.cons p ρ) = .cons p.1 (evalEnvMap (fun ⦃_⦄ v => Inl2 (σ v)) ρ) :=
      fun p ρ => by rw [evalEnvMap_inlOpsE, evalEnvMap_inlOpsE, evalEnvMap_inlOpsE, evalEnvMap_inlOpsE, evalEnvMap_liftEnvFst]
    change ThreadRel w enc Af Wdf _ _ (LRc (.bind (liftFsCoinComp c) (liftFsCoinComp k)))
      (LRc (.bind (SubQ σ rExpr c) (SubQ (liftEnvFst σ) (.snd (.var .zero)) k)))
    rw [LiftReC.liftReC_bind, LiftReC.liftReC_bind]
    exact threadRel_bind_step_aux _ _ hevF (Inl2 rExpr) (Inl2 (.snd (.var .zero))) (fun _ _ _ => rfl) _ _ _ _ hc hk
  | ite b c d ihc ihd => simp only [noZeroLoop, Bool.and_eq_true] at hnz; exact threadRel_ite_step σ hσ rExpr b c d (ihc σ hσ rExpr hr hnz.1) (ihd σ hσ rExpr hr hnz.2)
  | caseOpt e n s ihn ihs =>
    simp only [noZeroLoop, Bool.and_eq_true] at hnz
    exact threadRel_caseOpt_step σ hσ rExpr e n s (ihn σ hσ rExpr hr hnz.1) (ihs (liftEnv1 σ) (isWireOnly_liftEnv1 hσ) (exprWk1 rExpr) ((isWireOnly_renameM _ _).trans hr) hnz.2)
  | caseSum e l r ihl ihr =>
    simp only [noZeroLoop, Bool.and_eq_true] at hnz
    exact threadRel_caseSum_step σ hσ rExpr e l r (ihl (liftEnv1 σ) (isWireOnly_liftEnv1 hσ) (exprWk1 rExpr) ((isWireOnly_renameM _ _).trans hr) hnz.1) (ihr (liftEnv1 σ) (isWireOnly_liftEnv1 hσ) (exprWk1 rExpr) ((isWireOnly_renameM _ _).trans hr) hnz.2)
  | iter n e body ihb =>
    cases n with | zero => cases hnz | succ n => exact threadRel_iter_step σ hσ rExpr hr n e body (ihb (liftEnvFst σ) (isWireOnly_liftEnvFst hσ) (.snd (.var .zero)) rfl hnz)
  | foldM Kc l z f ihf =>
    cases Kc with | zero => cases hnz | succ Kc =>
      exact threadRel_foldM_step σ hσ rExpr hr Kc l z f (ihf (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.liftEnvFold σ) (isWireOnly_liftEnvFold hσ) (.snd (.var (.succ .zero))) rfl hnz)
  | findM Kc l p _ =>
    cases Kc with | zero => cases hnz | succ Kc =>
      have hc0 := castCoinToSlot_queries_zero (Dh := Dh) (encPt := encPt) (lam := lam) (.findM (Kc + 1) l p)
      have hsub := substNoQueryComp_castCoinToSlot_eq σ (.findM (Kc + 1) l p) hnz hc0
      have hq : SubQ σ rExpr (.findM (Kc + 1) l p) = .bind (substComp σ (liftFsCoinComp (.findM (Kc + 1) l p))) (.ret (.pair (.var .zero) (exprWk1 rExpr))) := by
        dsimp only [castCoinToSlot, liftFsSlotComp, substQueryComp]; simp only [castCoinToSlot, liftFsSlotComp] at hc0 hsub; rw [dite_eq_left_of_eq_true (eq_true hc0), hsub]
      rw [hq]; exact threadRel_of_substComp_pair (Af := Af) (Wdf := Wdf) (enc := enc) hσ hr (liftFsCoinComp (.findM (Kc + 1) l p))
  | anyM Kc l p _ =>
    cases Kc with | zero => cases hnz | succ Kc =>
      have hc0 := castCoinToSlot_queries_zero (Dh := Dh) (encPt := encPt) (lam := lam) (.anyM (Kc + 1) l p)
      have hsub := substNoQueryComp_castCoinToSlot_eq σ (.anyM (Kc + 1) l p) hnz hc0
      have hq : SubQ σ rExpr (.anyM (Kc + 1) l p) = .bind (substComp σ (liftFsCoinComp (.anyM (Kc + 1) l p))) (.ret (.pair (.var .zero) (exprWk1 rExpr))) := by
        dsimp only [castCoinToSlot, liftFsSlotComp, substQueryComp]; simp only [castCoinToSlot, liftFsSlotComp] at hc0 hsub; rw [dite_eq_left_of_eq_true (eq_true hc0), hsub]
      rw [hq]; exact threadRel_of_substComp_pair (Af := Af) (Wdf := Wdf) (enc := enc) hσ hr (liftFsCoinComp (.anyM (Kc + 1) l p))
  | mapM Kc l f _ =>
    cases Kc with | zero => cases hnz | succ Kc =>
      have hc0 := castCoinToSlot_queries_zero (Dh := Dh) (encPt := encPt) (lam := lam) (.mapM (Kc + 1) l f)
      have hsub := substNoQueryComp_castCoinToSlot_eq σ (.mapM (Kc + 1) l f) hnz hc0
      have hq : SubQ σ rExpr (.mapM (Kc + 1) l f) = .bind (substComp σ (liftFsCoinComp (.mapM (Kc + 1) l f))) (.ret (.pair (.var .zero) (exprWk1 rExpr))) := by
        dsimp only [castCoinToSlot, liftFsSlotComp, substQueryComp]; simp only [castCoinToSlot, liftFsSlotComp] at hc0 hsub; rw [dite_eq_left_of_eq_true (eq_true hc0), hsub]
      rw [hq]; exact threadRel_of_substComp_pair (Af := Af) (Wdf := Wdf) (enc := enc) hσ hr (liftFsCoinComp (.mapM (Kc + 1) l f))
  | consumeFirstM Kc l p mk _ =>
    cases Kc with | zero => cases hnz | succ Kc =>
      have hc0 := castCoinToSlot_queries_zero (Dh := Dh) (encPt := encPt) (lam := lam) (.consumeFirstM (Kc + 1) l p mk)
      have hsub := substNoQueryComp_castCoinToSlot_eq σ (.consumeFirstM (Kc + 1) l p mk) hnz hc0
      have hq : SubQ σ rExpr (.consumeFirstM (Kc + 1) l p mk) = .bind (substComp σ (liftFsCoinComp (.consumeFirstM (Kc + 1) l p mk))) (.ret (.pair (.var .zero) (exprWk1 rExpr))) := by
        dsimp only [castCoinToSlot, liftFsSlotComp, substQueryComp]; simp only [castCoinToSlot, liftFsSlotComp] at hc0 hsub; rw [dite_eq_left_of_eq_true (eq_true hc0), hsub]
      rw [hq]; exact threadRel_of_substComp_pair (Af := Af) (Wdf := Wdf) (enc := enc) hσ hr (liftFsCoinComp (.consumeFirstM (Kc + 1) l p mk))

end ThreadCases

/-- **Master Real-to-Slot Transfer Theorem**: lifts any `real`-mode `SessOK` certificate on a
query-free `coinOnlyBaseIface` computation directly to a `slot`-mode `SubstOK` certificate with
arbitrary `rStTy`, `qImpl`, wire-only `envMap`/`rExpr`, and arbitrary router invariant `Pextra`,
at **zero** dynamic-work overhead. -/
theorem substOK_of_real_coinComp {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {hw0 : 0 < w} {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {Af : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {Wdf : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
    {rStTy : Ty (atomicSig ℓ Pt)}
    {qImpl : (g : ReductionDsl.OTCCATag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
        [(slotOtccaTargetIface ℓ Pt).dom g, rStTy] (.prod ((slotOtccaTargetIface ℓ Pt).cod g) rStTy)}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (envMap : ∀ ⦃u⦄, Var Γ u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (henv : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (envMap v) = true)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ rStTy) (hr : isWireOnly rExpr = true)
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    {c : Comp (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) Γ t} (hnz : noZeroLoop c = true)
    (hReal : SessOK w enc Af Wdf P (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (liftFsCoinComp c)) Q B)
    (Pextra : rStTy.denote → Prop) :
    SubstOK K decT hw0 enc Af Wdf (I₁ := slotOtccaTargetIface ℓ Pt) (fun s {_} e => liftBaseSamp s e) qImpl envMap rExpr
      (fun ρ => P (evalEnvMap envMap ρ) ∧ Pextra (rExpr.eval ρ)) (liftFsSlotComp (castCoinToSlot c))
      (fun ρ vr => Q (evalEnvMap envMap ρ) vr.1 ∧ Pextra vr.2) B := by
  have hT := threadRel_substQueryComp (Af := Af) (Wdf := Wdf) (enc := enc) (qImpl := qImpl) envMap henv rExpr hr c hnz
  have hev : ∀ ρ, evalEnvMap (fun ⦃_⦄ v => (inlOpsE (O₂ := _) (inlOpsE (O₂ := _) (envMap v)) : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Δ _)) ρ = evalEnvMap envMap ρ :=
    fun ρ => by rw [evalEnvMap_inlOpsE, evalEnvMap_inlOpsE]
  have hrEv : ∀ ρ, (inlOpsE (O₂ := _) (inlOpsE (O₂ := _) rExpr) : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Δ rStTy).eval ρ = rExpr.eval ρ :=
    fun ρ => by rw [inlOpsE_eval_eq, inlOpsE_eval_eq]
  refine SubstOK.direct ⟨fun ρ hp hρ => hT.fits ρ hρ (by rw [hev]; exact hReal.fits _ hp.1 (envFitsW_evalEnvMap_of_wire w enc envMap ρ henv hρ)),
    fun ρ hp hρ vr hvr => by
      rw [hT.eval ρ, mem_gsupp_bind_pair_iff, hev, hrEv] at hvr
      exact ⟨hReal.post _ hp.1 (envFitsW_evalEnvMap_of_wire w enc envMap ρ henv hρ) vr.1 hvr.1, hvr.2 ▸ hp.2⟩,
    fun ρ hp hρ => by rw [hT.dyn ρ, hev]; exact hReal.dyn _ hp.1 (envFitsW_evalEnvMap_of_wire w enc envMap ρ henv hρ)⟩

end RealToSlot

end Computational.Proofs.WordRAM.Session.AutoSessRestRouter
