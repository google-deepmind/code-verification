/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8Compile  -- proof-setup: allow-public-import sessBaseIface, sessReSampFn, and withAtomicSmp appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8LiftSOK  -- proof-setup: allow-public-import SessOK appears in SessOK.of_sokd
public import Computational.Proofs.WordRAM.Session.SessLiftSOK  -- proof-setup: allow-public-import SOKD, sessGateHooks, sessDynKit, and sessBigL appear in SessOK.of_sokd
import Computational.Proofs.WordRAM.Session.Fig8AstOps

/-!
# Shared `SessOK.of_sokd` Bridge & `liftReC` / `liftReE` Renaming Algebra (`Session/LiftReC`)

**Not trusted.** Lightweight shared helper module (importing only `Fig8Compile`, `Fig8LiftSOK`, and
`SessLiftSOK`) for `KIT` (`SR-06`/`SR-10`), `C7C` (`Fig8Slice`), and `C8`/`C8B` (`OuterDFSlice`):

* `SessOK.of_sokd`: bridges `SokD.SOKD` at `sessGateHooks` directly to `Fig8LiftSOK.SessOK` on
  `sessDynKit`.
* `liftReC` / `liftReE` (`liftReC_bind`, `liftReC_renameM`, `liftReE_renameM`): lifted re-sampled
  session computation corresponding to `reSampR f (liftSessBaseRed … (fig8ToSessOps …))` and its
  exact commutation with arbitrary variable renamings `ξ`.
* `exprOps_renameM` / `compOps_renameM`: `ExprOps` and `CompOps` preservation across `renameM`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMMacros)
open ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var atomicFig8Ops atomicSessionOps atomicSig
  liftRen)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.LiftReC

open Computational.Proofs.ReductionDsl.CostAlg.CompSites (compSum)
open Computational.Proofs.ReductionDsl.OpQuery (OpQ OpQTbl SampQTbl TEmbed guardQ liftC liftE
  qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv EnvSat OpHooks Sat Shp)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Form1.SokD (SOKD)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC inlOpsC inlOpsE isSamplePt
  noSamp noSamplePt_liftC ptStbl sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (dynX_sess_le_of_sokd sessBigL
  sessGateHooks)

/-- Direct bridge from `SokD.SOKD` at `sessGateHooks` to `Fig8LiftSOK.SessOK` on `sessDynKit`. -/
theorem SessOK.of_sokd {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (M : RAMMacros)
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega)))}
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega))) A)
    (qc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.QueryCode
      (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I))
    (L G Nb K : ℕ)
    (wq : (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I).Tag → ℕ)
    (H : OpHooks (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam))
    (hH : H.Sound (aEnc ℓ Pt))
    (PG : (t : Ty (atomicSig ℓ Pt)) → Shp t → Prop)
    (hq : ∀ g (sh : Shp ((sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I).dom g)) v,
      Sat (aEnc ℓ Pt) _ sh v → PG _ sh → qc.XQ g v + 6 ≤ wq g)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {cm : Comp (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega))) Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (ε : AEnv Γ) (U : Shp t)
    (hD : SOKD w (aEnc ℓ Pt) A (sessGateHooks w L G Nb K H) PG ε cm U)
    (hEnv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → EnvSat (aEnc ℓ Pt) ε ρ)
    (hPost : ∀ ρ y, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Sat (aEnc ℓ Pt) t U y → Q ρ y)
    (hSum : compSum (sessBigL
      (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega)))
      C K_ml Dh encPt encT decT lam L G Nb K wq) cm ≤ B) :
    SessOK w (aEnc ℓ Pt) A (sessDynKit hw64 hw192 M hfin qc).W P cm Q B where
  fits ρ hp hρ := (hD ρ (hEnv ρ hp hρ)).1.1
  post ρ hp hρ y hy := hPost ρ y hp hρ ((hD ρ (hEnv ρ hp hρ)).1.2 y hy)
  dyn ρ hp hρ :=
    (dynX_sess_le_of_sokd hw64 hw192 M hfin qc L G Nb K wq H hH PG hq cm ε U hD ρ
      (hEnv ρ hp hρ)).trans hSum

/-- Lifted session computation corresponding to `(reSampR f (liftSessBaseRed … (fig8ToSessOps …))).c`. -/
@[expose] def liftReC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t) :
    Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) Γ t :=
  reSampC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
    (dropSamplePtC
      (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
        (inlOpsC (inlOpsC c)))
      (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
        (inlOpsC (inlOpsC c))))

/-- Lifted session computation of a single `atomicFig8Ops` expression `e`. -/
@[expose] def liftReE {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t) :
    Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) Γ t :=
  liftReC C K Dh encPt encT decT lam I hw0 (.ret e)

theorem liftReC_bind {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ a)
    (k : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) b) :
    liftReC C K Dh encPt encT decT lam I hw0 (.bind c k) =
      .bind (liftReC C K Dh encPt encT decT lam I hw0 c)
        (liftReC C K Dh encPt encT decT lam I hw0 k) := rfl

theorem exprOps_renameM {S : Sig} {O : Ops S} (P : O.Op → Prop) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t),
      ExprOps P e → ExprOps P (e.renameM ξ)
  | _, _, _, _, .var _, _ | _, _, _, _, .unit, _ | _, _, _, _, .bool _, _
  | _, _, _, _, .nat _, _ | _, _, _, _, .none, _ | _, _, _, _, .nil, _ => trivial
  | _, _, _, ξ, .op _ a, h => ⟨h.1, exprOps_renameM P ξ a h.2⟩
  | _, _, _, ξ, .mulK _ a, h | _, _, _, ξ, .divK _ a, h | _, _, _, ξ, .modK _ a, h
  | _, _, _, ξ, .not a, h | _, _, _, ξ, .fst a, h | _, _, _, ξ, .snd a, h
  | _, _, _, ξ, .inl a, h | _, _, _, ξ, .inr a, h | _, _, _, ξ, .some a, h
  | _, _, _, ξ, .len a, h | _, _, _, ξ, .tconst a, h => exprOps_renameM P ξ a h
  | _, _, _, ξ, .add a b, h | _, _, _, ξ, .sub a b, h | _, _, _, ξ, .lt a b, h
  | _, _, _, ξ, .eqN a b, h | _, _, _, ξ, .and a b, h | _, _, _, ξ, .pair a b, h
  | _, _, _, ξ, .cons a b, h | _, _, _, ξ, .take a b, h | _, _, _, ξ, .appendL _ a b, h
  | _, _, _, ξ, .tget a b, h => ⟨exprOps_renameM P ξ a h.1, exprOps_renameM P ξ b h.2⟩
  | _, _, _, ξ, .findB _ a b, h | _, _, _, ξ, .anyB _ a b, h | _, _, _, ξ, .mapB _ a b, h
  | _, _, _, ξ, .letE a b, h =>
      ⟨exprOps_renameM P ξ a h.1, exprOps_renameM P (liftRen ξ) b h.2⟩
  | _, _, _, ξ, .ite a b c, h | _, _, _, ξ, .tset a b c, h =>
      ⟨exprOps_renameM P ξ a h.1, exprOps_renameM P ξ b h.2.1,
       exprOps_renameM P ξ c h.2.2⟩
  | _, _, _, ξ, .caseOpt a b c, h =>
      ⟨exprOps_renameM P ξ a h.1, exprOps_renameM P ξ b h.2.1,
       exprOps_renameM P (liftRen ξ) c h.2.2⟩
  | _, _, _, ξ, .caseSum a b c, h =>
      ⟨exprOps_renameM P ξ a h.1, exprOps_renameM P (liftRen ξ) b h.2.1,
       exprOps_renameM P (liftRen ξ) c h.2.2⟩
  | _, _, _, ξ, .foldrB _ a b c, h =>
      ⟨exprOps_renameM P ξ a h.1, exprOps_renameM P ξ b h.2.1,
       exprOps_renameM P (liftRen (liftRen ξ)) c h.2.2⟩

theorem compOps_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (P : O.Op → Prop) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      CompOps P c → CompOps P (c.renameM ξ)
  | _, _, _, ξ, .ret e, h | _, _, _, ξ, .sample _ e, h | _, _, _, ξ, .query _ e, h =>
      exprOps_renameM P ξ e h
  | _, _, _, ξ, .bind c k, h =>
      ⟨compOps_renameM P ξ c h.1, compOps_renameM P (liftRen ξ) k h.2⟩
  | _, _, _, ξ, .ite b c d, h =>
      ⟨exprOps_renameM P ξ b h.1, compOps_renameM P ξ c h.2.1,
       compOps_renameM P ξ d h.2.2⟩
  | _, _, _, ξ, .caseOpt e n s, h =>
      ⟨exprOps_renameM P ξ e h.1, compOps_renameM P ξ n h.2.1,
       compOps_renameM P (liftRen ξ) s h.2.2⟩
  | _, _, _, ξ, .caseSum e l r, h =>
      ⟨exprOps_renameM P ξ e h.1, compOps_renameM P (liftRen ξ) l h.2.1,
       compOps_renameM P (liftRen ξ) r h.2.2⟩
  | _, _, _, ξ, .iter _ e body, h | _, _, _, ξ, .findM _ e body, h
  | _, _, _, ξ, .anyM _ e body, h | _, _, _, ξ, .mapM _ e body, h =>
      ⟨exprOps_renameM P ξ e h.1, compOps_renameM P (liftRen ξ) body h.2⟩
  | _, _, _, ξ, .consumeFirstM _ l p mk, h =>
      ⟨exprOps_renameM P ξ l h.1, compOps_renameM P (liftRen ξ) p h.2.1,
       exprOps_renameM P (liftRen ξ) mk h.2.2⟩
  | _, _, _, ξ, .foldM _ l z f, h =>
      ⟨exprOps_renameM P ξ l h.1, exprOps_renameM P ξ z h.2.1,
       compOps_renameM P (liftRen (liftRen ξ)) f h.2.2⟩

private theorem dropSamplePtC_renameM {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true)
      (h' : noSamp isSamplePt (c.renameM ξ) = true),
      dropSamplePtC (c.renameM ξ) h' = (dropSamplePtC c h).renameM ξ
  | _, _, _, _, .ret _, _, _ | _, _, _, _, .query _ _, _, _ => rfl
  | _, _, _, _, .sample s _, h, _ => by
      rcases s with _ | _ | (_ | _ | _ | _)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact nomatch h
  | _, _, _, ξ, .bind c k, h, h' =>
      congrArg₂ Comp.bind
        (dropSamplePtC_renameM ξ c _ _) (dropSamplePtC_renameM (liftRen ξ) k _ _)
  | _, _, _, ξ, .ite b c d, h, h' =>
      congrArg₂ (Comp.ite (b.renameM ξ))
        (dropSamplePtC_renameM ξ c _ _) (dropSamplePtC_renameM ξ d _ _)
  | _, _, _, ξ, .caseOpt e n s, h, h' =>
      congrArg₂ (Comp.caseOpt (e.renameM ξ))
        (dropSamplePtC_renameM ξ n _ _) (dropSamplePtC_renameM (liftRen ξ) s _ _)
  | _, _, _, ξ, .caseSum e l r, h, h' =>
      congrArg₂ (Comp.caseSum (e.renameM ξ))
        (dropSamplePtC_renameM (liftRen ξ) l _ _) (dropSamplePtC_renameM (liftRen ξ) r _ _)
  | _, _, _, ξ, .iter n e body, h, h' =>
      congrArg (Comp.iter n (e.renameM ξ)) (dropSamplePtC_renameM (liftRen ξ) body _ _)
  | _, _, _, ξ, .findM K l p, h, h' =>
      congrArg (Comp.findM K (l.renameM ξ)) (dropSamplePtC_renameM (liftRen ξ) p _ _)
  | _, _, _, ξ, .anyM K l p, h, h' =>
      congrArg (Comp.anyM K (l.renameM ξ)) (dropSamplePtC_renameM (liftRen ξ) p _ _)
  | _, _, _, ξ, .mapM K l f, h, h' =>
      congrArg (Comp.mapM K (l.renameM ξ)) (dropSamplePtC_renameM (liftRen ξ) f _ _)
  | _, _, _, ξ, .consumeFirstM K l p mk, h, h' =>
      congrArg (fun p' => Comp.consumeFirstM K (l.renameM ξ) p' (mk.renameM (liftRen ξ)))
        (dropSamplePtC_renameM (liftRen ξ) p _ _)
  | _, _, _, ξ, .foldM K l z f, h, h' =>
      congrArg (Comp.foldM K (l.renameM ξ) (z.renameM ξ))
        (dropSamplePtC_renameM (liftRen (liftRen ξ)) f _ _)

private theorem reSampC_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      reSampC f (c.renameM ξ) = (reSampC f c).renameM ξ
  | _, _, _, _, .ret _ | _, _, _, _, .query _ _ | _, _, _, _, .sample _ _ => rfl
  | _, _, _, ξ, .bind c k =>
      congrArg₂ Comp.bind (reSampC_renameM f ξ c) (reSampC_renameM f (liftRen ξ) k)
  | _, _, _, ξ, .ite b c d =>
      congrArg₂ (Comp.ite (b.renameM ξ)) (reSampC_renameM f ξ c) (reSampC_renameM f ξ d)
  | _, _, _, ξ, .caseOpt e n s =>
      congrArg₂ (Comp.caseOpt (e.renameM ξ))
        (reSampC_renameM f ξ n) (reSampC_renameM f (liftRen ξ) s)
  | _, _, _, ξ, .caseSum e l r =>
      congrArg₂ (Comp.caseSum (e.renameM ξ))
        (reSampC_renameM f (liftRen ξ) l) (reSampC_renameM f (liftRen ξ) r)
  | _, _, _, ξ, .iter n e body =>
      congrArg (Comp.iter n (e.renameM ξ)) (reSampC_renameM f (liftRen ξ) body)
  | _, _, _, ξ, .findM K l p =>
      congrArg (Comp.findM K (l.renameM ξ)) (reSampC_renameM f (liftRen ξ) p)
  | _, _, _, ξ, .anyM K l p =>
      congrArg (Comp.anyM K (l.renameM ξ)) (reSampC_renameM f (liftRen ξ) p)
  | _, _, _, ξ, .mapM K l g =>
      congrArg (Comp.mapM K (l.renameM ξ)) (reSampC_renameM f (liftRen ξ) g)
  | _, _, _, ξ, .consumeFirstM K l p mk =>
      congrArg (fun p' => Comp.consumeFirstM K (l.renameM ξ) p' (mk.renameM (liftRen ξ)))
        (reSampC_renameM f (liftRen ξ) p)
  | _, _, _, ξ, .foldM K l z g =>
      congrArg (Comp.foldM K (l.renameM ξ) (z.renameM ξ))
        (reSampC_renameM f (liftRen (liftRen ξ)) g)

private theorem inlOpsE_renameM {S : Sig} {O₁ O₂ : Ops S} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O₁ Γ t),
      inlOpsE (O₂ := O₂) (e.renameM ξ) = (inlOpsE (O₂ := O₂) e).renameM ξ
  | _, _, _, _, .var _ | _, _, _, _, .unit | _, _, _, _, .bool _
  | _, _, _, _, .nat _ | _, _, _, _, .none | _, _, _, _, .nil => rfl
  | _, _, _, ξ, .op o a =>
      congrArg (Expr.op (O := Ops.sum O₁ O₂) (Sum.inl o)) (inlOpsE_renameM ξ a)
  | _, _, _, ξ, .mulK k a => congrArg (Expr.mulK k) (inlOpsE_renameM ξ a)
  | _, _, _, ξ, .divK k a => congrArg (Expr.divK k) (inlOpsE_renameM ξ a)
  | _, _, _, ξ, .modK k a => congrArg (Expr.modK k) (inlOpsE_renameM ξ a)
  | _, _, _, ξ, .not a => congrArg Expr.not (inlOpsE_renameM ξ a)
  | _, _, _, ξ, .fst a => congrArg Expr.fst (inlOpsE_renameM ξ a)
  | _, _, _, ξ, .snd a => congrArg Expr.snd (inlOpsE_renameM ξ a)
  | _, _, _, ξ, .inl a => congrArg Expr.inl (inlOpsE_renameM ξ a)
  | _, _, _, ξ, .inr a => congrArg Expr.inr (inlOpsE_renameM ξ a)
  | _, _, _, ξ, .some a => congrArg Expr.some (inlOpsE_renameM ξ a)
  | _, _, _, ξ, .len a => congrArg Expr.len (inlOpsE_renameM ξ a)
  | _, _, _, ξ, .tconst a => congrArg Expr.tconst (inlOpsE_renameM ξ a)
  | _, _, _, ξ, .add a b => congrArg₂ Expr.add (inlOpsE_renameM ξ a) (inlOpsE_renameM ξ b)
  | _, _, _, ξ, .sub a b => congrArg₂ Expr.sub (inlOpsE_renameM ξ a) (inlOpsE_renameM ξ b)
  | _, _, _, ξ, .lt a b => congrArg₂ Expr.lt (inlOpsE_renameM ξ a) (inlOpsE_renameM ξ b)
  | _, _, _, ξ, .eqN a b => congrArg₂ Expr.eqN (inlOpsE_renameM ξ a) (inlOpsE_renameM ξ b)
  | _, _, _, ξ, .and a b => congrArg₂ Expr.and (inlOpsE_renameM ξ a) (inlOpsE_renameM ξ b)
  | _, _, _, ξ, .pair a b => congrArg₂ Expr.pair (inlOpsE_renameM ξ a) (inlOpsE_renameM ξ b)
  | _, _, _, ξ, .cons a b => congrArg₂ Expr.cons (inlOpsE_renameM ξ a) (inlOpsE_renameM ξ b)
  | _, _, _, ξ, .take a b => congrArg₂ Expr.take (inlOpsE_renameM ξ a) (inlOpsE_renameM ξ b)
  | _, _, _, ξ, .appendL K a b =>
      congrArg₂ (Expr.appendL K) (inlOpsE_renameM ξ a) (inlOpsE_renameM ξ b)
  | _, _, _, ξ, .tget a b => congrArg₂ Expr.tget (inlOpsE_renameM ξ a) (inlOpsE_renameM ξ b)
  | _, _, _, ξ, .findB K a b =>
      congrArg₂ (Expr.findB K) (inlOpsE_renameM ξ a) (inlOpsE_renameM (liftRen ξ) b)
  | _, _, _, ξ, .anyB K a b =>
      congrArg₂ (Expr.anyB K) (inlOpsE_renameM ξ a) (inlOpsE_renameM (liftRen ξ) b)
  | _, _, _, ξ, .mapB K a b =>
      congrArg₂ (Expr.mapB K) (inlOpsE_renameM ξ a) (inlOpsE_renameM (liftRen ξ) b)
  | _, _, _, ξ, .letE a b =>
      congrArg₂ Expr.letE (inlOpsE_renameM ξ a) (inlOpsE_renameM (liftRen ξ) b)
  | _, _, _, ξ, .ite a b c =>
      congrArg₂ (Expr.ite _) (inlOpsE_renameM ξ b) (inlOpsE_renameM ξ c) |>.trans
        (by rw [inlOpsE_renameM ξ a]; rfl)
  | _, _, _, ξ, .tset a b c =>
      congrArg₂ (Expr.tset _) (inlOpsE_renameM ξ b) (inlOpsE_renameM ξ c) |>.trans
        (by rw [inlOpsE_renameM ξ a]; rfl)
  | _, _, _, ξ, .caseOpt a b c =>
      congrArg₂ (Expr.caseOpt _) (inlOpsE_renameM ξ b) (inlOpsE_renameM (liftRen ξ) c) |>.trans
        (by rw [inlOpsE_renameM ξ a]; rfl)
  | _, _, _, ξ, .caseSum a b c =>
      congrArg₂ (Expr.caseSum _) (inlOpsE_renameM (liftRen ξ) b)
        (inlOpsE_renameM (liftRen ξ) c) |>.trans (by rw [inlOpsE_renameM ξ a]; rfl)
  | _, _, _, ξ, .foldrB K a b c =>
      congrArg₂ (Expr.foldrB K _) (inlOpsE_renameM ξ b)
        (inlOpsE_renameM (liftRen (liftRen ξ)) c) |>.trans (by rw [inlOpsE_renameM ξ a]; rfl)

private theorem inlOpsC_renameM {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O₁ I Γ t),
      inlOpsC (O₂ := O₂) (c.renameM ξ) = (inlOpsC (O₂ := O₂) c).renameM ξ
  | _, _, _, ξ, .ret e => congrArg Comp.ret (inlOpsE_renameM ξ e)
  | _, _, _, ξ, .sample s e => congrArg (Comp.sample s) (inlOpsE_renameM ξ e)
  | _, _, _, ξ, .query g e => congrArg (Comp.query g) (inlOpsE_renameM ξ e)
  | _, _, _, ξ, .bind c k =>
      congrArg₂ Comp.bind (inlOpsC_renameM ξ c) (inlOpsC_renameM (liftRen ξ) k)
  | _, _, _, ξ, .ite b c d =>
      congrArg₂ (Comp.ite _) (inlOpsC_renameM ξ c) (inlOpsC_renameM ξ d) |>.trans
        (by rw [inlOpsE_renameM ξ b]; rfl)
  | _, _, _, ξ, .caseOpt e n s =>
      congrArg₂ (Comp.caseOpt _) (inlOpsC_renameM ξ n) (inlOpsC_renameM (liftRen ξ) s) |>.trans
        (by rw [inlOpsE_renameM ξ e]; rfl)
  | _, _, _, ξ, .caseSum e l r =>
      congrArg₂ (Comp.caseSum _) (inlOpsC_renameM (liftRen ξ) l)
        (inlOpsC_renameM (liftRen ξ) r) |>.trans (by rw [inlOpsE_renameM ξ e]; rfl)
  | _, _, _, ξ, .iter n e body =>
      congrArg (Comp.iter n _) (inlOpsC_renameM (liftRen ξ) body) |>.trans
        (by rw [inlOpsE_renameM ξ e]; rfl)
  | _, _, _, ξ, .findM K l p =>
      congrArg (Comp.findM K _) (inlOpsC_renameM (liftRen ξ) p) |>.trans
        (by rw [inlOpsE_renameM ξ l]; rfl)
  | _, _, _, ξ, .anyM K l p =>
      congrArg (Comp.anyM K _) (inlOpsC_renameM (liftRen ξ) p) |>.trans
        (by rw [inlOpsE_renameM ξ l]; rfl)
  | _, _, _, ξ, .mapM K l f =>
      congrArg (Comp.mapM K _) (inlOpsC_renameM (liftRen ξ) f) |>.trans
        (by rw [inlOpsE_renameM ξ l]; rfl)
  | _, _, _, ξ, .consumeFirstM K l p mk => by
      dsimp only [Comp.renameM, inlOpsC]
      rw [inlOpsE_renameM ξ l, inlOpsC_renameM (liftRen ξ) p, inlOpsE_renameM (liftRen ξ) mk]
  | _, _, _, ξ, .foldM K l z f => by
      dsimp only [Comp.renameM, inlOpsC]
      rw [inlOpsE_renameM ξ l, inlOpsE_renameM ξ z, inlOpsC_renameM (liftRen (liftRen ξ)) f]

private theorem liftRen_comp {S : Sig} {Γ Δ Ε : List (Ty S)} {a : Ty S}
    (ξ₁ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ξ₂ : ∀ ⦃u⦄, Var Δ u → Var Ε u) :
    (fun ⦃u⦄ (v : Var (a :: Γ) u) => liftRen ξ₂ (liftRen ξ₁ v)) =
      liftRen (fun ⦃_⦄ v => ξ₂ (ξ₁ v)) := by
  funext u v
  cases v <;> rfl

private theorem expr_renameM_comp {S : Sig} {O : Ops S} :
    ∀ {Γ Δ Ε : List (Ty S)} {t : Ty S}
      (ξ₁ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ξ₂ : ∀ ⦃u⦄, Var Δ u → Var Ε u) (e : Expr O Γ t),
      (e.renameM ξ₁).renameM ξ₂ = e.renameM (fun ⦃_⦄ v => ξ₂ (ξ₁ v))
  | _, _, _, _, _, _, .var _ | _, _, _, _, _, _, .unit | _, _, _, _, _, _, .bool _
  | _, _, _, _, _, _, .nat _ | _, _, _, _, _, _, .none | _, _, _, _, _, _, .nil => rfl
  | _, _, _, _, ξ₁, ξ₂, .op o a => congrArg (Expr.op o) (expr_renameM_comp ξ₁ ξ₂ a)
  | _, _, _, _, ξ₁, ξ₂, .mulK k a => congrArg (Expr.mulK k) (expr_renameM_comp ξ₁ ξ₂ a)
  | _, _, _, _, ξ₁, ξ₂, .divK k a => congrArg (Expr.divK k) (expr_renameM_comp ξ₁ ξ₂ a)
  | _, _, _, _, ξ₁, ξ₂, .modK k a => congrArg (Expr.modK k) (expr_renameM_comp ξ₁ ξ₂ a)
  | _, _, _, _, ξ₁, ξ₂, .not a => congrArg Expr.not (expr_renameM_comp ξ₁ ξ₂ a)
  | _, _, _, _, ξ₁, ξ₂, .fst a => congrArg Expr.fst (expr_renameM_comp ξ₁ ξ₂ a)
  | _, _, _, _, ξ₁, ξ₂, .snd a => congrArg Expr.snd (expr_renameM_comp ξ₁ ξ₂ a)
  | _, _, _, _, ξ₁, ξ₂, .inl a => congrArg Expr.inl (expr_renameM_comp ξ₁ ξ₂ a)
  | _, _, _, _, ξ₁, ξ₂, .inr a => congrArg Expr.inr (expr_renameM_comp ξ₁ ξ₂ a)
  | _, _, _, _, ξ₁, ξ₂, .some a => congrArg Expr.some (expr_renameM_comp ξ₁ ξ₂ a)
  | _, _, _, _, ξ₁, ξ₂, .len a => congrArg Expr.len (expr_renameM_comp ξ₁ ξ₂ a)
  | _, _, _, _, ξ₁, ξ₂, .tconst a => congrArg Expr.tconst (expr_renameM_comp ξ₁ ξ₂ a)
  | _, _, _, _, ξ₁, ξ₂, .add a b =>
      congrArg₂ Expr.add (expr_renameM_comp ξ₁ ξ₂ a) (expr_renameM_comp ξ₁ ξ₂ b)
  | _, _, _, _, ξ₁, ξ₂, .sub a b =>
      congrArg₂ Expr.sub (expr_renameM_comp ξ₁ ξ₂ a) (expr_renameM_comp ξ₁ ξ₂ b)
  | _, _, _, _, ξ₁, ξ₂, .lt a b =>
      congrArg₂ Expr.lt (expr_renameM_comp ξ₁ ξ₂ a) (expr_renameM_comp ξ₁ ξ₂ b)
  | _, _, _, _, ξ₁, ξ₂, .eqN a b =>
      congrArg₂ Expr.eqN (expr_renameM_comp ξ₁ ξ₂ a) (expr_renameM_comp ξ₁ ξ₂ b)
  | _, _, _, _, ξ₁, ξ₂, .and a b =>
      congrArg₂ Expr.and (expr_renameM_comp ξ₁ ξ₂ a) (expr_renameM_comp ξ₁ ξ₂ b)
  | _, _, _, _, ξ₁, ξ₂, .pair a b =>
      congrArg₂ Expr.pair (expr_renameM_comp ξ₁ ξ₂ a) (expr_renameM_comp ξ₁ ξ₂ b)
  | _, _, _, _, ξ₁, ξ₂, .cons a b =>
      congrArg₂ Expr.cons (expr_renameM_comp ξ₁ ξ₂ a) (expr_renameM_comp ξ₁ ξ₂ b)
  | _, _, _, _, ξ₁, ξ₂, .take a b =>
      congrArg₂ Expr.take (expr_renameM_comp ξ₁ ξ₂ a) (expr_renameM_comp ξ₁ ξ₂ b)
  | _, _, _, _, ξ₁, ξ₂, .appendL K a b =>
      congrArg₂ (Expr.appendL K) (expr_renameM_comp ξ₁ ξ₂ a) (expr_renameM_comp ξ₁ ξ₂ b)
  | _, _, _, _, ξ₁, ξ₂, .tget a b =>
      congrArg₂ Expr.tget (expr_renameM_comp ξ₁ ξ₂ a) (expr_renameM_comp ξ₁ ξ₂ b)
  | _, _, _, _, ξ₁, ξ₂, .findB K a b => by
      dsimp only [Expr.renameM]
      rw [expr_renameM_comp ξ₁ ξ₂ a, expr_renameM_comp (liftRen ξ₁) (liftRen ξ₂) b, liftRen_comp]
  | _, _, _, _, ξ₁, ξ₂, .anyB K a b => by
      dsimp only [Expr.renameM]
      rw [expr_renameM_comp ξ₁ ξ₂ a, expr_renameM_comp (liftRen ξ₁) (liftRen ξ₂) b, liftRen_comp]
  | _, _, _, _, ξ₁, ξ₂, .mapB K a b => by
      dsimp only [Expr.renameM]
      rw [expr_renameM_comp ξ₁ ξ₂ a, expr_renameM_comp (liftRen ξ₁) (liftRen ξ₂) b, liftRen_comp]
  | _, _, _, _, ξ₁, ξ₂, .letE a b => by
      dsimp only [Expr.renameM]
      rw [expr_renameM_comp ξ₁ ξ₂ a, expr_renameM_comp (liftRen ξ₁) (liftRen ξ₂) b, liftRen_comp]
  | _, _, _, _, ξ₁, ξ₂, .ite a b c => by
      dsimp only [Expr.renameM]
      rw [expr_renameM_comp ξ₁ ξ₂ a, expr_renameM_comp ξ₁ ξ₂ b, expr_renameM_comp ξ₁ ξ₂ c]
  | _, _, _, _, ξ₁, ξ₂, .tset a b c => by
      dsimp only [Expr.renameM]
      rw [expr_renameM_comp ξ₁ ξ₂ a, expr_renameM_comp ξ₁ ξ₂ b, expr_renameM_comp ξ₁ ξ₂ c]
  | _, _, _, _, ξ₁, ξ₂, .caseOpt a b c => by
      dsimp only [Expr.renameM]
      rw [expr_renameM_comp ξ₁ ξ₂ a, expr_renameM_comp ξ₁ ξ₂ b,
        expr_renameM_comp (liftRen ξ₁) (liftRen ξ₂) c, liftRen_comp]
  | _, _, _, _, ξ₁, ξ₂, .caseSum a b c => by
      dsimp only [Expr.renameM]
      rw [expr_renameM_comp ξ₁ ξ₂ a, expr_renameM_comp (liftRen ξ₁) (liftRen ξ₂) b,
        expr_renameM_comp (liftRen ξ₁) (liftRen ξ₂) c, liftRen_comp, liftRen_comp]
  | _, _, _, _, ξ₁, ξ₂, .foldrB K a b c => by
      dsimp only [Expr.renameM]
      rw [expr_renameM_comp ξ₁ ξ₂ a, expr_renameM_comp ξ₁ ξ₂ b,
        expr_renameM_comp (liftRen (liftRen ξ₁)) (liftRen (liftRen ξ₂)) c,
        liftRen_comp, liftRen_comp]

private theorem comp_renameM_comp {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ Δ Ε : List (Ty S)} {t : Ty S}
      (ξ₁ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ξ₂ : ∀ ⦃u⦄, Var Δ u → Var Ε u) (c : Comp O I Γ t),
      (c.renameM ξ₁).renameM ξ₂ = c.renameM (fun ⦃_⦄ v => ξ₂ (ξ₁ v))
  | _, _, _, _, ξ₁, ξ₂, .ret e => congrArg Comp.ret (expr_renameM_comp ξ₁ ξ₂ e)
  | _, _, _, _, ξ₁, ξ₂, .sample s e => congrArg (Comp.sample s) (expr_renameM_comp ξ₁ ξ₂ e)
  | _, _, _, _, ξ₁, ξ₂, .query g e => congrArg (Comp.query g) (expr_renameM_comp ξ₁ ξ₂ e)
  | _, _, _, _, ξ₁, ξ₂, .bind c k => by
      dsimp only [Comp.renameM]
      rw [comp_renameM_comp ξ₁ ξ₂ c, comp_renameM_comp (liftRen ξ₁) (liftRen ξ₂) k, liftRen_comp]
  | _, _, _, _, ξ₁, ξ₂, .ite b c d => by
      dsimp only [Comp.renameM]
      rw [expr_renameM_comp ξ₁ ξ₂ b, comp_renameM_comp ξ₁ ξ₂ c, comp_renameM_comp ξ₁ ξ₂ d]
  | _, _, _, _, ξ₁, ξ₂, .caseOpt e n s => by
      dsimp only [Comp.renameM]
      rw [expr_renameM_comp ξ₁ ξ₂ e, comp_renameM_comp ξ₁ ξ₂ n,
        comp_renameM_comp (liftRen ξ₁) (liftRen ξ₂) s, liftRen_comp]
  | _, _, _, _, ξ₁, ξ₂, .caseSum e l r => by
      dsimp only [Comp.renameM]
      rw [expr_renameM_comp ξ₁ ξ₂ e, comp_renameM_comp (liftRen ξ₁) (liftRen ξ₂) l,
        comp_renameM_comp (liftRen ξ₁) (liftRen ξ₂) r, liftRen_comp, liftRen_comp]
  | _, _, _, _, ξ₁, ξ₂, .iter n e body => by
      dsimp only [Comp.renameM]
      rw [expr_renameM_comp ξ₁ ξ₂ e, comp_renameM_comp (liftRen ξ₁) (liftRen ξ₂) body,
        liftRen_comp]
  | _, _, _, _, ξ₁, ξ₂, .findM K l p => by
      dsimp only [Comp.renameM]
      rw [expr_renameM_comp ξ₁ ξ₂ l, comp_renameM_comp (liftRen ξ₁) (liftRen ξ₂) p, liftRen_comp]
  | _, _, _, _, ξ₁, ξ₂, .anyM K l p => by
      dsimp only [Comp.renameM]
      rw [expr_renameM_comp ξ₁ ξ₂ l, comp_renameM_comp (liftRen ξ₁) (liftRen ξ₂) p, liftRen_comp]
  | _, _, _, _, ξ₁, ξ₂, .mapM K l f => by
      dsimp only [Comp.renameM]
      rw [expr_renameM_comp ξ₁ ξ₂ l, comp_renameM_comp (liftRen ξ₁) (liftRen ξ₂) f, liftRen_comp]
  | _, _, _, _, ξ₁, ξ₂, .consumeFirstM K l p mk => by
      dsimp only [Comp.renameM]
      rw [expr_renameM_comp ξ₁ ξ₂ l, comp_renameM_comp (liftRen ξ₁) (liftRen ξ₂) p,
        expr_renameM_comp (liftRen ξ₁) (liftRen ξ₂) mk, liftRen_comp]
  | _, _, _, _, ξ₁, ξ₂, .foldM K l z f => by
      dsimp only [Comp.renameM]
      rw [expr_renameM_comp ξ₁ ξ₂ l, expr_renameM_comp ξ₁ ξ₂ z,
        comp_renameM_comp (liftRen (liftRen ξ₁)) (liftRen (liftRen ξ₂)) f,
        liftRen_comp, liftRen_comp]

private theorem qFree_renameM {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t),
      qFree tbl (e.renameM ξ) = qFree tbl e
  | _, _, _, _, .var _ | _, _, _, _, .unit | _, _, _, _, .bool _
  | _, _, _, _, .nat _ | _, _, _, _, .none | _, _, _, _, .nil => rfl
  | _, _, _, ξ, .op o a => congrArg (!(tbl o).isSome && ·) (qFree_renameM tbl ξ a)
  | _, _, _, ξ, .mulK _ a | _, _, _, ξ, .divK _ a | _, _, _, ξ, .modK _ a
  | _, _, _, ξ, .not a | _, _, _, ξ, .fst a | _, _, _, ξ, .snd a
  | _, _, _, ξ, .inl a | _, _, _, ξ, .inr a | _, _, _, ξ, .some a
  | _, _, _, ξ, .len a | _, _, _, ξ, .tconst a => qFree_renameM tbl ξ a
  | _, _, _, ξ, .add a b | _, _, _, ξ, .sub a b | _, _, _, ξ, .lt a b
  | _, _, _, ξ, .eqN a b | _, _, _, ξ, .and a b | _, _, _, ξ, .pair a b
  | _, _, _, ξ, .cons a b | _, _, _, ξ, .take a b | _, _, _, ξ, .appendL _ a b
  | _, _, _, ξ, .tget a b => by
      dsimp only [Expr.renameM, qFree]; rw [qFree_renameM tbl ξ a, qFree_renameM tbl ξ b]
  | _, _, _, ξ, .findB _ a b | _, _, _, ξ, .anyB _ a b | _, _, _, ξ, .mapB _ a b
  | _, _, _, ξ, .letE a b => by
      dsimp only [Expr.renameM, qFree]
      rw [qFree_renameM tbl ξ a, qFree_renameM tbl (liftRen ξ) b]
  | _, _, _, ξ, .ite a b c | _, _, _, ξ, .tset a b c => by
      dsimp only [Expr.renameM, qFree]
      rw [qFree_renameM tbl ξ a, qFree_renameM tbl ξ b, qFree_renameM tbl ξ c]
  | _, _, _, ξ, .caseOpt a b c => by
      dsimp only [Expr.renameM, qFree]
      rw [qFree_renameM tbl ξ a, qFree_renameM tbl ξ b, qFree_renameM tbl (liftRen ξ) c]
  | _, _, _, ξ, .caseSum a b c => by
      dsimp only [Expr.renameM, qFree]
      rw [qFree_renameM tbl ξ a, qFree_renameM tbl (liftRen ξ) b, qFree_renameM tbl (liftRen ξ) c]
  | _, _, _, ξ, .foldrB _ a b c => by
      dsimp only [Expr.renameM, qFree]
      rw [qFree_renameM tbl ξ a, qFree_renameM tbl ξ b,
        qFree_renameM tbl (liftRen (liftRen ξ)) c]

private theorem guardQ_renameM {S : Sig} {O : Ops S} {ι' ι₀ : Type} {T' : OracleSpec ι'}
    {T₀ : OracleSpec ι₀} {I' : Iface S T₀} (tbl : OpQTbl O T')
    {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (e : Expr O Γ t) (c₁ : Comp O I' Δ t) (c₂ : Comp O I' Γ t)
    (hc : c₁ = c₂.renameM ξ) :
    guardQ tbl (e.renameM ξ) c₁ = (guardQ tbl e c₂).renameM ξ := by
  dsimp only [guardQ]
  rw [qFree_renameM tbl ξ e, hc]
  split_ifs <;> rfl

private theorem postE_renameM_liftRen2 {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {o : O.Op} (io : OpQ O T' o) {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    (io.postE Γ).renameM (liftRen (liftRen ξ)) = io.postE Δ := by
  dsimp only [OpQ.postE]
  rw [expr_renameM_comp]
  congr 1
  funext u v
  rcases v with _ | (_ | v)
  · rfl
  · rfl
  · exact nomatch v

@[simp] private theorem liftRen_zero {S : Sig} {Γ Δ : List (Ty S)} {a : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    liftRen ξ (Var.zero (t := a)) = Var.zero := rfl

@[simp] private theorem liftRen_succ {S : Sig} {Γ Δ : List (Ty S)} {a b : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (v : Var Γ b) :
    liftRen ξ (Var.succ (u := a) v) = Var.succ (ξ v) := rfl

private theorem wk1_renameM_liftRen {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} {a t : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t) :
    (Comp.wk1 (a := a) c).renameM (liftRen ξ) = Comp.wk1 (a := a) (c.renameM ξ) := by
  dsimp only [Comp.wk1]
  rw [comp_renameM_comp, comp_renameM_comp]
  rfl

private theorem wk2_renameM_liftRen2 {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} {a b t : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t) :
    (Comp.wk2 (a := a) (b := b) c).renameM (liftRen (liftRen ξ)) =
      Comp.wk2 (a := a) (b := b) (c.renameM ξ) := by
  dsimp only [Comp.wk2, Comp.wk1]
  rw [comp_renameM_comp, comp_renameM_comp]
  rfl

private theorem liftRen_succ_comm {S : Sig} {Γ Δ : List (Ty S)} {a b : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    (fun ⦃u⦄ (v : Var (a :: Γ) u) =>
      liftRen (liftRen ξ) (liftRen (fun ⦃_⦄ (w : Var Γ _) => Var.succ (u := b) w) v)) =
    (fun ⦃u⦄ (v : Var (a :: Γ) u) =>
      liftRen (fun ⦃_⦄ (w : Var Δ _) => Var.succ (u := b) w) (liftRen ξ v)) := by
  funext u v
  cases v <;> rfl

private theorem liftE_renameM_local {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t),
      liftE I E tbl stbl (e.renameM ξ) = (liftE I E tbl stbl e).renameM ξ
  | _, _, _, _, .var _ | _, _, _, _, .unit | _, _, _, _, .bool _
  | _, _, _, _, .nat _ | _, _, _, _, .none | _, _, _, _, .nil => rfl
  | _, _, _, ξ, .op o a => by
      dsimp only [Expr.renameM, liftE]
      split_ifs with h
      · dsimp only [Comp.renameM, Expr.renameM]
        rw [liftE_renameM_local I E tbl stbl ξ a]
        exact congrArg (Comp.bind _)
          (congrArg₂ Comp.bind rfl
            (congrArg Comp.ret (postE_renameM_liftRen2 ((tbl o).get h) ξ).symm))
      · refine guardQ_renameM tbl ξ (.op o a) _ _ ?_
        simp only [Comp.renameM, Expr.renameM, liftRen_zero]
        rw [liftE_renameM_local I E tbl stbl ξ a]
  | _, _, _, ξ, .mulK k a =>
      guardQ_renameM tbl ξ (.mulK k a) _ _ (by
        simp only [Comp.renameM, Expr.renameM, liftRen_zero]
        rw [liftE_renameM_local I E tbl stbl ξ a])
  | _, _, _, ξ, .divK k a =>
      guardQ_renameM tbl ξ (.divK k a) _ _ (by
        simp only [Comp.renameM, Expr.renameM, liftRen_zero]
        rw [liftE_renameM_local I E tbl stbl ξ a])
  | _, _, _, ξ, .modK k a =>
      guardQ_renameM tbl ξ (.modK k a) _ _ (by
        simp only [Comp.renameM, Expr.renameM, liftRen_zero]
        rw [liftE_renameM_local I E tbl stbl ξ a])
  | _, _, _, ξ, .not a =>
      guardQ_renameM tbl ξ (.not a) _ _ (by
        simp only [Comp.renameM, Expr.renameM, liftRen_zero]
        rw [liftE_renameM_local I E tbl stbl ξ a])
  | _, _, _, ξ, .fst a =>
      guardQ_renameM tbl ξ (.fst a) _ _ (by
        simp only [Comp.renameM, Expr.renameM, liftRen_zero]
        rw [liftE_renameM_local I E tbl stbl ξ a])
  | _, _, _, ξ, .snd a =>
      guardQ_renameM tbl ξ (.snd a) _ _ (by
        simp only [Comp.renameM, Expr.renameM, liftRen_zero]
        rw [liftE_renameM_local I E tbl stbl ξ a])
  | _, _, _, ξ, .inl (u := u) a =>
      guardQ_renameM tbl ξ (Expr.inl (u := u) a) _ _ (by
        simp only [Comp.renameM, Expr.renameM, liftRen_zero]
        rw [liftE_renameM_local I E tbl stbl ξ a])
  | _, _, _, ξ, .inr (t := t) a =>
      guardQ_renameM tbl ξ (Expr.inr (t := t) a) _ _ (by
        simp only [Comp.renameM, Expr.renameM, liftRen_zero]
        rw [liftE_renameM_local I E tbl stbl ξ a])
  | _, _, _, ξ, .some a =>
      guardQ_renameM tbl ξ (.some a) _ _ (by
        simp only [Comp.renameM, Expr.renameM, liftRen_zero]
        rw [liftE_renameM_local I E tbl stbl ξ a])
  | _, _, _, ξ, .len a =>
      guardQ_renameM tbl ξ (.len a) _ _ (by
        simp only [Comp.renameM, Expr.renameM, liftRen_zero]
        rw [liftE_renameM_local I E tbl stbl ξ a])
  | _, _, _, ξ, .tconst a =>
      guardQ_renameM tbl ξ (.tconst a) _ _ (by
        simp only [Comp.renameM, Expr.renameM, liftRen_zero]
        rw [liftE_renameM_local I E tbl stbl ξ a])
  | _, _, _, ξ, .add a b =>
      guardQ_renameM tbl ξ (.add a b) _ _ (by
        simp only [Comp.renameM, Expr.renameM, liftRen_zero, liftRen_succ]
        rw [liftE_renameM_local I E tbl stbl ξ a, liftE_renameM_local I E tbl stbl ξ b,
          wk1_renameM_liftRen])
  | _, _, _, ξ, .sub a b =>
      guardQ_renameM tbl ξ (.sub a b) _ _ (by
        simp only [Comp.renameM, Expr.renameM, liftRen_zero, liftRen_succ]
        rw [liftE_renameM_local I E tbl stbl ξ a, liftE_renameM_local I E tbl stbl ξ b,
          wk1_renameM_liftRen])
  | _, _, _, ξ, .lt a b =>
      guardQ_renameM tbl ξ (.lt a b) _ _ (by
        simp only [Comp.renameM, Expr.renameM, liftRen_zero, liftRen_succ]
        rw [liftE_renameM_local I E tbl stbl ξ a, liftE_renameM_local I E tbl stbl ξ b,
          wk1_renameM_liftRen])
  | _, _, _, ξ, .eqN a b =>
      guardQ_renameM tbl ξ (.eqN a b) _ _ (by
        simp only [Comp.renameM, Expr.renameM, liftRen_zero, liftRen_succ]
        rw [liftE_renameM_local I E tbl stbl ξ a, liftE_renameM_local I E tbl stbl ξ b,
          wk1_renameM_liftRen])
  | _, _, _, ξ, .and a b =>
      guardQ_renameM tbl ξ (.and a b) _ _ (by
        simp only [Comp.renameM, Expr.renameM, liftRen_zero, liftRen_succ]
        rw [liftE_renameM_local I E tbl stbl ξ a, liftE_renameM_local I E tbl stbl ξ b,
          wk1_renameM_liftRen])
  | _, _, _, ξ, .pair a b =>
      guardQ_renameM tbl ξ (.pair a b) _ _ (by
        simp only [Comp.renameM, Expr.renameM, liftRen_zero, liftRen_succ]
        rw [liftE_renameM_local I E tbl stbl ξ a, liftE_renameM_local I E tbl stbl ξ b,
          wk1_renameM_liftRen])
  | _, _, _, ξ, .cons a b =>
      guardQ_renameM tbl ξ (.cons a b) _ _ (by
        simp only [Comp.renameM, Expr.renameM, liftRen_zero, liftRen_succ]
        rw [liftE_renameM_local I E tbl stbl ξ a, liftE_renameM_local I E tbl stbl ξ b,
          wk1_renameM_liftRen])
  | _, _, _, ξ, .take a b =>
      guardQ_renameM tbl ξ (.take a b) _ _ (by
        simp only [Comp.renameM, Expr.renameM, liftRen_zero, liftRen_succ]
        rw [liftE_renameM_local I E tbl stbl ξ a, liftE_renameM_local I E tbl stbl ξ b,
          wk1_renameM_liftRen])
  | _, _, _, ξ, .appendL K a b =>
      guardQ_renameM tbl ξ (.appendL K a b) _ _ (by
        simp only [Comp.renameM, Expr.renameM, liftRen_zero, liftRen_succ]
        rw [liftE_renameM_local I E tbl stbl ξ a, liftE_renameM_local I E tbl stbl ξ b,
          wk1_renameM_liftRen])
  | _, _, _, ξ, .tget a b =>
      guardQ_renameM tbl ξ (.tget a b) _ _ (by
        simp only [Comp.renameM, Expr.renameM, liftRen_zero, liftRen_succ]
        rw [liftE_renameM_local I E tbl stbl ξ a, liftE_renameM_local I E tbl stbl ξ b,
          wk1_renameM_liftRen])
  | _, _, _, ξ, .letE a b =>
      guardQ_renameM tbl ξ (.letE a b) _ _ (by
        dsimp only [Comp.renameM]
        rw [liftE_renameM_local I E tbl stbl ξ a, liftE_renameM_local I E tbl stbl (liftRen ξ) b])
  | _, _, _, ξ, .ite a b c =>
      guardQ_renameM tbl ξ (.ite a b c) _ _ (by
        simp only [Comp.renameM, Expr.renameM, liftRen_zero]
        rw [liftE_renameM_local I E tbl stbl ξ a, liftE_renameM_local I E tbl stbl ξ b,
          liftE_renameM_local I E tbl stbl ξ c, wk1_renameM_liftRen, wk1_renameM_liftRen])
  | _, _, _, ξ, .tset a b c =>
      guardQ_renameM tbl ξ (.tset a b c) _ _ (by
        simp only [Comp.renameM, Expr.renameM, liftRen_zero, liftRen_succ]
        rw [liftE_renameM_local I E tbl stbl ξ a, liftE_renameM_local I E tbl stbl ξ b,
          liftE_renameM_local I E tbl stbl ξ c, wk1_renameM_liftRen, wk2_renameM_liftRen2])
  | _, _, _, ξ, .caseOpt a b c =>
      guardQ_renameM tbl ξ (.caseOpt a b c) _ _ (by
        simp only [Comp.renameM, Expr.renameM, liftRen_zero]
        rw [liftE_renameM_local I E tbl stbl ξ a, liftE_renameM_local I E tbl stbl ξ b,
          liftE_renameM_local I E tbl stbl (liftRen ξ) c, wk1_renameM_liftRen,
          comp_renameM_comp, comp_renameM_comp, liftRen_succ_comm])
  | _, _, _, ξ, .caseSum a b c =>
      guardQ_renameM tbl ξ (.caseSum a b c) _ _ (by
        simp only [Comp.renameM, Expr.renameM, liftRen_zero]
        rw [liftE_renameM_local I E tbl stbl ξ a,
          liftE_renameM_local I E tbl stbl (liftRen ξ) b,
          liftE_renameM_local I E tbl stbl (liftRen ξ) c,
          comp_renameM_comp, comp_renameM_comp, comp_renameM_comp, comp_renameM_comp,
          liftRen_succ_comm, liftRen_succ_comm])
  | _, _, _, ξ, .findB K a b =>
      guardQ_renameM tbl ξ (.findB K a b) _ _ (by
        simp only [Comp.renameM, Expr.renameM, liftRen_zero]
        rw [liftE_renameM_local I E tbl stbl ξ a,
          liftE_renameM_local I E tbl stbl (liftRen ξ) b,
          comp_renameM_comp, comp_renameM_comp, liftRen_succ_comm])
  | _, _, _, ξ, .anyB K a b =>
      guardQ_renameM tbl ξ (.anyB K a b) _ _ (by
        simp only [Comp.renameM, Expr.renameM, liftRen_zero]
        rw [liftE_renameM_local I E tbl stbl ξ a,
          liftE_renameM_local I E tbl stbl (liftRen ξ) b,
          comp_renameM_comp, comp_renameM_comp, liftRen_succ_comm])
  | _, _, _, ξ, .mapB K a b =>
      guardQ_renameM tbl ξ (.mapB K a b) _ _ (by
        simp only [Comp.renameM, Expr.renameM, liftRen_zero]
        rw [liftE_renameM_local I E tbl stbl ξ a,
          liftE_renameM_local I E tbl stbl (liftRen ξ) b,
          comp_renameM_comp, comp_renameM_comp, liftRen_succ_comm])
  | _, _, _, ξ, .foldrB K a b c =>
      guardQ_renameM tbl ξ (.foldrB K a b c) _ _ (by
        simp only [Comp.renameM, Expr.renameM, liftRen_zero, liftRen_succ]
        rw [liftE_renameM_local I E tbl stbl ξ a, liftE_renameM_local I E tbl stbl ξ b,
          liftE_renameM_local I E tbl stbl (liftRen (liftRen ξ)) c, wk2_renameM_liftRen2,
          comp_renameM_comp, comp_renameM_comp]
        congr 5
        funext u v
        rcases v with _ | (_ | v) <;> rfl)

private theorem liftC_renameM_local {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      liftC I E tbl stbl (c.renameM ξ) = (liftC I E tbl stbl c).renameM ξ
  | _, _, _, ξ, .ret e => liftE_renameM_local I E tbl stbl ξ e
  | _, _, _, ξ, .bind c k =>
      congrArg₂ Comp.bind (liftC_renameM_local I E tbl stbl ξ c)
        (liftC_renameM_local I E tbl stbl (liftRen ξ) k)
  | _, _, _, ξ, .ite b c d => by
      dsimp only [Comp.renameM, liftC]
      rw [qFree_renameM tbl ξ b]
      split_ifs
      · dsimp only [Comp.renameM]
        rw [liftC_renameM_local I E tbl stbl ξ c, liftC_renameM_local I E tbl stbl ξ d]
      · simp only [Comp.renameM, Expr.renameM, liftRen_zero]
        rw [liftE_renameM_local I E tbl stbl ξ b, liftC_renameM_local I E tbl stbl ξ c,
          liftC_renameM_local I E tbl stbl ξ d, wk1_renameM_liftRen, wk1_renameM_liftRen]
  | _, _, _, ξ, .caseOpt e n s => by
      dsimp only [Comp.renameM, liftC]
      rw [qFree_renameM tbl ξ e]
      split_ifs
      · dsimp only [Comp.renameM]
        rw [liftC_renameM_local I E tbl stbl ξ n, liftC_renameM_local I E tbl stbl (liftRen ξ) s]
      · simp only [Comp.renameM, Expr.renameM, liftRen_zero]
        rw [liftE_renameM_local I E tbl stbl ξ e, liftC_renameM_local I E tbl stbl ξ n,
          liftC_renameM_local I E tbl stbl (liftRen ξ) s, wk1_renameM_liftRen,
          comp_renameM_comp, comp_renameM_comp, liftRen_succ_comm]
  | _, _, _, ξ, .caseSum e l r => by
      dsimp only [Comp.renameM, liftC]
      rw [qFree_renameM tbl ξ e]
      split_ifs
      · dsimp only [Comp.renameM]
        rw [liftC_renameM_local I E tbl stbl (liftRen ξ) l,
          liftC_renameM_local I E tbl stbl (liftRen ξ) r]
      · simp only [Comp.renameM, Expr.renameM, liftRen_zero]
        rw [liftE_renameM_local I E tbl stbl ξ e,
          liftC_renameM_local I E tbl stbl (liftRen ξ) l,
          liftC_renameM_local I E tbl stbl (liftRen ξ) r,
          comp_renameM_comp, comp_renameM_comp, comp_renameM_comp, comp_renameM_comp,
          liftRen_succ_comm, liftRen_succ_comm]
  | _, _, _, ξ, .sample s e => by
      dsimp only [Comp.renameM, liftC]
      rw [qFree_renameM tbl ξ e]
      by_cases h1 : (stbl s).isSome = true <;> by_cases h2 : qFree tbl e = true <;>
        simp only [h1, h2, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, Comp.renameM,
          Expr.renameM, liftE_renameM_local] <;>
        rfl
  | _, _, _, ξ, .query g e => by
      dsimp only [Comp.renameM, liftC]
      rw [qFree_renameM tbl ξ e]
      by_cases hq : qFree tbl e = true <;>
        simp only [hq, ↓reduceIte, Bool.false_eq_true, Comp.renameM, Expr.renameM,
          liftE_renameM_local] <;>
        rfl
  | _, _, _, ξ, .iter n e body => by
      dsimp only [Comp.renameM, liftC]
      rw [qFree_renameM tbl ξ e]
      split_ifs
      · dsimp only [Comp.renameM]
        rw [liftC_renameM_local I E tbl stbl (liftRen ξ) body]
      · simp only [Comp.renameM, Expr.renameM, liftRen_zero]
        rw [liftE_renameM_local I E tbl stbl ξ e,
          liftC_renameM_local I E tbl stbl (liftRen ξ) body,
          comp_renameM_comp, comp_renameM_comp, liftRen_succ_comm]
  | _, _, _, ξ, .findM K l p => by
      dsimp only [Comp.renameM, liftC]
      rw [qFree_renameM tbl ξ l]
      split_ifs
      · dsimp only [Comp.renameM]
        rw [liftC_renameM_local I E tbl stbl (liftRen ξ) p]
      · simp only [Comp.renameM, Expr.renameM, liftRen_zero]
        rw [liftE_renameM_local I E tbl stbl ξ l,
          liftC_renameM_local I E tbl stbl (liftRen ξ) p,
          comp_renameM_comp, comp_renameM_comp, liftRen_succ_comm]
  | _, _, _, ξ, .anyM K l p => by
      dsimp only [Comp.renameM, liftC]
      rw [qFree_renameM tbl ξ l]
      split_ifs
      · dsimp only [Comp.renameM]
        rw [liftC_renameM_local I E tbl stbl (liftRen ξ) p]
      · simp only [Comp.renameM, Expr.renameM, liftRen_zero]
        rw [liftE_renameM_local I E tbl stbl ξ l,
          liftC_renameM_local I E tbl stbl (liftRen ξ) p,
          comp_renameM_comp, comp_renameM_comp, liftRen_succ_comm]
  | _, _, _, ξ, .mapM K l f => by
      dsimp only [Comp.renameM, liftC]
      rw [qFree_renameM tbl ξ l]
      split_ifs
      · dsimp only [Comp.renameM]
        rw [liftC_renameM_local I E tbl stbl (liftRen ξ) f]
      · simp only [Comp.renameM, Expr.renameM, liftRen_zero]
        rw [liftE_renameM_local I E tbl stbl ξ l,
          liftC_renameM_local I E tbl stbl (liftRen ξ) f,
          comp_renameM_comp, comp_renameM_comp, liftRen_succ_comm]
  | _, _, _, ξ, .consumeFirstM K l p mk => by
      dsimp only [Comp.renameM, liftC]
      rw [qFree_renameM tbl ξ l, qFree_renameM tbl (liftRen ξ) mk]
      split_ifs
      · dsimp only [Comp.renameM]
        rw [liftC_renameM_local I E tbl stbl (liftRen ξ) p]
      · dsimp only [Comp.renameM, Expr.renameM]
        rw [liftE_renameM_local I E tbl stbl ξ l,
          liftE_renameM_local I E tbl stbl (liftRen ξ) mk,
          liftC_renameM_local I E tbl stbl (liftRen ξ) p,
          comp_renameM_comp, comp_renameM_comp, comp_renameM_comp, comp_renameM_comp]
        exact congrArg₂
          (fun mk' p' =>
            Comp.bind (Comp.renameM ξ (liftE I E tbl stbl l))
              (.bind
                (.mapM K (.var .zero)
                  (.bind mk' (.ret (.pair (.var (.succ .zero)) (.var .zero)))))
                (.bind
                  (.consumeFirstM K (.var .zero)
                    (.bind (.ret (.fst (.var .zero))) p')
                    (.pair (.snd (.var .zero)) (.snd (.var .zero))))
                  (.ret (.pair (.fst (.var .zero)) (.mapB K (.snd (.var .zero)) (.fst (.var .zero))))))))
          (congrArg (fun f' => Comp.renameM f' (liftE I E tbl stbl mk))
            (by funext u v; cases v <;> rfl))
          (congrArg (fun f' => Comp.renameM f' (liftC I E tbl stbl p))
            (by funext u v; cases v <;> rfl))
  | _, _, _, ξ, .foldM K l z f => by
      dsimp only [Comp.renameM, liftC]
      rw [qFree_renameM tbl ξ l, qFree_renameM tbl ξ z]
      split_ifs
      · dsimp only [Comp.renameM]
        rw [liftC_renameM_local I E tbl stbl (liftRen (liftRen ξ)) f]
      · simp only [Comp.renameM, Expr.renameM, liftRen_zero, liftRen_succ]
        rw [liftE_renameM_local I E tbl stbl ξ l, liftE_renameM_local I E tbl stbl ξ z,
          liftC_renameM_local I E tbl stbl (liftRen (liftRen ξ)) f, wk1_renameM_liftRen,
          comp_renameM_comp, comp_renameM_comp]
        exact congrArg
          (fun f' =>
            Comp.bind (Comp.renameM ξ (liftE I E tbl stbl l))
              (.bind (Comp.wk1 (Comp.renameM ξ (liftE I E tbl stbl z)))
                (.foldM K (.var (.succ .zero)) (.var .zero)
                  (Comp.renameM f' (liftC I E tbl stbl f)))))
          (by funext u v; rcases v with _ | (_ | v) <;> rfl)

private theorem dropSamplePtC_congr_renameM {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {c₁ : Comp O (withAtomicSmp J) Δ t} {c₂ : Comp O (withAtomicSmp J) Γ t}
    (hc : c₁ = c₂.renameM ξ)
    (h₁ : noSamp isSamplePt c₁ = true) (h₂ : noSamp isSamplePt c₂ = true) :
    dropSamplePtC c₁ h₁ = (dropSamplePtC c₂ h₂).renameM ξ := by
  subst hc
  exact dropSamplePtC_renameM ξ c₂ h₂ h₁

theorem liftReC_renameM {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t) :
    liftReC C K Dh encPt encT decT lam I hw0 (c.renameM ξ) =
      (liftReC C K Dh encPt encT decT lam I hw0 c).renameM ξ := by
  dsimp only [liftReC]
  let O_mid := Ops.sum (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
    (Ops.sum (ReductionDsl.atomicPtDecOps ℓ decT) (ReductionDsl.atomicCurveCheckOps ℓ decT encT))
  have hinl :
      inlOpsC (O₁ := O_mid) (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K)
        (inlOpsC (O₁ := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
          (O₂ := Ops.sum (ReductionDsl.atomicPtDecOps ℓ decT)
            (ReductionDsl.atomicCurveCheckOps ℓ decT encT)) (c.renameM ξ)) =
      (inlOpsC (O₁ := O_mid) (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K)
        (inlOpsC (O₁ := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
          (O₂ := Ops.sum (ReductionDsl.atomicPtDecOps ℓ decT)
            (ReductionDsl.atomicCurveCheckOps ℓ decT encT)) c)).renameM ξ := by
    rw [inlOpsC_renameM, inlOpsC_renameM]
  have hlift : liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
      (inlOpsC (inlOpsC (c.renameM ξ))) =
      (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
        (inlOpsC (inlOpsC c))).renameM ξ := by
    change liftC _ _ _ _ (inlOpsC (O₁ := O_mid) (inlOpsC (c.renameM ξ))) = _
    rw [hinl, liftC_renameM_local]
  refine Eq.trans ?_ (reSampC_renameM _ ξ _)
  exact congrArg (reSampC _)
    (dropSamplePtC_congr_renameM
      (J := Fig8Compile.sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) ξ hlift _ _)

theorem liftReE_renameM {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t) :
    liftReE C K Dh encPt encT decT lam I hw0 (e.renameM ξ) =
      (liftReE C K Dh encPt encT decT lam I hw0 e).renameM ξ :=
  liftReC_renameM C K Dh encPt encT decT lam I hw0 ξ (.ret e)

end Computational.Proofs.WordRAM.Session.LiftReC
