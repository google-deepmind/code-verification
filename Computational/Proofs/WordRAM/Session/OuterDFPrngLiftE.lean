/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8LiftReSOK  -- proof-setup: allow-public-import SessOK, liftReC, liftReX, LiftQFree appear in exported signatures
public import Computational.Proofs.WordRAM.Session.LiftReC  -- proof-setup: allow-public-import liftReE and liftReC appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SessKitSOK  -- proof-setup: allow-public-import callPureMacroAux helpers appear in exported signatures

/-!
# `qFree`-agnostic `liftReE` / `liftReC` `SessOK` combinators (`OuterDFPrngLiftE`)

**Not trusted.** Extends `Fig8LiftReSOK`'s `LiftQFree`-gated combinators with **unconditional**
(tabled-op-capable) `SessOK` rules for `LiftReC.liftReE` and `LiftReC.liftReC` over `atomicFig8Ops`
expressions and computations. Each rule splits on `LiftQFree`:
* when `true`, `guardQ` stays `.ret`, extracted via `qFree_extract`;
* when `false`, `guardQ` unfolds to the monadic `.bind` chain through `liftReE` / `liftReC`.

Used by `OuterDFPrngOps`, `OuterDFPrngPkg` (`SESS-ODF-5`), and `OuterDFPrngBucketPkg`
(`SESS-ODF-8`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (AtomicGroupOp AtomicPureOp AtomicSymOp AtomicUnifBase AtomicBaseUnif Comp Env
  Expr Iface Ops PK Sig Ty UniformSamplerTag Var atomicFig8Ops atomicSessionOps atomicSig
  liftRen)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE

open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar mapCtx)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed guardQ liftC liftE qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (callPureMacroAux)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Fits (envFitsW_get exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  opFitsK wireEval)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC inlOpsC inlOpsE isSamplePt
  noSamp noSamplePt_liftC ptStbl sessBaseIface sessPtIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree exprFitsW_liftReX
  exprWork_liftReX liftReC_ret_of_qFree liftReX liftReX_eval)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReC_renameM liftReE liftReE_renameM)

local notation:25 h:25 " <~ " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ hq => hq) hB)
local notation:25 h:25 " <~T " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB)



section AutoVars

variable {ℓ : ℕ} {Pt : Type} [SampleableType Pt] {S : Sig} {ι : Type} {T : OracleSpec ι}

local notation "sSig" => atomicSig ℓ Pt

private theorem dropSamplePtC_renameM'
 {O : Ops (sSig)}
 {J : Iface (sSig) T} :
    ∀ {Γ Δ : List (Ty (sSig))} {t : Ty (sSig)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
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
  | _, _, _, ξ, .bind c k, _, _ =>
      congrArg₂ Comp.bind (dropSamplePtC_renameM' ξ c _ _) (dropSamplePtC_renameM' (liftRen ξ) k _ _)
  | _, _, _, ξ, .ite b c d, _, _ =>
      congrArg₂ (Comp.ite (b.renameM ξ)) (dropSamplePtC_renameM' ξ c _ _) (dropSamplePtC_renameM' ξ d _ _)
  | _, _, _, ξ, .caseOpt e n s, _, _ =>
      congrArg₂ (Comp.caseOpt (e.renameM ξ))
        (dropSamplePtC_renameM' ξ n _ _) (dropSamplePtC_renameM' (liftRen ξ) s _ _)
  | _, _, _, ξ, .caseSum e l r, _, _ =>
      congrArg₂ (Comp.caseSum (e.renameM ξ))
        (dropSamplePtC_renameM' (liftRen ξ) l _ _) (dropSamplePtC_renameM' (liftRen ξ) r _ _)
  | _, _, _, ξ, .iter n e body, _, _ =>
      congrArg (Comp.iter n (e.renameM ξ)) (dropSamplePtC_renameM' (liftRen ξ) body _ _)
  | _, _, _, ξ, .findM K l p, _, _ =>
      congrArg (Comp.findM K (l.renameM ξ)) (dropSamplePtC_renameM' (liftRen ξ) p _ _)
  | _, _, _, ξ, .anyM K l p, _, _ =>
      congrArg (Comp.anyM K (l.renameM ξ)) (dropSamplePtC_renameM' (liftRen ξ) p _ _)
  | _, _, _, ξ, .mapM K l f, _, _ =>
      congrArg (Comp.mapM K (l.renameM ξ)) (dropSamplePtC_renameM' (liftRen ξ) f _ _)
  | _, _, _, ξ, .consumeFirstM K l p mk, _, _ =>
      congrArg (fun p' => Comp.consumeFirstM K (l.renameM ξ) p' (mk.renameM (liftRen ξ)))
        (dropSamplePtC_renameM' (liftRen ξ) p _ _)
  | _, _, _, ξ, .foldM K l z f, _, _ =>
      congrArg (Comp.foldM K (l.renameM ξ) (z.renameM ξ)) (dropSamplePtC_renameM' (liftRen (liftRen ξ)) f _ _)

private theorem reSampC_renameM' {O : Ops S}
 {I : Iface S T} (f : SampFn I) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      reSampC f (c.renameM ξ) = (reSampC f c).renameM ξ
  | _, _, _, _, .ret _ | _, _, _, _, .query _ _ | _, _, _, _, .sample _ _ => rfl
  | _, _, _, ξ, .bind c k =>
      congrArg₂ Comp.bind (reSampC_renameM' f ξ c) (reSampC_renameM' f (liftRen ξ) k)
  | _, _, _, ξ, .ite b c d =>
      congrArg₂ (Comp.ite (b.renameM ξ)) (reSampC_renameM' f ξ c) (reSampC_renameM' f ξ d)
  | _, _, _, ξ, .caseOpt e n s =>
      congrArg₂ (Comp.caseOpt (e.renameM ξ)) (reSampC_renameM' f ξ n) (reSampC_renameM' f (liftRen ξ) s)
  | _, _, _, ξ, .caseSum e l r =>
      congrArg₂ (Comp.caseSum (e.renameM ξ)) (reSampC_renameM' f (liftRen ξ) l) (reSampC_renameM' f (liftRen ξ) r)
  | _, _, _, ξ, .iter n e body =>
      congrArg (Comp.iter n (e.renameM ξ)) (reSampC_renameM' f (liftRen ξ) body)
  | _, _, _, ξ, .findM K l p =>
      congrArg (Comp.findM K (l.renameM ξ)) (reSampC_renameM' f (liftRen ξ) p)
  | _, _, _, ξ, .anyM K l p =>
      congrArg (Comp.anyM K (l.renameM ξ)) (reSampC_renameM' f (liftRen ξ) p)
  | _, _, _, ξ, .mapM K l g =>
      congrArg (Comp.mapM K (l.renameM ξ)) (reSampC_renameM' f (liftRen ξ) g)
  | _, _, _, ξ, .consumeFirstM K l p mk =>
      congrArg (fun p' => Comp.consumeFirstM K (l.renameM ξ) p' (mk.renameM (liftRen ξ)))
        (reSampC_renameM' f (liftRen ξ) p)
  | _, _, _, ξ, .foldM K l z g =>
      congrArg (Comp.foldM K (l.renameM ξ) (z.renameM ξ)) (reSampC_renameM' f (liftRen (liftRen ξ)) g)

private theorem dropSamplePtC_eq
 {O : Ops (sSig)}
 {J : Iface (sSig) T} {Γ : List (Ty (sSig))}
 {t : Ty (sSig)} {c₁ c₂ : Comp O (withAtomicSmp J) Γ t}
 (h : c₁ = c₂) (h₁ : noSamp isSamplePt c₁ = true) (h₂ : noSamp isSamplePt c₂ = true) :
    dropSamplePtC c₁ h₁ = dropSamplePtC c₂ h₂ := by
  subst h; rfl

private theorem noSamp_rename'
 {O : Ops (sSig)}
 {J : Iface (sSig) T} {Γ Δ : List (Ty (sSig))}
 {t : Ty (sSig)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
 (c : Comp O (withAtomicSmp J) Γ t) (hc : noSamp isSamplePt c = true) :
    noSamp isSamplePt (c.renameM ξ) = true := by
  induction c generalizing Δ with
  | ret _ | query _ _ => rfl
  | sample s _ => simpa [Comp.renameM, noSamp] using hc
  | bind _ _ ihc ihk =>
    simp only [Comp.renameM, noSamp, Bool.and_eq_true] at hc ⊢
    exact ⟨ihc ξ hc.1, ihk (liftRen ξ) hc.2⟩
  | ite _ _ _ ihc ihd =>
    simp only [Comp.renameM, noSamp, Bool.and_eq_true] at hc ⊢
    exact ⟨ihc ξ hc.1, ihd ξ hc.2⟩
  | caseOpt _ _ _ ihn ihs =>
    simp only [Comp.renameM, noSamp, Bool.and_eq_true] at hc ⊢
    exact ⟨ihn ξ hc.1, ihs (liftRen ξ) hc.2⟩
  | caseSum _ _ _ ihl ihr =>
    simp only [Comp.renameM, noSamp, Bool.and_eq_true] at hc ⊢
    exact ⟨ihl (liftRen ξ) hc.1, ihr (liftRen ξ) hc.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
    exact ih (liftRen ξ) hc
  | foldM _ _ _ _ ih => exact ih (liftRen (liftRen ξ)) hc

private theorem env_eval_var0 {O : Ops S} {a : Ty S} {Γ : List (Ty S)}
 (ρ : Env (a :: Γ)) : (Expr.var (O := O) (.zero : Var (a :: Γ) a)).eval ρ = envHd ρ := by
  cases ρ; rfl

private theorem env_eval_var1 {O : Ops S} {a b : Ty S} {Γ : List (Ty S)}
 (ρ : Env (b :: a :: Γ)) :
    (Expr.var (O := O) (.succ .zero : Var (b :: a :: Γ) a)).eval ρ = envHd (envTl ρ) := by
  rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl

private theorem sum_map_le_const' {α : Type} (c : ℕ) :
    ∀ (xs : List α) (f : α → ℕ), (∀ x ∈ xs, f x ≤ c) → (xs.map f).sum ≤ xs.length * c
  | [], _, _ => by simp
  | x :: xs, f, h => by
    have h1 := h x List.mem_cons_self
    have h2 := sum_map_le_const' c xs f fun y hy => h y (List.mem_cons_of_mem x hy)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

end AutoVars

section LiftEqHelpers

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "aFig8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam

private abbrev lE {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (aFig8Ops) Γ t) : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) Γ t :=
  liftE (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) (liftReX C K Dh encPt encT decT lam e)

private abbrev lC {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (aFig8Ops) (withAtomicSmp I) Γ t) : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) Γ t :=
  liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) (inlOpsC (inlOpsC c))

omit [BitCodec Pt] in
private theorem lE_noSamp {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (aFig8Ops) Γ t) :
    noSamp isSamplePt (lE (K := K) (decT := decT) (I := I) e) = true :=
  noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (inlOpsC (inlOpsC (.ret e)))

omit [BitCodec Pt] in
private theorem lC_noSamp {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (aFig8Ops) (withAtomicSmp I) Γ t) :
    noSamp isSamplePt (lC (K := K) (decT := decT) (I := I) c) = true :=
  noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (inlOpsC (inlOpsC c))

omit [BitCodec Pt] in
private theorem lE_guardQ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (aFig8Ops) Γ t)
    (rhs : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) Γ t)
    (hdef : lE (K := K) (decT := decT) (I := I) e = guardQ (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
        (liftReX C K Dh encPt encT decT lam e) rhs)
    (hnq : ¬LiftQFree (W := W) C K Dh encPt encT decT lam e) :
    lE (K := K) (decT := decT) (I := I) e = rhs := by
  rw [hdef]
  have hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (liftReX C K Dh encPt encT decT lam e) = false := Bool.eq_false_iff.mpr hnq
  simp [guardQ, hqf]

omit [BitCodec Pt] in
private theorem noSamp_wk1 {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) Γ t)
    (hc : noSamp isSamplePt c = true) : noSamp isSamplePt (Comp.wk1 (a := a) c) = true :=
  noSamp_rename' (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
    (Δ := a :: Γ) (fun _ v => .succ v) c hc

omit [BitCodec Pt] in
private theorem noSamp_wk2 {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) Γ t)
    (hc : noSamp isSamplePt c = true) : noSamp isSamplePt (Comp.wk2 (a := a) (b := b) c) = true :=
  noSamp_rename' (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
    (Δ := a :: b :: Γ) (fun _ v => .succ (.succ v)) c hc

omit [BitCodec Pt] in
private theorem noSamp_lift1 {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) (a :: Γ) t)
    (hc : noSamp isSamplePt c = true) : noSamp isSamplePt (c.renameM (Δ := a :: b :: Γ)
      (liftRen (fun _ v => .succ v))) = true :=
  noSamp_rename' (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
    (Δ := a :: b :: Γ) (liftRen (fun _ v => .succ v)) c hc

omit [BitCodec Pt] in
private theorem noSamp_lift2 {Γ : List (Ty (atomicSig ℓ Pt))} {a b c0 c1 c2 t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) (a :: b :: Γ) t)
    (hc : noSamp isSamplePt cm = true) : noSamp isSamplePt (cm.renameM (Δ := a :: b :: c0 :: c1 :: c2 :: Γ)
      (liftRen (liftRen (fun _ v => .succ (.succ (.succ v)))))) = true :=
  noSamp_rename' (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
    (Δ := a :: b :: c0 :: c1 :: c2 :: Γ)
    (liftRen (liftRen (fun _ v => .succ (.succ (.succ v))))) cm hc

private theorem reSamp_drop_eq {w : ℕ} (hw0 : 0 < w) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c₁ c₂ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) Γ t}
    (h : c₁ = c₂) (h₁ : noSamp isSamplePt c₁ = true) (h₂ : noSamp isSamplePt c₂ = true) :
    reSampC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0) (dropSamplePtC c₁ h₁) =
    reSampC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0) (dropSamplePtC c₂ h₂) :=
  congrArg (reSampC _)
    (dropSamplePtC_eq (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) h h₁ h₂)

private theorem reSamp_drop_ren {w : ℕ} (hw0 : 0 < w) {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) Γ t)
    (h : noSamp isSamplePt c = true) (h' : noSamp isSamplePt (c.renameM ξ) = true) :
    reSampC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0) (dropSamplePtC (c.renameM ξ) h') =
    (reSampC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0) (dropSamplePtC c h)).renameM ξ :=
  (congrArg (reSampC _)
    (dropSamplePtC_renameM' (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) ξ c h h')).trans
    (reSampC_renameM' _ ξ _)

private theorem liftReE_un_eq {w : ℕ} (hw0 : 0 < w) {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (e : Expr (aFig8Ops) Γ a) (e' : Expr (aFig8Ops) Γ b)
    (retE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (a :: Γ) b)
    (hnq : ¬LiftQFree (W := W) C K Dh encPt encT decT lam e')
    (hdef : lE (K := K) (decT := decT) (I := I) e' = guardQ (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
        (liftReX C K Dh encPt encT decT lam e')
        (.bind (lE (K := K) (decT := decT) (I := I) e) (.ret retE))) :
    liftReE C K Dh encPt encT decT lam I hw0 e' =
      .bind (liftReE C K Dh encPt encT decT lam I hw0 e) (.ret retE) := by
  have he := lE_guardQ (I := I) e' _ hdef hnq
  have h1 : noSamp isSamplePt (.bind (lE (K := K) (decT := decT) (I := I) e) (.ret retE)) = true :=
    by simp [noSamp, lE_noSamp]
  exact reSamp_drop_eq hw0 he _ h1

private theorem liftReE_bin_eq {w : ℕ} (hw0 : 0 < w) {Γ : List (Ty (atomicSig ℓ Pt))} {a b c : Ty (atomicSig ℓ Pt)}
    (e₁ : Expr (aFig8Ops) Γ a) (e₂ : Expr (aFig8Ops) Γ b) (e' : Expr (aFig8Ops) Γ c)
    (retE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (b :: a :: Γ) c)
    (hnq : ¬LiftQFree (W := W) C K Dh encPt encT decT lam e')
    (hdef : lE (K := K) (decT := decT) (I := I) e' = guardQ (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
        (liftReX C K Dh encPt encT decT lam e')
        (.bind (lE (K := K) (decT := decT) (I := I) e₁)
          (.bind (lE (K := K) (decT := decT) (I := I) e₂).wk1 (.ret retE)))) :
    liftReE C K Dh encPt encT decT lam I hw0 e' =
      .bind (liftReE C K Dh encPt encT decT lam I hw0 e₁)
        (.bind (liftReE C K Dh encPt encT decT lam I hw0 e₂).wk1 (.ret retE)) := by
  have he := lE_guardQ (I := I) e' _ hdef hnq
  have he1 := lE_noSamp (K := K) (decT := decT) (I := I) e₁
  have he2 := lE_noSamp (K := K) (decT := decT) (I := I) e₂
  have he2w := noSamp_wk1 (a := a) _ he2
  have h1 : noSamp isSamplePt (.bind (lE (K := K) (decT := decT) (I := I) e₁)
        (.bind (lE (K := K) (decT := decT) (I := I) e₂).wk1 (.ret retE))) = true := by
    simp [noSamp, he1, he2w]
  refine (reSamp_drop_eq hw0 he _ h1).trans ?_
  change Comp.bind _ (Comp.bind _ (.ret retE)) = _
  congr 1; congr 1
  exact reSamp_drop_ren hw0 (Δ := a :: Γ) (fun _ v => .succ v) _ he2 he2w

end LiftEqHelpers

section Core

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}

local notation "AOp" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "SOp" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "RE" => liftReE C K Dh encPt encT decT lam I hw0
local notation "RC" => liftReC C K Dh encPt encT decT lam I hw0
local notation "RX" => liftReX C K Dh encPt encT decT lam
local notation "SOK" => SessOK w enc A Wd
local notation "LQF" => LiftQFree (W := W) C K Dh encPt encT decT lam

/-- Extract `exprFitsW`, value post `Q`, and pure `exprWork` from `SessOK` on `qFree` `liftReE`. -/
theorem qFree_extract {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {e : Expr (AOp) Γ t} {Q : Env Γ → t.denote → Prop} {B : ℕ} (hq : LQF e)
    (h : SOK P (RE e) Q B) {ρ : Env Γ} (hp : P ρ) (hρ : EnvFitsW w enc ρ) : exprFitsW w enc e ρ ∧ Q ρ (e.eval ρ) ∧
      exprWork (fun o x => Wd.f (Sum.inl (Sum.inl o)) x) e ρ ≤ B := by
  have heq : RE e = .ret (RX e) := liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 e hq
  have hf := h.fits ρ hp hρ
  have hpo := h.post ρ hp hρ (e.eval ρ)
  have hd := h.dyn ρ hp hρ
  rw [heq] at hf hpo hd
  refine ⟨(exprFitsW_liftReX C K Dh encPt encT decT lam enc e ρ).mp hf, ?_, ?_⟩
  · apply hpo
    change e.eval ρ ∈ gsupp _ A (pure ((RX e).eval ρ))
    rw [liftReX_eval C K Dh encPt encT decT lam e ρ]
    exact Set.mem_singleton _
  · change exprWork Wd.f (RX e) ρ ≤ B at hd
    rwa [exprWork_liftReX C K Dh encPt encT decT lam Wd.f e ρ] at hd

/-- Build `SessOK` of `liftReE e` on a `qFree` expression directly from pure leaf obligations. -/
theorem liftReE_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (e : Expr (AOp) Γ t) {Q : Env Γ → t.denote → Prop} {B : ℕ} (hq : LQF e)
    (hfits : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ)
    (hqPost : ∀ ρ, P ρ → EnvFitsW w enc ρ → Q ρ (e.eval ρ)) (hdyn : ∀ ρ, P ρ → EnvFitsW w enc ρ →
      exprWork (fun o x => Wd.f (Sum.inl (Sum.inl o)) x) e ρ ≤ B) :
    SOK P (RE e) Q B := by
  rw [show RE e = .ret (RX e) from liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 e hq]
  exact SessOK.ret A Wd (fun ρ hp hρ => (exprFitsW_liftReX C K Dh encPt encT decT lam enc e ρ).mpr (hfits ρ hp hρ))
    (fun ρ hp hρ => by
      rw [liftReX_eval C K Dh encPt encT decT lam e ρ]; exact hqPost ρ hp hρ)
    (fun ρ hp hρ => by
      rw [exprWork_liftReX C K Dh encPt encT decT lam Wd.f e ρ]; exact hdyn ρ hp hρ)

/-- Renaming invariance for `liftReE`. -/
theorem liftReE_renameM_ok {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {P : Env Γ → Prop} {P' : Env Δ → Prop} {e : Expr (AOp) Γ t}
    {Q : Env Γ → t.denote → Prop} {Q' : Env Δ → t.denote → Prop} {B : ℕ} (h : SOK P (RE e) Q B)
    (hpull : ∀ ρ', P' ρ' → EnvFitsW w enc ρ' → ∃ ρ, P ρ ∧ EnvFitsW w enc ρ ∧
        (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) ∧
        (∀ y, Q ρ y → Q' ρ' y)) :
    SOK P' (RE (e.renameM ξ)) Q' B := by
  rw [liftReE_renameM C K Dh encPt encT decT lam I hw0 ξ e]
  exact h.renameM ξ hpull

/-- Renaming invariance for `liftReC`. -/
theorem liftReC_renameM_ok {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {P : Env Γ → Prop} {P' : Env Δ → Prop} {c : Comp (AOp) (withAtomicSmp I) Γ t}
    {Q : Env Γ → t.denote → Prop} {Q' : Env Δ → t.denote → Prop} {B : ℕ} (h : SOK P (RC c) Q B)
    (hpull : ∀ ρ', P' ρ' → EnvFitsW w enc ρ' → ∃ ρ, P ρ ∧ EnvFitsW w enc ρ ∧
        (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) ∧
        (∀ y, Q ρ y → Q' ρ' y)) :
    SOK P' (RC (c.renameM ξ)) Q' B := by
  rw [liftReC_renameM C K Dh encPt encT decT lam I hw0 ξ c]
  exact h.renameM ξ hpull

/-- Weakening `Comp.wk1` for `SessOK`. -/
theorem sessOK_wk1 {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)} {cm : Comp (SOp)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) Γ t}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {B : ℕ} (h : SOK P cm Q B) :
    SOK (fun ρ' : Env (a :: Γ) => P (envTl ρ')) cm.wk1 (fun ρ' y => Q (envTl ρ') y) B :=
  h.renameM (fun _ v => .succ v) fun ρ' hp hρ' => by
    cases ρ' with
    | cons _ ρ => exact ⟨ρ, hp, hρ'.2, fun _ _ => rfl, fun _ hy => hy⟩

/-- Weakening `Comp.wk2` for `SessOK`. -/
theorem sessOK_wk2 {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)} {cm : Comp (SOp)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) Γ t}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {B : ℕ} (h : SOK P cm Q B) :
    SOK (fun ρ' : Env (a :: b :: Γ) => P (envTl (envTl ρ'))) cm.wk2 (fun ρ' y => Q (envTl (envTl ρ')) y) B :=
  h.renameM (fun _ v => .succ (.succ v)) fun ρ' hp hρ' => by
    rcases ρ' with _ | ⟨_, _ | ⟨_, ρ⟩⟩
    exact ⟨ρ, hp, hρ'.2.2, fun _ _ => rfl, fun _ hy => hy⟩

/-- Call-site transfer for `callPureMacroAux f auxT Γ mac`. -/
theorem liftReE_callPureMacroAux {S₁ : Sig} (f : S₁.Base → Ty (atomicSig ℓ Pt))
    (auxT : Ty (atomicSig ℓ Pt)) (Γ₁ : List (Ty S₁)) {a b : Ty (atomicSig ℓ Pt)} {mac : Expr (AOp) [a, auxT] b}
    {P : Env [a, auxT] → Prop} {Q : Env [a, auxT] → b.denote → Prop} {B : ℕ} (h : SOK P (RE mac) Q B) : SOK
      (fun ρ : Env (a :: mapCtx f auxT Γ₁) =>
        P (.cons (envHd ρ) (.cons ((envTl ρ).get (auxVar f auxT Γ₁)) .nil)))
      (RE (callPureMacroAux f auxT Γ₁ mac))
      (fun ρ y => Q (.cons (envHd ρ) (.cons ((envTl ρ).get (auxVar f auxT Γ₁)) .nil)) y) B :=
  liftReE_renameM_ok _ h fun ρ' hp hρ' => by
    rcases ρ' with _ | ⟨x, ρ⟩
    exact ⟨_, hp, ⟨hρ'.1, envFitsW_get w enc ρ _ hρ'.2, trivial⟩,
      fun _ v => by rcases v with _ | _ | ⟨⟨⟩⟩ <;> rfl, fun _ hy => hy⟩

/-! ### Constants & variables (`0` work) -/

theorem liftReE_var {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (P : Env Γ → Prop) (v : Var Γ t) :
    SOK P (RE (.var v)) (fun ρ y => y = ρ.get v) 0 :=
  SessOK.ret A Wd (fun _ _ _ => trivial) (fun _ _ _ => rfl) (fun _ _ _ => le_rfl)

theorem liftReE_unit {Γ : List (Ty (atomicSig ℓ Pt))} (P : Env Γ → Prop) : SOK P (RE .unit)
      (fun _ y => y = ()) 0 :=
  SessOK.ret A Wd (fun _ _ _ => trivial) (fun _ _ _ => rfl) (fun _ _ _ => le_rfl)

theorem liftReE_bool {Γ : List (Ty (atomicSig ℓ Pt))} (P : Env Γ → Prop) (b : Bool) : SOK P (RE (.bool b))
      (fun _ y => y = b) 0 :=
  SessOK.ret A Wd (fun _ _ _ => trivial) (fun _ _ _ => rfl) (fun _ _ _ => le_rfl)

theorem liftReE_nat {Γ : List (Ty (atomicSig ℓ Pt))} (P : Env Γ → Prop) (n : ℕ) (hn : Fits w n) :
    SOK P (RE (.nat n)) (fun _ y => y = n) 0 :=
  SessOK.ret A Wd (fun _ _ _ => hn) (fun _ _ _ => rfl) (fun _ _ _ => le_rfl)

theorem liftReE_none {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (P : Env Γ → Prop) :
    SOK P (RE (.none (t := t))) (fun _ y => y = none) 0 :=
  SessOK.ret A Wd (fun _ _ _ => trivial) (fun _ _ _ => rfl) (fun _ _ _ => le_rfl)

theorem liftReE_nil {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (P : Env Γ → Prop) :
    SOK P (RE (.nil (t := t))) (fun _ y => y = []) 0 :=
  SessOK.ret A Wd (fun _ _ _ => trivial) (fun _ _ _ => rfl) (fun _ _ _ => le_rfl)

/-! ### Generic unary / binary lifting combinators (`qFree`-agnostic) -/

private theorem liftReE_un_ret {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {e : Expr (AOp) Γ a} {retE : Expr (SOp) (a :: Γ) b}
    {Qa : Env Γ → a.denote → Prop} {Q : Env Γ → b.denote → Prop} {B : ℕ} (h : SOK P (RE e) Qa B)
    (hf : ∀ (x : a.denote) (ρ : Env Γ), P ρ → Qa ρ x → exprFitsW w enc retE (.cons x ρ))
    (hp : ∀ (x : a.denote) (ρ : Env Γ), P ρ → Qa ρ x → Q ρ (retE.eval (.cons x ρ)))
    (hw : ∀ (x : a.denote) (ρ : Env Γ), exprWork Wd.f retE (.cons x ρ) = 0) :
    SOK P (.bind (RE e) (.ret retE)) Q B :=
  (SessOK.bind h (SessOK.ret A Wd (e := retE) (fun ρ h _ => by rcases ρ with _ | ⟨x, ρ⟩; exact hf x ρ h.1 h.2)
    (fun ρ h _ => by rcases ρ with _ | ⟨x, ρ⟩; exact hp x ρ h.1 h.2)
    (fun ρ _ _ => by rcases ρ with _ | ⟨x, ρ⟩; exact (hw x ρ).le))) <~ (Nat.add_zero B).le

private theorem liftReE_bin_ret {Γ : List (Ty (atomicSig ℓ Pt))} {a b c : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {e₁ : Expr (AOp) Γ a} {e₂ : Expr (AOp) Γ b} {retE : Expr (SOp) (b :: a :: Γ) c}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop} {Q : Env Γ → c.denote → Prop} {B₁ B₂ : ℕ}
    (h₁ : SOK P (RE e₁) Qa B₁) (h₂ : SOK P (RE e₂) Qb B₂)
    (hf : ∀ x y ρ, P ρ → Qa ρ x → Qb ρ y → exprFitsW w enc retE (.cons y (.cons x ρ)))
    (hp : ∀ x y ρ, P ρ → Qa ρ x → Qb ρ y → Q ρ (retE.eval (.cons y (.cons x ρ))))
    (hw : ∀ x y ρ, exprWork Wd.f retE (.cons y (.cons x ρ)) = 0) : SOK P (.bind (RE e₁)
        (.bind (RE e₂).wk1 (.ret retE))) Q (B₁ + B₂) :=
  SessOK.bind h₁ ((SessOK.bind ((sessOK_wk1 h₂).conseq (fun _ h => h.1) (fun _ _ _ hy => hy) le_rfl)
    (SessOK.ret A Wd (e := retE)
      (fun ρ h _ => by rcases ρ with _ | ⟨y, _ | ⟨x, ρ⟩⟩; exact hf x y ρ h.1.1 h.1.2 h.2)
      (fun ρ h _ => by rcases ρ with _ | ⟨y, _ | ⟨x, ρ⟩⟩; exact hp x y ρ h.1.1 h.1.2 h.2)
      (fun ρ _ _ => by rcases ρ with _ | ⟨y, _ | ⟨x, ρ⟩⟩; exact (hw x y ρ).le))) <~ (Nat.add_zero B₂).le)

/-! ### Unary constructors (`qFree`-agnostic) -/

private theorem liftReE_un_gen {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {e : Expr AOp Γ a} (fe : Expr AOp Γ b) (retE : Expr SOp (a :: Γ) b)
    {Qa : Env Γ → a.denote → Prop} {Q : Env Γ → b.denote → Prop} {B : ℕ}
    (h : SOK P (RE e) Qa B) (hqImp : LQF fe → LQF e) (hunEq : ¬LQF fe → RE fe = .bind (RE e) (.ret retE))
    (hfQ : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ → Qa ρ (e.eval ρ) → exprFitsW w enc fe ρ)
    (hpQ : ∀ ρ, P ρ → Qa ρ (e.eval ρ) → Q ρ (fe.eval ρ))
    (hwQ : ∀ ρ, exprWork (fun o x => Wd.f (Sum.inl (Sum.inl o)) x) fe ρ =
      exprWork (fun o x => Wd.f (Sum.inl (Sum.inl o)) x) e ρ)
    (hfR : ∀ x ρ, P ρ → Qa ρ x → exprFitsW w enc retE (.cons x ρ))
    (hpR : ∀ x ρ, P ρ → Qa ρ x → Q ρ (retE.eval (.cons x ρ)))
    (hwR : ∀ x ρ, exprWork Wd.f retE (.cons x ρ) = 0) : SOK P (RE fe) Q B := by
  by_cases hq : LQF fe
  · have hqa := hqImp hq
    exact liftReE_of_qFree fe hq (fun ρ hp hρ => let r := qFree_extract hqa h hp hρ; hfQ ρ hp hρ r.1 r.2.1)
      (fun ρ hp hρ => hpQ ρ hp (qFree_extract hqa h hp hρ).2.1)
      (fun ρ hp hρ => (hwQ ρ).trans_le (qFree_extract hqa h hp hρ).2.2)
  · rw [hunEq hq]; exact liftReE_un_ret h hfR hpR hwR

private theorem liftReE_un_triv {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {e : Expr AOp Γ a} (fe : Expr AOp Γ b) (retE : Expr SOp (a :: Γ) b)
    (g : a.denote → b.denote) {Qa : Env Γ → a.denote → Prop} {B : ℕ}
    (h : SOK P (RE e) Qa B) (hqImp : LQF fe → LQF e) (hEq : lE (K := K) (decT := decT) (I := I) fe =
      guardQ (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (RX fe)
        (.bind (lE (K := K) (decT := decT) (I := I) e) (.ret retE)))
    (hfQ : ∀ ρ, exprFitsW w enc fe ρ = exprFitsW w enc e ρ) (heQ : ∀ ρ, fe.eval ρ = g (e.eval ρ))
    (hwQ : ∀ ρ, exprWork (fun o x => Wd.f (Sum.inl (Sum.inl o)) x) fe ρ =
      exprWork (fun o x => Wd.f (Sum.inl (Sum.inl o)) x) e ρ)
    (hfR : ∀ x ρ, exprFitsW w enc retE (.cons x ρ)) (heR : ∀ x ρ, retE.eval (.cons x ρ) = g x)
    (hwR : ∀ x ρ, exprWork Wd.f retE (.cons x ρ) = 0) : SOK P (RE fe) (fun ρ y => ∃ x, Qa ρ x ∧ y = g x) B :=
  liftReE_un_gen fe retE h hqImp (fun hq => liftReE_un_eq hw0 e fe retE hq hEq)
    (fun ρ _ _ hf _ => (hfQ ρ).mpr hf) (fun ρ _ hx => ⟨e.eval ρ, hx, heQ ρ⟩) hwQ
    (fun x ρ _ _ => hfR x ρ) (fun x ρ _ hx => ⟨x, hx, heR x ρ⟩) hwR

theorem liftReE_fst {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {e : Expr AOp Γ (.prod a b)} {Qa : Env Γ → a.denote × b.denote → Prop} {B : ℕ}
    (h : SOK P (RE e) Qa B) : SOK P (RE (.fst e)) (fun ρ y => ∃ p, Qa ρ p ∧ y = p.1) B :=
  liftReE_un_triv (.fst e) (.fst (.var .zero)) Prod.fst h id rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => trivial) (fun _ _ => rfl) (fun _ _ => rfl)

theorem liftReE_snd {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {e : Expr AOp Γ (.prod a b)} {Qa : Env Γ → a.denote × b.denote → Prop} {B : ℕ}
    (h : SOK P (RE e) Qa B) : SOK P (RE (.snd e)) (fun ρ y => ∃ p, Qa ρ p ∧ y = p.2) B :=
  liftReE_un_triv (.snd e) (.snd (.var .zero)) Prod.snd h id rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => trivial) (fun _ _ => rfl) (fun _ _ => rfl)

theorem liftReE_not {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {e : Expr AOp Γ .bool} {Qa : Env Γ → Bool → Prop} {B : ℕ}
    (h : SOK P (RE e) Qa B) : SOK P (RE (.not e)) (fun ρ y => ∃ b, Qa ρ b ∧ y = !b) B :=
  liftReE_un_triv (.not e) (.not (.var .zero)) (!·) h id rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => trivial) (fun _ _ => rfl) (fun _ _ => rfl)

theorem liftReE_inl {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {e : Expr AOp Γ a} {Qa : Env Γ → a.denote → Prop} {B : ℕ}
    (h : SOK P (RE e) Qa B) : SOK P (RE (.inl (u := b) e)) (fun ρ y => ∃ x, Qa ρ x ∧ y = Sum.inl x) B :=
  liftReE_un_triv (.inl (u := b) e) (.inl (.var .zero)) Sum.inl h id rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => trivial) (fun _ _ => rfl) (fun _ _ => rfl)

theorem liftReE_inr {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {e : Expr AOp Γ b} {Qb : Env Γ → b.denote → Prop} {B : ℕ}
    (h : SOK P (RE e) Qb B) : SOK P (RE (.inr (t := a) e)) (fun ρ y => ∃ x, Qb ρ x ∧ y = Sum.inr x) B :=
  liftReE_un_triv (.inr (t := a) e) (.inr (.var .zero)) Sum.inr h id rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => trivial) (fun _ _ => rfl) (fun _ _ => rfl)

theorem liftReE_some {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {e : Expr AOp Γ a} {Qa : Env Γ → a.denote → Prop} {B : ℕ}
    (h : SOK P (RE e) Qa B) : SOK P (RE (.some e)) (fun ρ y => ∃ x, Qa ρ x ∧ y = some x) B :=
  liftReE_un_triv (.some e) (.some (.var .zero)) some h id rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => trivial) (fun _ _ => rfl) (fun _ _ => rfl)

theorem liftReE_tconst {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {e : Expr AOp Γ a} {Qa : Env Γ → a.denote → Prop} {B : ℕ}
    (h : SOK P (RE e) Qa B) : SOK P (RE (.tconst e)) (fun ρ y => ∃ x, Qa ρ x ∧ y = fun _ => x) B :=
  liftReE_un_triv (.tconst e) (.tconst (.var .zero)) (fun x _ => x) h id rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => trivial) (fun _ _ => rfl) (fun _ _ => rfl)

theorem liftReE_mulK {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} (k : ℕ)
    (hk : Fits w k) {e : Expr AOp Γ .nat} {Qa : Env Γ → ℕ → Prop} {B : ℕ}
    (h : SOK P (RE e) Qa B) (hfit : ∀ ρ x, P ρ → Qa ρ x → Fits w (k * x)) :
    SOK P (RE (.mulK k e)) (fun ρ y => ∃ n, Qa ρ n ∧ y = k * n) B :=
  liftReE_un_gen (.mulK k e) (.mulK k (.var .zero)) h id (fun hq => liftReE_un_eq hw0 e _ _ hq rfl)
    (fun ρ hp _ hf hx => ⟨hk, hf, hfit ρ _ hp hx⟩) (fun ρ _ hx => ⟨e.eval ρ, hx, rfl⟩) (fun _ => rfl)
    (fun x ρ hp hx => ⟨hk, trivial, hfit ρ x hp hx⟩) (fun x _ _ hx => ⟨x, hx, rfl⟩) (fun _ _ => rfl)

theorem liftReE_divK {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} (k : ℕ)
    (hk : Fits w k) {e : Expr AOp Γ .nat} {Qa : Env Γ → ℕ → Prop} {B : ℕ}
    (h : SOK P (RE e) Qa B) : SOK P (RE (.divK k e)) (fun ρ y => ∃ n, Qa ρ n ∧ y = n / k) B :=
  liftReE_un_gen (.divK k e) (.divK k (.var .zero)) h id (fun hq => liftReE_un_eq hw0 e _ _ hq rfl)
    (fun _ _ _ hf _ => ⟨hk, hf⟩) (fun ρ _ hx => ⟨e.eval ρ, hx, rfl⟩) (fun _ => rfl)
    (fun _ _ _ _ => ⟨hk, trivial⟩) (fun x _ _ hx => ⟨x, hx, rfl⟩) (fun _ _ => rfl)

theorem liftReE_modK {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} (k : ℕ)
    (hk : Fits w k) {e : Expr AOp Γ .nat} {Qa : Env Γ → ℕ → Prop} {B : ℕ}
    (h : SOK P (RE e) Qa B) : SOK P (RE (.modK k e)) (fun ρ y => ∃ n, Qa ρ n ∧ y = n % k) B :=
  liftReE_un_gen (.modK k e) (.modK k (.var .zero)) h id (fun hq => liftReE_un_eq hw0 e _ _ hq rfl)
    (fun _ _ _ hf _ => ⟨hk, hf⟩) (fun ρ _ hx => ⟨e.eval ρ, hx, rfl⟩) (fun _ => rfl)
    (fun _ _ _ _ => ⟨hk, trivial⟩) (fun x _ _ hx => ⟨x, hx, rfl⟩) (fun _ _ => rfl)

theorem liftReE_len {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {e : Expr AOp Γ (.list a)} {Qa : Env Γ → List a.denote → Prop} {B : ℕ}
    (h : SOK P (RE e) Qa B) : SOK P (RE (.len e)) (fun ρ y => ∃ l, Qa ρ l ∧ y = l.length) B :=
  liftReE_un_triv (.len e) (.len (.var .zero)) List.length h id rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => trivial) (fun _ _ => rfl) (fun _ _ => rfl)

/-! ### Binary constructors (`qFree`-agnostic) -/

private theorem liftReE_bin_gen {Γ : List (Ty (atomicSig ℓ Pt))} {a b c : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {e₁ : Expr AOp Γ a} {e₂ : Expr AOp Γ b}
    (fe : Expr AOp Γ c) (retE : Expr SOp (b :: a :: Γ) c)
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop} {Q : Env Γ → c.denote → Prop} {B₁ B₂ : ℕ}
    (h₁ : SOK P (RE e₁) Qa B₁) (h₂ : SOK P (RE e₂) Qb B₂) (hqImp : LQF fe → LQF e₁ ∧ LQF e₂)
    (hbinEq : ¬LQF fe → RE fe = .bind (RE e₁) (.bind (RE e₂).wk1 (.ret retE)))
    (hfQ : ∀ ρ, P ρ → exprFitsW w enc e₁ ρ → exprFitsW w enc e₂ ρ →
      Qa ρ (e₁.eval ρ) → Qb ρ (e₂.eval ρ) → exprFitsW w enc fe ρ)
    (hpQ : ∀ ρ, P ρ → Qa ρ (e₁.eval ρ) → Qb ρ (e₂.eval ρ) → Q ρ (fe.eval ρ))
    (hwQ : ∀ ρ, exprWork (fun o x => Wd.f (Sum.inl (Sum.inl o)) x) fe ρ =
      exprWork (fun o x => Wd.f (Sum.inl (Sum.inl o)) x) e₁ ρ +
      exprWork (fun o x => Wd.f (Sum.inl (Sum.inl o)) x) e₂ ρ)
    (hfR : ∀ x y ρ, P ρ → Qa ρ x → Qb ρ y → exprFitsW w enc retE (.cons y (.cons x ρ)))
    (hpR : ∀ x y ρ, P ρ → Qa ρ x → Qb ρ y → Q ρ (retE.eval (.cons y (.cons x ρ))))
    (hwR : ∀ x y ρ, exprWork Wd.f retE (.cons y (.cons x ρ)) = 0) : SOK P (RE fe) Q (B₁ + B₂) := by
  by_cases hq : LQF fe
  · have hq12 := hqImp hq
    exact liftReE_of_qFree fe hq
      (fun ρ hp hρ =>
        let r₁ := qFree_extract hq12.1 h₁ hp hρ; let r₂ := qFree_extract hq12.2 h₂ hp hρ
        hfQ ρ hp r₁.1 r₂.1 r₁.2.1 r₂.2.1)
      (fun ρ hp hρ => hpQ ρ hp (qFree_extract hq12.1 h₁ hp hρ).2.1 (qFree_extract hq12.2 h₂ hp hρ).2.1)
      (fun ρ hp hρ => (hwQ ρ).trans_le
        (Nat.add_le_add (qFree_extract hq12.1 h₁ hp hρ).2.2 (qFree_extract hq12.2 h₂ hp hρ).2.2))
  · rw [hbinEq hq]; exact liftReE_bin_ret h₁ h₂ hfR hpR hwR

omit [BitCodec Pt] [SampleableType Pt] in
private theorem lqf_and {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {e₁ : Expr AOp Γ a} {e₂ : Expr AOp Γ b} (h : (qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (RX e₁) &&
          qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (RX e₂)) = true) :
    LQF e₁ ∧ LQF e₂ := by
  simpa only [LiftQFree, Bool.and_eq_true] using h

theorem liftReE_pair {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {e₁ : Expr AOp Γ a} {e₂ : Expr AOp Γ b}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop} {B₁ B₂ : ℕ}
    (h₁ : SOK P (RE e₁) Qa B₁) (h₂ : SOK P (RE e₂) Qb B₂) :
    SOK P (RE (.pair e₁ e₂)) (fun ρ y => Qa ρ y.1 ∧ Qb ρ y.2) (B₁ + B₂) :=
  liftReE_bin_gen (.pair e₁ e₂) (.pair (.var (.succ .zero)) (.var .zero)) h₁ h₂
    lqf_and (fun hq => liftReE_bin_eq hw0 e₁ e₂ _ _ hq rfl)
    (fun _ _ hf₁ hf₂ _ _ => ⟨hf₁, hf₂⟩) (fun _ _ hx hy => ⟨hx, hy⟩) (fun _ => rfl)
    (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ _ hx hy => ⟨hx, hy⟩) (fun _ _ _ => rfl)

theorem liftReE_add {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {e₁ e₂ : Expr AOp Γ .nat} {Qa Qb : Env Γ → ℕ → Prop} {B₁ B₂ : ℕ}
    (h₁ : SOK P (RE e₁) Qa B₁) (h₂ : SOK P (RE e₂) Qb B₂)
    (hfit : ∀ ρ x y, P ρ → Qa ρ x → Qb ρ y → Fits w (x + y)) :
    SOK P (RE (.add e₁ e₂)) (fun ρ z => ∃ x y, Qa ρ x ∧ Qb ρ y ∧ z = x + y) (B₁ + B₂) :=
  liftReE_bin_gen (.add e₁ e₂) (.add (.var (.succ .zero)) (.var .zero)) h₁ h₂
    lqf_and (fun hq => liftReE_bin_eq hw0 e₁ e₂ _ _ hq rfl)
    (fun ρ hp hf₁ hf₂ hx hy => ⟨hf₁, hf₂, hfit ρ _ _ hp hx hy⟩)
    (fun ρ _ hx hy => ⟨e₁.eval ρ, e₂.eval ρ, hx, hy, rfl⟩) (fun _ => rfl)
    (fun x y ρ hp hx hy => ⟨trivial, trivial, hfit ρ x y hp hx hy⟩)
    (fun x y _ _ hx hy => ⟨x, y, hx, hy, rfl⟩) (fun _ _ _ => rfl)

theorem liftReE_sub {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {e₁ e₂ : Expr AOp Γ .nat} {Qa Qb : Env Γ → ℕ → Prop} {B₁ B₂ : ℕ}
    (h₁ : SOK P (RE e₁) Qa B₁) (h₂ : SOK P (RE e₂) Qb B₂) :
    SOK P (RE (.sub e₁ e₂)) (fun ρ z => ∃ x y, Qa ρ x ∧ Qb ρ y ∧ z = x - y) (B₁ + B₂) :=
  liftReE_bin_gen (.sub e₁ e₂) (.sub (.var (.succ .zero)) (.var .zero)) h₁ h₂
    lqf_and (fun hq => liftReE_bin_eq hw0 e₁ e₂ _ _ hq rfl)
    (fun _ _ hf₁ hf₂ _ _ => ⟨hf₁, hf₂⟩) (fun ρ _ hx hy => ⟨e₁.eval ρ, e₂.eval ρ, hx, hy, rfl⟩) (fun _ => rfl)
    (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩) (fun x y _ _ hx hy => ⟨x, y, hx, hy, rfl⟩) (fun _ _ _ => rfl)

theorem liftReE_lt {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {e₁ e₂ : Expr AOp Γ .nat} {Qa Qb : Env Γ → ℕ → Prop} {B₁ B₂ : ℕ}
    (h₁ : SOK P (RE e₁) Qa B₁) (h₂ : SOK P (RE e₂) Qb B₂) :
    SOK P (RE (.lt e₁ e₂)) (fun ρ z => ∃ x y, Qa ρ x ∧ Qb ρ y ∧ z = decide (x < y)) (B₁ + B₂) :=
  liftReE_bin_gen (.lt e₁ e₂) (.lt (.var (.succ .zero)) (.var .zero)) h₁ h₂
    lqf_and (fun hq => liftReE_bin_eq hw0 e₁ e₂ _ _ hq rfl)
    (fun _ _ hf₁ hf₂ _ _ => ⟨hf₁, hf₂⟩) (fun ρ _ hx hy => ⟨e₁.eval ρ, e₂.eval ρ, hx, hy, rfl⟩) (fun _ => rfl)
    (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩) (fun x y _ _ hx hy => ⟨x, y, hx, hy, rfl⟩) (fun _ _ _ => rfl)

theorem liftReE_eqN {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {e₁ e₂ : Expr AOp Γ .nat} {Qa Qb : Env Γ → ℕ → Prop} {B₁ B₂ : ℕ}
    (h₁ : SOK P (RE e₁) Qa B₁) (h₂ : SOK P (RE e₂) Qb B₂) :
    SOK P (RE (.eqN e₁ e₂)) (fun ρ z => ∃ x y, Qa ρ x ∧ Qb ρ y ∧ z = decide (x = y)) (B₁ + B₂) :=
  liftReE_bin_gen (.eqN e₁ e₂) (.eqN (.var (.succ .zero)) (.var .zero)) h₁ h₂
    lqf_and (fun hq => liftReE_bin_eq hw0 e₁ e₂ _ _ hq rfl)
    (fun _ _ hf₁ hf₂ _ _ => ⟨hf₁, hf₂⟩) (fun ρ _ hx hy => ⟨e₁.eval ρ, e₂.eval ρ, hx, hy, rfl⟩) (fun _ => rfl)
    (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩) (fun x y _ _ hx hy => ⟨x, y, hx, hy, rfl⟩) (fun _ _ _ => rfl)

theorem liftReE_and {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {e₁ e₂ : Expr AOp Γ .bool} {Qa Qb : Env Γ → Bool → Prop} {B₁ B₂ : ℕ}
    (h₁ : SOK P (RE e₁) Qa B₁) (h₂ : SOK P (RE e₂) Qb B₂) :
    SOK P (RE (.and e₁ e₂)) (fun ρ z => ∃ x y, Qa ρ x ∧ Qb ρ y ∧ z = (x && y)) (B₁ + B₂) :=
  liftReE_bin_gen (.and e₁ e₂) (.and (.var (.succ .zero)) (.var .zero)) h₁ h₂
    lqf_and (fun hq => liftReE_bin_eq hw0 e₁ e₂ _ _ hq rfl)
    (fun _ _ hf₁ hf₂ _ _ => ⟨hf₁, hf₂⟩) (fun ρ _ hx hy => ⟨e₁.eval ρ, e₂.eval ρ, hx, hy, rfl⟩) (fun _ => rfl)
    (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩) (fun x y _ _ hx hy => ⟨x, y, hx, hy, rfl⟩) (fun _ _ _ => rfl)

theorem liftReE_cons {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {e₁ : Expr AOp Γ a} {e₂ : Expr AOp Γ (.list a)}
    {Qa : Env Γ → a.denote → Prop} {Ql : Env Γ → List a.denote → Prop} {B₁ B₂ : ℕ}
    (h₁ : SOK P (RE e₁) Qa B₁) (h₂ : SOK P (RE e₂) Ql B₂) (hfit : ∀ ρ l, P ρ → Ql ρ l → Fits w (l.length + 1)) :
    SOK P (RE (.cons e₁ e₂)) (fun ρ z => ∃ x l, Qa ρ x ∧ Ql ρ l ∧ z = x :: l) (B₁ + B₂) :=
  liftReE_bin_gen (.cons e₁ e₂) (.cons (.var (.succ .zero)) (.var .zero)) h₁ h₂
    lqf_and (fun hq => liftReE_bin_eq hw0 e₁ e₂ _ _ hq rfl)
    (fun ρ hp hf₁ hf₂ _ hl => ⟨hf₁, hf₂, hfit ρ _ hp hl⟩)
    (fun ρ _ hx hl => ⟨e₁.eval ρ, e₂.eval ρ, hx, hl, rfl⟩) (fun _ => rfl)
    (fun _ l ρ hp _ hl => ⟨trivial, trivial, hfit ρ l hp hl⟩)
    (fun x l _ _ hx hl => ⟨x, l, hx, hl, rfl⟩) (fun _ _ _ => rfl)

theorem liftReE_take {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {en : Expr AOp Γ .nat} {el : Expr AOp Γ (.list a)}
    {Qn : Env Γ → ℕ → Prop} {Ql : Env Γ → List a.denote → Prop} {B₁ B₂ : ℕ}
    (h₁ : SOK P (RE en) Qn B₁) (h₂ : SOK P (RE el) Ql B₂) :
    SOK P (RE (.take en el)) (fun ρ z => ∃ n l, Qn ρ n ∧ Ql ρ l ∧ z = l.take n) (B₁ + B₂) :=
  liftReE_bin_gen (.take en el) (.take (.var (.succ .zero)) (.var .zero)) h₁ h₂
    lqf_and (fun hq => liftReE_bin_eq hw0 en el _ _ hq rfl)
    (fun _ _ hf₁ hf₂ _ _ => ⟨hf₁, hf₂⟩) (fun ρ _ hn hl => ⟨en.eval ρ, el.eval ρ, hn, hl, rfl⟩) (fun _ => rfl)
    (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩) (fun n l _ _ hn hl => ⟨n, l, hn, hl, rfl⟩) (fun _ _ _ => rfl)

theorem liftReE_appendL {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (Kc : ℕ) (hKc : Fits w Kc)
    {e₁ e₂ : Expr AOp Γ (.list a)} {Q₁ Q₂ : Env Γ → List a.denote → Prop} {B₁ B₂ : ℕ}
    (h₁ : SOK P (RE e₁) Q₁ B₁) (h₂ : SOK P (RE e₂) Q₂ B₂) :
    SOK P (RE (.appendL Kc e₁ e₂)) (fun ρ z => ∃ l₁ l₂, Q₁ ρ l₁ ∧ Q₂ ρ l₂ ∧ z = (l₁ ++ l₂).take Kc) (B₁ + B₂) :=
  liftReE_bin_gen (.appendL Kc e₁ e₂) (.appendL Kc (.var (.succ .zero)) (.var .zero)) h₁ h₂
    lqf_and (fun hq => liftReE_bin_eq hw0 e₁ e₂ _ _ hq rfl)
    (fun _ _ hf₁ hf₂ _ _ => ⟨hKc, hf₁, hf₂⟩) (fun ρ _ h1 h2 => ⟨e₁.eval ρ, e₂.eval ρ, h1, h2, rfl⟩) (fun _ => rfl)
    (fun _ _ _ _ _ _ => ⟨hKc, trivial, trivial⟩) (fun l₁ l₂ _ _ h1 h2 => ⟨l₁, l₂, h1, h2, rfl⟩) (fun _ _ _ => rfl)

theorem liftReE_tget {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {em : Expr AOp Γ (.tbl a)} {ei : Expr AOp Γ .nat}
    {Qm : Env Γ → (ℕ → a.denote) → Prop} {Qi : Env Γ → ℕ → Prop} {B₁ B₂ : ℕ}
    (h₁ : SOK P (RE em) Qm B₁) (h₂ : SOK P (RE ei) Qi B₂) :
    SOK P (RE (.tget em ei)) (fun ρ z => ∃ m i, Qm ρ m ∧ Qi ρ i ∧ z = m i) (B₁ + B₂) :=
  liftReE_bin_gen (.tget em ei) (.tget (.var (.succ .zero)) (.var .zero)) h₁ h₂
    lqf_and (fun hq => liftReE_bin_eq hw0 em ei _ _ hq rfl)
    (fun _ _ hf₁ hf₂ _ _ => ⟨hf₁, hf₂⟩) (fun ρ _ hm hi => ⟨em.eval ρ, ei.eval ρ, hm, hi, rfl⟩) (fun _ => rfl)
    (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩) (fun m i _ _ hm hi => ⟨m, i, hm, hi, rfl⟩) (fun _ _ _ => rfl)

theorem liftReE_tset {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {em : Expr (AOp) Γ (.tbl a)} {ei : Expr (AOp) Γ .nat} {ea : Expr (AOp) Γ a}
    {Qm : Env Γ → (ℕ → a.denote) → Prop} {Qi : Env Γ → ℕ → Prop} {Qa : Env Γ → a.denote → Prop} {B₁ B₂ B₃ : ℕ}
    (h₁ : SOK P (RE em) Qm B₁) (h₂ : SOK P (RE ei) Qi B₂) (h₃ : SOK P (RE ea) Qa B₃) : SOK P (RE (.tset em ei ea))
      (fun ρ z => ∃ m i v, Qm ρ m ∧ Qi ρ i ∧ Qa ρ v ∧ z = Function.update m i v)
      (B₁ + (B₂ + B₃)) := by
  by_cases hq : LQF (.tset em ei ea)
  · have hq123 : LQF em ∧
        LQF ei ∧
        LQF ea := by
      simp only [LiftQFree, liftReX, inlOpsE, qFree, Bool.and_eq_true] at hq
      exact ⟨hq.1.1, hq.1.2, hq.2⟩
    exact liftReE_of_qFree (.tset em ei ea) hq
      (fun ρ hp hρ => ⟨(qFree_extract hq123.1 h₁ hp hρ).1, (qFree_extract hq123.2.1 h₂ hp hρ).1,
        (qFree_extract hq123.2.2 h₃ hp hρ).1⟩)
      (fun ρ hp hρ => ⟨em.eval ρ, ei.eval ρ, ea.eval ρ, (qFree_extract hq123.1 h₁ hp hρ).2.1,
        (qFree_extract hq123.2.1 h₂ hp hρ).2.1, (qFree_extract hq123.2.2 h₃ hp hρ).2.1, by
          funext j; simp [Expr.eval, Function.update]⟩)
      (fun ρ hp hρ => by
        have := (qFree_extract hq123.1 h₁ hp hρ).2.2
        have := (qFree_extract hq123.2.1 h₂ hp hρ).2.2
        have := (qFree_extract hq123.2.2 h₃ hp hρ).2.2
        change exprWork _ em ρ + exprWork _ ei ρ + exprWork _ ea ρ ≤ _
        omega)
  · have hem := lE_noSamp (K := K) (decT := decT) (I := I) em
    have hei := lE_noSamp (K := K) (decT := decT) (I := I) ei
    have hea := lE_noSamp (K := K) (decT := decT) (I := I) ea
    have heiw := noSamp_wk1 (a := .tbl a) _ hei
    have heaw := noSamp_wk2 (a := .nat) (b := .tbl a) _ hea
    have hcomp : RE (.tset em ei ea) = .bind (RE em) (.bind (RE ei).wk1 (.bind (RE ea).wk2
              (.ret (.tset (.var (.succ (.succ .zero))) (.var (.succ .zero)) (.var .zero))))) := by
      have he := lE_guardQ (I := I) (.tset em ei ea) _ rfl hq
      have h1 : noSamp isSamplePt (.bind (lE (K := K) (decT := decT) (I := I) em)
            (.bind (lE (K := K) (decT := decT) (I := I) ei).wk1 (.bind (lE (K := K) (decT := decT) (I := I) ea).wk2
                (.ret (.tset (.var (.succ (.succ .zero))) (.var (.succ .zero)) (.var .zero)))))) =
          true := by simp [noSamp, hem, heiw, heaw]
      refine (reSamp_drop_eq (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := I) hw0 he _ h1).trans ?_
      change Comp.bind _ (Comp.bind _ (Comp.bind _ (.ret _))) = _
      congr 1; congr 1
      · exact reSamp_drop_ren hw0 (Δ := .tbl a :: Γ) (fun _ v => .succ v) _ hei heiw
      · congr 1
        exact reSamp_drop_ren hw0 (Δ := .nat :: .tbl a :: Γ) (fun _ v => .succ (.succ v)) _ hea heaw
    rw [hcomp]
    refine SessOK.bind h₁ (SessOK.bind ((sessOK_wk1 h₂).conseq (fun _ h => h.1) (fun _ _ _ hy => hy) le_rfl)
      ((SessOK.bind ((sessOK_wk2 h₃).conseq (fun _ h => h.1.1) (fun _ _ _ hy => hy) le_rfl) (SessOK.ret A Wd
          (e := .tset (.var (.succ (.succ .zero))) (.var (.succ .zero)) (.var .zero))
          (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
          (fun ρ h _ => by
            rcases ρ with _ | ⟨v, _ | ⟨i, _ | ⟨m, _⟩⟩⟩
            exact ⟨m, i, v, h.1.1.2, h.1.2, h.2, by
              funext j; by_cases hj : j = i <;>
                simp [Expr.eval, Function.update, hj]⟩)
          (fun _ _ _ => le_rfl))) <~ (Nat.add_zero B₃).le))

/-! ### Control flow (`letE`, `ite`, `caseOpt`, `caseSum`) -/

theorem liftReE_letE {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {e : Expr (AOp) Γ a} {body : Expr (AOp) (a :: Γ) b}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop} {Be Bb : ℕ} (he : SOK P (RE e) Qa Be)
    (hb : SOK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (RE body) (fun ρ' y => Qb (envTl ρ') y) Bb) :
    SOK P (RE (.letE e body)) Qb (Be + Bb) := by
  by_cases hq : LQF (.letE e body)
  · have hq12 : LQF e ∧
        LQF body := by
      simpa only [LiftQFree, liftReX, inlOpsE, qFree, Bool.and_eq_true] using hq
    refine liftReE_of_qFree (.letE e body) hq ?_ ?_ ?_
    · intro ρ hp hρ
      have re := qFree_extract hq12.1 he hp hρ
      have hve := exprFitsW_val w enc e ρ hρ re.1
      exact ⟨re.1, (qFree_extract hq12.2 hb (ρ := .cons (e.eval ρ) ρ) ⟨hp, re.2.1⟩ ⟨hve, hρ⟩).1⟩
    · intro ρ hp hρ
      have re := qFree_extract hq12.1 he hp hρ
      have hve := exprFitsW_val w enc e ρ hρ re.1
      exact (qFree_extract hq12.2 hb (ρ := .cons (e.eval ρ) ρ) ⟨hp, re.2.1⟩ ⟨hve, hρ⟩).2.1
    · intro ρ hp hρ
      have re := qFree_extract hq12.1 he hp hρ
      have hve := exprFitsW_val w enc e ρ hρ re.1
      exact Nat.add_le_add re.2.2 (qFree_extract hq12.2 hb (ρ := .cons (e.eval ρ) ρ) ⟨hp, re.2.1⟩ ⟨hve, hρ⟩).2.2
  · have h1 : noSamp isSamplePt
        (.bind (lE (K := K) (decT := decT) (I := I) e)
          (lE (K := K) (decT := decT) (I := I) body)) = true := by
      simp [noSamp, lE_noSamp]
    have hcomp : RE (.letE e body) = .bind (RE e) (RE body) :=
      reSamp_drop_eq (I := I) hw0
        (lE_guardQ (I := I) (.letE e body) (.bind (lE (K := K) (decT := decT) (I := I) e)
            (lE (K := K) (decT := decT) (I := I) body)) rfl hq) _ h1
    rw [hcomp]
    exact SessOK.bind he hb

private theorem liftReE_ite_eq {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)} (c : Expr (AOp) Γ .bool)
    (t f : Expr (AOp) Γ a) (hnq : ¬LQF (.ite c t f)) : RE (.ite c t f) = .bind (RE c) (.ite (.var .zero) (RE t).wk1
          (RE f).wk1) := by
  have hc1 := lE_noSamp (K := K) (decT := decT) (I := I) c
  have ht1 := lE_noSamp (K := K) (decT := decT) (I := I) t
  have hf1 := lE_noSamp (K := K) (decT := decT) (I := I) f
  have htw := noSamp_wk1 (a := .bool) _ ht1
  have hfw := noSamp_wk1 (a := .bool) _ hf1
  refine (reSamp_drop_eq (I := I) hw0 (lE_guardQ (I := I) (.ite c t f) _ rfl hnq) _
    (by simp [noSamp, hc1, htw, hfw])).trans ?_
  change Comp.bind _ (Comp.ite (.var .zero) _ _) = _
  congr 1; congr 1
  · exact reSamp_drop_ren hw0 (Δ := .bool :: Γ) (fun _ v => .succ v) _ ht1 htw
  · exact reSamp_drop_ren hw0 (Δ := .bool :: Γ) (fun _ v => .succ v) _ hf1 hfw

/-- `ite` for `liftReE` when `t` and `f` are bounded unconditionally (`qFree`-agnostic). -/
theorem liftReE_ite {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {c : Expr (AOp) Γ .bool} {t f : Expr (AOp) Γ a}
    {Qc : Env Γ → Bool → Prop} {Q : Env Γ → a.denote → Prop} {Bc Bbody : ℕ} (hc : SOK P (RE c) Qc Bc)
    (ht : SOK P (RE t) Q Bbody) (hf : SOK P (RE f) Q Bbody) : SOK P (RE (.ite c t f)) Q (Bc + Bbody) := by
  by_cases hq : LQF (.ite c t f)
  · have hq3 : LQF c ∧
        LQF t ∧
        LQF f := by
      simp only [LiftQFree, liftReX, inlOpsE, qFree, Bool.and_eq_true] at hq
      exact ⟨hq.1.1, hq.1.2, hq.2⟩
    refine liftReE_of_qFree (.ite c t f) hq ?_ ?_ ?_
    · intro ρ hp hρ
      refine ⟨(qFree_extract hq3.1 hc hp hρ).1, ?_⟩
      cases c.eval ρ <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact (qFree_extract hq3.2.2 hf hp hρ).1
      · exact (qFree_extract hq3.2.1 ht hp hρ).1
    · intro ρ hp hρ
      change Q ρ (if c.eval ρ then t.eval ρ else f.eval ρ)
      cases c.eval ρ <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact (qFree_extract hq3.2.2 hf hp hρ).2.1
      · exact (qFree_extract hq3.2.1 ht hp hρ).2.1
    · intro ρ hp hρ
      exact Nat.add_le_add (qFree_extract hq3.1 hc hp hρ).2.2
        (max_le (qFree_extract hq3.2.1 ht hp hρ).2.2 (qFree_extract hq3.2.2 hf hp hρ).2.2)
  · rw [liftReE_ite_eq c t f hq]
    exact SessOK.bind hc
      ((SessOK.ite (w := w) (enc := enc) (A := A) (W := Wd) (b := .var .zero) (Bb := 0)
        (fun _ _ _ => ⟨by trivial, le_rfl⟩)
        ((sessOK_wk1 ht).conseq (fun _ h => h.1.1) (fun _ _ _ hy => hy) le_rfl)
        ((sessOK_wk1 hf).conseq (fun _ h => h.1.1) (fun _ _ _ hy => hy) le_rfl)) <~ (Nat.zero_add Bbody).le)

/-- Guarded `ite` for `liftReE` when `.ite c t f` is NOT `qFree`. -/
theorem liftReE_ite_notQFree {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {c : Expr (AOp) Γ .bool} {t f : Expr (AOp) Γ a}
    {Qc : Env Γ → Bool → Prop} {Q : Env Γ → a.denote → Prop} {Bc Bbody : ℕ}
    (hnq : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (RX (.ite c t f)) = false) (hc : SOK P (RE c) Qc Bc)
    (ht : SOK (fun ρ => P ρ ∧ Qc ρ true) (RE t) Q Bbody) (hf : SOK (fun ρ => P ρ ∧ Qc ρ false) (RE f) Q Bbody) :
    SOK P (RE (.ite c t f)) Q
      (Bc + Bbody) := by
  rw [liftReE_ite_eq c t f (Bool.eq_false_iff.mp hnq)]
  exact SessOK.bind hc
    ((SessOK.ite (w := w) (enc := enc) (A := A) (W := Wd) (b := .var .zero) (Bb := 0)
      (fun _ _ _ => ⟨by trivial, le_rfl⟩)
      ((sessOK_wk1 ht).conseq (fun ρ h => ⟨h.1.1, by
        have hv : envHd ρ = true := by rw [← env_eval_var0 ρ]; exact h.2
        simpa [hv] using h.1.2⟩) (fun _ _ _ hy => hy) le_rfl)
      ((sessOK_wk1 hf).conseq (fun ρ h => ⟨h.1.1, by
        have hv : envHd ρ = false := by rw [← env_eval_var0 ρ]; exact h.2
        simpa [hv] using h.1.2⟩) (fun _ _ _ hy => hy) le_rfl)) <~ (Nat.zero_add Bbody).le)

theorem liftReE_caseOpt {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {e : Expr (AOp) Γ (.opt a)} {n : Expr (AOp) Γ t} {s : Expr (AOp) (a :: Γ) t}
    {Qe : Env Γ → Option a.denote → Prop} {Qa : Env Γ → a.denote → Prop}
    {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ} (he : SOK P (RE e) Qe Be)
    (hSome : ∀ ρ x, P ρ → Qe ρ (some x) → Qa ρ x) (hn : SOK (fun ρ => P ρ ∧ Qe ρ none) (RE n) Q Bbody)
    (hs : SOK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (RE s) (fun ρ' y => Q (envTl ρ') y) Bbody) :
    SOK P (RE (.caseOpt e n s)) Q
      (Be + Bbody) := by
  by_cases hq : LQF (.caseOpt e n s)
  · have hq3 : LQF e ∧
        LQF n ∧
        LQF s := by
      simp only [LiftQFree, liftReX, inlOpsE, qFree, Bool.and_eq_true] at hq
      exact ⟨hq.1.1, hq.1.2, hq.2⟩
    refine liftReE_of_qFree (.caseOpt e n s) hq ?_ ?_ ?_
    · intro ρ hp hρ
      have re := qFree_extract hq3.1 he hp hρ
      refine ⟨re.1, ?_⟩
      have hve := exprFitsW_val w enc e ρ hρ re.1
      cases hx : e.eval ρ with
      | none => exact (qFree_extract hq3.2.1 hn ⟨hp, by simpa [hx] using re.2.1⟩ hρ).1
      | some x =>
        rw [hx] at hve
        exact (qFree_extract hq3.2.2 hs (ρ := .cons x ρ)
          ⟨hp, hSome ρ x hp (by simpa [hx] using re.2.1)⟩ ⟨hve, hρ⟩).1
    · intro ρ hp hρ
      have re := qFree_extract hq3.1 he hp hρ
      have hve := exprFitsW_val w enc e ρ hρ re.1
      dsimp only [Expr.eval]
      cases hx : e.eval ρ with
      | none => exact (qFree_extract hq3.2.1 hn ⟨hp, by simpa [hx] using re.2.1⟩ hρ).2.1
      | some x =>
        rw [hx] at hve
        exact (qFree_extract hq3.2.2 hs (ρ := .cons x ρ)
          ⟨hp, hSome ρ x hp (by simpa [hx] using re.2.1)⟩ ⟨hve, hρ⟩).2.1
    · intro ρ hp hρ
      have re := qFree_extract hq3.1 he hp hρ
      have hve := exprFitsW_val w enc e ρ hρ re.1
      dsimp only [exprWork]
      refine Nat.add_le_add re.2.2 ?_
      cases hx : e.eval ρ with
      | none => exact (qFree_extract hq3.2.1 hn ⟨hp, by simpa [hx] using re.2.1⟩ hρ).2.2
      | some x =>
        rw [hx] at hve
        exact (qFree_extract hq3.2.2 hs (ρ := .cons x ρ)
          ⟨hp, hSome ρ x hp (by simpa [hx] using re.2.1)⟩ ⟨hve, hρ⟩).2.2
  · have he1 := lE_noSamp (K := K) (decT := decT) (I := I) e
    have hn1 := lE_noSamp (K := K) (decT := decT) (I := I) n
    have hs1 := lE_noSamp (K := K) (decT := decT) (I := I) s
    have hnw := noSamp_wk1 (a := .opt a) _ hn1
    have hsw := noSamp_lift1 (b := .opt a) _ hs1
    have hcomp : RE (.caseOpt e n s) = .bind (RE e) (.caseOpt (.var .zero) (RE n).wk1 ((RE s).renameM
              (liftRen (fun ⦃_⦄ v => .succ v)))) := by
      refine (reSamp_drop_eq (I := I) hw0 (lE_guardQ (I := I) (.caseOpt e n s) _ rfl hq) _
        (by simp [noSamp, he1, hnw, hsw])).trans ?_
      change Comp.bind _ (Comp.caseOpt (.var .zero) _ _) = _
      congr 1; congr 1
      · exact reSamp_drop_ren hw0 (Δ := .opt a :: Γ) (fun _ v => .succ v) _ hn1 hnw
      · exact reSamp_drop_ren hw0 (Δ := a :: .opt a :: Γ) (liftRen (fun _ v => .succ v)) _ hs1 hsw
    rw [hcomp]
    refine SessOK.bind he
      ((SessOK.caseOpt (w := w) (enc := enc) (A := A) (W := Wd) (e := .var .zero) (Be := 0)
        (Qa := fun ρ' x => Qa (envTl ρ') x)
        (fun ρ' h _ => ⟨by trivial, le_rfl, fun x hx => by
          have hv : envHd ρ' = some x := by rw [← env_eval_var0 ρ']; exact hx
          exact hSome _ x h.1 (by simpa [hv] using h.2)⟩)
        ((sessOK_wk1 hn).conseq
          (fun ρ' h => ⟨h.1.1, by
            have hv : envHd ρ' = none := by rw [← env_eval_var0 ρ']; exact h.2
            simpa [hv] using h.1.2⟩)
          (fun _ _ _ hy => hy) le_rfl)
        (hs.renameM (liftRen (fun ⦃_⦄ v => .succ v)) fun ρ'' h hρ'' => by
          rcases ρ'' with _ | ⟨x, _ | ⟨_, ρ⟩⟩
          exact ⟨.cons x ρ, ⟨h.1.1, h.2⟩, ⟨hρ''.1, hρ''.2.2⟩,
            fun _ v => by cases v <;> rfl, fun _ hy => hy⟩)) <~ (Nat.zero_add Bbody).le)

theorem liftReE_caseSum {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {e : Expr (AOp) Γ (.sum a b)} {l : Expr (AOp) (a :: Γ) t} {r : Expr (AOp) (b :: Γ) t}
    {Qe : Env Γ → a.denote ⊕ b.denote → Prop} {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ} (he : SOK P (RE e) Qe Be)
    (hInl : ∀ ρ x, P ρ → Qe ρ (Sum.inl x) → Qa ρ x) (hInr : ∀ ρ y, P ρ → Qe ρ (Sum.inr y) → Qb ρ y)
    (hl : SOK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (RE l) (fun ρ' z => Q (envTl ρ') z) Bbody)
    (hr : SOK (fun ρ' => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ')) (RE r) (fun ρ' z => Q (envTl ρ') z) Bbody) :
    SOK P (RE (.caseSum e l r)) Q
      (Be + Bbody) := by
  by_cases hq : LQF (.caseSum e l r)
  · have hq3 : LQF e ∧
        LQF l ∧
        LQF r := by
      simp only [LiftQFree, liftReX, inlOpsE, qFree, Bool.and_eq_true] at hq
      exact ⟨hq.1.1, hq.1.2, hq.2⟩
    refine liftReE_of_qFree (.caseSum e l r) hq ?_ ?_ ?_
    · intro ρ hp hρ
      have re := qFree_extract hq3.1 he hp hρ
      refine ⟨re.1, ?_⟩
      have hve := exprFitsW_val w enc e ρ hρ re.1
      cases hx : e.eval ρ with
      | inl x =>
        rw [hx] at hve
        exact (qFree_extract hq3.2.1 hl (ρ := .cons x ρ)
          ⟨hp, hInl ρ x hp (by simpa [hx] using re.2.1)⟩ ⟨hve, hρ⟩).1
      | inr y =>
        rw [hx] at hve
        exact (qFree_extract hq3.2.2 hr (ρ := .cons y ρ)
          ⟨hp, hInr ρ y hp (by simpa [hx] using re.2.1)⟩ ⟨hve, hρ⟩).1
    · intro ρ hp hρ
      have re := qFree_extract hq3.1 he hp hρ
      have hve := exprFitsW_val w enc e ρ hρ re.1
      dsimp only [Expr.eval]
      cases hx : e.eval ρ with
      | inl x =>
        rw [hx] at hve
        exact (qFree_extract hq3.2.1 hl (ρ := .cons x ρ)
          ⟨hp, hInl ρ x hp (by simpa [hx] using re.2.1)⟩ ⟨hve, hρ⟩).2.1
      | inr y =>
        rw [hx] at hve
        exact (qFree_extract hq3.2.2 hr (ρ := .cons y ρ)
          ⟨hp, hInr ρ y hp (by simpa [hx] using re.2.1)⟩ ⟨hve, hρ⟩).2.1
    · intro ρ hp hρ
      have re := qFree_extract hq3.1 he hp hρ
      have hve := exprFitsW_val w enc e ρ hρ re.1
      dsimp only [exprWork]
      refine Nat.add_le_add re.2.2 ?_
      cases hx : e.eval ρ with
      | inl x =>
        rw [hx] at hve
        exact (qFree_extract hq3.2.1 hl (ρ := .cons x ρ)
          ⟨hp, hInl ρ x hp (by simpa [hx] using re.2.1)⟩ ⟨hve, hρ⟩).2.2
      | inr y =>
        rw [hx] at hve
        exact (qFree_extract hq3.2.2 hr (ρ := .cons y ρ)
          ⟨hp, hInr ρ y hp (by simpa [hx] using re.2.1)⟩ ⟨hve, hρ⟩).2.2
  · have he1 := lE_noSamp (K := K) (decT := decT) (I := I) e
    have hl1 := lE_noSamp (K := K) (decT := decT) (I := I) l
    have hr1 := lE_noSamp (K := K) (decT := decT) (I := I) r
    have hlw := noSamp_lift1 (b := .sum a b) _ hl1
    have hrw := noSamp_lift1 (b := .sum a b) _ hr1
    have hcomp : RE (.caseSum e l r) = .bind (RE e) (.caseSum (.var .zero) ((RE l).renameM
              (liftRen (fun ⦃_⦄ v => .succ v)))
            ((RE r).renameM
              (liftRen (fun ⦃_⦄ v => .succ v)))) := by
      refine (reSamp_drop_eq (I := I) hw0 (lE_guardQ (I := I) (.caseSum e l r) _ rfl hq) _
        (by simp [noSamp, he1, hlw, hrw])).trans ?_
      change Comp.bind _ (Comp.caseSum (.var .zero) _ _) = _
      congr 1; congr 1
      · exact reSamp_drop_ren hw0 (Δ := a :: .sum a b :: Γ)
          (liftRen (fun _ v => .succ v)) _ hl1 hlw
      · exact reSamp_drop_ren hw0 (Δ := b :: .sum a b :: Γ)
          (liftRen (fun _ v => .succ v)) _ hr1 hrw
    rw [hcomp]
    refine SessOK.bind he
      ((SessOK.caseSum (w := w) (enc := enc) (A := A) (W := Wd) (e := .var .zero) (Be := 0)
        (Qa := fun ρ' x => Qa (envTl ρ') x) (Qb := fun ρ' y => Qb (envTl ρ') y)
        (fun ρ' h _ => ⟨by trivial, le_rfl,
          fun x hx => by
            have hv : envHd ρ' = Sum.inl x := by rw [← env_eval_var0 ρ']; exact hx
            exact hInl _ x h.1 (by simpa [hv] using h.2),
          fun y hy => by
            have hv : envHd ρ' = Sum.inr y := by rw [← env_eval_var0 ρ']; exact hy
            exact hInr _ y h.1 (by simpa [hv] using h.2)⟩)
        (hl.renameM (liftRen (fun ⦃_⦄ v => .succ v)) fun ρ'' h hρ'' => by
          rcases ρ'' with _ | ⟨x, _ | ⟨_, ρ⟩⟩
          exact ⟨.cons x ρ, ⟨h.1.1, h.2⟩, ⟨hρ''.1, hρ''.2.2⟩, fun _ v => by cases v <;> rfl, fun _ hy => hy⟩)
        (hr.renameM (liftRen (fun ⦃_⦄ v => .succ v)) fun ρ'' h hρ'' => by
          rcases ρ'' with _ | ⟨y, _ | ⟨_, ρ⟩⟩
          exact ⟨.cons y ρ, ⟨h.1.1, h.2⟩, ⟨hρ''.1, hρ''.2.2⟩,
            fun _ v => by cases v <;> rfl, fun _ hy => hy⟩)) <~ (Nat.zero_add Bbody).le)

/-! ### Bounded list loops (`findB`, `anyB`, `foldrB`) -/

theorem liftReE_findB {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop} (Kc Mc : ℕ)
    {el : Expr (AOp) Γ (.list a)} {p : Expr (AOp) (a :: Γ) .bool}
    {ElemOK : Env Γ → a.denote → Prop} {Bl Bp : ℕ} (hKc : Fits w Kc) (hl : SOK P (RE el)
      (fun ρ (v : List a.denote) => (v.take Kc).length ≤ Mc ∧ ∀ x ∈ v.take Kc, ElemOK ρ x) Bl)
    (hp : SOK (fun ρ' => P (envTl ρ') ∧ ElemOK (envTl ρ') (envHd ρ')) (RE p) (fun _ _ => True) Bp) :
    SOK P (RE (.findB Kc el p))
      (fun ρ y => ∀ x, y = some x → ElemOK ρ x) (Bl + Mc * Bp) := by
  by_cases hq : LQF (.findB Kc el p)
  · have hq12 : LQF el ∧
        LQF p := by
      simpa only [LiftQFree, liftReX, inlOpsE, qFree, Bool.and_eq_true] using hq
    refine liftReE_of_qFree (.findB Kc el p) hq ?_ ?_ ?_
    · intro ρ hP hρ
      have rl := qFree_extract hq12.1 hl hP hρ
      have hvl := exprFitsW_val w enc el ρ hρ rl.1
      exact ⟨hKc, rl.1, fun x hx =>
        (qFree_extract hq12.2 hp (ρ := .cons x ρ) ⟨hP, rl.2.1.2 x hx⟩ ⟨hvl.2 x (List.mem_of_mem_take hx), hρ⟩).1⟩
    · intro ρ hP hρ x hx
      exact (qFree_extract hq12.1 hl hP hρ).2.1.2 x (List.mem_of_find?_eq_some hx)
    · intro ρ hP hρ
      have rl := qFree_extract hq12.1 hl hP hρ
      have hvl := exprFitsW_val w enc el ρ hρ rl.1
      refine Nat.add_le_add rl.2.2 ?_
      change (((el.eval ρ).take Kc).map _).sum ≤ Mc * Bp
      exact (sum_map_le_const' Bp ((el.eval ρ).take Kc) _ fun x hx =>
        (qFree_extract hq12.2 hp (ρ := .cons x ρ) ⟨hP, rl.2.1.2 x hx⟩
          ⟨hvl.2 x (List.mem_of_mem_take hx), hρ⟩).2.2).trans
        (Nat.mul_le_mul_right Bp rl.2.1.1)
  · have hel := lE_noSamp (K := K) (decT := decT) (I := I) el
    have hp1 := lE_noSamp (K := K) (decT := decT) (I := I) p
    have hpw := noSamp_lift1 (b := .list a) _ hp1
    have hcomp : RE (.findB Kc el p) = .bind (RE el) (.findM Kc (.var .zero) ((RE p).renameM
              (liftRen (fun ⦃_⦄ v => .succ v)))) := by
      refine (reSamp_drop_eq (I := I) hw0 (lE_guardQ (I := I) (.findB Kc el p) _ rfl hq) _
        (by simp [noSamp, hel, hpw])).trans ?_
      change Comp.bind _ (Comp.findM Kc (.var .zero) _) = _
      congr 1; congr 1
      exact reSamp_drop_ren hw0 (Δ := a :: .list a :: Γ) (liftRen (fun _ v => .succ v)) _ hp1 hpw
    rw [hcomp]
    refine SessOK.bind hl
      ((SessOK.findM (w := w) (enc := enc) (A := A) (W := Wd) Kc Mc (.var .zero) _
        (Bl := 0) (ElemOK := fun ρ' x => ElemOK (envTl ρ') x) hKc
        (fun ρ' h _ => ⟨by trivial, le_rfl, by rw [env_eval_var0]; exact h.2.1,
          by rw [env_eval_var0]; exact h.2.2⟩)
        (hp.renameM (liftRen (fun ⦃_⦄ v => .succ v)) fun ρ'' h hρ'' => by
          rcases ρ'' with _ | ⟨x, _ | ⟨_, ρ⟩⟩
          exact ⟨.cons x ρ, ⟨h.1.1, h.2⟩, ⟨hρ''.1, hρ''.2.2⟩,
            fun _ v => by cases v <;> rfl, fun _ _ => trivial⟩)) <~ (Nat.zero_add _).le)

theorem liftReE_anyB {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop} (Kc Mc : ℕ)
    {el : Expr (AOp) Γ (.list a)} {p : Expr (AOp) (a :: Γ) .bool}
    {ElemOK : Env Γ → a.denote → Prop} {Bl Bp : ℕ} (hKc : Fits w Kc) (hl : SOK P (RE el)
      (fun ρ (v : List a.denote) => (v.take Kc).length ≤ Mc ∧ ∀ x ∈ v.take Kc, ElemOK ρ x) Bl)
    (hp : SOK (fun ρ' => P (envTl ρ') ∧ ElemOK (envTl ρ') (envHd ρ')) (RE p) (fun _ _ => True) Bp) :
    SOK P (RE (.anyB Kc el p))
      (fun _ _ => True) (Bl + Mc * Bp) := by
  by_cases hq : LQF (.anyB Kc el p)
  · have hq12 : LQF el ∧
        LQF p := by
      simpa only [LiftQFree, liftReX, inlOpsE, qFree, Bool.and_eq_true] using hq
    refine liftReE_of_qFree (.anyB Kc el p) hq ?_ (fun _ _ _ => trivial) ?_
    · intro ρ hP hρ
      have rl := qFree_extract hq12.1 hl hP hρ
      have hvl := exprFitsW_val w enc el ρ hρ rl.1
      exact ⟨hKc, rl.1, fun x hx =>
        (qFree_extract hq12.2 hp (ρ := .cons x ρ) ⟨hP, rl.2.1.2 x hx⟩ ⟨hvl.2 x (List.mem_of_mem_take hx), hρ⟩).1⟩
    · intro ρ hP hρ
      have rl := qFree_extract hq12.1 hl hP hρ
      have hvl := exprFitsW_val w enc el ρ hρ rl.1
      refine Nat.add_le_add rl.2.2 ?_
      change (((el.eval ρ).take Kc).map _).sum ≤ Mc * Bp
      exact (sum_map_le_const' Bp ((el.eval ρ).take Kc) _ fun x hx =>
        (qFree_extract hq12.2 hp (ρ := .cons x ρ) ⟨hP, rl.2.1.2 x hx⟩
          ⟨hvl.2 x (List.mem_of_mem_take hx), hρ⟩).2.2).trans
        (Nat.mul_le_mul_right Bp rl.2.1.1)
  · have hel := lE_noSamp (K := K) (decT := decT) (I := I) el
    have hp1 := lE_noSamp (K := K) (decT := decT) (I := I) p
    have hpw := noSamp_lift1 (b := .list a) _ hp1
    have hcomp : RE (.anyB Kc el p) = .bind (RE el) (.anyM Kc (.var .zero) ((RE p).renameM
              (liftRen (fun ⦃_⦄ v => .succ v)))) := by
      refine (reSamp_drop_eq (I := I) hw0 (lE_guardQ (I := I) (.anyB Kc el p) _ rfl hq) _
        (by simp [noSamp, hel, hpw])).trans ?_
      change Comp.bind _ (Comp.anyM Kc (.var .zero) _) = _
      congr 1; congr 1
      exact reSamp_drop_ren hw0 (Δ := a :: .list a :: Γ) (liftRen (fun _ v => .succ v)) _ hp1 hpw
    rw [hcomp]
    refine SessOK.bind hl
      ((SessOK.anyM (w := w) (enc := enc) (A := A) (W := Wd) Kc Mc (.var .zero) _
        (Bl := 0) (ElemOK := fun ρ' x => ElemOK (envTl ρ') x) hKc
        (fun ρ' h _ => ⟨by trivial, le_rfl, by rw [env_eval_var0]; exact h.2.1,
          by rw [env_eval_var0]; exact h.2.2⟩)
        (hp.renameM (liftRen (fun ⦃_⦄ v => .succ v)) fun ρ'' h hρ'' => by
          rcases ρ'' with _ | ⟨x, _ | ⟨_, ρ⟩⟩
          exact ⟨.cons x ρ, ⟨h.1.1, h.2⟩, ⟨hρ''.1, hρ''.2.2⟩,
            fun _ v => by cases v <;> rfl, fun _ _ => trivial⟩)) <~ (Nat.zero_add _).le)

/-- `foldrB` for `liftReE` when the `foldrB` is NOT `qFree` (e.g. `skipFold1` in `fsRecvExpr`). -/
theorem liftReE_foldrB_notQFree {Γ : List (Ty (atomicSig ℓ Pt))} {a u : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (Kc : ℕ) {el : Expr (AOp) Γ (.list a)} {ez : Expr (AOp) Γ u}
    {f : Expr (AOp) (a :: u :: Γ) u} {ElemOK : Env Γ → a.denote → Prop} {Inv : Env Γ → ℕ → u.denote → Prop}
    {Bl Bz Bf : ℕ} (hnq : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (RX (.foldrB Kc el ez f)) = false)
    (hKc : Fits w Kc) (hKc1 : ∀ j, j ≤ Kc → Fits w j) (hl : SOK P (RE el)
      (fun ρ (v : List a.denote) => ∀ x ∈ v.take Kc, ElemOK ρ x) Bl)
    (hz : SOK P (RE ez) (fun ρ v => Inv ρ 0 v) Bz) (hf : ∀ j < Kc, SOK
        (fun ρ' => P (envTl (envTl ρ')) ∧ ElemOK (envTl (envTl ρ')) (envHd ρ') ∧
          Inv (envTl (envTl ρ')) j (envHd (envTl ρ')))
        (RE f)
        (fun ρ' y => Inv (envTl (envTl ρ')) (j + 1) y) Bf) :
    SOK P (RE (.foldrB Kc el ez f))
      (fun ρ y => ∃ n ≤ Kc, Inv ρ n y) (Bl + (Bz + Kc * Bf)) := by
  have hel := lE_noSamp (K := K) (decT := decT) (I := I) el
  have hez := lE_noSamp (K := K) (decT := decT) (I := I) ez
  have hf1 := lE_noSamp (K := K) (decT := decT) (I := I) f
  have hezw := noSamp_wk2 (a := .list a) (b := .list a) _ hez
  have hfw := noSamp_lift2 (c0 := u) (c1 := .list a) (c2 := .list a) _ hf1
  have hcomp : RE (.foldrB Kc el ez f) = .bind (RE el)
        (.bind (.foldM Kc (.var .zero) .nil (.ret (.cons (.var .zero) (.var (.succ .zero))))) (.bind (RE ez).wk2
            (.foldM Kc (.var (.succ .zero)) (.var .zero) ((RE f).renameM
                (liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ (.succ v))))))))) := by
    refine (reSamp_drop_eq (I := I) hw0
      (lE_guardQ (I := I) (.foldrB Kc el ez f) _ rfl (Bool.eq_false_iff.mp hnq)) _
      (by simp [noSamp, hel, hezw, hfw])).trans ?_
    change Comp.bind _ (Comp.bind _ (Comp.bind _ (Comp.foldM _ _ _ _))) = _
    congr 1; congr 1; congr 1
    · exact reSamp_drop_ren hw0 (Δ := .list a :: .list a :: Γ)
        (fun _ v => .succ (.succ v)) _ hez hezw
    · congr 1
      exact reSamp_drop_ren hw0 (Δ := a :: u :: u :: .list a :: .list a :: Γ)
        (liftRen (liftRen (fun _ v => .succ (.succ (.succ v))))) _ hf1 hfw
  rw [hcomp]
  have hrev : SOK (fun ρ' : Env (.list a :: Γ) => P (envTl ρ') ∧ ∀ x ∈ (envHd ρ').take Kc, ElemOK (envTl ρ') x)
      (.foldM Kc (.var .zero) .nil (.ret (.cons (.var .zero) (.var (.succ .zero)))))
      (fun ρ' rev => rev.length ≤ Kc ∧ ∀ x ∈ rev, ElemOK (envTl ρ') x) 0 := by
    refine (SessOK.foldM (w := w) (enc := enc) (A := A) (W := Wd) (Bl := 0) (Bz := 0) (Bf := 0)
      Kc (.var .zero) .nil
      (.ret (.cons (.var .zero) (.var (.succ .zero))))
      (ElemOK := fun ρ' x => ElemOK (envTl ρ') x)
      (Inv := fun ρ' j acc => acc.length = j ∧ ∀ x ∈ acc, ElemOK (envTl ρ') x)
      hKc
      (fun ρ' h _ => ⟨by trivial, le_rfl, by rw [env_eval_var0]; exact h.2⟩)
      (fun _ _ _ => ⟨by trivial, le_rfl, rfl, fun _ hx => (List.not_mem_nil hx).elim⟩)
      (fun j hj => SessOK.ret A Wd (e := .cons (.var .zero) (.var (.succ .zero)))
        (fun ρ'' h _ => ⟨trivial, trivial, by
          rcases ρ'' with _ | ⟨_, _ | ⟨acc, _⟩⟩
          change acc.length + 1 < 2 ^ w
          have hacc : acc.length = j := h.2.2.1
          rw [hacc]; exact hKc1 (j + 1) (by omega)⟩)
        (fun ρ'' h _ => by
          rcases ρ'' with _ | ⟨x, _ | ⟨acc, _⟩⟩
          exact ⟨by have hacc : acc.length = j := h.2.2.1; change acc.length + 1 = j + 1; omega,
            fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz
            · exact h.2.1
            · exact h.2.2.2 z hz⟩)
        (fun _ _ _ => le_rfl))).conseq
      (fun _ h => h)
      (fun _ y _ hy => ⟨by rw [hy.1]; exact Nat.min_le_left _ _, hy.2⟩)
      (by simp)
  have hstep : SOK
      (fun ρ3 : Env (u :: .list a :: .list a :: Γ) =>
        P (envTl (envTl (envTl ρ3))) ∧
        ((envHd (envTl ρ3)).length ≤ Kc ∧ ∀ x ∈ envHd (envTl ρ3), ElemOK (envTl (envTl (envTl ρ3))) x) ∧
        Inv (envTl (envTl (envTl ρ3))) 0 (envHd ρ3))
      (.foldM Kc (.var (.succ .zero)) (.var .zero) ((RE f).renameM
          (liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ (.succ v)))))))
      (fun ρ3 y => ∃ n ≤ Kc, Inv (envTl (envTl (envTl ρ3))) n y) (Kc * Bf) := by
    refine (SessOK.foldM (w := w) (enc := enc) (A := A) (W := Wd) (Bl := 0) (Bz := 0) (Bf := Bf)
      Kc (.var (.succ .zero)) (.var .zero) _
      (ElemOK := fun ρ3 x => ElemOK (envTl (envTl (envTl ρ3))) x)
      (Inv := fun ρ3 j acc => Inv (envTl (envTl (envTl ρ3))) j acc)
      hKc
      (fun ρ3 h _ => ⟨by trivial, le_rfl, fun x hx => by
        rw [env_eval_var1] at hx; exact h.2.1.2 x (List.mem_of_mem_take hx)⟩)
      (fun ρ3 h _ => ⟨by trivial, le_rfl, by rw [env_eval_var0]; exact h.2.2⟩)
      (fun j hj => (hf j hj).renameM _ fun ρ'' h hρ'' => by
        rcases ρ'' with _ | ⟨x, _ | ⟨acc, _ | ⟨z0, _ | ⟨rev, _ | ⟨orig, ρ⟩⟩⟩⟩⟩
        exact ⟨.cons x (.cons acc ρ), ⟨h.1.1, h.2.1, h.2.2⟩, ⟨hρ''.1, hρ''.2.1, hρ''.2.2.2.2.2⟩,
          fun _ v => by rcases v with _ | (_ | v) <;> rfl, fun _ hy => hy⟩)).conseq
      (fun _ h => h)
      (fun _ y _ hy => ⟨min Kc _, Nat.min_le_left _ _, hy⟩)
      (by simp)
  have hinner : SOK
      (fun ρ2 : Env (.list a :: .list a :: Γ) =>
        (P (envTl (envTl ρ2)) ∧ ∀ x ∈ (envHd (envTl ρ2)).take Kc, ElemOK (envTl (envTl ρ2)) x) ∧
        (envHd ρ2).length ≤ Kc ∧ ∀ x ∈ envHd ρ2, ElemOK (envTl (envTl ρ2)) x)
      (.bind (RE ez).wk2 (.foldM Kc (.var (.succ .zero)) (.var .zero) ((RE f).renameM
            (liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ (.succ v))))))))
      (fun ρ2 y => ∃ n ≤ Kc, Inv (envTl (envTl ρ2)) n y) (Bz + Kc * Bf) :=
    SessOK.bind ((sessOK_wk2 hz).conseq (fun _ h => h.1.1) (fun _ _ _ hy => hy) le_rfl)
      (hstep.conseq (fun _ h => ⟨h.1.1.1, h.1.2, h.2⟩) (fun _ _ _ hy => hy) le_rfl)
  have hmid := SessOK.bind (Qb := fun ρ' y => ∃ n ≤ Kc, Inv (envTl ρ') n y) hrev hinner
  exact (SessOK.bind hl hmid) <~ (by omega)

/-! ### Operator rules: pure vs tabled (`ptEnc`, `sym`, `grp`) -/

/-- Pure `AtomicPureOp` node (`Sum.inl (Sum.inl p)`): stays an op (never tabled in `sessTblL`). -/
theorem liftReE_op_pure {Γ : List (Ty (atomicSig ℓ Pt))} (p : AtomicPureOp) {P : Env Γ → Prop}
    {a : Expr (AOp) Γ (AtomicPureOp.dom ℓ Pt p)} {Qa : Env Γ → (AtomicPureOp.dom ℓ Pt p).denote → Prop}
    {Q : Env Γ → (AtomicPureOp.cod ℓ Pt p).denote → Prop} {Ba Bo : ℕ} (ha : SOK P (RE a) Qa Ba)
    (hfit : ∀ ρ x, P ρ → Qa ρ x → ValFitsW w enc (AtomicPureOp.dom ℓ Pt p) x →
      ValFitsW w enc (AtomicPureOp.cod ℓ Pt p) ((AOp).eval (Sum.inl (Sum.inl p)) x) ∧
      Fits w (opFitsK * w * ((AOp).ioW (Sum.inl (Sum.inl p)) x + 1)) ∧
      Wd.f (Sum.inl (Sum.inl (Sum.inl (Sum.inl p)))) x ≤ Bo ∧
      Q ρ ((AOp).eval (Sum.inl (Sum.inl p)) x)) :
    SOK P (RE (Expr.op (O := AOp) (Sum.inl (Sum.inl p)) a))
      Q (Ba + Bo) := by
  let op : (AOp).Op := Sum.inl (Sum.inl p)
  let ops : (SOp).Op := Sum.inl (Sum.inl op)
  by_cases hq : LQF (.op op a)
  · have hqa : LQF a := by
      have hq' := hq
      simp only [LiftQFree, liftReX, inlOpsE, qFree, Bool.and_eq_true] at hq'
      exact hq'.2
    refine liftReE_of_qFree (.op op a) hq ?_ ?_ ?_
    · intro ρ hp hρ
      have ra := qFree_extract hqa ha hp hρ
      have hfp := hfit ρ (a.eval ρ) hp ra.2.1 (exprFitsW_val w enc a ρ hρ ra.1)
      exact ⟨ra.1, hfp.1, hfp.2.1⟩
    · intro ρ hp hρ
      have ra := qFree_extract hqa ha hp hρ
      exact (hfit ρ (a.eval ρ) hp ra.2.1 (exprFitsW_val w enc a ρ hρ ra.1)).2.2.2
    · intro ρ hp hρ
      have ra := qFree_extract hqa ha hp hρ
      exact Nat.add_le_add ra.2.2 (hfit ρ (a.eval ρ) hp ra.2.1 (exprFitsW_val w enc a ρ hρ ra.1)).2.2.1
  · have hcomp : RE (.op op a) =
        .bind (RE a) (.ret (.op ops (.var .zero))) := by
      refine liftReE_un_eq hw0 a (.op op a) (.op ops (.var .zero)) hq ?_
      change liftE _ _ _ _ (.op ops _) = _
      simp [liftE, ops, op, sessTblL, Computational.Proofs.ReductionDsl.OpQuerySess.sessTbl,
        Computational.Proofs.ReductionDsl.OpQuerySess.fig8Tbl,
        Computational.Proofs.ReductionDsl.OpQuerySess.fsTbl,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none']
      rfl
    rw [hcomp]
    refine SessOK.bind ha (SessOK.ret A Wd (e := .op ops (.var .zero))
      (fun ρ h hρ => by
        rcases ρ with _ | ⟨x, ρ⟩
        have hfp := hfit ρ x h.1 h.2 hρ.1
        exact ⟨trivial, hfp.1, hfp.2.1⟩)
      (fun ρ h hρ => by
        rcases ρ with _ | ⟨x, ρ⟩
        exact (hfit ρ x h.1 h.2 hρ.1).2.2.2)
      (fun ρ h hρ => by
        rcases ρ with _ | ⟨x, ρ⟩
        exact (Nat.zero_add _).le.trans (hfit ρ x h.1 h.2 hρ.1).2.2.1))

private theorem liftReE_op_tabled {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {domT codT : Ty (atomicSig ℓ Pt)} (g : (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).Tag)
    (hdom : (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).dom g = domT)
    (hcod : (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).cod g = codT)
    {a : Expr AOp Γ domT} {eOp : Expr AOp Γ codT}
    {Qa : Env Γ → domT.denote → Prop} {Q : Env Γ → codT.denote → Prop} {Ba Bq : ℕ}
    (hcomp : RE eOp = .bind (RE a) (.bind (.query g (hdom ▸ .var .zero)) (.ret (hcod ▸ .var .zero))))
    (ha : SOK P (RE a) Qa Ba) (hwq : ∀ ρ x, P ρ → Qa ρ x → ValFitsW w enc domT x → Wd.q g (hdom ▸ x) ≤ Bq)
    (hans : ∀ ρ x y, P ρ → Qa ρ x → ValFitsW w enc domT x → A g (hdom ▸ x) y →
      ValFitsW w enc codT (hcod ▸ y) ∧ Q ρ (hcod ▸ y)) : SOK P (RE eOp) Q (Ba + Bq) := by
  subst hdom; subst hcod; rw [hcomp]
  exact SessOK.bind ha ((SessOK.bind (SessOK.query (w := w) (enc := enc) (A := A) (W := Wd) (g := g) (.var .zero)
      (Be := 0) (Bq := Bq) (Q := fun ρ y => Q (envTl ρ) y)
      (fun ρ h hρ => by rcases ρ with _ | ⟨x, ρ⟩; exact ⟨trivial, le_rfl, hwq ρ x h.1 h.2 hρ.1⟩)
      (fun ρ h hρ y hy => by rcases ρ with _ | ⟨x, ρ⟩; exact hans ρ x y h.1 h.2 hρ.1 hy))
    (SessOK.ret A Wd (e := .var .zero) (B := 0) (fun _ _ _ => trivial)
      (fun ρ h _ => by rcases ρ with _ | ⟨_, _⟩; exact h.2) (fun _ _ _ => le_rfl))) <~ (by simp only [Nat.zero_add, Nat.add_zero, le_rfl]))

/-- Tabled `ptEnc` op node. -/
theorem liftReE_op_ptEnc {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {a : Expr AOp Γ (.base .pt)} {Qa : Env Γ → Pt → Prop} {Q : Env Γ → PublicKey → Prop} {Ba Bq : ℕ}
    (ha : SOK P (RE a) Qa Ba) (hwq : ∀ ρ x, P ρ → Qa ρ x → ValFitsW w enc (.base .pt) x →
      Wd.q (Sum.inl ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl .ptEncPk)))), rfl⟩) x ≤ Bq)
    (hans : ∀ ρ x y, P ρ → Qa ρ x → ValFitsW w enc (.base .pt) x →
      A (Sum.inl ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl .ptEncPk)))), rfl⟩) x y →
        ValFitsW w enc (PK (ℓ := ℓ) (Pt := Pt)) y ∧ Q ρ y) :
    SOK P (RE (Expr.op (O := AOp) (Sum.inl (Sum.inr (Sum.inl .ptEncPk))) a)) Q (Ba + Bq) :=
  liftReE_op_tabled (Sum.inl ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl .ptEncPk)))), rfl⟩)
    rfl rfl rfl ha hwq hans

/-- Tabled `AtomicSymOp` node. -/
theorem liftReE_op_sym {Γ : List (Ty (atomicSig ℓ Pt))} (s : AtomicSymOp) {P : Env Γ → Prop}
    {a : Expr AOp Γ (AtomicSymOp.dom ℓ Pt s)} {Qa : Env Γ → (AtomicSymOp.dom ℓ Pt s).denote → Prop}
    {Q : Env Γ → (AtomicSymOp.cod ℓ Pt s).denote → Prop} {Ba Bq : ℕ} (ha : SOK P (RE a) Qa Ba)
    (hwq : ∀ ρ x, P ρ → Qa ρ x → ValFitsW w enc (AtomicSymOp.dom ℓ Pt s) x →
      Wd.q (Sum.inl ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr s)))), rfl⟩) x ≤ Bq)
    (hans : ∀ ρ x y, P ρ → Qa ρ x → ValFitsW w enc (AtomicSymOp.dom ℓ Pt s) x →
      A (Sum.inl ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr s)))), rfl⟩) x y →
        ValFitsW w enc (AtomicSymOp.cod ℓ Pt s) y ∧ Q ρ y) :
    SOK P (RE (Expr.op (O := AOp) (Sum.inl (Sum.inr (Sum.inr s))) a)) Q (Ba + Bq) :=
  liftReE_op_tabled (Sum.inl ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr s)))), rfl⟩)
    rfl rfl rfl ha hwq hans

/-- Tabled `AtomicGroupOp` node. -/
theorem liftReE_op_grp {Γ : List (Ty (atomicSig ℓ Pt))} (o : AtomicGroupOp) {P : Env Γ → Prop}
    {a : Expr AOp Γ (AtomicGroupOp.dom ℓ Pt o)} {Qa : Env Γ → (AtomicGroupOp.dom ℓ Pt o).denote → Prop}
    {Q : Env Γ → (AtomicGroupOp.cod ℓ Pt o).denote → Prop} {Ba Bq : ℕ} (ha : SOK P (RE a) Qa Ba)
    (hwq : ∀ ρ x, P ρ → Qa ρ x → ValFitsW w enc (AtomicGroupOp.dom ℓ Pt o) x →
      Wd.q (Sum.inl ⟨Sum.inl (Sum.inl (Sum.inr o)), rfl⟩) x ≤ Bq)
    (hans : ∀ ρ x y, P ρ → Qa ρ x → ValFitsW w enc (AtomicGroupOp.dom ℓ Pt o) x →
      A (Sum.inl ⟨Sum.inl (Sum.inl (Sum.inr o)), rfl⟩) x y →
        ValFitsW w enc (AtomicGroupOp.cod ℓ Pt o) y ∧ Q ρ y) :
    SOK P (RE (Expr.op (O := AOp) (Sum.inr o) a)) Q (Ba + Bq) :=
  liftReE_op_tabled (Sum.inl ⟨Sum.inl (Sum.inl (Sum.inr o)), rfl⟩) rfl rfl rfl ha hwq hans

/-! ### `liftReC` rules (unconditional in `qFree`) -/

theorem liftReC_ret_eq {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (AOp) Γ t) :
    RC (.ret e) = RE e := rfl

theorem liftReC_bind_ok {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop} {Bc Bk : ℕ}
    {c : Comp (AOp) (withAtomicSmp I) Γ a} {k : Comp (AOp) (withAtomicSmp I) (a :: Γ) b} (hc : SOK P (RC c) Qa Bc)
    (hk : SOK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (RC k) (fun ρ' y => Qb (envTl ρ') y) Bk) :
    SOK P (RC (.bind c k)) Qb (Bc + Bk) :=
  SessOK.bind hc hk

theorem liftReC_ite {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {b : Expr (AOp) Γ .bool} {c d : Comp (AOp) (withAtomicSmp I) Γ t}
    {Qb : Env Γ → Bool → Prop} {Q : Env Γ → t.denote → Prop} {Bb Bbody : ℕ} (hb : SOK P (RE b) Qb Bb)
    (hc : SOK (fun ρ => P ρ ∧ Qb ρ true) (RC c) Q Bbody) (hd : SOK (fun ρ => P ρ ∧ Qb ρ false) (RC d) Q Bbody) :
    SOK P (RC (.ite b c d)) Q
      (Bb + Bbody) := by
  by_cases hq : LQF b
  · have he : lC (K := K) (decT := decT) (I := I) (.ite b c d) =
        .ite (RX b) (lC (K := K) (decT := decT) (I := I) c)
          (lC (K := K) (decT := decT) (I := I) d) := by
      have hq' : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (RX b) = true := hq
      change (if qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (RX b) then _ else _) = _
      simp only [hq', ↓reduceIte]
    have hns : noSamp isSamplePt (Comp.ite (RX b) (lC (K := K) (decT := decT) (I := I) c)
          (lC (K := K) (decT := decT) (I := I) d)) = true := by
      simp [noSamp, lC_noSamp]
    have hcomp : RC (.ite b c d) = .ite (RX b) (RC c) (RC d) := reSamp_drop_eq (I := I) hw0 he _ hns
    rw [hcomp]
    refine { fits := ?_, post := ?_, dyn := ?_ }
    · intro ρ hp hρ
      have rb := qFree_extract hq hb hp hρ
      refine ⟨(exprFitsW_liftReX C K Dh encPt encT decT lam enc b ρ).mpr rb.1, ?_⟩
      rw [liftReX_eval]
      cases hx : b.eval ρ
      · exact hd.fits ρ ⟨hp, by simpa [hx] using rb.2.1⟩ hρ
      · exact hc.fits ρ ⟨hp, by simpa [hx] using rb.2.1⟩ hρ
    · intro ρ hp hρ y hy
      have rb := qFree_extract hq hb hp hρ
      dsimp only [wireEval] at hy
      rw [liftReX_eval] at hy
      cases hx : b.eval ρ
      · rw [hx] at hy; exact hd.post ρ ⟨hp, by simpa [hx] using rb.2.1⟩ hρ y hy
      · rw [hx] at hy; exact hc.post ρ ⟨hp, by simpa [hx] using rb.2.1⟩ hρ y hy
    · intro ρ hp hρ
      have rb := qFree_extract hq hb hp hρ
      exact SessLiftSOK.dynX_ite_le A Wd (RX b) _ _ ρ
        ((exprWork_liftReX C K Dh encPt encT decT lam Wd.f b ρ).trans_le rb.2.2)
        (fun hx => hc.dyn ρ ⟨hp, by rw [liftReX_eval] at hx; simpa [hx] using rb.2.1⟩ hρ)
        (fun hx => hd.dyn ρ ⟨hp, by rw [liftReX_eval] at hx; simpa [hx] using rb.2.1⟩ hρ)
  · have hb1 := lE_noSamp (K := K) (decT := decT) (I := I) b
    have hc1 := lC_noSamp (K := K) (decT := decT) (I := I) c
    have hd1 := lC_noSamp (K := K) (decT := decT) (I := I) d
    have hcw := noSamp_wk1 (a := .bool) _ hc1
    have hdw := noSamp_wk1 (a := .bool) _ hd1
    have hcomp : RC (.ite b c d) = .bind (RE b) (.ite (.var .zero) (RC c).wk1 (RC d).wk1) := by
      have he : lC (K := K) (decT := decT) (I := I) (.ite b c d) =
          .bind (lE (K := K) (decT := decT) (I := I) b)
            (.ite (.var .zero) (lC (K := K) (decT := decT) (I := I) c).wk1
              (lC (K := K) (decT := decT) (I := I) d).wk1) := by
        have hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (RX b) = false := Bool.eq_false_iff.mpr hq
        change (if qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (RX b) then _ else _) = _
        simp only [hqf, Bool.false_eq_true, ↓reduceIte]
      have hns : noSamp isSamplePt (.bind (lE (K := K) (decT := decT) (I := I) b) (.ite (.var .zero)
              (lC (K := K) (decT := decT) (I := I) c).wk1
              (lC (K := K) (decT := decT) (I := I) d).wk1)) = true := by
        simp [noSamp, hb1, hcw, hdw]
      refine (reSamp_drop_eq (I := I) hw0 he _ hns).trans ?_
      change Comp.bind _ (Comp.ite (.var .zero) _ _) = _
      congr 1; congr 1
      · exact reSamp_drop_ren hw0 (Δ := .bool :: Γ) (fun _ v => .succ v) _ hc1 hcw
      · exact reSamp_drop_ren hw0 (Δ := .bool :: Γ) (fun _ v => .succ v) _ hd1 hdw
    rw [hcomp]
    exact SessOK.bind hb
      ((SessOK.ite (w := w) (enc := enc) (A := A) (W := Wd) (b := .var .zero) (Bb := 0)
        (fun _ _ _ => ⟨by trivial, le_rfl⟩)
        ((sessOK_wk1 hc).conseq (fun ρ h => ⟨h.1.1, by
          have hv : envHd ρ = true := by rw [← env_eval_var0 ρ]; exact h.2
          simpa [hv] using h.1.2⟩) (fun _ _ _ hy => hy) le_rfl)
        ((sessOK_wk1 hd).conseq (fun ρ h => ⟨h.1.1, by
          have hv : envHd ρ = false := by rw [← env_eval_var0 ρ]; exact h.2
          simpa [hv] using h.1.2⟩) (fun _ _ _ hy => hy) le_rfl)) <~ (Nat.zero_add Bbody).le)

theorem liftReC_caseOpt {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {e : Expr (AOp) Γ (.opt a)} {n : Comp (AOp) (withAtomicSmp I) Γ t}
    {s : Comp (AOp) (withAtomicSmp I) (a :: Γ) t}
    {Qe : Env Γ → Option a.denote → Prop} {Qa : Env Γ → a.denote → Prop}
    {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ} (he : SOK P (RE e) Qe Be)
    (hSome : ∀ ρ x, P ρ → Qe ρ (some x) → Qa ρ x) (hn : SOK (fun ρ => P ρ ∧ Qe ρ none) (RC n) Q Bbody)
    (hs : SOK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (RC s) (fun ρ' y => Q (envTl ρ') y) Bbody) :
    SOK P (RC (.caseOpt e n s)) Q
      (Be + Bbody) := by
  by_cases hq : LQF e
  · have he0 : lC (K := K) (decT := decT) (I := I) (.caseOpt e n s) =
        .caseOpt (RX e) (lC (K := K) (decT := decT) (I := I) n)
          (lC (K := K) (decT := decT) (I := I) s) := by
      have hq' : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (RX e) = true := hq
      change (if qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (RX e) then _ else _) = _
      simp only [hq', ↓reduceIte]
    have hns : noSamp isSamplePt (Comp.caseOpt (RX e) (lC (K := K) (decT := decT) (I := I) n)
          (lC (K := K) (decT := decT) (I := I) s)) = true := by
      simp [noSamp, lC_noSamp]
    have hcomp : RC (.caseOpt e n s) = .caseOpt (RX e) (RC n) (RC s) := reSamp_drop_eq (I := I) hw0 he0 _ hns
    rw [hcomp]
    refine { fits := ?_, post := ?_, dyn := ?_ }
    · intro ρ hp hρ
      have re := qFree_extract hq he hp hρ
      have hve := exprFitsW_val w enc e ρ hρ re.1
      refine ⟨(exprFitsW_liftReX C K Dh encPt encT decT lam enc e ρ).mpr re.1, ?_⟩
      rw [liftReX_eval]
      cases hx : e.eval ρ with
      | none => exact hn.fits ρ ⟨hp, by simpa [hx] using re.2.1⟩ hρ
      | some x =>
        rw [hx] at hve
        exact hs.fits (.cons x ρ) ⟨hp, hSome ρ x hp (by simpa [hx] using re.2.1)⟩ ⟨hve, hρ⟩
    · intro ρ hp hρ y hy
      have re := qFree_extract hq he hp hρ
      have hve := exprFitsW_val w enc e ρ hρ re.1
      dsimp only [wireEval] at hy
      rw [liftReX_eval] at hy
      cases hx : e.eval ρ with
      | none =>
        rw [hx] at hy; exact hn.post ρ ⟨hp, by simpa [hx] using re.2.1⟩ hρ y hy
      | some x =>
        rw [hx] at hy hve
        exact hs.post (.cons x ρ) ⟨hp, hSome ρ x hp (by simpa [hx] using re.2.1)⟩ ⟨hve, hρ⟩ y hy
    · intro ρ hp hρ
      have re := qFree_extract hq he hp hρ
      have hve := exprFitsW_val w enc e ρ hρ re.1
      exact SessLiftSOK.dynX_caseOpt_le A Wd (RX e) _ _ ρ
        ((exprWork_liftReX C K Dh encPt encT decT lam Wd.f e ρ).trans_le re.2.2)
        (fun hx => hn.dyn ρ ⟨hp, by rw [liftReX_eval] at hx; simpa [hx] using re.2.1⟩ hρ)
        (fun x hx => by
          rw [liftReX_eval] at hx; rw [hx] at hve
          exact hs.dyn (.cons x ρ) ⟨hp, hSome ρ x hp (by simpa [hx] using re.2.1)⟩ ⟨hve, hρ⟩)
  · have he1 := lE_noSamp (K := K) (decT := decT) (I := I) e
    have hn1 := lC_noSamp (K := K) (decT := decT) (I := I) n
    have hs1 := lC_noSamp (K := K) (decT := decT) (I := I) s
    have hnw := noSamp_wk1 (a := .opt a) _ hn1
    have hsw := noSamp_lift1 (b := .opt a) _ hs1
    have hcomp : RC (.caseOpt e n s) = .bind (RE e) (.caseOpt (.var .zero) (RC n).wk1 ((RC s).renameM
              (liftRen (fun ⦃_⦄ v => .succ v)))) := by
      have he0 : lC (K := K) (decT := decT) (I := I) (.caseOpt e n s) =
          .bind (lE (K := K) (decT := decT) (I := I) e)
            (.caseOpt (.var .zero) (lC (K := K) (decT := decT) (I := I) n).wk1
              ((lC (K := K) (decT := decT) (I := I) s).renameM
                (liftRen (fun ⦃_⦄ v => .succ v)))) := by
        have hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (RX e) = false := Bool.eq_false_iff.mpr hq
        change (if qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (RX e) then _ else _) = _
        simp only [hqf, Bool.false_eq_true, ↓reduceIte]
      have hns : noSamp isSamplePt (.bind (lE (K := K) (decT := decT) (I := I) e) (.caseOpt (.var .zero)
              (lC (K := K) (decT := decT) (I := I) n).wk1
              ((lC (K := K) (decT := decT) (I := I) s).renameM
                (liftRen (fun ⦃_⦄ v => .succ v))))) = true := by
        simp [noSamp, he1, hnw, hsw]
      refine (reSamp_drop_eq (I := I) hw0 he0 _ hns).trans ?_
      change Comp.bind _ (Comp.caseOpt (.var .zero) _ _) = _
      congr 1; congr 1
      · exact reSamp_drop_ren hw0 (Δ := .opt a :: Γ) (fun _ v => .succ v) _ hn1 hnw
      · exact reSamp_drop_ren hw0 (Δ := a :: .opt a :: Γ) (liftRen (fun _ v => .succ v)) _ hs1 hsw
    rw [hcomp]
    refine SessOK.bind he
      ((SessOK.caseOpt (w := w) (enc := enc) (A := A) (W := Wd) (e := .var .zero) (Be := 0)
        (Qa := fun ρ' x => Qa (envTl ρ') x)
        (fun ρ' h _ => ⟨by trivial, le_rfl, fun x hx => by
          have hv : envHd ρ' = some x := by rw [← env_eval_var0 ρ']; exact hx
          exact hSome _ x h.1 (by simpa [hv] using h.2)⟩)
        ((sessOK_wk1 hn).conseq
          (fun ρ' h => ⟨h.1.1, by
            have hv : envHd ρ' = none := by rw [← env_eval_var0 ρ']; exact h.2
            simpa [hv] using h.1.2⟩)
          (fun _ _ _ hy => hy) le_rfl)
        (hs.renameM (liftRen (fun ⦃_⦄ v => .succ v)) fun ρ'' h hρ'' => by
          rcases ρ'' with _ | ⟨x, _ | ⟨_, ρ⟩⟩
          exact ⟨.cons x ρ, ⟨h.1.1, h.2⟩, ⟨hρ''.1, hρ''.2.2⟩,
            fun _ v => by cases v <;> rfl, fun _ hy => hy⟩)) <~ (Nat.zero_add Bbody).le)

theorem liftReC_caseSum {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {e : Expr (AOp) Γ (.sum a b)} {l : Comp (AOp) (withAtomicSmp I) (a :: Γ) t}
    {r : Comp (AOp) (withAtomicSmp I) (b :: Γ) t} {Qe : Env Γ → a.denote ⊕ b.denote → Prop}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop} {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ}
    (he : SOK P (RE e) Qe Be) (hInl : ∀ ρ x, P ρ → Qe ρ (Sum.inl x) → Qa ρ x)
    (hInr : ∀ ρ y, P ρ → Qe ρ (Sum.inr y) → Qb ρ y) (hl : SOK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (RC l) (fun ρ' z => Q (envTl ρ') z) Bbody)
    (hr : SOK (fun ρ' => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ')) (RC r) (fun ρ' z => Q (envTl ρ') z) Bbody) :
    SOK P (RC (.caseSum e l r)) Q
      (Be + Bbody) := by
  by_cases hq : LQF e
  · have he0 : lC (K := K) (decT := decT) (I := I) (.caseSum e l r) =
        .caseSum (RX e) (lC (K := K) (decT := decT) (I := I) l)
          (lC (K := K) (decT := decT) (I := I) r) := by
      have hq' : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (RX e) = true := hq
      change (if qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (RX e) then _ else _) = _
      simp only [hq', ↓reduceIte]
    have hns : noSamp isSamplePt (Comp.caseSum (RX e) (lC (K := K) (decT := decT) (I := I) l)
          (lC (K := K) (decT := decT) (I := I) r)) = true := by
      simp [noSamp, lC_noSamp]
    have hcomp : RC (.caseSum e l r) = .caseSum (RX e) (RC l) (RC r) := reSamp_drop_eq (I := I) hw0 he0 _ hns
    rw [hcomp]
    refine { fits := ?_, post := ?_, dyn := ?_ }
    · intro ρ hp hρ
      have re := qFree_extract hq he hp hρ
      have hve := exprFitsW_val w enc e ρ hρ re.1
      refine ⟨(exprFitsW_liftReX C K Dh encPt encT decT lam enc e ρ).mpr re.1, ?_⟩
      rw [liftReX_eval]
      cases hx : e.eval ρ with
      | inl x =>
        rw [hx] at hve
        exact hl.fits (.cons x ρ) ⟨hp, hInl ρ x hp (by simpa [hx] using re.2.1)⟩ ⟨hve, hρ⟩
      | inr y =>
        rw [hx] at hve
        exact hr.fits (.cons y ρ) ⟨hp, hInr ρ y hp (by simpa [hx] using re.2.1)⟩ ⟨hve, hρ⟩
    · intro ρ hp hρ z hz
      have re := qFree_extract hq he hp hρ
      have hve := exprFitsW_val w enc e ρ hρ re.1
      dsimp only [wireEval] at hz
      rw [liftReX_eval] at hz
      cases hx : e.eval ρ with
      | inl x =>
        rw [hx] at hz hve
        exact hl.post (.cons x ρ) ⟨hp, hInl ρ x hp (by simpa [hx] using re.2.1)⟩ ⟨hve, hρ⟩ z hz
      | inr y =>
        rw [hx] at hz hve
        exact hr.post (.cons y ρ) ⟨hp, hInr ρ y hp (by simpa [hx] using re.2.1)⟩ ⟨hve, hρ⟩ z hz
    · intro ρ hp hρ
      have re := qFree_extract hq he hp hρ
      have hve := exprFitsW_val w enc e ρ hρ re.1
      exact SessLiftSOK.dynX_caseSum_le A Wd (RX e) _ _ ρ
        ((exprWork_liftReX C K Dh encPt encT decT lam Wd.f e ρ).trans_le re.2.2)
        (fun x hx => by
          rw [liftReX_eval] at hx; rw [hx] at hve
          exact hl.dyn (.cons x ρ) ⟨hp, hInl ρ x hp (by simpa [hx] using re.2.1)⟩ ⟨hve, hρ⟩)
        (fun y hy => by
          rw [liftReX_eval] at hy; rw [hy] at hve
          exact hr.dyn (.cons y ρ) ⟨hp, hInr ρ y hp (by simpa [hy] using re.2.1)⟩ ⟨hve, hρ⟩)
  · have he1 := lE_noSamp (K := K) (decT := decT) (I := I) e
    have hl1 := lC_noSamp (K := K) (decT := decT) (I := I) l
    have hr1 := lC_noSamp (K := K) (decT := decT) (I := I) r
    have hlw := noSamp_lift1 (b := .sum a b) _ hl1
    have hrw := noSamp_lift1 (b := .sum a b) _ hr1
    have hcomp : RC (.caseSum e l r) = .bind (RE e) (.caseSum (.var .zero) ((RC l).renameM
              (liftRen (fun ⦃_⦄ v => .succ v)))
            ((RC r).renameM
              (liftRen (fun ⦃_⦄ v => .succ v)))) := by
      have he0 : lC (K := K) (decT := decT) (I := I) (.caseSum e l r) =
          .bind (lE (K := K) (decT := decT) (I := I) e)
            (.caseSum (.var .zero) ((lC (K := K) (decT := decT) (I := I) l).renameM
                (liftRen (fun ⦃_⦄ v => .succ v)))
              ((lC (K := K) (decT := decT) (I := I) r).renameM
                (liftRen (fun ⦃_⦄ v => .succ v)))) := by
        have hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (RX e) = false := Bool.eq_false_iff.mpr hq
        change (if qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (RX e) then _ else _) = _
        simp only [hqf, Bool.false_eq_true, ↓reduceIte]
      have hns : noSamp isSamplePt (.bind (lE (K := K) (decT := decT) (I := I) e) (.caseSum (.var .zero)
              ((lC (K := K) (decT := decT) (I := I) l).renameM (liftRen (fun ⦃_⦄ v => .succ v)))
              ((lC (K := K) (decT := decT) (I := I) r).renameM
                (liftRen (fun ⦃_⦄ v => .succ v))))) = true := by
        simp [noSamp, he1, hlw, hrw]
      refine (reSamp_drop_eq (I := I) hw0 he0 _ hns).trans ?_
      change Comp.bind _ (Comp.caseSum (.var .zero) _ _) = _
      congr 1; congr 1
      · exact reSamp_drop_ren hw0 (Δ := a :: .sum a b :: Γ)
          (liftRen (fun _ v => .succ v)) _ hl1 hlw
      · exact reSamp_drop_ren hw0 (Δ := b :: .sum a b :: Γ)
          (liftRen (fun _ v => .succ v)) _ hr1 hrw
    rw [hcomp]
    refine SessOK.bind he
      ((SessOK.caseSum (w := w) (enc := enc) (A := A) (W := Wd) (e := .var .zero) (Be := 0)
        (Qa := fun ρ' x => Qa (envTl ρ') x) (Qb := fun ρ' y => Qb (envTl ρ') y)
        (fun ρ' h _ => ⟨by trivial, le_rfl,
          fun x hx => by
            have hv : envHd ρ' = Sum.inl x := by rw [← env_eval_var0 ρ']; exact hx
            exact hInl _ x h.1 (by simpa [hv] using h.2),
          fun y hy => by
            have hv : envHd ρ' = Sum.inr y := by rw [← env_eval_var0 ρ']; exact hy
            exact hInr _ y h.1 (by simpa [hv] using h.2)⟩)
        (hl.renameM (liftRen (fun ⦃_⦄ v => .succ v)) fun ρ'' h hρ'' => by
          rcases ρ'' with _ | ⟨x, _ | ⟨_, ρ⟩⟩
          exact ⟨.cons x ρ, ⟨h.1.1, h.2⟩, ⟨hρ''.1, hρ''.2.2⟩, fun _ v => by cases v <;> rfl, fun _ hy => hy⟩)
        (hr.renameM (liftRen (fun ⦃_⦄ v => .succ v)) fun ρ'' h hρ'' => by
          rcases ρ'' with _ | ⟨y, _ | ⟨_, ρ⟩⟩
          exact ⟨.cons y ρ, ⟨h.1.1, h.2⟩, ⟨hρ''.1, hρ''.2.2⟩,
            fun _ v => by cases v <;> rfl, fun _ hy => hy⟩)) <~ (Nat.zero_add Bbody).le)

theorem liftReC_query {Γ : List (Ty (atomicSig ℓ Pt))} (g : I.Tag) {P : Env Γ → Prop} {e : Expr (AOp) Γ (I.dom g)}
    {Qe : Env Γ → (I.dom g).denote → Prop} {Q : Env Γ → (I.cod g).denote → Prop} {Be Bq : ℕ}
    (he : SOK P (RE e) Qe Be) (hwq : ∀ ρ x, P ρ → Qe ρ x → ValFitsW w enc (I.dom g) x →
      Wd.q (Sum.inr (Sum.inr g)) x ≤ Bq)
    (hans : ∀ ρ x y, P ρ → Qe ρ x → ValFitsW w enc (I.dom g) x →
      A (Sum.inr (Sum.inr g)) x y → ValFitsW w enc (I.cod g) y ∧ Q ρ y) :
    SOK P
      (RC
        (Comp.query (I := withAtomicSmp I) g e)) Q (Be + Bq) := by
  let gg : (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).Tag :=
    Sum.inr (Sum.inr g)
  by_cases hq : LQF e
  · have he0 : lC (K := K) (decT := decT) (I := I) (Comp.query (I := withAtomicSmp I) g e) =
        Comp.query (I := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
          (Sum.inr (Sum.inr g)) (RX e) := by
      have hq' : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (RX e) = true := hq
      change (if qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (RX e) then _ else _) = _
      simp only [hq', ↓reduceIte]
      rfl
    have hcomp : RC (Comp.query (I := withAtomicSmp I) g e) = .query gg (RX e) :=
      reSamp_drop_eq (I := I) hw0 he0 _ rfl
    rw [hcomp]
    refine SessOK.query (w := w) (enc := enc) (A := A) (W := Wd)
      (g := Sum.inr (Sum.inr g)) (RX e) (Be := Be) (Bq := Bq)
      (fun ρ hp hρ => by
        have re := qFree_extract hq he hp hρ
        have hve := exprFitsW_val w enc e ρ hρ re.1
        refine ⟨(exprFitsW_liftReX C K Dh encPt encT decT lam enc e ρ).mpr re.1,
          (exprWork_liftReX C K Dh encPt encT decT lam Wd.f e ρ).trans_le re.2.2, ?_⟩
        have hev : (RX e).eval ρ = e.eval ρ := liftReX_eval C K Dh encPt encT decT lam e ρ
        change Wd.q (Sum.inr (Sum.inr g)) _ ≤ Bq
        erw [hev]
        exact hwq ρ (e.eval ρ) hp re.2.1 hve)
      (fun ρ hp hρ y hy => by
        have re := qFree_extract hq he hp hρ
        have hve := exprFitsW_val w enc e ρ hρ re.1
        have hev : (RX e).eval ρ = e.eval ρ := liftReX_eval C K Dh encPt encT decT lam e ρ
        erw [hev] at hy
        exact hans ρ (e.eval ρ) y hp re.2.1 hve hy)
  · have he1 := lE_noSamp (K := K) (decT := decT) (I := I) e
    have he0 : lC (K := K) (decT := decT) (I := I) (Comp.query (I := withAtomicSmp I) g e) =
        .bind (lE (K := K) (decT := decT) (I := I) e)
          (Comp.query (I := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
            (Sum.inr (Sum.inr g)) (.var .zero)) := by
      have hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (RX e) = false := Bool.eq_false_iff.mpr hq
      change (if qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (RX e) then _ else _) = _
      simp only [hqf, Bool.false_eq_true, ↓reduceIte]
    have hns : noSamp isSamplePt (.bind (lE (K := K) (decT := decT) (I := I) e)
          (Comp.query (I := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
            (Sum.inr (Sum.inr g)) (.var .zero))) = true := by
      simp [noSamp, he1]
    have hcomp : RC (Comp.query (I := withAtomicSmp I) g e) = .bind (RE e) (.query gg (.var .zero)) :=
      reSamp_drop_eq (I := I) hw0 he0 _ hns
    rw [hcomp]
    refine SessOK.bind he
      ((SessOK.query (w := w) (enc := enc) (A := A) (W := Wd) gg (.var .zero) (Be := 0) (Bq := Bq)
        (fun ρ h hρ => by
          rcases ρ with _ | ⟨x, ρ⟩; exact ⟨by trivial, le_rfl, hwq ρ x h.1 h.2 hρ.1⟩)
        (fun ρ h hρ y hy => by rcases ρ with _ | ⟨x, ρ⟩; exact hans ρ x y h.1 h.2 hρ.1 hy)) <~ (Nat.zero_add Bq).le)

theorem liftReC_sample_pt {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} {e : Expr (AOp) Γ .unit}
    {Qe : Env Γ → Unit → Prop} {Q : Env Γ → Pt → Prop} {Be Bq : ℕ} (he : SOK P (RE e) Qe Be) (hwq : ∀ ρ, P ρ →
      Wd.q (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) () ≤ Bq)
    (hans : ∀ ρ y, P ρ → A (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) () y →
      ValFitsW w enc (.base .pt) y ∧ Q ρ y) :
    SOK P (RC (Comp.sample (I := withAtomicSmp I) (UniformSamplerTag.base AtomicUnifBase.pt) e))
      Q (Be + Bq) := by
  let gg : (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).Tag :=
    Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)
  by_cases hq : LQF e
  · have he0 : lC (K := K) (decT := decT) (I := I)
        (Comp.sample (I := withAtomicSmp I) (UniformSamplerTag.base AtomicUnifBase.pt) e) =
        Comp.query (I := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
          (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩))
          (RX e) := by
      have hq' : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (RX e) = true := hq
      change (if qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (RX e) then _ else _) = _
      simp only [hq', ↓reduceIte]
      rfl
    have hcomp : RC (Comp.sample (I := withAtomicSmp I) (UniformSamplerTag.base AtomicUnifBase.pt) e) =
        .query gg (RX e) :=
      reSamp_drop_eq (I := I) hw0 he0 _ rfl
    rw [hcomp]
    exact SessOK.query (w := w) (enc := enc) (A := A) (W := Wd) gg (RX e) (Be := Be) (Bq := Bq)
      (fun ρ hp hρ =>
        let re := qFree_extract hq he hp hρ
        ⟨(exprFitsW_liftReX C K Dh encPt encT decT lam enc e ρ).mpr re.1,
         (exprWork_liftReX C K Dh encPt encT decT lam Wd.f e ρ).trans_le re.2.2,
         hwq ρ hp⟩)
      (fun ρ hp _ y hy => hans ρ y hp hy)
  · have he1 := lE_noSamp (K := K) (decT := decT) (I := I) e
    have he0 : lC (K := K) (decT := decT) (I := I)
        (Comp.sample (I := withAtomicSmp I) (UniformSamplerTag.base AtomicUnifBase.pt) e) =
        .bind (lE (K := K) (decT := decT) (I := I) e)
          (Comp.query (I := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
            (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) (.var .zero)) := by
      have hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (RX e) = false := Bool.eq_false_iff.mpr hq
      change (if qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (RX e) then _ else _) = _
      simp only [hqf, Bool.false_eq_true, ↓reduceIte]
    have hns : noSamp isSamplePt (.bind (lE (K := K) (decT := decT) (I := I) e)
          (Comp.query (I := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
            (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) (.var .zero))) =
        true := by
      simp [noSamp, he1]
    have hcomp : RC (Comp.sample (I := withAtomicSmp I) (UniformSamplerTag.base AtomicUnifBase.pt) e) =
        .bind (RE e) (.query gg (.var .zero)) :=
      reSamp_drop_eq (I := I) hw0 he0 _ hns
    rw [hcomp]
    exact SessOK.bind he
      ((SessOK.query (w := w) (enc := enc) (A := A) (W := Wd) gg (.var .zero) (Be := 0) (Bq := Bq)
        (fun ρ h _ => ⟨by trivial, le_rfl, hwq (envTl ρ) h.1⟩)
        (fun ρ h _ y hy => hans (envTl ρ) y h.1 hy)) <~ (Nat.zero_add Bq).le)

theorem liftReC_sample_bool_unit {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} {Bs : ℕ}
    (hs : ∀ ρ, P ρ → Wd.s UniformSamplerTag.bool () ≤ Bs) : SOK P (RC
        (Comp.sample (I := withAtomicSmp I) UniformSamplerTag.bool .unit))
      (fun _ _ => True) Bs :=
  (SessOK.sample (w := w) (enc := enc) (A := A) (W := Wd)
    (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))
    UniformSamplerTag.bool .unit (Be := 0) (Bs := Bs)
    (fun ρ hp _ => ⟨by trivial, le_rfl, hs ρ hp⟩) (fun _ _ _ _ _ => ⟨trivial, trivial⟩)) <~ (Nat.zero_add Bs).le

theorem liftReC_sample_bv256_unit {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} {Bs : ℕ}
    (hs : ∀ ρ, P ρ → Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ Bs)
    (hfit : ∀ x : BitVec 256, ValFitsW w enc (.base .bv256) x) : SOK P (RC
        (Comp.sample (I := withAtomicSmp I) (UniformSamplerTag.base AtomicUnifBase.bv256) .unit))
      (fun _ _ => True) Bs :=
  (SessOK.sample (w := w) (enc := enc) (A := A) (W := Wd)
    (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))
    (UniformSamplerTag.base AtomicBaseUnif.bv256) .unit (Be := 0) (Bs := Bs)
    (fun ρ hp _ => ⟨by trivial, le_rfl, hs ρ hp⟩) (fun _ _ _ y _ => ⟨hfit y, trivial⟩)) <~ (Nat.zero_add Bs).le

theorem liftReC_findM {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop} (Kc Mc : ℕ)
    {el : Expr (AOp) Γ (.list a)} {p : Comp (AOp) (withAtomicSmp I) (a :: Γ) .bool}
    {ElemOK : Env Γ → a.denote → Prop} {Bl Bp : ℕ} (hKc : Fits w Kc) (hl : SOK P (RE el)
      (fun ρ (v : List a.denote) => (v.take Kc).length ≤ Mc ∧ ∀ x ∈ v.take Kc, ElemOK ρ x) Bl)
    (hp : SOK (fun ρ' => P (envTl ρ') ∧ ElemOK (envTl ρ') (envHd ρ')) (RC p) (fun _ _ => True) Bp) :
    SOK P (RC (.findM Kc el p))
      (fun ρ y => ∀ x, y = some x → ElemOK ρ x) (Bl + Mc * Bp) := by
  by_cases hq : LQF el
  · have he0 : lC (K := K) (decT := decT) (I := I) (.findM Kc el p) =
        .findM Kc (RX el)
          (lC (K := K) (decT := decT) (I := I) p) := by
      have hq' : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (RX el) = true := hq
      change (if qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (RX el) then _ else _) = _
      simp only [hq', ↓reduceIte]
    have hcomp : RC (.findM Kc el p) = .findM Kc (RX el) (RC p) :=
      reSamp_drop_eq (I := I) hw0 he0 _ (lC_noSamp (I := I) p)
    rw [hcomp]
    exact SessOK.findM Kc Mc (RX el) _ hKc
      (fun ρ hP hρ => by
        have rl := qFree_extract hq hl hP hρ
        refine ⟨(exprFitsW_liftReX C K Dh encPt encT decT lam enc el ρ).mpr rl.1,
          (exprWork_liftReX C K Dh encPt encT decT lam Wd.f el ρ).trans_le rl.2.2, ?_, ?_⟩
        · rw [liftReX_eval]; exact rl.2.1.1
        · rw [liftReX_eval]; exact rl.2.1.2)
      hp
  · have hel := lE_noSamp (K := K) (decT := decT) (I := I) el
    have hp1 := lC_noSamp (K := K) (decT := decT) (I := I) p
    have hpw := noSamp_lift1 (b := .list a) _ hp1
    have hcomp : RC (.findM Kc el p) = .bind (RE el) (.findM Kc (.var .zero) ((RC p).renameM
              (liftRen (fun ⦃_⦄ v => .succ v)))) := by
      have he0 : lC (K := K) (decT := decT) (I := I) (.findM Kc el p) =
          .bind (lE (K := K) (decT := decT) (I := I) el)
            (.findM Kc (.var .zero) ((lC (K := K) (decT := decT) (I := I) p).renameM
                (liftRen (fun ⦃_⦄ v => .succ v)))) := by
        have hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (RX el) = false := Bool.eq_false_iff.mpr hq
        change (if qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (RX el) then _ else _) = _
        simp only [hqf, Bool.false_eq_true, ↓reduceIte]
      have hns : noSamp isSamplePt (.bind (lE (K := K) (decT := decT) (I := I) el) (.findM Kc (.var .zero)
              ((lC (K := K) (decT := decT) (I := I) p).renameM
                (liftRen (fun ⦃_⦄ v => .succ v))))) = true := by
        simp [noSamp, hel, hpw]
      refine (reSamp_drop_eq (I := I) hw0 he0 _ hns).trans ?_
      change Comp.bind _ (Comp.findM Kc (.var .zero) _) = _
      congr 1; congr 1
      exact reSamp_drop_ren hw0 (Δ := a :: .list a :: Γ) (liftRen (fun _ v => .succ v)) _ hp1 hpw
    rw [hcomp]
    refine SessOK.bind hl
      ((SessOK.findM (w := w) (enc := enc) (A := A) (W := Wd) Kc Mc (.var .zero) _
        (Bl := 0) (ElemOK := fun ρ' x => ElemOK (envTl ρ') x) hKc
        (fun ρ' h _ => ⟨by trivial, le_rfl, by rw [env_eval_var0]; exact h.2.1,
          by rw [env_eval_var0]; exact h.2.2⟩)
        (hp.renameM (liftRen (fun ⦃_⦄ v => .succ v)) fun ρ'' h hρ'' => by
          rcases ρ'' with _ | ⟨x, _ | ⟨_, ρ⟩⟩
          exact ⟨.cons x ρ, ⟨h.1.1, h.2⟩, ⟨hρ''.1, hρ''.2.2⟩,
            fun _ v => by cases v <;> rfl, fun _ _ => trivial⟩)) <~ (Nat.zero_add _).le)

theorem liftReC_anyM {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop} (Kc Mc : ℕ)
    {el : Expr (AOp) Γ (.list a)} {p : Comp (AOp) (withAtomicSmp I) (a :: Γ) .bool}
    {ElemOK : Env Γ → a.denote → Prop} {Bl Bp : ℕ} (hKc : Fits w Kc) (hl : SOK P (RE el)
      (fun ρ (v : List a.denote) => (v.take Kc).length ≤ Mc ∧ ∀ x ∈ v.take Kc, ElemOK ρ x) Bl)
    (hp : SOK (fun ρ' => P (envTl ρ') ∧ ElemOK (envTl ρ') (envHd ρ')) (RC p) (fun _ _ => True) Bp) :
    SOK P (RC (.anyM Kc el p))
      (fun _ _ => True) (Bl + Mc * Bp) := by
  by_cases hq : LQF el
  · have he0 : lC (K := K) (decT := decT) (I := I) (.anyM Kc el p) =
        .anyM Kc (RX el)
          (lC (K := K) (decT := decT) (I := I) p) := by
      have hq' : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (RX el) = true := hq
      change (if qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (RX el) then _ else _) = _
      simp only [hq', ↓reduceIte]
    have hcomp : RC (.anyM Kc el p) = .anyM Kc (RX el) (RC p) :=
      reSamp_drop_eq (I := I) hw0 he0 _ (lC_noSamp (I := I) p)
    rw [hcomp]
    exact SessOK.anyM Kc Mc (RX el) _ hKc
      (fun ρ hP hρ => by
        have rl := qFree_extract hq hl hP hρ
        refine ⟨(exprFitsW_liftReX C K Dh encPt encT decT lam enc el ρ).mpr rl.1,
          (exprWork_liftReX C K Dh encPt encT decT lam Wd.f el ρ).trans_le rl.2.2, ?_, ?_⟩
        · rw [liftReX_eval]; exact rl.2.1.1
        · rw [liftReX_eval]; exact rl.2.1.2)
      hp
  · have hel := lE_noSamp (K := K) (decT := decT) (I := I) el
    have hp1 := lC_noSamp (K := K) (decT := decT) (I := I) p
    have hpw := noSamp_lift1 (b := .list a) _ hp1
    have hcomp : RC (.anyM Kc el p) = .bind (RE el) (.anyM Kc (.var .zero) ((RC p).renameM
              (liftRen (fun ⦃_⦄ v => .succ v)))) := by
      have he0 : lC (K := K) (decT := decT) (I := I) (.anyM Kc el p) =
          .bind (lE (K := K) (decT := decT) (I := I) el)
            (.anyM Kc (.var .zero) ((lC (K := K) (decT := decT) (I := I) p).renameM
                (liftRen (fun ⦃_⦄ v => .succ v)))) := by
        have hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (RX el) = false := Bool.eq_false_iff.mpr hq
        change (if qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (RX el) then _ else _) = _
        simp only [hqf, Bool.false_eq_true, ↓reduceIte]
      have hns : noSamp isSamplePt (.bind (lE (K := K) (decT := decT) (I := I) el) (.anyM Kc (.var .zero)
              ((lC (K := K) (decT := decT) (I := I) p).renameM
                (liftRen (fun ⦃_⦄ v => .succ v))))) = true := by
        simp [noSamp, hel, hpw]
      refine (reSamp_drop_eq (I := I) hw0 he0 _ hns).trans ?_
      change Comp.bind _ (Comp.anyM Kc (.var .zero) _) = _
      congr 1; congr 1
      exact reSamp_drop_ren hw0 (Δ := a :: .list a :: Γ) (liftRen (fun _ v => .succ v)) _ hp1 hpw
    rw [hcomp]
    refine SessOK.bind hl
      ((SessOK.anyM (w := w) (enc := enc) (A := A) (W := Wd) Kc Mc (.var .zero) _
        (Bl := 0) (ElemOK := fun ρ' x => ElemOK (envTl ρ') x) hKc
        (fun ρ' h _ => ⟨by trivial, le_rfl, by rw [env_eval_var0]; exact h.2.1,
          by rw [env_eval_var0]; exact h.2.2⟩)
        (hp.renameM (liftRen (fun ⦃_⦄ v => .succ v)) fun ρ'' h hρ'' => by
          rcases ρ'' with _ | ⟨x, _ | ⟨_, ρ⟩⟩
          exact ⟨.cons x ρ, ⟨h.1.1, h.2⟩, ⟨hρ''.1, hρ''.2.2⟩,
            fun _ v => by cases v <;> rfl, fun _ _ => trivial⟩)) <~ (Nat.zero_add _).le)

end Core

end Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE
