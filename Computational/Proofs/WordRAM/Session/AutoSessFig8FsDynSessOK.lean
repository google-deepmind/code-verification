/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean -- shake: keep
public import Computational.Proofs.ReductionDsl.CostAlg.Work  -- proof-setup: allow-public-import exprWork appears in exported zero-work lemmas
public import Computational.Proofs.WordRAM.Compile.GsuppFiniteA  -- proof-setup: allow-public-import GsuppFiniteAll appears in exported zero-work liftReE lemma
public import Computational.Proofs.WordRAM.Session.Fig8CkaLiftE  -- proof-setup: allow-public-import liftReC, liftReE, SessOK appear in exported signatures and tactics
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.WordRAM.Compile.GsuppFits

/-!
# Shared `SessOK` Pure-Expression & `PureAuxBundle` Proof Automation (`AutoSessFig8FsDynSessOK`)

**Not trusted.** Reusable shard-internal engine providing:
- §1. Structural `exprHasNoOps`, `exprNoOpStaticFits`, and computable `exprPureSafe` (1-step `rfl`
  discharge for op-free expressions whose static `Nat` / loop bounds are `< cap ≤ 2 ^ w`),
  together with zero-work `SessOK` lemmas `liftReE_of_hasNoOps`, `liftReE_cpa_noOp`,
  `liftReE_of_staticFits`, `cpaE_of_staticFits`, `liftReE_of_pureSafe`, `cpaE_of_pureSafe`.
- §2. Shared deterministic `liftReE_*_eq` & `liftReE_v0..v5` combinators (polymorphic in `enc`).
- §3. `cpaE` / `cpaC` monadic `SessOK` combinators + `SessOK.conseq_valFitsW` / `sessOK_le`.
- §4. Head-dispatched Lean 4 `elab` tactics (`cpa_bind`, `cpa_ite`, `cpa_caseOpt`, `cpa_caseSum`,
  `cpa_ret`) extracting `I`, `M`, and AST children directly from `SessOK` goals.

LEAVES: none (no `sorry`, no axioms beyond the standard three).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var atomicFig8Ops atomicSessionOps atomicSig)

namespace Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynSessOK

open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX loopX)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar mapCtx mapTy)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxComp
  compilePureAuxExpr)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Session.Fig8CkaLiftE (liftReC_caseOpt liftReC_caseSum
  liftReC_compilePureAuxComp_query liftReC_compilePureAuxComp_sample liftReC_ite liftReE_add
  liftReE_and liftReE_anyB liftReE_appendL liftReE_bool liftReE_caseOpt liftReE_caseSum
  liftReE_compilePureAuxExpr_op liftReE_cons liftReE_divK liftReE_eqN liftReE_findB liftReE_foldrB
  liftReE_fst liftReE_inl liftReE_inr liftReE_ite_u liftReE_len liftReE_letE liftReE_lt
  liftReE_modK liftReE_nat liftReE_nil liftReE_none liftReE_not liftReE_of_qFree liftReE_pair
  liftReE_snd liftReE_some liftReE_sub liftReE_take liftReE_tconst liftReE_tget liftReE_tset
  liftReE_unit liftReE_var)
open Computational.Proofs.WordRAM.Session.Fig8Compile (inlOpsE sessBaseIface sessReSampFn
  withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree liftReX)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReC_bind liftReE)

/-! ## §0. Small `Fits`, `Env`, & `SessOK` utility lemmas -/

theorem fits_zero {w : ℕ} : Fits w 0 := Nat.two_pow_pos w

theorem fits_one {w : ℕ} (hw0 : 0 < w) : Fits w 1 := Nat.one_lt_two_pow hw0.ne'

theorem fits_mono {w a b : ℕ} (h : a ≤ b) (hb : Fits w b) : Fits w a :=
  lt_of_le_of_lt h hb

theorem fits_small_of_hw64 {w k : ℕ} (hw : 64 ≤ w) (hk : k < 2 ^ 64) : Fits w k :=
  lt_of_lt_of_le hk (Nat.pow_le_pow_right (by omega) hw)

@[simp] theorem get_auxVar_cons {S₁ : Sig} {ℓ : ℕ} {Pt : Type}
    (f : S₁.Base → Ty (atomicSig ℓ Pt)) (auxT : Ty (atomicSig ℓ Pt))
    {Γ : List (Ty S₁)} {t : Ty S₁} (ρ : Env (mapCtx f auxT (t :: Γ))) :
    ρ.get (auxVar f auxT (t :: Γ)) = (envTl ρ).get (auxVar f auxT Γ) := by
  cases ρ; rfl

theorem env_get_zero {S : Sig} {Γ : List (Ty S)} {t : Ty S}
    (x : t.denote) (ρ : Env Γ) : (Env.cons x ρ).get .zero = x := rfl

theorem env_get_succ {S : Sig} {Γ : List (Ty S)} {t u : Ty S}
    (x : u.denote) (ρ : Env Γ) (v : Var Γ t) : (Env.cons x ρ).get (.succ v) = ρ.get v := rfl

theorem sessOK_le {S : Sig} {O : Ops S} {ι : Type} {TSpec : OracleSpec ι}
    {I : Iface S TSpec} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {Wd : SiteD O I} {Γ : List (Ty S)} {t : Ty S}
    {P : Env Γ → Prop} {cm : Comp O I Γ t} {Q : Env Γ → t.denote → Prop} {B B' : ℕ}
    (hB : B ≤ B') (h : SessOK w enc A Wd P cm Q B) :
    SessOK w enc A Wd P cm Q B' :=
  h.conseq (fun _ hp => hp) (fun _ _ _ hq => hq) hB


/-! ## §1. Structural `exprHasNoOps`, `exprNoOpStaticFits`, and computable `exprPureSafe` -/

/-- Decidable predicate: `e` contains **no** `.op` nodes. -/
@[expose] def exprHasNoOps {S : Sig} {O : Ops S} : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op _ _ => false
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a
  | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a
  | _, _, .len a | _, _, .tconst a => exprHasNoOps a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b | _, _, .letE a b | _, _, .findB _ a b | _, _, .anyB _ a b
  | _, _, .mapB _ a b => exprHasNoOps a && exprHasNoOps b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => exprHasNoOps c && exprHasNoOps a && exprHasNoOps b


theorem loopX_zero {α : Type} (K : ℕ) (xs : List α) {f : α → ℕ}
    (hf : ∀ x ∈ xs.take K, f x = 0) : loopX K xs f = 0 := by
  unfold loopX
  generalize hxs : xs.take K = ys
  have hf' : ∀ x ∈ ys, f x = 0 := hxs ▸ hf
  clear hxs hf
  induction ys with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have hx : f x = 0 := hf' x List.mem_cons_self
      have hr : (rest.map f).sum = 0 := ih fun y hy => hf' y (List.mem_cons_of_mem x hy)
      omega

theorem foldrX_zero {α β : Type} (f : α → β → β) (g : α → β → ℕ)
    (hg : ∀ x acc, g x acc = 0) : ∀ (xs : List α) (z : β), foldrX f g xs z = 0
  | [], _ => rfl
  | x :: xs, z => by
      dsimp only [foldrX]
      rw [hg, foldrX_zero f g hg xs z]

theorem exprWork_zero_of_hasNoOps {S : Sig} {O : Ops S}
    (opX : (o : O.Op) → (O.dom o).denote → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ),
      exprHasNoOps e = true → exprWork opX e ρ = 0
  | _, _, .var _, _, _ | _, _, .unit, _, _ | _, _, .bool _, _, _
  | _, _, .nat _, _, _ | _, _, .none, _, _ | _, _, .nil, _, _ => rfl
  | _, _, .op _ _, _, h => by cases h
  | _, _, .mulK _ a, ρ, h | _, _, .divK _ a, ρ, h | _, _, .modK _ a, ρ, h
  | _, _, .not a, ρ, h | _, _, .fst a, ρ, h | _, _, .snd a, ρ, h
  | _, _, .inl a, ρ, h | _, _, .inr a, ρ, h | _, _, .some a, ρ, h
  | _, _, .len a, ρ, h | _, _, .tconst a, ρ, h =>
      exprWork_zero_of_hasNoOps opX a ρ h
  | _, _, .add a b, ρ, h | _, _, .sub a b, ρ, h | _, _, .lt a b, ρ, h
  | _, _, .eqN a b, ρ, h | _, _, .and a b, ρ, h | _, _, .pair a b, ρ, h
  | _, _, .cons a b, ρ, h | _, _, .take a b, ρ, h | _, _, .appendL _ a b, ρ, h
  | _, _, .tget a b, ρ, h => by
      simp only [exprHasNoOps, Bool.and_eq_true] at h
      simp only [exprWork, exprWork_zero_of_hasNoOps opX a ρ h.1,
        exprWork_zero_of_hasNoOps opX b ρ h.2]
  | _, _, .letE a b, ρ, h => by
      simp only [exprHasNoOps, Bool.and_eq_true] at h
      simp only [exprWork, exprWork_zero_of_hasNoOps opX a ρ h.1,
        exprWork_zero_of_hasNoOps opX b (.cons (a.eval ρ) ρ) h.2]
  | _, _, .ite c a b, ρ, h => by
      simp only [exprHasNoOps, Bool.and_eq_true] at h
      simp only [exprWork, exprWork_zero_of_hasNoOps opX c ρ h.1.1, Nat.zero_add]
      rw [exprWork_zero_of_hasNoOps opX a ρ h.1.2, exprWork_zero_of_hasNoOps opX b ρ h.2]; rfl
  | _, _, .caseOpt c n s, ρ, h => by
      simp only [exprHasNoOps, Bool.and_eq_true] at h
      simp only [exprWork, exprWork_zero_of_hasNoOps opX c ρ h.1.1, Nat.zero_add]
      cases c.eval ρ with
      | none => exact exprWork_zero_of_hasNoOps opX n ρ h.1.2
      | some x => exact exprWork_zero_of_hasNoOps opX s (.cons x ρ) h.2
  | _, _, .caseSum c l r, ρ, h => by
      simp only [exprHasNoOps, Bool.and_eq_true] at h
      simp only [exprWork, exprWork_zero_of_hasNoOps opX c ρ h.1.1, Nat.zero_add]
      cases c.eval ρ with
      | inl x => exact exprWork_zero_of_hasNoOps opX l (.cons x ρ) h.1.2
      | inr y => exact exprWork_zero_of_hasNoOps opX r (.cons y ρ) h.2
  | _, _, .tset c i v, ρ, h => by
      simp only [exprHasNoOps, Bool.and_eq_true] at h
      simp only [exprWork, exprWork_zero_of_hasNoOps opX c ρ h.1.1,
        exprWork_zero_of_hasNoOps opX i ρ h.1.2, exprWork_zero_of_hasNoOps opX v ρ h.2]
  | _, _, .findB K l p, ρ, h | _, _, .anyB K l p, ρ, h | _, _, .mapB K l p, ρ, h => by
      simp only [exprHasNoOps, Bool.and_eq_true] at h
      simp only [exprWork, exprWork_zero_of_hasNoOps opX l ρ h.1, Nat.zero_add]
      exact loopX_zero K (l.eval ρ) fun x _ => exprWork_zero_of_hasNoOps opX p (.cons x ρ) h.2
  | _, _, .foldrB K l z f, ρ, h => by
      simp only [exprHasNoOps, Bool.and_eq_true] at h
      simp only [exprWork, exprWork_zero_of_hasNoOps opX l ρ h.1.1,
        exprWork_zero_of_hasNoOps opX z ρ h.1.2, Nat.zero_add]
      exact foldrX_zero _ _
        (fun x acc => exprWork_zero_of_hasNoOps opX f (.cons x (.cons acc ρ)) h.2)
        ((l.eval ρ).take K) (z.eval ρ)


theorem compilePureAuxExpr_hasNoOps {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {W : OracleSpec ι} {I₁ : Iface S₁ W} {I₂ : Iface S₂ W} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      exprHasNoOps e = true → exprHasNoOps (compilePureAuxExpr M e) = true
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .op _ _, h => by cases h
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h
  | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h => compilePureAuxExpr_hasNoOps M a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .cons a b, h | _, _, .take a b, h
  | _, _, .appendL _ a b, h | _, _, .tget a b, h | _, _, .letE a b, h
  | _, _, .findB _ a b, h | _, _, .anyB _ a b, h | _, _, .mapB _ a b, h => by
      simp only [exprHasNoOps, compilePureAuxExpr, Bool.and_eq_true] at h ⊢
      exact ⟨compilePureAuxExpr_hasNoOps M a h.1, compilePureAuxExpr_hasNoOps M b h.2⟩
  | _, _, .ite c a b, h | _, _, .caseOpt c a b, h | _, _, .caseSum c a b, h
  | _, _, .tset c a b, h | _, _, .foldrB _ c a b, h => by
      simp only [exprHasNoOps, compilePureAuxExpr, Bool.and_eq_true] at h ⊢
      exact ⟨⟨compilePureAuxExpr_hasNoOps M c h.1.1, compilePureAuxExpr_hasNoOps M a h.1.2⟩,
        compilePureAuxExpr_hasNoOps M b h.2⟩


theorem liftQFree_of_hasNoOps {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t),
      exprHasNoOps e = true → LiftQFree (W := W) C K Dh encPt encT decT lam e
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .op _ _, h => by cases h
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h
  | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h =>
      liftQFree_of_hasNoOps C K Dh encPt encT decT lam a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .cons a b, h | _, _, .take a b, h
  | _, _, .appendL _ a b, h | _, _, .tget a b, h | _, _, .letE a b, h
  | _, _, .findB _ a b, h | _, _, .anyB _ a b, h | _, _, .mapB _ a b, h => by
      simp only [exprHasNoOps, Bool.and_eq_true] at h
      simp only [LiftQFree, liftReX, inlOpsE, Computational.Proofs.ReductionDsl.OpQuery.qFree,
        Bool.and_eq_true]
      exact ⟨liftQFree_of_hasNoOps C K Dh encPt encT decT lam a h.1,
        liftQFree_of_hasNoOps C K Dh encPt encT decT lam b h.2⟩
  | _, _, .ite c a b, h | _, _, .caseOpt c a b, h | _, _, .caseSum c a b, h
  | _, _, .tset c a b, h | _, _, .foldrB _ c a b, h => by
      simp only [exprHasNoOps, Bool.and_eq_true] at h
      simp only [LiftQFree, liftReX, inlOpsE, Computational.Proofs.ReductionDsl.OpQuery.qFree,
        Bool.and_eq_true]
      exact ⟨⟨liftQFree_of_hasNoOps C K Dh encPt encT decT lam c h.1.1,
        liftQFree_of_hasNoOps C K Dh encPt encT decT lam a h.1.2⟩,
        liftQFree_of_hasNoOps C K Dh encPt encT decT lam b h.2⟩

section LiftReEZeroCost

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

theorem liftReE_of_hasNoOps {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t)
    (hno : exprHasNoOps e = true)
    (hfits : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ)
    (hpost : ∀ ρ, P ρ → EnvFitsW w enc ρ → Q ρ (e.eval ρ)) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 e) Q 0 :=
  liftReE_of_qFree e (liftQFree_of_hasNoOps C K Dh encPt encT decT lam e hno) hfits hpost
    (fun ρ _ _ => le_of_eq (exprWork_zero_of_hasNoOps _ e ρ hno))


theorem liftReE_cpa_noOp {S₁ : Sig} {O₁ : Ops S₁} {I₁ : Iface S₁ (unifSpec + W)}
    {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
      (withAtomicSmp I) auxT)
    {Γ : List (Ty S₁)} {t : Ty S₁}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop}
    (e : Expr O₁ Γ t) (hno : exprHasNoOps e = true)
    (hfits : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M e) ρ)
    (hpost : ∀ ρ, P ρ → EnvFitsW w enc ρ → Q ρ ((compilePureAuxExpr M e).eval ρ)) :
    SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M e)) Q 0 :=
  liftReE_of_hasNoOps (compilePureAuxExpr M e) (compilePureAuxExpr_hasNoOps M e hno) hfits hpost


/-! ## §2. Shared deterministic `liftReE_*_eq` & `liftReE_v0..v5` combinators -/

theorem liftReE_fst_eq {Γ : List (Ty (atomicSig ℓ Pt))} {t₁ t₂ : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {f : Env Γ → t₁.denote × t₂.denote} {B : ℕ}
    {a : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.prod t₁ t₂)}
    (ha : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 a)
      (fun ρ x => x = f ρ) B) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.fst a))
      (fun ρ y => y = (f ρ).1) B :=
  (liftReE_fst ha).conseq (fun _ h => h) (fun _ _ _ ⟨_, hx, hy⟩ => by rw [hy, hx]) le_rfl

theorem liftReE_snd_eq {Γ : List (Ty (atomicSig ℓ Pt))} {t₁ t₂ : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {f : Env Γ → t₁.denote × t₂.denote} {B : ℕ}
    {a : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.prod t₁ t₂)}
    (ha : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 a)
      (fun ρ x => x = f ρ) B) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.snd a))
      (fun ρ y => y = (f ρ).2) B :=
  (liftReE_snd ha).conseq (fun _ h => h) (fun _ _ _ ⟨_, hx, hy⟩ => by rw [hy, hx]) le_rfl

theorem liftReE_some_eq {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {f : Env Γ → t.denote} {B : ℕ}
    {a : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t}
    (ha : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 a)
      (fun ρ x => x = f ρ) B) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.some a))
      (fun ρ y => y = some (f ρ)) B :=
  (liftReE_some ha).conseq (fun _ h => h) (fun _ _ _ ⟨_, hx, hy⟩ => by rw [hy, hx]) le_rfl

theorem liftReE_not_eq {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} {f : Env Γ → Bool} {B : ℕ}
    {a : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .bool}
    (ha : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 a)
      (fun ρ x => x = f ρ) B) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.not a))
      (fun ρ y => y = !(f ρ)) B :=
  (liftReE_not ha).conseq (fun _ h => h) (fun _ _ _ ⟨_, hx, hy⟩ => by rw [hy, hx]) le_rfl

theorem liftReE_tconst_eq {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {f : Env Γ → t.denote} {B : ℕ}
    {a : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t}
    (ha : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 a)
      (fun ρ x => x = f ρ) B) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.tconst a))
      (fun ρ y => y = fun _ => f ρ) B :=
  (liftReE_tconst ha).conseq (fun _ h => h) (fun _ _ _ ⟨_, hx, hy⟩ => by rw [hy, hx]) le_rfl

theorem liftReE_pair_eq {Γ : List (Ty (atomicSig ℓ Pt))} {t₁ t₂ : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {f : Env Γ → t₁.denote} {g : Env Γ → t₂.denote} {Ba Bb : ℕ}
    {a : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t₁}
    {b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t₂}
    (ha : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 a)
      (fun ρ x => x = f ρ) Ba)
    (hb : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 b)
      (fun ρ y => y = g ρ) Bb) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.pair a b))
      (fun ρ z => z = (f ρ, g ρ)) (Ba + Bb) :=
  (liftReE_pair ha hb).conseq (fun _ h => h) (fun _ _ _ ⟨h1, h2⟩ => Prod.ext h1 h2) le_rfl

theorem liftReE_tget_eq {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {f : Env Γ → (ℕ → t.denote)} {k : Env Γ → ℕ} {Bm Bi : ℕ}
    {m : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.tbl t)}
    {i : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .nat}
    (hm : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 m)
      (fun ρ x => x = f ρ) Bm)
    (hi : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 i)
      (fun ρ x => x = k ρ) Bi) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.tget m i))
      (fun ρ y => y = f ρ (k ρ)) (Bm + Bi) :=
  (liftReE_tget hm hi).conseq (fun _ h => h)
    (fun _ _ _ ⟨_, _, h1, h2, hy⟩ => by rw [hy, h1, h2]) le_rfl

theorem liftReE_tset_eq {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {f : Env Γ → (ℕ → t.denote)} {k : Env Γ → ℕ} {v : Env Γ → t.denote}
    {Bm Bi Ba : ℕ}
    {m : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.tbl t)}
    {i : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .nat}
    {a : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t}
    (hm : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 m)
      (fun ρ x => x = f ρ) Bm)
    (hi : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 i)
      (fun ρ x => x = k ρ) Bi)
    (ha : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 a)
      (fun ρ x => x = v ρ) Ba) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.tset m i a))
      (fun ρ g => g = fun j => if j = k ρ then v ρ else f ρ j) (Bm + Bi + Ba) :=
  (liftReE_tset hm hi ha).conseq (fun _ h => h)
    (fun _ _ _ ⟨_, _, _, h1, h2, h3, hy⟩ => by rw [hy, h1, h2, h3]) le_rfl

theorem liftReE_lt_eq {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} {f g : Env Γ → ℕ} {Ba Bb : ℕ}
    {a b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .nat}
    (ha : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 a)
      (fun ρ x => x = f ρ) Ba)
    (hb : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 b)
      (fun ρ x => x = g ρ) Bb) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.lt a b))
      (fun ρ y => y = decide (f ρ < g ρ)) (Ba + Bb) :=
  (liftReE_lt ha hb).conseq (fun _ h => h)
    (fun _ _ _ ⟨_, _, h1, h2, hy⟩ => by rw [hy, h1, h2]) le_rfl

theorem liftReE_eqN_eq {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} {f g : Env Γ → ℕ} {Ba Bb : ℕ}
    {a b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .nat}
    (ha : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 a)
      (fun ρ x => x = f ρ) Ba)
    (hb : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 b)
      (fun ρ x => x = g ρ) Bb) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.eqN a b))
      (fun ρ y => y = decide (f ρ = g ρ)) (Ba + Bb) :=
  (liftReE_eqN ha hb).conseq (fun _ h => h)
    (fun _ _ _ ⟨_, _, h1, h2, hy⟩ => by rw [hy, h1, h2]) le_rfl

theorem liftReE_and_eq {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} {f g : Env Γ → Bool} {Ba Bb : ℕ}
    {a b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .bool}
    (ha : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 a)
      (fun ρ x => x = f ρ) Ba)
    (hb : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 b)
      (fun ρ x => x = g ρ) Bb) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.and a b))
      (fun ρ y => y = (f ρ && g ρ)) (Ba + Bb) :=
  (liftReE_and ha hb).conseq (fun _ h => h)
    (fun _ _ _ ⟨_, _, h1, h2, hy⟩ => by rw [hy, h1, h2]) le_rfl

theorem liftReE_add_eq {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} {f g : Env Γ → ℕ} {Ba Bb : ℕ}
    {a b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .nat}
    (ha : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 a)
      (fun ρ x => x = f ρ) Ba)
    (hb : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 b)
      (fun ρ x => x = g ρ) Bb)
    (hfit : ∀ ρ, P ρ → Fits w (f ρ + g ρ)) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.add a b))
      (fun ρ y => y = f ρ + g ρ) (Ba + Bb) :=
  (liftReE_add ha hb (fun ρ _ _ hp h1 h2 => by rw [h1, h2]; exact hfit ρ hp)).conseq
    (fun _ h => h) (fun _ _ _ ⟨_, _, h1, h2, hy⟩ => by rw [hy, h1, h2]) le_rfl

theorem liftReE_sub_eq {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} {f g : Env Γ → ℕ} {Ba Bb : ℕ}
    {a b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .nat}
    (ha : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 a)
      (fun ρ x => x = f ρ) Ba)
    (hb : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 b)
      (fun ρ x => x = g ρ) Bb) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.sub a b))
      (fun ρ y => y = f ρ - g ρ) (Ba + Bb) :=
  (liftReE_sub ha hb).conseq (fun _ h => h)
    (fun _ _ _ ⟨_, _, h1, h2, hy⟩ => by rw [hy, h1, h2]) le_rfl

theorem liftReE_cons_eq {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {f : Env Γ → t.denote} {g : Env Γ → List t.denote} {Bx Bl : ℕ}
    {x : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t}
    {l : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.list t)}
    (hx : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 x)
      (fun ρ a => a = f ρ) Bx)
    (hl : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 l)
      (fun ρ xs => xs = g ρ) Bl)
    (hfit : ∀ ρ, P ρ → Fits w ((g ρ).length + 1)) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.cons x l))
      (fun ρ ys => ys = f ρ :: g ρ) (Bx + Bl) :=
  (liftReE_cons hx hl (fun ρ ys hp hys => by rw [hys]; exact hfit ρ hp)).conseq
    (fun _ h => h) (fun _ _ _ ⟨_, _, h1, h2, hy⟩ => by rw [hy, h1, h2]) le_rfl

theorem liftReE_v0 {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (P : Env (t :: Γ) → Prop) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.var .zero))
      (fun ρ y => y = envHd ρ) 0 :=
  (liftReE_var P .zero).conseq (fun _ h => h) (fun ρ _ _ hy => by cases ρ; exact hy) le_rfl

theorem liftReE_v1 {Γ : List (Ty (atomicSig ℓ Pt))} {t₀ t₁ : Ty (atomicSig ℓ Pt)}
    (P : Env (t₀ :: t₁ :: Γ) → Prop) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.var (.succ .zero)))
      (fun ρ y => y = envHd (envTl ρ)) 0 :=
  (liftReE_var P (.succ .zero)).conseq (fun _ h => h)
    (fun ρ _ _ hy => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hy) le_rfl

theorem liftReE_v2 {Γ : List (Ty (atomicSig ℓ Pt))} {t₀ t₁ t₂ : Ty (atomicSig ℓ Pt)}
    (P : Env (t₀ :: t₁ :: t₂ :: Γ) → Prop) :
    SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (.var (.succ (.succ .zero))))
      (fun ρ y => y = envHd (envTl (envTl ρ))) 0 :=
  (liftReE_var P (.succ (.succ .zero))).conseq (fun _ h => h)
    (fun ρ _ _ hy => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hy) le_rfl

theorem liftReE_v3 {Γ : List (Ty (atomicSig ℓ Pt))} {t₀ t₁ t₂ t₃ : Ty (atomicSig ℓ Pt)}
    (P : Env (t₀ :: t₁ :: t₂ :: t₃ :: Γ) → Prop) :
    SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (.var (.succ (.succ (.succ .zero)))))
      (fun ρ y => y = envHd (envTl (envTl (envTl ρ)))) 0 :=
  (liftReE_var P (.succ (.succ (.succ .zero)))).conseq (fun _ h => h)
    (fun ρ _ _ hy => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact hy) le_rfl

theorem liftReE_v4 {Γ : List (Ty (atomicSig ℓ Pt))} {t₀ t₁ t₂ t₃ t₄ : Ty (atomicSig ℓ Pt)}
    (P : Env (t₀ :: t₁ :: t₂ :: t₃ :: t₄ :: Γ) → Prop) :
    SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (.var (.succ (.succ (.succ (.succ .zero))))))
      (fun ρ y => y = envHd (envTl (envTl (envTl (envTl ρ))))) 0 :=
  (liftReE_var P (.succ (.succ (.succ (.succ .zero))))).conseq (fun _ h => h)
    (fun ρ _ _ hy => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩; exact hy)
    le_rfl

theorem liftReE_v5 {Γ : List (Ty (atomicSig ℓ Pt))} {t₀ t₁ t₂ t₃ t₄ t₅ : Ty (atomicSig ℓ Pt)}
    (P : Env (t₀ :: t₁ :: t₂ :: t₃ :: t₄ :: t₅ :: Γ) → Prop) :
    SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0
        (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
      (fun ρ y => y = envHd (envTl (envTl (envTl (envTl (envTl ρ)))))) 0 :=
  (liftReE_var P (.succ (.succ (.succ (.succ (.succ .zero)))))).conseq (fun _ h => h)
    (fun ρ _ _ hy => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩; exact hy) le_rfl

/-! ## §3. `compilePureAuxComp` monadic combinators -/

section CpaCompCombinators

variable {S₁ : Sig} {O₁ : Ops S₁} {I₁ : Iface S₁ (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}

theorem cpaC_ret
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
      (withAtomicSmp I) auxT)
    {Γ : List (Ty S₁)} {t : Ty S₁}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop} {B : ℕ}
    {e : Expr O₁ Γ t}
    (he : SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M e)) Q B) :
    SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M (.ret e))) Q B :=
  he

theorem cpaC_bind
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
      (withAtomicSmp I) auxT)
    {Γ : List (Ty S₁)} {a b : Ty S₁}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qa : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort a).denote → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort b).denote → Prop}
    {Bc Bk : ℕ} {c : Comp O₁ I₁ Γ a} {k : Comp O₁ I₁ (a :: Γ) b}
    (hc : SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M c)) Qa Bc)
    (hk : SessOK w enc A Wd (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M k))
      (fun ρ' y => Q (envTl ρ') y) Bk) :
    SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M (.bind c k))) Q (Bc + Bk) := by
  change SessOK w enc A Wd P
    (liftReC C K Dh encPt encT decT lam I hw0
      (.bind (compilePureAuxComp M c) (compilePureAuxComp M k))) Q (Bc + Bk)
  rw [liftReC_bind]
  exact SessOK.bind hc hk

theorem cpaC_ite
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
      (withAtomicSmp I) auxT)
    {Γ : List (Ty S₁)} {t : Ty S₁}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qb : Env (mapCtx M.fSort auxT Γ) → Bool → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop}
    {Bb Bbody : ℕ} {b : Expr O₁ Γ .bool} {c d : Comp O₁ I₁ Γ t}
    (hb : SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M b)) Qb Bb)
    (hc : SessOK w enc A Wd (fun ρ => P ρ ∧ Qb ρ true)
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M c)) Q Bbody)
    (hd : SessOK w enc A Wd (fun ρ => P ρ ∧ Qb ρ false)
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M d)) Q Bbody) :
    SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M (.ite b c d))) Q (Bb + Bbody) :=
  liftReC_ite hb hc hd

theorem cpaC_caseOpt
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
      (withAtomicSmp I) auxT)
    {Γ : List (Ty S₁)} {a t : Ty S₁}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qe : Env (mapCtx M.fSort auxT Γ) → Option (mapTy M.fSort a).denote → Prop}
    {Qa : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort a).denote → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop}
    {Be Bbody : ℕ} {e : Expr O₁ Γ (.opt a)} {n : Comp O₁ I₁ Γ t} {s : Comp O₁ I₁ (a :: Γ) t}
    (he : SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M e)) Qe Be)
    (hSome : ∀ ρ x, P ρ → Qe ρ (some x) → Qa ρ x)
    (hn : SessOK w enc A Wd (fun ρ => P ρ ∧ Qe ρ none)
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M n)) Q Bbody)
    (hs : SessOK w enc A Wd (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M s))
      (fun ρ' y => Q (envTl ρ') y) Bbody) :
    SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M (.caseOpt e n s))) Q
      (Be + Bbody) :=
  liftReC_caseOpt he hSome hn hs

theorem cpaC_caseSum
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
      (withAtomicSmp I) auxT)
    {Γ : List (Ty S₁)} {a b t : Ty S₁}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qe : Env (mapCtx M.fSort auxT Γ) → ((mapTy M.fSort a).denote ⊕ (mapTy M.fSort b).denote) → Prop}
    {Qa : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort a).denote → Prop}
    {Qb : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort b).denote → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop}
    {Be Bbody : ℕ} {e : Expr O₁ Γ (.sum a b)}
    {l : Comp O₁ I₁ (a :: Γ) t} {r : Comp O₁ I₁ (b :: Γ) t}
    (he : SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M e)) Qe Be)
    (hInl : ∀ ρ x, P ρ → Qe ρ (.inl x) → Qa ρ x)
    (hInr : ∀ ρ y, P ρ → Qe ρ (.inr y) → Qb ρ y)
    (hl : SessOK w enc A Wd (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M l))
      (fun ρ' z => Q (envTl ρ') z) Bbody)
    (hr : SessOK w enc A Wd (fun ρ' => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M r))
      (fun ρ' z => Q (envTl ρ') z) Bbody) :
    SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M (.caseSum e l r))) Q
      (Be + Bbody) :=
  liftReC_caseSum he hInl hInr hl hr

end CpaCompCombinators

end LiftReEZeroCost

/-! ## §4. Head-dispatched Lean 4 tactics for `compilePureAuxComp` `SessOK` goals -/

open Lean Meta Elab Tactic in
/-- Extract `(I, M, ast)` from a `SessOK ... (liftReC ... I hw0 (compilePureAuxComp M ast))` goal. -/
meta def extractCpaGoal : TacticM (Lean.Expr × Lean.Expr × Lean.Expr) := do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  if tgt.getAppNumArgs < 4 then
    throwError "cpa tactic: expected SessOK goal, got {tgt}"
  let cm ← whnfR (tgt.getArg! (tgt.getAppNumArgs - 3))
  let cpaApp := cm.appArg!
  let iExpr := cm.appFn!.appFn!.appFn!.appFn!.appArg!
  let ast := cpaApp.appArg!
  let mExpr := cpaApp.appFn!.appFn!.appFn!.appArg!
  return (iExpr, mExpr, ast)

open Lean Meta Elab Tactic in
elab "cpa_bind " qa:term : tactic => withMainContext do
  let (iExpr, mExpr, ast) ← extractCpaGoal
  let iStx ← Term.exprToSyntax iExpr
  let mStx ← Term.exprToSyntax mExpr
  let cStx ← Term.exprToSyntax ast.appFn!.appArg!
  let kStx ← Term.exprToSyntax ast.appArg!
  evalTactic (← `(tactic| refine cpaC_bind (I := $iStx) $mStx (c := $cStx) (k := $kStx) (Qa := $qa) ?_ ?_))

open Lean Meta Elab Tactic in
elab "cpa_ite " qb:term : tactic => withMainContext do
  let (iExpr, mExpr, ast) ← extractCpaGoal
  let iStx ← Term.exprToSyntax iExpr
  let mStx ← Term.exprToSyntax mExpr
  let bStx ← Term.exprToSyntax ast.appFn!.appFn!.appArg!
  let cStx ← Term.exprToSyntax ast.appFn!.appArg!
  let dStx ← Term.exprToSyntax ast.appArg!
  evalTactic (← `(tactic| refine cpaC_ite (I := $iStx) $mStx (b := $bStx) (c := $cStx) (d := $dStx) (Qb := $qb) ?_ ?_ ?_))

open Lean Meta Elab Tactic in
elab "cpa_caseOpt " qe:term " , " qa:term " , " hsome:term : tactic => withMainContext do
  let (iExpr, mExpr, ast) ← extractCpaGoal
  let iStx ← Term.exprToSyntax iExpr
  let mStx ← Term.exprToSyntax mExpr
  let eStx ← Term.exprToSyntax ast.appFn!.appFn!.appArg!
  let nStx ← Term.exprToSyntax ast.appFn!.appArg!
  let sStx ← Term.exprToSyntax ast.appArg!
  evalTactic (← `(tactic| refine cpaC_caseOpt (I := $iStx) $mStx (e := $eStx) (n := $nStx) (s := $sStx) (Qe := $qe) (Qa := $qa) ?_ $hsome ?_ ?_))

open Lean Meta Elab Tactic in
elab "cpa_caseSum " qe:term " , " qa:term " , " qb:term " , " hinl:term " , " hinr:term : tactic => withMainContext do
  let (iExpr, mExpr, ast) ← extractCpaGoal
  let iStx ← Term.exprToSyntax iExpr
  let mStx ← Term.exprToSyntax mExpr
  let eStx ← Term.exprToSyntax ast.appFn!.appFn!.appArg!
  let lStx ← Term.exprToSyntax ast.appFn!.appArg!
  let rStx ← Term.exprToSyntax ast.appArg!
  evalTactic (← `(tactic| refine cpaC_caseSum (I := $iStx) $mStx (e := $eStx) (l := $lStx) (r := $rStx) (Qe := $qe) (Qa := $qa) (Qb := $qb) ?_ $hinl $hinr ?_ ?_))

open Lean Meta Elab Tactic in
elab "cpa_ret" : tactic => withMainContext do
  let (iExpr, mExpr, ast) ← extractCpaGoal
  let iStx ← Term.exprToSyntax iExpr
  let mStx ← Term.exprToSyntax mExpr
  let eStx ← Term.exprToSyntax ast.appArg!
  evalTactic (← `(tactic| apply cpaC_ret (I := $iStx) $mStx (e := $eStx)))

/-! ## §5. Zero-Work `liftReE` Exact Evaluation (`sessOK_liftReE_zero_with_eval`) -/

section ZeroWorkEval

private theorem iterM_succ_right {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (f : α → m α) : ∀ (k : ℕ) (a : α),
      _root_.ReductionDsl.iterM f (k + 1) a = _root_.ReductionDsl.iterM f k a >>= f
  | 0, a => by simp [_root_.ReductionDsl.iterM]
  | k + 1, a => by simp only [_root_.ReductionDsl.iterM, bind_assoc]; congr 1; funext x; exact iterM_succ_right f k x

private theorem foldML_append_singleton {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type}
    (f : α → β → m β) : ∀ (xs : List α) (x : α) (b : β),
      _root_.ReductionDsl.foldML f b (xs ++ [x]) = _root_.ReductionDsl.foldML f b xs >>= f x
  | [], x, b => by simp [_root_.ReductionDsl.foldML]
  | a :: xs, x, b => by simp [_root_.ReductionDsl.foldML, foldML_append_singleton f xs x]

private theorem list_sum_map_eq_zero {α : Type} {f : α → ℕ} :
    ∀ {xs : List α}, (xs.map f).sum = 0 → ∀ x ∈ xs, f x = 0
  | [], _, _, h => nomatch h
  | a :: xs, h, x, hx => by
    simp only [List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at h
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h.1
    · exact list_sum_map_eq_zero h.2 x hmem

private theorem sSup_eq_zero_of_bdd {S0 : Set ℕ} (hbdd : BddAbove S0) (h0 : sSup S0 = 0)
    {v : ℕ} (hv : v ∈ S0) : v = 0 :=
  Nat.eq_zero_of_le_zero (h0 ▸ le_csSup hbdd hv)

/-- If `dynX A W (reSampC f c) ρ = 0` under strictly positive sampler and query site weights, then
`reSampC f c` executes zero samplers and zero queries, so both `wireEval (reSampC f c) ρ` and
`c.eval ρ` equal `pure v` for the same deterministic value `v`. -/
theorem wireEval_reSampC_eq_pure_of_dynX_zero {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : Computational.Proofs.WordRAM.Compile.ReSamp.SampFn I)
    (A : AnsPred (reSampI I f)) (hfin : Computational.Proofs.WordRAM.Compile.GsuppFiniteA.GsuppFiniteAll _ A)
    (W : SiteD O (reSampI I f))
    (hsPos : ∀ s x, 0 < W.s s x) (hqPos : ∀ g x, 0 < W.q g x) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ),
      Computational.Proofs.WordRAM.Compile.DynSites.dynX A W
        (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC f c) ρ = 0 →
      ∃ v : t.denote,
        Computational.Proofs.WordRAM.Compile.Interface.wireEval
          (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC f c) ρ = pure v ∧
        c.eval ρ = pure v := by
  intro Γ t c
  induction c with
  | ret e => intro ρ _; exact ⟨e.eval ρ, rfl, rfl⟩
  | sample s e =>
    intro ρ h0
    have hs := hsPos s (e.eval ρ)
    change exprWork W.f e ρ + W.s s (e.eval ρ) = 0 at h0
    omega
  | query g e =>
    intro ρ h0
    have hq := hqPos g (e.eval ρ)
    change exprWork W.f e ρ + W.q g (e.eval ρ) = 0 at h0
    omega
  | bind c k ihc ihk =>
    intro ρ h0
    dsimp only [Computational.Proofs.WordRAM.Compile.ReSamp.reSampC,
      Computational.Proofs.WordRAM.Compile.DynSites.dynX] at h0
    obtain ⟨hc0, hkSup0⟩ := Nat.add_eq_zero_iff.mp h0
    obtain ⟨x, hxW, hxE⟩ := ihc ρ hc0
    have hxMem : x ∈ Computational.Proofs.WordRAM.Compile.Interface.gsupp (reSampI I f) A
        (Computational.Proofs.WordRAM.Compile.Interface.wireEval
          (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC f c) ρ) := by
      rw [hxW]; simp [Computational.Proofs.WordRAM.Compile.Interface.gsupp, OptionT.run_pure]
    have hbdd : BddAbove ((fun x => Computational.Proofs.WordRAM.Compile.DynSites.dynX A W
        (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC f k) (.cons x ρ)) ''
        Computational.Proofs.WordRAM.Compile.Interface.gsupp (reSampI I f) A
          (Computational.Proofs.WordRAM.Compile.Interface.wireEval
            (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC f c) ρ)) :=
      ((hfin _).image _).bddAbove
    have hk0 := sSup_eq_zero_of_bdd hbdd hkSup0 ⟨x, hxMem, rfl⟩
    obtain ⟨y, hyW, hyE⟩ := ihk (.cons x ρ) hk0
    exact ⟨y, by simp [Computational.Proofs.WordRAM.Compile.ReSamp.reSampC,
      Computational.Proofs.WordRAM.Compile.Interface.wireEval, hxW, hyW],
      by simp [Comp.eval, hxE, hyE]⟩
  | ite b c d ihc ihd =>
    intro ρ h0
    dsimp only [Computational.Proofs.WordRAM.Compile.ReSamp.reSampC,
      Computational.Proofs.WordRAM.Compile.DynSites.dynX] at h0
    obtain ⟨_, hbr⟩ := Nat.add_eq_zero_iff.mp h0
    cases hb : b.eval ρ with
    | true =>
      rw [hb] at hbr
      obtain ⟨v, hvW, hvE⟩ := ihc ρ hbr
      exact ⟨v, by simp [Computational.Proofs.WordRAM.Compile.ReSamp.reSampC,
        Computational.Proofs.WordRAM.Compile.Interface.wireEval, hb, hvW],
        by simp [Comp.eval, hb, hvE]⟩
    | false =>
      rw [hb] at hbr
      obtain ⟨v, hvW, hvE⟩ := ihd ρ hbr
      exact ⟨v, by simp [Computational.Proofs.WordRAM.Compile.ReSamp.reSampC,
        Computational.Proofs.WordRAM.Compile.Interface.wireEval, hb, hvW],
        by simp [Comp.eval, hb, hvE]⟩
  | caseOpt e n s ihn ihs =>
    intro ρ h0
    dsimp only [Computational.Proofs.WordRAM.Compile.ReSamp.reSampC,
      Computational.Proofs.WordRAM.Compile.DynSites.dynX] at h0
    obtain ⟨_, hbr⟩ := Nat.add_eq_zero_iff.mp h0
    cases he : e.eval ρ with
    | none =>
      rw [he] at hbr
      obtain ⟨v, hvW, hvE⟩ := ihn ρ hbr
      exact ⟨v, by simp [Computational.Proofs.WordRAM.Compile.ReSamp.reSampC,
        Computational.Proofs.WordRAM.Compile.Interface.wireEval, he, hvW],
        by simp [Comp.eval, he, hvE]⟩
    | some x =>
      rw [he] at hbr
      obtain ⟨v, hvW, hvE⟩ := ihs (.cons x ρ) hbr
      exact ⟨v, by simp [Computational.Proofs.WordRAM.Compile.ReSamp.reSampC,
        Computational.Proofs.WordRAM.Compile.Interface.wireEval, he, hvW],
        by simp [Comp.eval, he, hvE]⟩
  | caseSum e l r ihl ihr =>
    intro ρ h0
    dsimp only [Computational.Proofs.WordRAM.Compile.ReSamp.reSampC,
      Computational.Proofs.WordRAM.Compile.DynSites.dynX] at h0
    obtain ⟨_, hbr⟩ := Nat.add_eq_zero_iff.mp h0
    cases he : e.eval ρ with
    | inl x =>
      rw [he] at hbr
      obtain ⟨v, hvW, hvE⟩ := ihl (.cons x ρ) hbr
      exact ⟨v, by simp [Computational.Proofs.WordRAM.Compile.ReSamp.reSampC,
        Computational.Proofs.WordRAM.Compile.Interface.wireEval, he, hvW],
        by simp [Comp.eval, he, hvE]⟩
    | inr y =>
      rw [he] at hbr
      obtain ⟨v, hvW, hvE⟩ := ihr (.cons y ρ) hbr
      exact ⟨v, by simp [Computational.Proofs.WordRAM.Compile.ReSamp.reSampC,
        Computational.Proofs.WordRAM.Compile.Interface.wireEval, he, hvW],
        by simp [Comp.eval, he, hvE]⟩
  | iter n e body ih =>
    intro ρ h0
    dsimp only [Computational.Proofs.WordRAM.Compile.ReSamp.reSampC,
      Computational.Proofs.WordRAM.Compile.DynSites.dynX] at h0
    obtain ⟨_, hmul⟩ := Nat.add_eq_zero_iff.mp h0
    cases n with
    | zero => exact ⟨e.eval ρ, rfl, rfl⟩
    | succ m =>
      have hsup0 : sSup {v | ∃ k < m + 1, ∃ a ∈
          Computational.Proofs.WordRAM.Compile.Interface.gsupp (reSampI I f) A
            (_root_.ReductionDsl.iterM (fun a =>
              Computational.Proofs.WordRAM.Compile.Interface.wireEval
                (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC f body) (.cons a ρ))
              k (e.eval ρ)),
          v = Computational.Proofs.WordRAM.Compile.DynSites.dynX A W
            (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC f body) (.cons a ρ)} = 0 := by
        rcases Nat.mul_eq_zero.mp hmul with h | h
        · exact absurd h (Nat.succ_ne_zero m)
        · exact h
      have hbdd : BddAbove {v | ∃ k < m + 1, ∃ a ∈
          Computational.Proofs.WordRAM.Compile.Interface.gsupp (reSampI I f) A
            (_root_.ReductionDsl.iterM (fun a =>
              Computational.Proofs.WordRAM.Compile.Interface.wireEval
                (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC f body) (.cons a ρ))
              k (e.eval ρ)),
          v = Computational.Proofs.WordRAM.Compile.DynSites.dynX A W
            (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC f body) (.cons a ρ)} := by
        refine Set.Finite.bddAbove ((Set.finite_Iio (m + 1)).biUnion fun k _ =>
          (hfin (_root_.ReductionDsl.iterM (fun a =>
              Computational.Proofs.WordRAM.Compile.Interface.wireEval
                (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC f body) (.cons a ρ))
              k (e.eval ρ))).image fun a =>
            Computational.Proofs.WordRAM.Compile.DynSites.dynX A W
              (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC f body) (.cons a ρ)) |>.mono ?_
        rintro v ⟨k, hk, a, ha, rfl⟩
        exact Set.mem_biUnion (x := k) hk ⟨a, ha, rfl⟩
      have hstep : ∀ k ≤ m + 1, ∃ v,
          _root_.ReductionDsl.iterM (fun a =>
            Computational.Proofs.WordRAM.Compile.Interface.wireEval
              (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC f body) (.cons a ρ))
            k (e.eval ρ) = pure v ∧
          _root_.ReductionDsl.iterM (fun a => body.eval (.cons a ρ)) k (e.eval ρ) = pure v := by
        intro k
        induction k with
        | zero => intro _; exact ⟨e.eval ρ, rfl, rfl⟩
        | succ k ihk =>
          intro hk
          obtain ⟨a, haW, haE⟩ := ihk (Nat.le_of_succ_le hk)
          have haMem : a ∈ Computational.Proofs.WordRAM.Compile.Interface.gsupp (reSampI I f) A
              (_root_.ReductionDsl.iterM (fun a =>
                Computational.Proofs.WordRAM.Compile.Interface.wireEval
                  (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC f body) (.cons a ρ))
                k (e.eval ρ)) := by
            rw [haW]; simp [Computational.Proofs.WordRAM.Compile.Interface.gsupp, OptionT.run_pure]
          have hb0 := sSup_eq_zero_of_bdd hbdd hsup0 ⟨k, hk, a, haMem, rfl⟩
          obtain ⟨v, hvW, hvE⟩ := ih (.cons a ρ) hb0
          exact ⟨v, by rw [iterM_succ_right, haW, pure_bind, hvW],
            by rw [iterM_succ_right, haE, pure_bind, hvE]⟩
      exact hstep (m + 1) le_rfl
  | findM K l p ih =>
    intro ρ h0
    dsimp only [Computational.Proofs.WordRAM.Compile.ReSamp.reSampC,
      Computational.Proofs.WordRAM.Compile.DynSites.dynX] at h0
    have hall := list_sum_map_eq_zero (Nat.add_eq_zero_iff.mp h0).2
    suffices ∀ xs, (∀ x ∈ xs, Computational.Proofs.WordRAM.Compile.DynSites.dynX A W
        (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC f p) (.cons x ρ) = 0) →
        ∃ v, _root_.ReductionDsl.findML (fun x =>
          Computational.Proofs.WordRAM.Compile.Interface.wireEval
            (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC f p) (.cons x ρ)) xs = pure v ∧
        _root_.ReductionDsl.findML (fun x => p.eval (.cons x ρ)) xs = pure v from
      this _ hall
    intro xs; induction xs with
    | nil => intro _; exact ⟨none, rfl, rfl⟩
    | cons x xs ihxs =>
      intro hxs
      obtain ⟨b, hbW, hbE⟩ := ih (.cons x ρ) (hxs x (by simp))
      cases b with
      | true => exact ⟨some x, by simp [_root_.ReductionDsl.findML, hbW], by simp [_root_.ReductionDsl.findML, hbE]⟩
      | false =>
        obtain ⟨v, hvW, hvE⟩ := ihxs fun y hy => hxs y (by simp [hy])
        exact ⟨v, by simp [_root_.ReductionDsl.findML, hbW, hvW], by simp [_root_.ReductionDsl.findML, hbE, hvE]⟩
  | anyM K l p ih =>
    intro ρ h0
    dsimp only [Computational.Proofs.WordRAM.Compile.ReSamp.reSampC,
      Computational.Proofs.WordRAM.Compile.DynSites.dynX] at h0
    have hall := list_sum_map_eq_zero (Nat.add_eq_zero_iff.mp h0).2
    suffices ∀ xs, (∀ x ∈ xs, Computational.Proofs.WordRAM.Compile.DynSites.dynX A W
        (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC f p) (.cons x ρ) = 0) →
        ∃ v, _root_.ReductionDsl.anyML (fun x =>
          Computational.Proofs.WordRAM.Compile.Interface.wireEval
            (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC f p) (.cons x ρ)) xs = pure v ∧
        _root_.ReductionDsl.anyML (fun x => p.eval (.cons x ρ)) xs = pure v from
      this _ hall
    intro xs; induction xs with
    | nil => intro _; exact ⟨false, rfl, rfl⟩
    | cons x xs ihxs =>
      intro hxs
      obtain ⟨b, hbW, hbE⟩ := ih (.cons x ρ) (hxs x (by simp))
      cases b with
      | true => exact ⟨true, by simp [_root_.ReductionDsl.anyML, hbW], by simp [_root_.ReductionDsl.anyML, hbE]⟩
      | false =>
        obtain ⟨v, hvW, hvE⟩ := ihxs fun y hy => hxs y (by simp [hy])
        exact ⟨v, by simp [_root_.ReductionDsl.anyML, hbW, hvW], by simp [_root_.ReductionDsl.anyML, hbE, hvE]⟩
  | mapM K l p ih =>
    intro ρ h0
    dsimp only [Computational.Proofs.WordRAM.Compile.ReSamp.reSampC,
      Computational.Proofs.WordRAM.Compile.DynSites.dynX] at h0
    have hall := list_sum_map_eq_zero (Nat.add_eq_zero_iff.mp h0).2
    suffices ∀ xs, (∀ x ∈ xs, Computational.Proofs.WordRAM.Compile.DynSites.dynX A W
        (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC f p) (.cons x ρ) = 0) →
        ∃ v, _root_.ReductionDsl.mapML (fun x =>
          Computational.Proofs.WordRAM.Compile.Interface.wireEval
            (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC f p) (.cons x ρ)) xs = pure v ∧
        _root_.ReductionDsl.mapML (fun x => p.eval (.cons x ρ)) xs = pure v from
      this _ hall
    intro xs; induction xs with
    | nil => intro _; exact ⟨[], rfl, rfl⟩
    | cons x xs ihxs =>
      intro hxs
      obtain ⟨y, hyW, hyE⟩ := ih (.cons x ρ) (hxs x (by simp))
      obtain ⟨ys, hysW, hysE⟩ := ihxs fun z hz => hxs z (by simp [hz])
      exact ⟨y :: ys, by simp [_root_.ReductionDsl.mapML, hyW, hysW],
        by simp [_root_.ReductionDsl.mapML, hyE, hysE]⟩
  | consumeFirstM K l p mk ih =>
    intro ρ h0
    dsimp only [Computational.Proofs.WordRAM.Compile.ReSamp.reSampC,
      Computational.Proofs.WordRAM.Compile.DynSites.dynX] at h0
    have hall := list_sum_map_eq_zero (Nat.add_eq_zero_iff.mp h0).2
    suffices ∀ xs, (∀ x ∈ xs, Computational.Proofs.WordRAM.Compile.DynSites.dynX A W
        (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC f p) (.cons x ρ) = 0) →
        ∃ v, _root_.ReductionDsl.consumeFirstML (fun x =>
          Computational.Proofs.WordRAM.Compile.Interface.wireEval
            (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC f p) (.cons x ρ))
          (fun x => mk.eval (.cons x ρ)) xs = pure v ∧
        _root_.ReductionDsl.consumeFirstML (fun x => p.eval (.cons x ρ))
          (fun x => mk.eval (.cons x ρ)) xs = pure v from
      this _ (fun x hx => (Nat.add_eq_zero_iff.mp (hall x hx)).1)
    intro xs; induction xs with
    | nil => intro _; exact ⟨(false, []), rfl, rfl⟩
    | cons x xs ihxs =>
      intro hxs
      obtain ⟨b, hbW, hbE⟩ := ih (.cons x ρ) (hxs x (by simp))
      cases b with
      | true =>
        exact ⟨(true, mk.eval (.cons x ρ) :: xs),
          by simp [_root_.ReductionDsl.consumeFirstML, hbW],
          by simp [_root_.ReductionDsl.consumeFirstML, hbE]⟩
      | false =>
        obtain ⟨r, hrW, hrE⟩ := ihxs fun y hy => hxs y (by simp [hy])
        exact ⟨(r.1, x :: r.2),
          by simp [_root_.ReductionDsl.consumeFirstML, hbW, hrW],
          by simp [_root_.ReductionDsl.consumeFirstML, hbE, hrE]⟩
  | foldM K l z g ih =>
    intro ρ h0
    dsimp only [Computational.Proofs.WordRAM.Compile.ReSamp.reSampC,
      Computational.Proofs.WordRAM.Compile.DynSites.dynX] at h0
    obtain ⟨_, hmul⟩ := Nat.add_eq_zero_iff.mp h0
    cases K with
    | zero => exact ⟨z.eval ρ, by simp [Computational.Proofs.WordRAM.Compile.ReSamp.reSampC,
        Computational.Proofs.WordRAM.Compile.Interface.wireEval, _root_.ReductionDsl.foldML],
        by simp [Comp.eval, _root_.ReductionDsl.foldML]⟩
    | succ M =>
      have hsup0 : sSup {v | ∃ k < M + 1, ∃ x ∈ (l.eval ρ).take (M + 1), ∃ acc ∈
          Computational.Proofs.WordRAM.Compile.Interface.gsupp (reSampI I f) A
            (_root_.ReductionDsl.foldML (fun x acc =>
              Computational.Proofs.WordRAM.Compile.Interface.wireEval
                (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC f g) (.cons x (.cons acc ρ)))
              (z.eval ρ) ((l.eval ρ).take k)),
          v = Computational.Proofs.WordRAM.Compile.DynSites.dynX A W
            (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC f g) (.cons x (.cons acc ρ))} = 0 := by
        rcases Nat.mul_eq_zero.mp hmul with h | h
        · exact absurd h (Nat.succ_ne_zero M)
        · exact h
      have hbdd : BddAbove {v | ∃ k < M + 1, ∃ x ∈ (l.eval ρ).take (M + 1), ∃ acc ∈
          Computational.Proofs.WordRAM.Compile.Interface.gsupp (reSampI I f) A
            (_root_.ReductionDsl.foldML (fun x acc =>
              Computational.Proofs.WordRAM.Compile.Interface.wireEval
                (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC f g) (.cons x (.cons acc ρ)))
              (z.eval ρ) ((l.eval ρ).take k)),
          v = Computational.Proofs.WordRAM.Compile.DynSites.dynX A W
            (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC f g) (.cons x (.cons acc ρ))} := by
        refine Set.Finite.bddAbove ((Set.finite_Iio (M + 1)).biUnion fun k _ =>
          (List.finite_toSet ((l.eval ρ).take (M + 1))).biUnion fun x _ =>
            (hfin (_root_.ReductionDsl.foldML (fun x acc =>
                Computational.Proofs.WordRAM.Compile.Interface.wireEval
                  (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC f g) (.cons x (.cons acc ρ)))
                (z.eval ρ) ((l.eval ρ).take k))).image fun acc =>
              Computational.Proofs.WordRAM.Compile.DynSites.dynX A W
                (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC f g) (.cons x (.cons acc ρ))) |>.mono ?_
        rintro v ⟨k, hk, x, hx, acc, hacc, rfl⟩
        exact Set.mem_biUnion (x := k) hk (Set.mem_biUnion (x := x) hx ⟨acc, hacc, rfl⟩)
      have hstep : ∀ k ≤ M + 1, ∃ acc,
          _root_.ReductionDsl.foldML (fun x acc =>
            Computational.Proofs.WordRAM.Compile.Interface.wireEval
              (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC f g) (.cons x (.cons acc ρ)))
            (z.eval ρ) ((l.eval ρ).take k) = pure acc ∧
          _root_.ReductionDsl.foldML (fun x acc => g.eval (.cons x (.cons acc ρ)))
            (z.eval ρ) ((l.eval ρ).take k) = pure acc := by
        intro k
        induction k with
        | zero => intro _; exact ⟨z.eval ρ, rfl, rfl⟩
        | succ k ihk =>
          intro hk
          obtain ⟨acc, haccW, haccE⟩ := ihk (Nat.le_of_succ_le hk)
          by_cases hlen : k < (l.eval ρ).length
          · have htake : (l.eval ρ).take (k + 1) = (l.eval ρ).take k ++ [(l.eval ρ)[k]] :=
              List.take_succ_eq_append_getElem hlen
            have hxMem : (l.eval ρ)[k] ∈ (l.eval ρ).take (M + 1) :=
              List.mem_take_iff_getElem.mpr ⟨k, by omega, by simp⟩
            have haccMem : acc ∈ Computational.Proofs.WordRAM.Compile.Interface.gsupp (reSampI I f) A
                (_root_.ReductionDsl.foldML (fun x acc =>
                  Computational.Proofs.WordRAM.Compile.Interface.wireEval
                    (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC f g) (.cons x (.cons acc ρ)))
                  (z.eval ρ) ((l.eval ρ).take k)) := by
              rw [haccW]; simp [Computational.Proofs.WordRAM.Compile.Interface.gsupp, OptionT.run_pure]
            have hg0 := sSup_eq_zero_of_bdd hbdd hsup0 ⟨k, hk, (l.eval ρ)[k], hxMem, acc, haccMem, rfl⟩
            obtain ⟨v, hvW, hvE⟩ := ih (.cons (l.eval ρ)[k] (.cons acc ρ)) hg0
            exact ⟨v, by rw [htake, foldML_append_singleton, haccW, pure_bind, hvW],
              by rw [htake, foldML_append_singleton, haccE, pure_bind, hvE]⟩
          · have htake : (l.eval ρ).take (k + 1) = (l.eval ρ).take k := by
              rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
            exact ⟨acc, by rw [htake]; exact haccW, by rw [htake]; exact haccE⟩
      exact hstep (M + 1) le_rfl

/-- Strengthens any cost-`0` `liftReE` `SessOK` certificate with `y = e.eval ρ`, polymorphic over
any target game `W` and interface `I` whose coin forwarder is verbatim (`∀ u, I.fwdU u = liftM ...`). -/
theorem sessOK_liftReE_zero_with_eval {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (hw0 : 0 < w)
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    (hfin : Computational.Proofs.WordRAM.Compile.GsuppFiniteA.GsuppFiniteAll _ A)
    (hsPos : ∀ s x, 0 < Wd.s s x)
    (hqPos : ∀ g x, 0 < Wd.q g x)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t}
    {Q : Env Γ → t.denote → Prop}
    (h : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 e) Q 0) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 e)
      (fun ρ y => Q ρ y ∧ y = e.eval ρ) 0 where
  fits := h.fits
  post ρ hp hρ y hy := by
    refine ⟨h.post ρ hp hρ y hy, ?_⟩
    have hd0 : Computational.Proofs.WordRAM.Compile.DynSites.dynX A Wd
        (liftReE C K Dh encPt encT decT lam I hw0 e) ρ = 0 :=
      Nat.eq_zero_of_le_zero (h.dyn ρ hp hρ)
    obtain ⟨v, hvW, hvE⟩ := wireEval_reSampC_eq_pure_of_dynX_zero _ A hfin Wd hsPos hqPos _ ρ hd0
    have hyV : y = v := by
      dsimp only [liftReE, LiftReC.liftReC] at hy
      rw [hvW] at hy
      exact Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_pure hy
    have hvE' : (Computational.Proofs.ReductionDsl.OpQuery.liftE
        (withAtomicSmp I)
        (Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid
          (SessionPrim.sessPrimSpec ℓ Pt) W)
        (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt W C K Dh encPt encT decT lam)
        (Computational.Proofs.WordRAM.Session.Fig8Compile.ptStbl ℓ Pt W I)
        (liftReX C K Dh encPt encT decT lam e)).eval ρ = pure v :=
      (Computational.Proofs.WordRAM.Session.Fig8Compile.dropSamplePtC_eval _ _ ρ).symm.trans hvE
    let P_args : CryptoVerification.E2E.RAM.SessPrimArgs ℓ Pt :=
      { C := C, K := K, Dh := Dh, encPt := encPt, encT := encT, decT := decT, lam := lam }
    have hSim := Computational.Proofs.ReductionDsl.OpQuery.simulateQ_liftE_eval
      (Computational.Proofs.WordRAM.Session.Fig8Compile.ansOK_sessPt_simAdv P_args W I hIU)
      (liftReX C K Dh encPt encT decT lam e) ρ
    rw [hvE', simulateQ_pure] at hSim
    have hvEq : v = (liftReX C K Dh encPt encT decT lam e).eval ρ := by
      have hsup : v ∈ support (pure ((liftReX C K Dh encPt encT decT lam e).eval ρ) :
          OracleComp (unifSpec + W) t.denote) := by
        rw [← hSim]; simp
      simpa using hsup
    exact hyV.trans (hvEq.trans (Computational.Proofs.WordRAM.Session.Fig8LiftReSOK.liftReX_eval
      C K Dh encPt encT decT lam e ρ))
  dyn := h.dyn

end ZeroWorkEval

/-! ## §5. Generic Trivial-Postcondition CPA Structural Engine (`cpaExpr_ok_triv` / `cpaComp_ok_triv`) -/

section CpaTrivEngine

variable {S₁ : Sig} {O₁ : Ops S₁} {ιW : Type} {W : OracleSpec ιW} {I₁ : Iface S₁ (unifSpec + W)}

/-- Tight syntactic dynamic-cost budget for `compilePureAuxExpr M e` (takes `max` across branches). -/
@[expose, reducible] def cpaExprBud (opB : O₁.Op → ℕ) :
    {Γ : List (Ty S₁)} → {t : Ty S₁} → Expr O₁ Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 0
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a | _, _, .divK _ a | _, _, .modK _ a
  | _, _, .mulK _ a => cpaExprBud opB a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b | _, _, .letE a b => cpaExprBud opB a + cpaExprBud opB b
  | _, _, .ite c a b => cpaExprBud opB c + max (cpaExprBud opB a) (cpaExprBud opB b)
  | _, _, .caseOpt e n s => cpaExprBud opB e + max (cpaExprBud opB n) (cpaExprBud opB s)
  | _, _, .caseSum e l r => cpaExprBud opB e + max (cpaExprBud opB l) (cpaExprBud opB r)
  | _, _, .tset m i a => cpaExprBud opB m + cpaExprBud opB i + cpaExprBud opB a
  | _, _, .op o a => cpaExprBud opB a + opB o
  | _, _, .findB Kc l p | _, _, .anyB Kc l p | _, _, .mapB Kc l p =>
      cpaExprBud opB l + Kc * cpaExprBud opB p
  | _, _, .foldrB Kc l z f => cpaExprBud opB l + cpaExprBud opB z + Kc * cpaExprBud opB f

/-- Syntactic `Fits w` and op-certificate side conditions for `cpaExpr_ok_triv`. -/
@[expose, reducible] def cpaExprSafe (w : ℕ) (opP : O₁.Op → Prop) :
    {Γ : List (Ty S₁)} → {t : Ty S₁} → Expr O₁ Γ t → Prop
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => True
  | _, _, .nat n => Fits w n
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a => cpaExprSafe w opP a
  | _, _, .divK k a | _, _, .modK k a => Fits w k ∧ cpaExprSafe w opP a
  | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b =>
      cpaExprSafe w opP a ∧ cpaExprSafe w opP b
  | _, _, .appendL Kc a b => Fits w Kc ∧ cpaExprSafe w opP a ∧ cpaExprSafe w opP b
  | _, _, .ite c a b => cpaExprSafe w opP c ∧ cpaExprSafe w opP a ∧ cpaExprSafe w opP b
  | _, _, .caseOpt e n s => cpaExprSafe w opP e ∧ cpaExprSafe w opP n ∧ cpaExprSafe w opP s
  | _, _, .caseSum e l r => cpaExprSafe w opP e ∧ cpaExprSafe w opP l ∧ cpaExprSafe w opP r
  | _, _, .tset m i a => cpaExprSafe w opP m ∧ cpaExprSafe w opP i ∧ cpaExprSafe w opP a
  | _, _, .op o a => opP o ∧ cpaExprSafe w opP a
  | _, _, .findB Kc l p | _, _, .anyB Kc l p =>
      Fits w Kc ∧ cpaExprSafe w opP l ∧ cpaExprSafe w opP p
  | _, _, .foldrB Kc l z f =>
      Fits w Kc ∧ Fits w (Kc + 1) ∧ cpaExprSafe w opP l ∧ cpaExprSafe w opP z ∧ cpaExprSafe w opP f
  | _, _, .add _ _ | _, _, .mulK _ _ | _, _, .cons _ _ | _, _, .mapB _ _ _ => False

/-- Tight syntactic dynamic-cost budget for `compilePureAuxComp M c` (takes `max` across branches). -/
@[expose, reducible] def cpaCompBud (opB : O₁.Op → ℕ) (qryB : I₁.Tag → ℕ) (smpB : I₁.smp.Samp → ℕ) :
    {Γ : List (Ty S₁)} → {t : Ty S₁} → Comp O₁ I₁ Γ t → ℕ
  | _, _, .ret e => cpaExprBud opB e
  | _, _, .sample s e => cpaExprBud opB e + smpB s
  | _, _, .query g e => cpaExprBud opB e + qryB g
  | _, _, .bind c k => cpaCompBud opB qryB smpB c + cpaCompBud opB qryB smpB k
  | _, _, .ite b c d =>
      cpaExprBud opB b + max (cpaCompBud opB qryB smpB c) (cpaCompBud opB qryB smpB d)
  | _, _, .caseOpt e n s =>
      cpaExprBud opB e + max (cpaCompBud opB qryB smpB n) (cpaCompBud opB qryB smpB s)
  | _, _, .caseSum e l r =>
      cpaExprBud opB e + max (cpaCompBud opB qryB smpB l) (cpaCompBud opB qryB smpB r)
  | _, _, .iter _ _ _ | _, _, .findM _ _ _ | _, _, .anyM _ _ _
  | _, _, .mapM _ _ _ | _, _, .consumeFirstM _ _ _ _ | _, _, .foldM _ _ _ _ => 0

/-- Syntactic `Fits w` and op/query/sample-certificate side conditions for `cpaComp_ok_triv`. -/
@[expose, reducible] def cpaCompSafe (w : ℕ) (opP : O₁.Op → Prop) (qryP : I₁.Tag → Prop)
    (smpP : I₁.smp.Samp → Prop) : {Γ : List (Ty S₁)} → {t : Ty S₁} → Comp O₁ I₁ Γ t → Prop
  | _, _, .ret e => cpaExprSafe w opP e
  | _, _, .sample s e => smpP s ∧ cpaExprSafe w opP e
  | _, _, .query g e => qryP g ∧ cpaExprSafe w opP e
  | _, _, .bind c k => cpaCompSafe w opP qryP smpP c ∧ cpaCompSafe w opP qryP smpP k
  | _, _, .ite b c d =>
      cpaExprSafe w opP b ∧ cpaCompSafe w opP qryP smpP c ∧ cpaCompSafe w opP qryP smpP d
  | _, _, .caseOpt e n s =>
      cpaExprSafe w opP e ∧ cpaCompSafe w opP qryP smpP n ∧ cpaCompSafe w opP qryP smpP s
  | _, _, .caseSum e l r =>
      cpaExprSafe w opP e ∧ cpaCompSafe w opP qryP smpP l ∧ cpaCompSafe w opP qryP smpP r
  | _, _, .iter _ _ _ | _, _, .findM _ _ _ | _, _, .anyM _ _ _
  | _, _, .mapM _ _ _ | _, _, .consumeFirstM _ _ _ _ | _, _, .foldM _ _ _ _ => False

section Soundness

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {auxT : Ty (atomicSig ℓ Pt)}

/-- `envTl` preserves the trailing `auxVar` slot in `mapCtx f auxT (a :: Γ)`. -/
theorem env_get_auxVar_tl {S₁ S₂ : Sig} {f : S₁.Base → Ty S₂} {auxT : Ty S₂}
    {a : Ty S₁} {Γ : List (Ty S₁)} (ρ : Env (mapCtx f auxT (a :: Γ))) :
    (envTl ρ).get (auxVar f auxT Γ) = ρ.get (auxVar f auxT (a :: Γ)) := by
  rcases ρ with _ | ⟨_, _⟩; rfl

/-- Structural `SessOK` with trivial postcondition and aux-slot invariant `AuxP` for any
`compilePureAuxExpr M e`. -/
theorem cpaExpr_ok_aux
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
      (withAtomicSmp I) auxT)
    (AuxP : auxT.denote → Prop) (opB : O₁.Op → ℕ) (opP : O₁.Op → Prop)
    (hop : ∀ o, opP o →
      SessOK w enc A Wd (fun ρ => AuxP (envHd (envTl ρ)))
        (liftReE C K Dh encPt encT decT lam I hw0 (M.opMacro o)) (fun _ _ => True) (opB o)) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t)
      (P : Env (mapCtx M.fSort auxT Γ) → Prop),
      (∀ ρ, P ρ → AuxP (ρ.get (auxVar M.fSort auxT Γ))) →
      cpaExprSafe w opP e →
      SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M e))
        (fun _ _ => True) (cpaExprBud opB e)
  | _, _, .var _, P, _, _ => (liftReE_var P _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  | _, _, .unit, P, _, _ => (liftReE_unit P).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  | _, _, .bool b, P, _, _ => (liftReE_bool P b).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  | _, _, .nat n, P, _, hn => (liftReE_nat P n hn).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  | _, _, .none, P, _, _ => (liftReE_none P).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  | _, _, .nil, P, _, _ => (liftReE_nil P).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  | _, _, .not a, P, haux, ha =>
      (liftReE_not (cpaExpr_ok_aux M AuxP opB opP hop a P haux ha)).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  | _, _, .fst a, P, haux, ha =>
      (liftReE_fst (cpaExpr_ok_aux M AuxP opB opP hop a P haux ha)).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  | _, _, .snd a, P, haux, ha =>
      (liftReE_snd (cpaExpr_ok_aux M AuxP opB opP hop a P haux ha)).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  | _, _, .inl a, P, haux, ha =>
      (liftReE_inl (cpaExpr_ok_aux M AuxP opB opP hop a P haux ha)).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  | _, _, .inr a, P, haux, ha =>
      (liftReE_inr (cpaExpr_ok_aux M AuxP opB opP hop a P haux ha)).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  | _, _, .some a, P, haux, ha =>
      (liftReE_some (cpaExpr_ok_aux M AuxP opB opP hop a P haux ha)).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  | _, _, .len a, P, haux, ha =>
      (liftReE_len (cpaExpr_ok_aux M AuxP opB opP hop a P haux ha)).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  | _, _, .tconst a, P, haux, ha =>
      (liftReE_tconst (cpaExpr_ok_aux M AuxP opB opP hop a P haux ha)).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  | _, _, .divK k a, P, haux, h =>
      (liftReE_divK k h.1 (cpaExpr_ok_aux M AuxP opB opP hop a P haux h.2)).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  | _, _, .modK k a, P, haux, h =>
      (liftReE_modK k h.1 (cpaExpr_ok_aux M AuxP opB opP hop a P haux h.2)).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  | _, _, .sub a b, P, haux, h =>
      (liftReE_sub (cpaExpr_ok_aux M AuxP opB opP hop a P haux h.1)
        (cpaExpr_ok_aux M AuxP opB opP hop b P haux h.2)).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  | _, _, .lt a b, P, haux, h =>
      (liftReE_lt (cpaExpr_ok_aux M AuxP opB opP hop a P haux h.1)
        (cpaExpr_ok_aux M AuxP opB opP hop b P haux h.2)).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  | _, _, .eqN a b, P, haux, h =>
      (liftReE_eqN (cpaExpr_ok_aux M AuxP opB opP hop a P haux h.1)
        (cpaExpr_ok_aux M AuxP opB opP hop b P haux h.2)).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  | _, _, .and a b, P, haux, h =>
      (liftReE_and (cpaExpr_ok_aux M AuxP opB opP hop a P haux h.1)
        (cpaExpr_ok_aux M AuxP opB opP hop b P haux h.2)).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  | _, _, .pair a b, P, haux, h =>
      (liftReE_pair (cpaExpr_ok_aux M AuxP opB opP hop a P haux h.1)
        (cpaExpr_ok_aux M AuxP opB opP hop b P haux h.2)).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  | _, _, .take a b, P, haux, h =>
      (liftReE_take (cpaExpr_ok_aux M AuxP opB opP hop a P haux h.1)
        (cpaExpr_ok_aux M AuxP opB opP hop b P haux h.2)).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  | _, _, .appendL Kc a b, P, haux, h =>
      (liftReE_appendL Kc h.1 (cpaExpr_ok_aux M AuxP opB opP hop a P haux h.2.1)
        (cpaExpr_ok_aux M AuxP opB opP hop b P haux h.2.2)).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  | _, _, .tget m i, P, haux, h =>
      (liftReE_tget (cpaExpr_ok_aux M AuxP opB opP hop m P haux h.1)
        (cpaExpr_ok_aux M AuxP opB opP hop i P haux h.2)).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  | _, _, .tset m i a, P, haux, h =>
      (liftReE_tset (cpaExpr_ok_aux M AuxP opB opP hop m P haux h.1)
        (cpaExpr_ok_aux M AuxP opB opP hop i P haux h.2.1)
        (cpaExpr_ok_aux M AuxP opB opP hop a P haux h.2.2)).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  | _, _, .letE a b, P, haux, h =>
      liftReE_letE (cpaExpr_ok_aux M AuxP opB opP hop a P haux h.1)
        (cpaExpr_ok_aux M AuxP opB opP hop b _
          (fun ρ' hP => env_get_auxVar_tl ρ' ▸ haux (envTl ρ') hP.1) h.2)
  | _, _, .ite c a b, P, haux, h =>
      liftReE_ite_u (cpaExpr_ok_aux M AuxP opB opP hop c P haux h.1)
        ((cpaExpr_ok_aux M AuxP opB opP hop a P haux h.2.1).conseq (fun _ h => h) (fun _ _ _ _ => trivial)
          (Nat.le_max_left _ _))
        ((cpaExpr_ok_aux M AuxP opB opP hop b P haux h.2.2).conseq (fun _ h => h) (fun _ _ _ _ => trivial)
          (Nat.le_max_right _ _))
  | _, _, .caseOpt e n s, P, haux, h =>
      liftReE_caseOpt (Qa := fun _ _ => True) (cpaExpr_ok_aux M AuxP opB opP hop e P haux h.1)
        (fun _ _ _ _ => trivial)
        ((cpaExpr_ok_aux M AuxP opB opP hop n _ (fun ρ hP => haux ρ hP.1) h.2.1).conseq
          (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.le_max_left _ _))
        ((cpaExpr_ok_aux M AuxP opB opP hop s _
          (fun ρ' hP => env_get_auxVar_tl ρ' ▸ haux (envTl ρ') hP.1) h.2.2).conseq
          (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.le_max_right _ _))
  | _, _, .caseSum e l r, P, haux, h =>
      liftReE_caseSum (Qa := fun _ _ => True) (Qb := fun _ _ => True)
        (cpaExpr_ok_aux M AuxP opB opP hop e P haux h.1)
        (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
        ((cpaExpr_ok_aux M AuxP opB opP hop l _
          (fun ρ' hP => env_get_auxVar_tl ρ' ▸ haux (envTl ρ') hP.1) h.2.1).conseq
          (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.le_max_left _ _))
        ((cpaExpr_ok_aux M AuxP opB opP hop r _
          (fun ρ' hP => env_get_auxVar_tl ρ' ▸ haux (envTl ρ') hP.1) h.2.2).conseq
          (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.le_max_right _ _))
  | _, _, .op o a, P, haux, h =>
      liftReE_compilePureAuxExpr_op (OpPre := fun _ aux => AuxP aux) (OpPost := fun _ _ _ => True)
        M o a (cpaExpr_ok_aux M AuxP opB opP hop a P haux h.2)
        ((hop o h.1).conseq (fun ρ hP => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨⟩⟩⟩; exact hP)
          (fun _ _ _ _ => trivial) le_rfl)
        (fun ρ _ hP _ => haux ρ hP) (fun _ _ _ _ _ _ => trivial)
  | _, _, .findB Kc l p, P, haux, h =>
      (liftReE_findB Kc Kc h.1 (ElemOK := fun _ _ => True)
        ((cpaExpr_ok_aux M AuxP opB opP hop l P haux h.2.1).conseq (fun _ h => h)
          (fun _ _ _ _ => ⟨List.length_take_le _ _, fun _ _ => trivial⟩) le_rfl)
        (cpaExpr_ok_aux M AuxP opB opP hop p _
          (fun ρ' hP => env_get_auxVar_tl ρ' ▸ haux (envTl ρ') hP.1) h.2.2)).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  | _, _, .anyB Kc l p, P, haux, h =>
      liftReE_anyB Kc Kc h.1 (ElemOK := fun _ _ => True)
        ((cpaExpr_ok_aux M AuxP opB opP hop l P haux h.2.1).conseq (fun _ h => h)
          (fun _ _ _ _ => ⟨List.length_take_le _ _, fun _ _ => trivial⟩) le_rfl)
        (cpaExpr_ok_aux M AuxP opB opP hop p _
          (fun ρ' hP => env_get_auxVar_tl ρ' ▸ haux (envTl ρ') hP.1) h.2.2)
  | _, _, .foldrB Kc l z f, P, haux, h =>
      (liftReE_foldrB Kc h.1 h.2.1 (fun _ _ => True) (fun _ _ _ => True)
        ((cpaExpr_ok_aux M AuxP opB opP hop l P haux h.2.2.1).conseq (fun _ h => h)
          (fun _ _ _ _ _ _ => trivial) le_rfl)
        (cpaExpr_ok_aux M AuxP opB opP hop z P haux h.2.2.2.1)
        (fun _ _ => cpaExpr_ok_aux M AuxP opB opP hop f _
          (fun ρ' hP => env_get_auxVar_tl ρ' ▸ env_get_auxVar_tl (envTl ρ') ▸ haux (envTl (envTl ρ')) hP.1)
          h.2.2.2.2)).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  | _, _, .add _ _, _, _, h | _, _, .mulK _ _, _, _, h | _, _, .cons _ _, _, _, h
  | _, _, .mapB _ _ _, _, _, h => False.elim h

/-- Structural `SessOK` with trivial postcondition and aux-slot invariant `AuxP` for any
`compilePureAuxComp M c`. -/
theorem cpaComp_ok_aux
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
      (withAtomicSmp I) auxT)
    (AuxP : auxT.denote → Prop)
    (opB : O₁.Op → ℕ) (qryB : I₁.Tag → ℕ) (smpB : I₁.smp.Samp → ℕ)
    (opP : O₁.Op → Prop) (qryP : I₁.Tag → Prop) (smpP : I₁.smp.Samp → Prop)
    (hop : ∀ o, opP o →
      SessOK w enc A Wd (fun ρ => AuxP (envHd (envTl ρ)))
        (liftReE C K Dh encPt encT decT lam I hw0 (M.opMacro o)) (fun _ _ => True) (opB o))
    (hqry : ∀ g, qryP g →
      SessOK w enc A Wd (fun ρ => AuxP (envHd (envTl ρ)))
        (liftReC C K Dh encPt encT decT lam I hw0 (M.queryMacro g)) (fun _ _ => True) (qryB g))
    (hsmp : ∀ s, smpP s →
      SessOK w enc A Wd (fun ρ => AuxP (envHd (envTl ρ)))
        (liftReC C K Dh encPt encT decT lam I hw0 (M.sampMacro s)) (fun _ _ => True) (smpB s)) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t)
      (P : Env (mapCtx M.fSort auxT Γ) → Prop),
      (∀ ρ, P ρ → AuxP (ρ.get (auxVar M.fSort auxT Γ))) →
      cpaCompSafe w opP qryP smpP c →
      SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M c))
        (fun _ _ => True) (cpaCompBud opB qryB smpB c)
  | _, _, .ret e, P, haux, he => cpaExpr_ok_aux M AuxP opB opP hop e P haux he
  | _, _, .sample s e, P, haux, h =>
      liftReC_compilePureAuxComp_sample (SPre := fun _ aux => AuxP aux) (SPost := fun _ _ _ => True)
        M s e (cpaExpr_ok_aux M AuxP opB opP hop e P haux h.2)
        ((hsmp s h.1).conseq (fun ρ hP => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨⟩⟩⟩; exact hP)
          (fun _ _ _ _ => trivial) le_rfl)
        (fun ρ _ hP _ => haux ρ hP) (fun _ _ _ _ _ _ => trivial)
  | _, _, .query g e, P, haux, h =>
      liftReC_compilePureAuxComp_query (QPre := fun _ aux => AuxP aux) (QPost := fun _ _ _ => True)
        M g e (cpaExpr_ok_aux M AuxP opB opP hop e P haux h.2)
        ((hqry g h.1).conseq (fun ρ hP => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨⟩⟩⟩; exact hP)
          (fun _ _ _ _ => trivial) le_rfl)
        (fun ρ _ hP _ => haux ρ hP) (fun _ _ _ _ _ _ => trivial)
  | _, _, .bind c k, P, haux, h =>
      cpaC_bind M (cpaComp_ok_aux M AuxP opB qryB smpB opP qryP smpP hop hqry hsmp c P haux h.1)
        (cpaComp_ok_aux M AuxP opB qryB smpB opP qryP smpP hop hqry hsmp k _
          (fun ρ' hP => env_get_auxVar_tl ρ' ▸ haux (envTl ρ') hP.1) h.2)
  | _, _, .ite b c d, P, haux, h =>
      cpaC_ite M (cpaExpr_ok_aux M AuxP opB opP hop b P haux h.1)
        ((cpaComp_ok_aux M AuxP opB qryB smpB opP qryP smpP hop hqry hsmp c _
          (fun ρ hP => haux ρ hP.1) h.2.1).conseq
          (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.le_max_left _ _))
        ((cpaComp_ok_aux M AuxP opB qryB smpB opP qryP smpP hop hqry hsmp d _
          (fun ρ hP => haux ρ hP.1) h.2.2).conseq
          (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.le_max_right _ _))
  | _, _, .caseOpt e n s, P, haux, h =>
      cpaC_caseOpt M (Qa := fun _ _ => True) (cpaExpr_ok_aux M AuxP opB opP hop e P haux h.1)
        (fun _ _ _ _ => trivial)
        ((cpaComp_ok_aux M AuxP opB qryB smpB opP qryP smpP hop hqry hsmp n _
          (fun ρ hP => haux ρ hP.1) h.2.1).conseq
          (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.le_max_left _ _))
        ((cpaComp_ok_aux M AuxP opB qryB smpB opP qryP smpP hop hqry hsmp s _
          (fun ρ' hP => env_get_auxVar_tl ρ' ▸ haux (envTl ρ') hP.1) h.2.2).conseq
          (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.le_max_right _ _))
  | _, _, .caseSum e l r, P, haux, h =>
      cpaC_caseSum M (Qa := fun _ _ => True) (Qb := fun _ _ => True)
        (cpaExpr_ok_aux M AuxP opB opP hop e P haux h.1)
        (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
        ((cpaComp_ok_aux M AuxP opB qryB smpB opP qryP smpP hop hqry hsmp l _
          (fun ρ' hP => env_get_auxVar_tl ρ' ▸ haux (envTl ρ') hP.1) h.2.1).conseq
          (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.le_max_left _ _))
        ((cpaComp_ok_aux M AuxP opB qryB smpB opP qryP smpP hop hqry hsmp r _
          (fun ρ' hP => env_get_auxVar_tl ρ' ▸ haux (envTl ρ') hP.1) h.2.2).conseq
          (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.le_max_right _ _))
  | _, _, .iter _ _ _, _, _, h | _, _, .findM _ _ _, _, _, h | _, _, .anyM _ _ _, _, _, h
  | _, _, .mapM _ _ _, _, _, h | _, _, .consumeFirstM _ _ _ _, _, _, h | _, _, .foldM _ _ _ _, _, _, h =>
      False.elim h

/-- Structural `SessOK` with trivial postcondition for any `compilePureAuxExpr M e`. -/
theorem cpaExpr_ok_triv
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
      (withAtomicSmp I) auxT)
    (opB : O₁.Op → ℕ) (opP : O₁.Op → Prop)
    (hop : ∀ o, opP o →
      SessOK w enc A Wd (fun _ => True)
        (liftReE C K Dh encPt encT decT lam I hw0 (M.opMacro o)) (fun _ _ => True) (opB o))
    {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t)
    (P : Env (mapCtx M.fSort auxT Γ) → Prop) (h : cpaExprSafe w opP e) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M e))
      (fun _ _ => True) (cpaExprBud opB e) :=
  cpaExpr_ok_aux M (fun _ => True) opB opP hop e P (fun _ _ => trivial) h

/-- Structural `SessOK` with trivial postcondition for any `compilePureAuxComp M c`. -/
theorem cpaComp_ok_triv
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
      (withAtomicSmp I) auxT)
    (opB : O₁.Op → ℕ) (qryB : I₁.Tag → ℕ) (smpB : I₁.smp.Samp → ℕ)
    (opP : O₁.Op → Prop) (qryP : I₁.Tag → Prop) (smpP : I₁.smp.Samp → Prop)
    (hop : ∀ o, opP o →
      SessOK w enc A Wd (fun _ => True)
        (liftReE C K Dh encPt encT decT lam I hw0 (M.opMacro o)) (fun _ _ => True) (opB o))
    (hqry : ∀ g, qryP g →
      SessOK w enc A Wd (fun _ => True)
        (liftReC C K Dh encPt encT decT lam I hw0 (M.queryMacro g)) (fun _ _ => True) (qryB g))
    (hsmp : ∀ s, smpP s →
      SessOK w enc A Wd (fun _ => True)
        (liftReC C K Dh encPt encT decT lam I hw0 (M.sampMacro s)) (fun _ _ => True) (smpB s))
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t)
    (P : Env (mapCtx M.fSort auxT Γ) → Prop) (h : cpaCompSafe w opP qryP smpP c) :
    SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M c))
      (fun _ _ => True) (cpaCompBud opB qryB smpB c) :=
  cpaComp_ok_aux M (fun _ => True) opB qryB smpB opP qryP smpP hop hqry hsmp c P
    (fun _ _ => trivial) h

/-- Convenience `cpaC_ite` taking `max` over two branches whose preconditions are both `P`. -/
theorem cpaC_ite_u
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
      (withAtomicSmp I) auxT)
    {Γ : List (Ty S₁)} {t : Ty S₁}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop}
    {Bb Bc Bd : ℕ} {b : Expr O₁ Γ .bool} {c d : Comp O₁ I₁ Γ t}
    (hb : SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M b)) (fun _ _ => True) Bb)
    (hc : SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M c)) Q Bc)
    (hd : SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M d)) Q Bd) :
    SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M (.ite b c d))) Q
      (Bb + max Bc Bd) :=
  cpaC_ite M hb
    (hc.conseq (fun _ h => h.1) (fun _ _ _ h => h) (Nat.le_max_left _ _))
    (hd.conseq (fun _ h => h.1) (fun _ _ _ h => h) (Nat.le_max_right _ _))

/-- Convenience `cpaC_caseOpt` taking `max` over two branches whose `some` arm ignores the value. -/
theorem cpaC_caseOpt_u
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
      (withAtomicSmp I) auxT)
    {Γ : List (Ty S₁)} {a t : Ty S₁}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop}
    {Be Bn Bs : ℕ} {e : Expr O₁ Γ (.opt a)} {n : Comp O₁ I₁ Γ t} {s : Comp O₁ I₁ (a :: Γ) t}
    (he : SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M e)) (fun _ _ => True) Be)
    (hn : SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M n)) Q Bn)
    (hs : SessOK w enc A Wd (fun ρ' => P (envTl ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M s))
      (fun ρ' y => Q (envTl ρ') y) Bs) :
    SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M (.caseOpt e n s))) Q
      (Be + max Bn Bs) :=
  cpaC_caseOpt M (Qa := fun _ _ => True) he (fun _ _ _ _ => trivial)
    (hn.conseq (fun _ h => h.1) (fun _ _ _ h => h) (Nat.le_max_left _ _))
    (hs.conseq (fun _ h => h.1) (fun _ _ _ h => h) (Nat.le_max_right _ _))

/-- `liftReE_letE` preserving `compilePureAuxExpr M` wrapper in both subgoals. -/
theorem cpaE_letE
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
      (withAtomicSmp I) auxT)
    {Γ : List (Ty S₁)} {a b : Ty S₁}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qa : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort a).denote → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort b).denote → Prop}
    {Ba Bb : ℕ} {e₁ : Expr O₁ Γ a} {e₂ : Expr O₁ (a :: Γ) b}
    (h₁ : SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M e₁)) Qa Ba)
    (h₂ : SessOK w enc A Wd (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M e₂))
      (fun ρ' y => Q (envTl ρ') y) Bb) :
    SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M (.letE e₁ e₂))) Q
      (Ba + Bb) :=
  liftReE_letE h₁ h₂

/-- `liftReE_pair` preserving `compilePureAuxExpr M` wrapper in both subgoals. -/
theorem cpaE_pair
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
      (withAtomicSmp I) auxT)
    {Γ : List (Ty S₁)} {a b : Ty S₁}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qa : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort a).denote → Prop}
    {Qb : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort b).denote → Prop}
    {Ba Bb : ℕ} {e₁ : Expr O₁ Γ a} {e₂ : Expr O₁ Γ b}
    (h₁ : SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M e₁)) Qa Ba)
    (h₂ : SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M e₂)) Qb Bb) :
    SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M (.pair e₁ e₂)))
      (fun ρ y => Qa ρ y.1 ∧ Qb ρ y.2) (Ba + Bb) :=
  liftReE_pair h₁ h₂

/-- `liftReE_some` preserving `compilePureAuxExpr M` wrapper. -/
theorem cpaE_some
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
      (withAtomicSmp I) auxT)
    {Γ : List (Ty S₁)} {a : Ty S₁}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qa : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort a).denote → Prop}
    {Ba : ℕ} {e : Expr O₁ Γ a}
    (h : SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M e)) Qa Ba) :
    SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M (.some e)))
      (fun ρ y => ∃ x, Qa ρ x ∧ y = some x) Ba :=
  liftReE_some h

/-- `liftReE_ite_u` preserving `compilePureAuxExpr M` wrapper with `max` budget. -/
theorem cpaE_ite_u
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
      (withAtomicSmp I) auxT)
    {Γ : List (Ty S₁)} {a : Ty S₁}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort a).denote → Prop}
    {Bc Bt Bf : ℕ} {c : Expr O₁ Γ .bool} {t f : Expr O₁ Γ a}
    (hc : SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M c)) (fun _ _ => True) Bc)
    (ht : SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M t)) Q Bt)
    (hf : SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M f)) Q Bf) :
    SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M (.ite c t f))) Q
      (Bc + max Bt Bf) :=
  liftReE_ite_u hc
    (ht.conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.le_max_left _ _))
    (hf.conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.le_max_right _ _))

/-- Trivial-pre/post wrapper for `liftReC_compilePureAuxComp_query` (arg `he` last for `apply`). -/
theorem cpaC_query_triv
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
      (withAtomicSmp I) auxT)
    {Γ : List (Ty S₁)} (g : I₁.Tag) (e : Expr O₁ Γ (I₁.dom g))
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qe : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort (I₁.dom g)).denote → Prop} {Be Bq : ℕ}
    (hqry : SessOK w enc A Wd (fun _ => True)
      (liftReC C K Dh encPt encT decT lam I hw0 (M.queryMacro g)) (fun _ _ => True) Bq)
    (he : SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M e)) Qe Be) :
    SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M (.query g e)))
      (fun _ _ => True) (Be + Bq) :=
  liftReC_compilePureAuxComp_query (QPre := fun _ _ => True) (QPost := fun _ _ _ => True)
    M g e he hqry (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)

/-- Trivial-pre/post wrapper for `liftReC_compilePureAuxComp_sample` (arg `he` last for `apply`). -/
theorem cpaC_sample_triv
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
      (withAtomicSmp I) auxT)
    {Γ : List (Ty S₁)} (s : I₁.smp.Samp) (e : Expr O₁ Γ (I₁.smp.sDom s))
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qe : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort (I₁.smp.sDom s)).denote → Prop} {Be Bs : ℕ}
    (hsmp : SessOK w enc A Wd (fun _ => True)
      (liftReC C K Dh encPt encT decT lam I hw0 (M.sampMacro s)) (fun _ _ => True) Bs)
    (he : SessOK w enc A Wd P
      (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M e)) Qe Be) :
    SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M (.sample s e)))
      (fun _ _ => True) (Be + Bs) :=
  liftReC_compilePureAuxComp_sample (SPre := fun _ _ => True) (SPost := fun _ _ _ => True)
    M s e he hsmp (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)

theorem cpaC_ite_max
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
      (withAtomicSmp I) auxT)
    {Γ : List (Ty S₁)} {t : Ty S₁}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop} {Qb : Env (mapCtx M.fSort auxT Γ) → Bool → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop}
    {Bb Bc Bd : ℕ} {b : Expr O₁ Γ .bool} {c d : Comp O₁ I₁ Γ t}
    (hb : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M b)) Qb Bb)
    (hc : SessOK w enc A Wd (fun ρ => P ρ ∧ Qb ρ true)
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M c)) Q Bc)
    (hd : SessOK w enc A Wd (fun ρ => P ρ ∧ Qb ρ false)
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M d)) Q Bd) :
    SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M (.ite b c d))) Q
      (Bb + max Bc Bd) :=
  cpaC_ite M hb (hc.conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.le_max_left _ _))
    (hd.conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.le_max_right _ _))

theorem cpaC_caseOpt_max
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
      (withAtomicSmp I) auxT)
    {Γ : List (Ty S₁)} {a t : Ty S₁}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qe : Env (mapCtx M.fSort auxT Γ) → Option (mapTy M.fSort a).denote → Prop}
    {Qa : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort a).denote → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop}
    {Be Bn Bs : ℕ} {e : Expr O₁ Γ (.opt a)} {n : Comp O₁ I₁ Γ t} {s : Comp O₁ I₁ (a :: Γ) t}
    (he : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M e)) Qe Be)
    (hSome : ∀ ρ x, P ρ → Qe ρ (some x) → Qa ρ x)
    (hn : SessOK w enc A Wd (fun ρ => P ρ ∧ Qe ρ none)
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M n)) Q Bn)
    (hs : SessOK w enc A Wd (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M s))
      (fun ρ' y => Q (envTl ρ') y) Bs) :
    SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M (.caseOpt e n s))) Q
      (Be + max Bn Bs) :=
  cpaC_caseOpt M he hSome (hn.conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.le_max_left _ _))
    (hs.conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.le_max_right _ _))

theorem cpaC_caseSum_max
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
      (withAtomicSmp I) auxT)
    {Γ : List (Ty S₁)} {a b t : Ty S₁}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qe : Env (mapCtx M.fSort auxT Γ) → ((mapTy M.fSort a).denote ⊕ (mapTy M.fSort b).denote) → Prop}
    {Qa : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort a).denote → Prop}
    {Qb : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort b).denote → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop}
    {Be Bl Br : ℕ} {e : Expr O₁ Γ (.sum a b)} {l : Comp O₁ I₁ (a :: Γ) t} {r : Comp O₁ I₁ (b :: Γ) t}
    (he : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M e)) Qe Be)
    (hInl : ∀ ρ x, P ρ → Qe ρ (.inl x) → Qa ρ x)
    (hInr : ∀ ρ y, P ρ → Qe ρ (.inr y) → Qb ρ y)
    (hl : SessOK w enc A Wd (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M l))
      (fun ρ' z => Q (envTl ρ') z) Bl)
    (hr : SessOK w enc A Wd (fun ρ' => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M r))
      (fun ρ' z => Q (envTl ρ') z) Br) :
    SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M (.caseSum e l r))) Q
      (Be + max Bl Br) :=
  cpaC_caseSum M he hInl hInr (hl.conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.le_max_left _ _))
    (hr.conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.le_max_right _ _))

end Soundness

end CpaTrivEngine

/-! ## §6. Top-Down Tactics for `compilePureAuxComp` / `compilePureAuxExpr` `SessOK` Goals -/

open Lean Meta Elab Tactic in
meta def extractCpaGoalCtx : TacticM (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr) := do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  if tgt.getAppNumArgs < 4 then
    throwError "cpa tactic: expected SessOK goal, got {tgt}"
  let cm ← whnfR (tgt.getArg! (tgt.getAppNumArgs - 3))
  let cpaApp := cm.appArg!
  let iExpr := cm.appFn!.appFn!.appFn!.appFn!.appArg!
  let ast := cpaApp.appArg!
  let γExpr := cpaApp.appFn!.appFn!.appArg!
  let mExpr := cpaApp.appFn!.appFn!.appFn!.appArg!
  return (iExpr, mExpr, γExpr, ast)

open Lean Meta Elab Tactic in
elab "name_P " id:ident : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  if tgt.getAppNumArgs < 4 then
    throwError "name_P: expected SessOK goal, got {tgt}"
  let pExpr := tgt.getArg! (tgt.getAppNumArgs - 4)
  let (_, mExpr, γExpr, _) ← extractCpaGoalCtx
  let mTy ← whnf (← inferType mExpr)
  let auxExpr := mTy.appArg!
  let fSortExpr ← whnf (← mkProjection mExpr `fSort)
  let pStx ← Term.exprToSyntax pExpr
  let fSortStx ← Term.exprToSyntax fSortExpr
  let auxStx ← Term.exprToSyntax auxExpr
  let γStx ← Term.exprToSyntax γExpr
  evalTactic (← `(tactic| let $id : Env (mapCtx $fSortStx $auxStx $γStx) → Prop := $pStx))

open Lean Meta Elab Tactic in
elab "cpa_bind_a " qa:term : tactic => withMainContext do
  let (iExpr, mExpr, γExpr, ast) ← extractCpaGoalCtx
  let iStx ← Term.exprToSyntax iExpr
  let mStx ← Term.exprToSyntax mExpr
  let γStx ← Term.exprToSyntax γExpr
  let aStx ← Term.exprToSyntax ast.appFn!.appFn!.appFn!.appArg!
  let cStx ← Term.exprToSyntax ast.appFn!.appArg!
  let kStx ← Term.exprToSyntax ast.appArg!
  evalTactic (← `(tactic| apply cpaC_bind (I := $iStx) $mStx (Γ := $γStx) (a := $aStx) (c := $cStx) (k := $kStx) (Qa := $qa)))

open Lean Meta Elab Tactic in
elab "cpa_ite_a " qb:term : tactic => withMainContext do
  let (iExpr, mExpr, γExpr, ast) ← extractCpaGoalCtx
  let iStx ← Term.exprToSyntax iExpr
  let mStx ← Term.exprToSyntax mExpr
  let γStx ← Term.exprToSyntax γExpr
  let bStx ← Term.exprToSyntax ast.appFn!.appFn!.appArg!
  let cStx ← Term.exprToSyntax ast.appFn!.appArg!
  let dStx ← Term.exprToSyntax ast.appArg!
  evalTactic (← `(tactic| apply cpaC_ite_max (I := $iStx) $mStx (Γ := $γStx) (b := $bStx) (c := $cStx) (d := $dStx) (Qb := $qb)))

open Lean Meta Elab Tactic in
elab "cpa_caseOpt_a " qe:term " , " qa:term " , " hsome:term : tactic => withMainContext do
  let (iExpr, mExpr, γExpr, ast) ← extractCpaGoalCtx
  let iStx ← Term.exprToSyntax iExpr
  let mStx ← Term.exprToSyntax mExpr
  let γStx ← Term.exprToSyntax γExpr
  let aStx ← Term.exprToSyntax ast.appFn!.appFn!.appFn!.appFn!.appArg!
  let eStx ← Term.exprToSyntax ast.appFn!.appFn!.appArg!
  let nStx ← Term.exprToSyntax ast.appFn!.appArg!
  let sStx ← Term.exprToSyntax ast.appArg!
  evalTactic (← `(tactic| apply cpaC_caseOpt_max (I := $iStx) $mStx (Γ := $γStx) (a := $aStx) (e := $eStx) (n := $nStx) (s := $sStx) (Qe := $qe) (Qa := $qa) (hSome := $hsome)))

open Lean Meta Elab Tactic in
elab "cpa_caseSum_a " qe:term " , " qa:term " , " qb:term " , " hinl:term " , " hinr:term : tactic => withMainContext do
  let (iExpr, mExpr, γExpr, ast) ← extractCpaGoalCtx
  let iStx ← Term.exprToSyntax iExpr
  let mStx ← Term.exprToSyntax mExpr
  let γStx ← Term.exprToSyntax γExpr
  let aStx ← Term.exprToSyntax ast.appFn!.appFn!.appFn!.appFn!.appFn!.appArg!
  let bStx ← Term.exprToSyntax ast.appFn!.appFn!.appFn!.appFn!.appArg!
  let eStx ← Term.exprToSyntax ast.appFn!.appFn!.appArg!
  let lStx ← Term.exprToSyntax ast.appFn!.appArg!
  let rStx ← Term.exprToSyntax ast.appArg!
  evalTactic (← `(tactic| apply cpaC_caseSum_max (I := $iStx) $mStx (Γ := $γStx) (a := $aStx) (b := $bStx) (e := $eStx) (l := $lStx) (r := $rStx) (Qe := $qe) (Qa := $qa) (Qb := $qb) (hInl := $hinl) (hInr := $hinr)))

open Lean Meta Elab Tactic in
elab "cpa_bind_u" : tactic => withMainContext do
  let (iExpr, mExpr, ast) ← extractCpaGoal
  let iStx ← Term.exprToSyntax iExpr
  let mStx ← Term.exprToSyntax mExpr
  let cStx ← Term.exprToSyntax ast.appFn!.appArg!
  let kStx ← Term.exprToSyntax ast.appArg!
  evalTactic (← `(tactic| apply cpaC_bind (I := $iStx) $mStx (c := $cStx) (k := $kStx)))

open Lean Meta Elab Tactic in
elab "cpa_ite_u" : tactic => withMainContext do
  let (iExpr, mExpr, ast) ← extractCpaGoal
  let iStx ← Term.exprToSyntax iExpr
  let mStx ← Term.exprToSyntax mExpr
  let bStx ← Term.exprToSyntax ast.appFn!.appFn!.appArg!
  let cStx ← Term.exprToSyntax ast.appFn!.appArg!
  let dStx ← Term.exprToSyntax ast.appArg!
  evalTactic (← `(tactic| apply cpaC_ite_u (I := $iStx) $mStx (b := $bStx) (c := $cStx) (d := $dStx)))

open Lean Meta Elab Tactic in
elab "cpa_caseOpt_u" : tactic => withMainContext do
  let (iExpr, mExpr, ast) ← extractCpaGoal
  let iStx ← Term.exprToSyntax iExpr
  let mStx ← Term.exprToSyntax mExpr
  let eStx ← Term.exprToSyntax ast.appFn!.appFn!.appArg!
  let nStx ← Term.exprToSyntax ast.appFn!.appArg!
  let sStx ← Term.exprToSyntax ast.appArg!
  evalTactic (← `(tactic| apply cpaC_caseOpt_u (I := $iStx) $mStx (e := $eStx) (n := $nStx) (s := $sStx)))

open Lean Meta Elab Tactic in
elab "cpa_triv_expr " opB:term:max opP:term:max hop:term:max : tactic => withMainContext do
  let (iExpr, mExpr, ast) ← extractCpaGoal
  let iStx ← Term.exprToSyntax iExpr
  let mStx ← Term.exprToSyntax mExpr
  let eStx ← Term.exprToSyntax ast
  evalTactic (← `(tactic| apply cpaExpr_ok_triv (I := $iStx) $mStx $opB $opP $hop $eStx))

open Lean Meta Elab Tactic in
elab "cpa_aux_expr " auxP:term:max opB:term:max opP:term:max hop:term:max : tactic => withMainContext do
  let (iExpr, mExpr, ast) ← extractCpaGoal
  let iStx ← Term.exprToSyntax iExpr
  let mStx ← Term.exprToSyntax mExpr
  let eStx ← Term.exprToSyntax ast
  evalTactic (← `(tactic| apply cpaExpr_ok_aux (I := $iStx) $mStx $auxP $opB $opP $hop $eStx))

open Lean Meta Elab Tactic in
elab "cpa_triv_comp " opB:term:max qryB:term:max smpB:term:max opP:term:max qryP:term:max smpP:term:max hop:term:max hqry:term:max hsmp:term:max : tactic => withMainContext do
  let (iExpr, mExpr, ast) ← extractCpaGoal
  let iStx ← Term.exprToSyntax iExpr
  let mStx ← Term.exprToSyntax mExpr
  let cStx ← Term.exprToSyntax ast
  evalTactic (← `(tactic| apply cpaComp_ok_triv (I := $iStx) $mStx $opB $qryB $smpB $opP $qryP $smpP $hop $hqry $hsmp $cStx))

open Lean Meta Elab Tactic in
elab "cpa_aux_comp " auxP:term:max opB:term:max qryB:term:max smpB:term:max opP:term:max qryP:term:max smpP:term:max hop:term:max hqry:term:max hsmp:term:max : tactic => withMainContext do
  let (iExpr, mExpr, ast) ← extractCpaGoal
  let iStx ← Term.exprToSyntax iExpr
  let mStx ← Term.exprToSyntax mExpr
  let cStx ← Term.exprToSyntax ast
  evalTactic (← `(tactic| apply cpaComp_ok_aux (I := $iStx) $mStx $auxP $opB $qryB $smpB $opP $qryP $smpP $hop $hqry $hsmp $cStx))

open Lean Meta Elab Tactic in
elab "cpa_query_triv " hqry:term:max : tactic => withMainContext do
  let (iExpr, mExpr, ast) ← extractCpaGoal
  let iStx ← Term.exprToSyntax iExpr
  let mStx ← Term.exprToSyntax mExpr
  let gStx ← Term.exprToSyntax ast.appFn!.appArg!
  let eStx ← Term.exprToSyntax ast.appArg!
  evalTactic (← `(tactic| apply cpaC_query_triv (I := $iStx) $mStx $gStx $eStx $hqry))

open Lean Meta Elab Tactic in
elab "cpa_sample_triv " hsmp:term:max : tactic => withMainContext do
  let (iExpr, mExpr, ast) ← extractCpaGoal
  let iStx ← Term.exprToSyntax iExpr
  let mStx ← Term.exprToSyntax mExpr
  let sStx ← Term.exprToSyntax ast.appFn!.appArg!
  let eStx ← Term.exprToSyntax ast.appArg!
  evalTactic (← `(tactic| apply cpaC_sample_triv (I := $iStx) $mStx $sStx $eStx $hsmp))

open Lean Meta Elab Tactic in
elab "cpa_letE" : tactic => withMainContext do
  let (iExpr, mExpr, ast) ← extractCpaGoal
  let iStx ← Term.exprToSyntax iExpr
  let mStx ← Term.exprToSyntax mExpr
  let aStx ← Term.exprToSyntax ast.appFn!.appArg!
  let bStx ← Term.exprToSyntax ast.appArg!
  evalTactic (← `(tactic| apply cpaE_letE (I := $iStx) $mStx (e₁ := $aStx) (e₂ := $bStx)))

open Lean Meta Elab Tactic in
elab "cpa_pair" : tactic => withMainContext do
  let (iExpr, mExpr, ast) ← extractCpaGoal
  let iStx ← Term.exprToSyntax iExpr
  let mStx ← Term.exprToSyntax mExpr
  let aStx ← Term.exprToSyntax ast.appFn!.appArg!
  let bStx ← Term.exprToSyntax ast.appArg!
  evalTactic (← `(tactic| apply cpaE_pair (I := $iStx) $mStx (e₁ := $aStx) (e₂ := $bStx)))

open Lean Meta Elab Tactic in
elab "cpa_some" : tactic => withMainContext do
  let (iExpr, mExpr, ast) ← extractCpaGoal
  let iStx ← Term.exprToSyntax iExpr
  let mStx ← Term.exprToSyntax mExpr
  let aStx ← Term.exprToSyntax ast.appArg!
  evalTactic (← `(tactic| apply cpaE_some (I := $iStx) $mStx (e := $aStx)))

open Lean Meta Elab Tactic in
elab "cpa_iteE_u" : tactic => withMainContext do
  let (iExpr, mExpr, ast) ← extractCpaGoal
  let iStx ← Term.exprToSyntax iExpr
  let mStx ← Term.exprToSyntax mExpr
  let cStx ← Term.exprToSyntax ast.appFn!.appFn!.appArg!
  let tStx ← Term.exprToSyntax ast.appFn!.appArg!
  let fStx ← Term.exprToSyntax ast.appArg!
  evalTactic (← `(tactic| apply cpaE_ite_u (I := $iStx) $mStx (c := $cStx) (t := $tStx) (f := $fStx)))

open Lean Meta Elab Tactic in
elab "cpa_noOp" : tactic => withMainContext do
  let (iExpr, mExpr, ast) ← extractCpaGoal
  let iStx ← Term.exprToSyntax iExpr
  let mStx ← Term.exprToSyntax mExpr
  let eStx ← Term.exprToSyntax ast
  evalTactic (← `(tactic| apply liftReE_cpa_noOp (I := $iStx) $mStx $eStx rfl))

end Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynSessOK
