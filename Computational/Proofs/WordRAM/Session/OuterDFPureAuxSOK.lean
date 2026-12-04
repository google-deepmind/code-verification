/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE  -- proof-setup: allow-public-import SessOK, liftReE, liftReC, LiftQFree appear in exported signatures
public import Computational.Proofs.SessionCostedFig8.Bundles  -- proof-setup: allow-public-import ckaSampMacro, prngSampMacro, fsSampMacro appear in exported signatures

/-!
# Generic `compilePureAuxExpr` / `compilePureAuxComp` `SessOK` combinators (`OuterDFPureAuxSOK`)

**Not trusted.** Reusable, `qFree`-agnostic `SessOK` combinator layer wrapping
`OuterDFPrngLiftE` (`liftReE_*` / `liftReC_*`) for **any** `PureAuxBundle` targeting
`atomicFig8Ops` (`#54` `B_cka`, `#55` `B_prng`, `#56` `B_fs`, `#57` `B_cka_u`, `#58` `B_prng_u`,
`#59` `B_fs_u`):

* **§1. Pure (`ExprOps (fun _ => False)`) fast path**: any op-free source `Expr`
  compiles to an op-free `atomicFig8Ops` `Expr`, hence automatically satisfies `LiftQFree = true`
  and **`exprWork opX _ ρ = 0`** (`0` dynamic work on every environment!). Covers every
  `O'`-polymorphic engine helper (`cDeleteE`, `cAcceptE`, `cChallContainsE`, `cMustBeCorrectE`,
  `cTrivialE`, `cCorrAllowedE`, `cAfterCorrE`, `cAfterCorrShiftedE`, `cCanonE`, `cAuthOKE`,
  `leakDoomE`, `corrDoomE`, `authOutE`, `privValidE`).
* **§2. Unconditional (`qFree`-agnostic) `liftReE_foldrB`**: closes the `LiftQFree = true` gap on
  `OuterDFPrngLiftE.liftReE_foldrB_notQFree`.
* **§3. Structural `compilePureAuxExpr` / `compilePureAuxComp` `SessOK` rules**:
  one-line wrappers `pureAux_*` for variables, constants, unary/binary/ternary ops, control flow,
  bounded loops, `.op o a` (via `liftReE_letE` + `liftReE_callPureMacroAux`), `.sample s e`, and
  `.query g e`, plus context-renaming / weakening rules.
* **§4. Shared `CKASamp` `sampMacro` `SessOK` certificates**: exact bounds for `ckaSampMacro`,
  `prngSampMacro`, and `fsSampMacro` (parametric in arbitrary `A`, `Wd`, `Bs`, `hPt`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (AtomicBaseUnif AtomicUnifBase Comp Env Expr Iface Ops Sig Ty
  UniformSamplerTag Var atomicFig8Ops atomicSessionOps atomicSig ckaTargetIface
  fsaeadHeaderIface prngTargetIface)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK

open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps exprWork foldrX loopX)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar callMacroAux
  mapCtx mapTy mapVarAux)
open Computational.Proofs.ReductionDsl.OpQuery (liftE qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle callPureMacroAux
  compilePureAuxComp compilePureAuxExpr)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaSampMacro fsSampMacro fSortCKA
  prngSampMacro)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Fits (envFitsW_get exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Session.Fig8Compile (inlOpsE sessBaseIface sessReSampFn
  withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree liftReX)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReC_bind_ok liftReC_caseOpt
  liftReC_caseSum liftReC_ite liftReC_renameM_ok liftReC_sample_bool_unit liftReC_sample_bv256_unit
  liftReC_sample_pt liftReE_callPureMacroAux liftReE_foldrB_notQFree liftReE_letE liftReE_of_qFree
  liftReE_unit qFree_extract)

/-! ## §1. Op-free (`ExprOps (fun _ => False)`) fast path -/

section NoOps

/-- `compilePureAuxExpr M e` is op-free whenever `e` is op-free. -/
theorem exprOps_false_compilePureAuxExpr {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) : ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      ExprOps (fun _ => False) e → ExprOps (fun _ => False) (compilePureAuxExpr M e)
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => trivial
  | _, _, .op _ _, h => False.elim h.1
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h
  | _, _, .not a, h | _, _, .fst a, h | _, _, .snd a, h
  | _, _, .inl a, h | _, _, .inr a, h | _, _, .some a, h
  | _, _, .len a, h | _, _, .tconst a, h =>
      exprOps_false_compilePureAuxExpr M a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h
  | _, _, .eqN a b, h | _, _, .and a b, h | _, _, .pair a b, h
  | _, _, .cons a b, h | _, _, .take a b, h | _, _, .appendL _ a b, h
  | _, _, .findB _ a b, h | _, _, .anyB _ a b, h | _, _, .mapB _ a b, h
  | _, _, .tget a b, h | _, _, .letE a b, h =>
      ⟨exprOps_false_compilePureAuxExpr M a h.1, exprOps_false_compilePureAuxExpr M b h.2⟩
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h | _, _, .caseSum a b c, h
  | _, _, .foldrB _ a b c, h | _, _, .tset a b c, h =>
      ⟨exprOps_false_compilePureAuxExpr M a h.1, exprOps_false_compilePureAuxExpr M b h.2.1,
        exprOps_false_compilePureAuxExpr M c h.2.2⟩

private theorem loopX_eq_zero {α : Type} (K : ℕ) (xs : List α) {f : α → ℕ}
    (hf : ∀ x, f x = 0) : loopX K xs f = 0 := by
  unfold loopX
  induction (xs.take K) with
  | nil => rfl
  | cons x tl ih => simp [hf x, ih]

private theorem foldrX_eq_zero {α β : Type} (f : α → β → β) {g : α → β → ℕ}
    (hg : ∀ x acc, g x acc = 0) : ∀ (xs : List α) (z : β), foldrX f g xs z = 0
  | [], _ => rfl
  | x :: xs, z => by
      simp [foldrX, hg, foldrX_eq_zero f hg xs z]

/-- Every op-free expression has `exprWork opX e ρ = 0` for EVERY cost assignment `opX`. -/
theorem exprWork_eq_zero_of_noOps {S : Sig} {O : Ops S} (opX : (o : O.Op) → (O.dom o).denote → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ),
      ExprOps (fun _ => False) e → exprWork opX e ρ = 0
  | _, _, .var _, _, _ | _, _, .unit, _, _ | _, _, .bool _, _, _
  | _, _, .nat _, _, _ | _, _, .none, _, _ | _, _, .nil, _, _ => rfl
  | _, _, .op _ _, _, h => False.elim h.1
  | _, _, .mulK _ a, ρ, h | _, _, .divK _ a, ρ, h | _, _, .modK _ a, ρ, h
  | _, _, .not a, ρ, h | _, _, .fst a, ρ, h | _, _, .snd a, ρ, h
  | _, _, .inl a, ρ, h | _, _, .inr a, ρ, h | _, _, .some a, ρ, h
  | _, _, .len a, ρ, h | _, _, .tconst a, ρ, h =>
      exprWork_eq_zero_of_noOps opX a ρ h
  | _, _, .add a b, ρ, h | _, _, .sub a b, ρ, h | _, _, .lt a b, ρ, h
  | _, _, .eqN a b, ρ, h | _, _, .and a b, ρ, h | _, _, .pair a b, ρ, h
  | _, _, .cons a b, ρ, h | _, _, .take a b, ρ, h | _, _, .appendL _ a b, ρ, h
  | _, _, .tget a b, ρ, h => by
      dsimp only [exprWork]
      rw [exprWork_eq_zero_of_noOps opX a ρ h.1, exprWork_eq_zero_of_noOps opX b ρ h.2]
  | _, _, .letE a b, ρ, h => by
      dsimp only [exprWork]
      rw [exprWork_eq_zero_of_noOps opX a ρ h.1, exprWork_eq_zero_of_noOps opX b (.cons (a.eval ρ) ρ) h.2]
  | _, _, .ite c a b, ρ, h => by
      dsimp only [exprWork]
      rw [exprWork_eq_zero_of_noOps opX c ρ h.1, exprWork_eq_zero_of_noOps opX a ρ h.2.1,
        exprWork_eq_zero_of_noOps opX b ρ h.2.2]
      rfl
  | _, _, .caseOpt e n s, ρ, h => by
      dsimp only [exprWork]
      rw [exprWork_eq_zero_of_noOps opX e ρ h.1]
      cases e.eval ρ with
      | none => exact Nat.zero_add _ |>.trans (exprWork_eq_zero_of_noOps opX n ρ h.2.1)
      | some v => exact Nat.zero_add _ |>.trans (exprWork_eq_zero_of_noOps opX s (.cons v ρ) h.2.2)
  | _, _, .caseSum e l r, ρ, h => by
      dsimp only [exprWork]
      rw [exprWork_eq_zero_of_noOps opX e ρ h.1]
      cases e.eval ρ with
      | inl a => exact Nat.zero_add _ |>.trans (exprWork_eq_zero_of_noOps opX l (.cons a ρ) h.2.1)
      | inr b => exact Nat.zero_add _ |>.trans (exprWork_eq_zero_of_noOps opX r (.cons b ρ) h.2.2)
  | _, _, .findB K l p, ρ, h | _, _, .anyB K l p, ρ, h | _, _, .mapB K l p, ρ, h => by
      dsimp only [exprWork]
      rw [exprWork_eq_zero_of_noOps opX l ρ h.1,
        loopX_eq_zero K (l.eval ρ) (fun x => exprWork_eq_zero_of_noOps opX p (.cons x ρ) h.2)]
  | _, _, .foldrB K l z f, ρ, h => by
      dsimp only [exprWork]
      rw [exprWork_eq_zero_of_noOps opX l ρ h.1, exprWork_eq_zero_of_noOps opX z ρ h.2.1,
        foldrX_eq_zero _ (fun x acc =>
          exprWork_eq_zero_of_noOps opX f (.cons x (.cons acc ρ)) h.2.2)
          ((l.eval ρ).take K) (z.eval ρ)]
  | _, _, .tset m i a, ρ, h => by
      dsimp only [exprWork]
      rw [exprWork_eq_zero_of_noOps opX m ρ h.1, exprWork_eq_zero_of_noOps opX i ρ h.2.1,
        exprWork_eq_zero_of_noOps opX a ρ h.2.2]

private theorem qFree_of_exprOps_false {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t),
      ExprOps (fun _ => False) e →
      LiftQFree (W := W) C K Dh encPt encT decT lam e
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .op _ _, h => False.elim h.1
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h
  | _, _, .not a, h | _, _, .fst a, h | _, _, .snd a, h
  | _, _, .inl a, h | _, _, .inr a, h | _, _, .some a, h
  | _, _, .len a, h | _, _, .tconst a, h =>
      qFree_of_exprOps_false a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h
  | _, _, .eqN a b, h | _, _, .and a b, h | _, _, .pair a b, h
  | _, _, .cons a b, h | _, _, .take a b, h | _, _, .appendL _ a b, h
  | _, _, .findB _ a b, h | _, _, .anyB _ a b, h | _, _, .mapB _ a b, h
  | _, _, .tget a b, h | _, _, .letE a b, h => by
      simp only [LiftQFree, liftReX, inlOpsE, qFree, Bool.and_eq_true]
      exact ⟨qFree_of_exprOps_false a h.1, qFree_of_exprOps_false b h.2⟩
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h | _, _, .caseSum a b c, h
  | _, _, .foldrB _ a b c, h | _, _, .tset a b c, h => by
      simp only [LiftQFree, liftReX, inlOpsE, qFree, Bool.and_eq_true]
      exact ⟨⟨qFree_of_exprOps_false a h.1, qFree_of_exprOps_false b h.2.1⟩, qFree_of_exprOps_false c h.2.2⟩

/-- Fast path: any op-free `atomicFig8Ops` `Expr` gets a **`0`-work** `SessOK` proof
from `exprFitsW` and its pure evaluation postcondition alone. -/
theorem liftReE_of_noOps {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t) {Q : Env Γ → t.denote → Prop}
    (hno : ExprOps (fun _ => False) e) (hfit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ)
    (hpost : ∀ ρ, P ρ → EnvFitsW w enc ρ → Q ρ (e.eval ρ)) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 e) Q 0 :=
  liftReE_of_qFree e (qFree_of_exprOps_false e hno) hfit hpost
    (fun ρ _ _ => by rw [exprWork_eq_zero_of_noOps _ e ρ hno])

/-- Fast path for `compilePureAuxExpr M e`: any **op-free** source expression `e : Expr O₁ Γ t`
(e.g. every `O'`-polymorphic engine helper in `Engine.lean` and `DeliverForgeShifted.lean`)
has **`0` dynamic work** under `liftReE`! -/
theorem pureAux_of_noOps {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {S₁ : Sig} {O₁ : Ops S₁} {I₁ : Iface S₁ (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ (withAtomicSmp I) auxT)
    {Γ : List (Ty S₁)} {t : Ty S₁} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    (e : Expr O₁ Γ t) {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop}
    (hno : ExprOps (fun _ => False) e)
    (hfit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M e) ρ)
    (hpost : ∀ ρ, P ρ → EnvFitsW w enc ρ → Q ρ ((compilePureAuxExpr M e).eval ρ)) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M e)) Q 0 :=
  liftReE_of_noOps (compilePureAuxExpr M e) (exprOps_false_compilePureAuxExpr M e hno) hfit hpost

end NoOps

/-! ## §2. `qFree`-agnostic `liftReE_foldrB` -/

section FoldrB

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

local notation "aFig8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "sSig" => atomicSig ℓ Pt

omit [BitCodec Pt] [SampleableType Pt] in
private theorem foldr_qFree_aux {Γ : List (Ty (sSig))} {a u : Ty (sSig)} (f : Expr (aFig8Ops) (a :: u :: Γ) u)
    (opX : (o : (aFig8Ops).Op) → ((aFig8Ops).dom o).denote → ℕ) (ρ : Env Γ) (hρ : EnvFitsW w enc ρ) (Kc Bf : ℕ)
    (ElemOK : a.denote → Prop) (Inv : ℕ → u.denote → Prop)
    (z : u.denote) (hzF : ValFitsW w enc u z) (hzI : Inv 0 z)
    (hf : ∀ j < Kc, ∀ x acc, ElemOK x → Inv j acc → ValFitsW w enc a x → ValFitsW w enc u acc →
      exprFitsW w enc f (.cons x (.cons acc ρ)) ∧
      Inv (j + 1) (f.eval (.cons x (.cons acc ρ))) ∧
      exprWork opX f (.cons x (.cons acc ρ)) ≤ Bf) :
    ∀ (xs : List a.denote), xs.length ≤ Kc → (∀ x ∈ xs, ElemOK x ∧ ValFitsW w enc a x) →
      Inv xs.length (xs.foldr (fun y acc => f.eval (.cons y (.cons acc ρ))) z) ∧
      ValFitsW w enc u (xs.foldr (fun y acc => f.eval (.cons y (.cons acc ρ))) z) ∧
      (∀ j x, xs[j]? = some x → exprFitsW w enc f (.cons x (.cons
          ((xs.drop (j + 1)).foldr (fun y acc => f.eval (.cons y (.cons acc ρ))) z) ρ))) ∧
      foldrX (fun x acc => f.eval (.cons x (.cons acc ρ)))
        (fun x acc => exprWork opX f (.cons x (.cons acc ρ))) xs z ≤ xs.length * Bf
  | [], _, _ => ⟨hzI, hzF, fun _ _ h => by simp at h, Nat.zero_le _⟩
  | x :: tl, hlen, hmem => by
      have hlen_tl : tl.length < Kc := by simp only [List.length_cons] at hlen; omega
      have hih := foldr_qFree_aux f opX ρ hρ Kc Bf ElemOK Inv z hzF hzI hf tl
        (Nat.le_of_lt hlen_tl) (fun y hy => hmem y (List.mem_cons_of_mem x hy))
      have hx := hmem x (List.mem_cons_self ..)
      have hstep := hf tl.length hlen_tl x _ hx.1 hih.1 hx.2 hih.2.1
      refine ⟨hstep.2.1, exprFitsW_val w enc f _ ⟨hx.2, hih.2.1, hρ⟩ hstep.1, ?_, ?_⟩
      · intro j y hj
        cases j with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
            subst hj; simpa only [List.drop_succ_cons, List.drop_zero] using hstep.1
        | succ k =>
            simp only [List.getElem?_cons_succ] at hj
            simpa only [List.drop_succ_cons] using hih.2.2.1 k y hj
      · dsimp only [foldrX]
        have hw := hih.2.2.2
        have hstepW := hstep.2.2
        simp only [List.length_cons]
        nlinarith

/-- Unconditional (`qFree`-agnostic) `foldrB` rule for `liftReE`, covering BOTH `LiftQFree = true`
(pure `foldr`) and `LiftQFree = false` (via `OuterDFPrngLiftE.liftReE_foldrB_notQFree`). -/
theorem liftReE_foldrB {Γ : List (Ty (sSig))} {a u : Ty (sSig)} {P : Env Γ → Prop} (Kc : ℕ)
    {el : Expr (aFig8Ops) Γ (.list a)} {ez : Expr (aFig8Ops) Γ u} {f : Expr (aFig8Ops) (a :: u :: Γ) u}
    {ElemOK : Env Γ → a.denote → Prop} {Inv : Env Γ → ℕ → u.denote → Prop} {Bl Bz Bf : ℕ} (hKc : Fits w Kc)
    (hKc1 : ∀ j, j ≤ Kc → Fits w j) (hl : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 el)
      (fun ρ (v : List a.denote) => ∀ x ∈ v.take Kc, ElemOK ρ x) Bl)
    (hz : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 ez) (fun ρ v => Inv ρ 0 v) Bz)
    (hf : ∀ j < Kc, SessOK w enc A Wd (fun ρ' => P (envTl (envTl ρ')) ∧ ElemOK (envTl (envTl ρ')) (envHd ρ') ∧
          Inv (envTl (envTl ρ')) j (envHd (envTl ρ')))
        (liftReE C K Dh encPt encT decT lam I hw0 f)
        (fun ρ' y => Inv (envTl (envTl ρ')) (j + 1) y) Bf) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 (.foldrB Kc el ez f))
      (fun ρ y => ∃ n ≤ Kc, Inv ρ n y) (Bl + (Bz + Kc * Bf)) := by
  by_cases hq : LiftQFree (W := W) C K Dh encPt encT decT lam (.foldrB Kc el ez f)
  · have hq3 : LiftQFree (W := W) C K Dh encPt encT decT lam el ∧
        LiftQFree (W := W) C K Dh encPt encT decT lam ez ∧
        LiftQFree (W := W) C K Dh encPt encT decT lam f := by
      simp only [LiftQFree, liftReX, inlOpsE, qFree, Bool.and_eq_true] at hq
      exact ⟨hq.1.1, hq.1.2, hq.2⟩
    have hrun := fun ρ (hp : P ρ) (hρ : EnvFitsW w enc ρ) =>
      let rl := qFree_extract hq3.1 hl hp hρ
      let rz := qFree_extract hq3.2.1 hz hp hρ
      let hvl := exprFitsW_val w enc el ρ hρ rl.1
      let hvz := exprFitsW_val w enc ez ρ hρ rz.1
      foldr_qFree_aux f (fun o x => Wd.f (.inl (.inl o)) x) ρ hρ Kc Bf (ElemOK ρ) (Inv ρ) (ez.eval ρ) hvz rz.2.1
        (fun j hj x acc hx hacc hfx hfa => by
          have rf := qFree_extract hq3.2.2 (hf j hj) (ρ := .cons x (.cons acc ρ)) ⟨hp, hx, hacc⟩ ⟨hfx, hfa, hρ⟩
          exact ⟨rf.1, rf.2.1, rf.2.2⟩)
        ((el.eval ρ).take Kc) (by simp only [List.length_take]; omega)
        (fun x hx => ⟨rl.2.1 x hx, hvl.2 x (List.mem_of_mem_take hx)⟩)
    refine liftReE_of_qFree (.foldrB Kc el ez f) hq ?_ ?_ ?_
    · intro ρ hp hρ
      have rl := qFree_extract hq3.1 hl hp hρ
      have rz := qFree_extract hq3.2.1 hz hp hρ
      exact ⟨hKc, rl.1, rz.1, (hrun ρ hp hρ).2.2.1⟩
    · intro ρ hp hρ
      exact ⟨((el.eval ρ).take Kc).length, by simp only [List.length_take]; omega, (hrun ρ hp hρ).1⟩
    · intro ρ hp hρ
      have rl := qFree_extract hq3.1 hl hp hρ
      have rz := qFree_extract hq3.2.1 hz hp hρ
      have hfold := (hrun ρ hp hρ).2.2.2
      have hlen : ((el.eval ρ).take Kc).length ≤ Kc := by simp only [List.length_take]; omega
      change exprWork _ el ρ + exprWork _ ez ρ + _ ≤ Bl + (Bz + Kc * Bf)
      have hmul : ((el.eval ρ).take Kc).length * Bf ≤ Kc * Bf := Nat.mul_le_mul_right Bf hlen
      have h1 := rl.2.2
      have h2 := rz.2.2
      omega
  · have hnq : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
        (liftReX C K Dh encPt encT decT lam (.foldrB Kc el ez f)) = false := by
      cases h : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
          (liftReX C K Dh encPt encT decT lam (.foldrB Kc el ez f))
      · rfl
      · exact False.elim (hq h)
    exact liftReE_foldrB_notQFree Kc hnq hKc hKc1 hl hz hf

end FoldrB

/-! ## §3. Generic `PureAuxBundle` `SessOK` combinators -/

section PureAux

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
  {S₁ : Sig} {O₁ : Ops S₁} {I₁ : Iface S₁ (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}
  (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ (withAtomicSmp I) auxT)

local notation "lRE0" => liftReE C K Dh encPt encT decT lam I hw0
local notation "lRC0" => liftReC C K Dh encPt encT decT lam I hw0
local notation "lRE" => liftReE C K Dh encPt encT decT lam
local notation "lRC" => liftReC C K Dh encPt encT decT lam

/-- Call-site rule for `compilePureAuxExpr M (.op o a)` (`letE a (callPureMacroAux _ _ _ (M.opMacro o))`). -/
theorem pureAux_op {Γ : List (Ty S₁)} (o : O₁.Op) {a : Expr O₁ Γ (O₁.dom o)}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qa : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort (O₁.dom o)).denote → Prop}
    {Pop : Env [mapTy M.fSort (O₁.dom o), auxT] → Prop}
    {Qop : Env [mapTy M.fSort (O₁.dom o), auxT] → (mapTy M.fSort (O₁.cod o)).denote → Prop} {Ba Bop : ℕ}
    (ha : SessOK w enc A Wd P (lRE0 (compilePureAuxExpr M a)) Qa Ba) (hpre : ∀ ρ x, P ρ → Qa ρ x →
      Pop (.cons x (.cons (ρ.get (auxVar M.fSort auxT Γ)) .nil)))
    (hop : SessOK w enc A Wd Pop (lRE0 (M.opMacro o)) Qop Bop) : SessOK w enc A Wd P
      (lRE0 (compilePureAuxExpr M (.op o a)))
      (fun ρ y => ∃ x, Qa ρ x ∧ Qop (.cons x (.cons (ρ.get (auxVar M.fSort auxT Γ)) .nil)) y)
      (Ba + Bop) := by
  change SessOK w enc A Wd P
    (lRE0 (.letE (compilePureAuxExpr M a) (callPureMacroAux M.fSort auxT Γ (M.opMacro o)))) _ _
  exact liftReE_letE ha
    ((liftReE_callPureMacroAux M.fSort auxT Γ hop).conseq (fun ρ' h => hpre (envTl ρ') (envHd ρ') h.1 h.2)
      (fun ρ' y h hy => ⟨envHd ρ', h.2, hy⟩) le_rfl)

/-- Call-site rule for `compilePureAuxComp M (.sample s e)` via a `SessOK` cert for `M.sampMacro s`. -/
theorem pureAux_sample {Γ : List (Ty S₁)} (s : I₁.smp.Samp) {e : Expr O₁ Γ (I₁.smp.sDom s)}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qe : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort (I₁.smp.sDom s)).denote → Prop}
    {Ps : Env [mapTy M.fSort (I₁.smp.sDom s), auxT] → Prop}
    {Qs : Env [mapTy M.fSort (I₁.smp.sDom s), auxT] → (mapTy M.fSort (I₁.smp.sTy s)).denote → Prop} {Be Bs : ℕ}
    (he : SessOK w enc A Wd P (lRE0 (compilePureAuxExpr M e)) Qe Be) (hpre : ∀ ρ x, P ρ → Qe ρ x →
      Ps (.cons x (.cons (ρ.get (auxVar M.fSort auxT Γ)) .nil)))
    (hs : SessOK w enc A Wd Ps (lRC0 (M.sampMacro s)) Qs Bs) : SessOK w enc A Wd P
      (lRC0 (compilePureAuxComp M (.sample s e)))
      (fun ρ y => ∃ x, Qe ρ x ∧ Qs (.cons x (.cons (ρ.get (auxVar M.fSort auxT Γ)) .nil)) y)
      (Be + Bs) := by
  change SessOK w enc A Wd P
    (.bind (lRE0 (compilePureAuxExpr M e)) (lRC0 (callMacroAux M.fSort auxT Γ (M.sampMacro s)))) _ _
  refine SessOK.bind he ?_
  refine (liftReC_renameM_ok _ hs fun ρ' hp hρ' => ?_).conseq
    (fun _ h => h) (fun ρ' y h hy => ⟨envHd ρ', h.2, hy⟩) le_rfl
  rcases ρ' with _ | ⟨x, ρ⟩
  exact ⟨_, hpre ρ x hp.1 hp.2, ⟨hρ'.1, envFitsW_get w enc ρ _ hρ'.2, trivial⟩,
    fun _ v => by rcases v with _ | _ | ⟨⟨⟩⟩ <;> rfl, fun _ hy => hy⟩

/-- Call-site rule for `compilePureAuxComp M (.query g e)` via a `SessOK` cert for `M.queryMacro g`. -/
theorem pureAux_query {Γ : List (Ty S₁)} (g : I₁.Tag) {e : Expr O₁ Γ (I₁.dom g)}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qe : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort (I₁.dom g)).denote → Prop}
    {Pq : Env [mapTy M.fSort (I₁.dom g), auxT] → Prop}
    {Qq : Env [mapTy M.fSort (I₁.dom g), auxT] → (mapTy M.fSort (I₁.cod g)).denote → Prop} {Be Bq : ℕ}
    (he : SessOK w enc A Wd P (lRE0 (compilePureAuxExpr M e)) Qe Be) (hpre : ∀ ρ x, P ρ → Qe ρ x →
      Pq (.cons x (.cons (ρ.get (auxVar M.fSort auxT Γ)) .nil)))
    (hq : SessOK w enc A Wd Pq (lRC0 (M.queryMacro g)) Qq Bq) : SessOK w enc A Wd P
      (lRC0 (compilePureAuxComp M (.query g e)))
      (fun ρ y => ∃ x, Qe ρ x ∧ Qq (.cons x (.cons (ρ.get (auxVar M.fSort auxT Γ)) .nil)) y)
      (Be + Bq) := by
  change SessOK w enc A Wd P
    (.bind (lRE0 (compilePureAuxExpr M e)) (lRC0 (callMacroAux M.fSort auxT Γ (M.queryMacro g)))) _ _
  refine SessOK.bind he ?_
  refine (liftReC_renameM_ok _ hq fun ρ' hp hρ' => ?_).conseq
    (fun _ h => h) (fun ρ' y h hy => ⟨envHd ρ', h.2, hy⟩) le_rfl
  rcases ρ' with _ | ⟨x, ρ⟩
  exact ⟨_, hpre ρ x hp.1 hp.2, ⟨hρ'.1, envFitsW_get w enc ρ _ hρ'.2, trivial⟩,
    fun _ v => by rcases v with _ | _ | ⟨⟨⟩⟩ <;> rfl, fun _ hy => hy⟩

/-- `Comp.bind` rule for `compilePureAuxComp`. -/
theorem pureAux_bind {Γ : List (Ty S₁)} {a b : Ty S₁} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {c : Comp O₁ I₁ Γ a} {k : Comp O₁ I₁ (a :: Γ) b}
    {Qa : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort a).denote → Prop}
    {Qb : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort b).denote → Prop} {Bc Bk : ℕ} (hc : SessOK w enc A Wd P
      (lRC0 (compilePureAuxComp M c)) Qa Bc)
    (hk : SessOK w enc A Wd (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (lRC0 (compilePureAuxComp M k))
      (fun ρ' y => Qb (envTl ρ') y) Bk) :
    SessOK w enc A Wd P (lRC0 (compilePureAuxComp M (.bind c k))) Qb (Bc + Bk) :=
  liftReC_bind_ok hc hk

/-- `Comp.ite` rule for `compilePureAuxComp`. -/
theorem pureAux_iteC {Γ : List (Ty S₁)} {t : Ty S₁} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {b : Expr O₁ Γ .bool} {c d : Comp O₁ I₁ Γ t} {Qb : Env (mapCtx M.fSort auxT Γ) → Bool → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop} {Bb Bbody : ℕ} (hb : SessOK w enc A Wd P
      (lRE0 (compilePureAuxExpr M b)) Qb Bb)
    (hc : SessOK w enc A Wd (fun ρ => P ρ ∧ Qb ρ true) (lRC0 (compilePureAuxComp M c)) Q Bbody)
    (hd : SessOK w enc A Wd (fun ρ => P ρ ∧ Qb ρ false) (lRC0 (compilePureAuxComp M d)) Q Bbody) :
    SessOK w enc A Wd P (lRC0 (compilePureAuxComp M (.ite b c d))) Q (Bb + Bbody) :=
  liftReC_ite hb hc hd

/-- `Comp.caseOpt` rule for `compilePureAuxComp`. -/
theorem pureAux_caseOptC {Γ : List (Ty S₁)} {a t : Ty S₁} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {e : Expr O₁ Γ (.opt a)} {n : Comp O₁ I₁ Γ t} {s : Comp O₁ I₁ (a :: Γ) t}
    {Qe : Env (mapCtx M.fSort auxT Γ) → Option (mapTy M.fSort a).denote → Prop}
    {Qa : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort a).denote → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop} {Be Bbody : ℕ} (he : SessOK w enc A Wd P
      (lRE0 (compilePureAuxExpr M e)) Qe Be)
    (hSome : ∀ ρ x, P ρ → Qe ρ (some x) → Qa ρ x) (hn : SessOK w enc A Wd (fun ρ => P ρ ∧ Qe ρ none)
      (lRC0 (compilePureAuxComp M n)) Q Bbody)
    (hs : SessOK w enc A Wd (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (lRC0 (compilePureAuxComp M s))
      (fun ρ' y => Q (envTl ρ') y) Bbody) :
    SessOK w enc A Wd P (lRC0 (compilePureAuxComp M (.caseOpt e n s))) Q (Be + Bbody) :=
  liftReC_caseOpt he hSome hn hs

/-- `Comp.caseSum` rule for `compilePureAuxComp`. -/
theorem pureAux_caseSumC {Γ : List (Ty S₁)} {a b t : Ty S₁} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {e : Expr O₁ Γ (.sum a b)} {l : Comp O₁ I₁ (a :: Γ) t} {r : Comp O₁ I₁ (b :: Γ) t}
    {Qe : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort a).denote ⊕ (mapTy M.fSort b).denote → Prop}
    {Qa : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort a).denote → Prop}
    {Qb : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort b).denote → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop} {Be Bbody : ℕ} (he : SessOK w enc A Wd P
      (lRE0 (compilePureAuxExpr M e)) Qe Be)
    (hInl : ∀ ρ x, P ρ → Qe ρ (Sum.inl x) → Qa ρ x) (hInr : ∀ ρ y, P ρ → Qe ρ (Sum.inr y) → Qb ρ y)
    (hl : SessOK w enc A Wd (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (lRC0 (compilePureAuxComp M l))
      (fun ρ' z => Q (envTl ρ') z) Bbody)
    (hr : SessOK w enc A Wd (fun ρ' => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ')) (lRC0 (compilePureAuxComp M r))
      (fun ρ' z => Q (envTl ρ') z) Bbody) :
    SessOK w enc A Wd P (lRC0 (compilePureAuxComp M (.caseSum e l r))) Q (Be + Bbody) :=
  liftReC_caseSum he hInl hInr hl hr

/-- `Comp.ret` rule for `compilePureAuxComp`. -/
theorem pureAux_ret {Γ : List (Ty S₁)} {t : Ty S₁} {P : Env (mapCtx M.fSort auxT Γ) → Prop} {e : Expr O₁ Γ t}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop} {B : ℕ} (he : SessOK w enc A Wd P
      (lRE0 (compilePureAuxExpr M e)) Q B) :
    SessOK w enc A Wd P (lRC0 (compilePureAuxComp M (.ret e))) Q B :=
  he

end PureAux

/-! ## §4. Shared `CKASamp` `sampMacro` `SessOK` certificates -/

section SampCerts

open CryptoGames.CKA (CKASamp)

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

omit [Inhabited Pt] in
/-- Generic `SessOK` certificate for the `BitVec 256` samplers of `prngSampMacro`. -/
theorem prngSampMacro_bv256_ok {hw0 : 0 < w}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool} {A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (CryptoVerification.E2E.RAM.PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt))
      (sessReSampFn ℓ Pt (CryptoVerification.E2E.RAM.PrngG Pt) C K Dh encPt encT decT lam
        (prngTargetIface ℓ Pt) w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (CryptoVerification.E2E.RAM.PrngG Pt) C K Dh encPt encT decT lam
        (prngTargetIface ℓ Pt))
        (sessReSampFn ℓ Pt (CryptoVerification.E2E.RAM.PrngG Pt) C K Dh encPt encT decT lam
          (prngTargetIface ℓ Pt) w hw0))}
    (sampBV : ProbComp (BitVec 256)) {Bs : ℕ} (hs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ Bs)
    (hfit : ∀ x : BitVec 256, ValFitsW w enc (.base .bv256) x)
    (s : CKASamp) (hne : s = .kr ∨ s = .kc ∨ s = .ccoins ∨ s = .k) : SessOK w enc A Wd (fun _ => True)
      (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0
        (prngSampMacro ℓ Pt C Dh encPt encT lam sampBV s))
      (fun _ _ => True) Bs := by
  rcases hne with rfl | rfl | rfl | rfl <;>
    exact liftReC_sample_bv256_unit (fun _ _ => hs) hfit

end SampCerts

end Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK
