/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SessLiftSOK  -- proof-setup: allow-public-import OpHooks, Shp, Sat, sessPureHooks appear in exported signatures
public import Computational.Proofs.SessionCostedFig8.Bundles  -- proof-setup: allow-public-import ckaOpMacro appears in exported signatures

/-!
# Shared `Fig8Atomic` operator certificates (`Fig8OpCerts`, KIT lane)

Untrusted. The single shared source of the `op` field of `SessKitSOK.KitMacroCert` for the
`atomicFig8Ops` operator macros (`ckaOpMacro`, shared by the CKA / PRNG / FS `PureAuxBundle`s).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open MainSecurity (BitCodec Fits)
open ReductionDsl (Env Expr Ops Sig Ty atomicFig8Ops atomicSig)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Caps EnvSat OpHooks Sat Shp aExpr
  aExpr_sound)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (genOpHooks genOpHooks_sound)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (sessCap sessCap_sound sessPureHooks
  sessPureHooks_sound sumOpHooks sumOpHooks_sound)

namespace Computational.Proofs.WordRAM.Session.Fig8OpCerts

section Hooks

/-- Nat-precise / byte-precise `OpHooks` on `atomicFig8Ops` (the `atomicFig8Ops` component of
`SessLiftSOK.sessOpHooks`). -/
@[expose] def fig8OpHooks (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (lam : Pt) : OpHooks (atomicFig8Ops ℓ Pt C Dh encPt encT lam) :=
  sumOpHooks (sumOpHooks (sessPureHooks ℓ Pt) (genOpHooks _ (sessCap ℓ Pt)))
    (genOpHooks _ (sessCap ℓ Pt))

theorem fig8OpHooks_sound (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (lam : Pt) : (fig8OpHooks ℓ Pt C Dh encPt encT lam).Sound (aEnc ℓ Pt) := by
  have hcap := sessCap_sound ℓ Pt hPt
  have hSig := ReductionDsl.atomicSig_ioCapSound ℓ Pt
  have hAll := Computational.Proofs.WordRAM.Session.Fig8AstOps.fig8Ops_sizeHonest
    ℓ Pt C Dh encPt encT lam
  exact sumOpHooks_sound
    (sumOpHooks_sound (sessPureHooks_sound ℓ Pt hPt)
      (genOpHooks_sound _ _ _ hcap (fun o x W h => hAll (.inl (.inr o)) x W h) hSig))
    (genOpHooks_sound _ _ _ hcap (fun o x W h => hAll (.inr o) x W h) hSig)

end Hooks

section Generic

open Computational.Proofs.ReductionDsl.CostAlg.CompSitesV (opCharge exprWork_le_opCharge)
open Computational.Proofs.WordRAM.Form1.ByteRange (aExpr_calls)

/-- **Generic expression certificate from the `NatRange` walker.** For any expression `e`, an
abstract environment `ε` satisfied by `ρ` and the walker side condition `(aExpr w H ε e).2`:
`exprFitsW`, the value respects the computed shape, and the dynamic work is bounded by the static
operator-site sum `opCharge cw e` (given a per-call bound `hQ` on the charged operator weight). -/
theorem exprCert_of_aExpr {S : Sig} {O : Ops S} (w : ℕ)
    (enc : (b : S.Base) → S.den b → List Bool) (H : OpHooks O) (hH : H.Sound enc)
    (opW : (o : O.Op) → (O.dom o).denote → ℕ) (cw : O.Op → ℕ)
    (hQ : ∀ o s x, Sat enc _ s x → Fits w (opFitsK * w * (H.opIo o s + 1)) → opW o x ≤ cw o)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ε : AEnv Γ) (ρ : Env Γ)
    (hρ : EnvSat enc ε ρ) (hok : (aExpr w H ε e).2) :
    exprFitsW w enc e ρ ∧ Sat enc t (aExpr w H ε e).1 (e.eval ρ) ∧
      exprWork opW e ρ ≤ opCharge cw e := by
  obtain ⟨hf, hs⟩ := aExpr_sound w enc H hH e ε ρ hρ hok
  exact ⟨hf, hs, exprWork_le_opCharge e ρ
    (aExpr_calls w enc H hH (fun o x => opW o x ≤ cw o) hQ e ε ρ hρ hok)⟩

/-- **`KitMacroCert.op`-shaped certificate for a family of operator macros.** For a macro family
`mac o : Expr O [domT o, auxT] (codT o)` with abstract input shapes `εD o` / `εA` whose walker side
condition holds for every `o`: under `OpPre := Sat εD ∧ Sat εA`, the macro is `exprFitsW`, its
output satisfies the computed shape (`OpPost`), and its work is at most `opCharge cw (mac o)`
(`opB`). Instantiate with `domT o := mapTy M.fSort (O₁.dom o)`, `mac := M.opMacro`. -/
theorem opField_of_aExpr {S : Sig} {O : Ops S} (w : ℕ)
    (enc : (b : S.Base) → S.den b → List Bool) (H : OpHooks O) (hH : H.Sound enc)
    (opW : (o : O.Op) → (O.dom o).denote → ℕ) (cw : O.Op → ℕ)
    (hQ : ∀ o s x, Sat enc _ s x → Fits w (opFitsK * w * (H.opIo o s + 1)) → opW o x ≤ cw o)
    {ι : Type} {domT codT : ι → Ty S} {auxT : Ty S}
    (mac : (o : ι) → Expr O [domT o, auxT] (codT o))
    (εD : (o : ι) → Shp (domT o)) (εA : Shp auxT)
    (hok : ∀ o, (aExpr w H (.cons (εD o) (.cons εA .nil)) (mac o)).2) :
    ∀ o x a, Sat enc _ (εD o) x → Sat enc _ εA a →
      exprFitsW w enc (mac o) (.cons x (.cons a .nil)) ∧
      Sat enc _ (aExpr w H (.cons (εD o) (.cons εA .nil)) (mac o)).1
        ((mac o).eval (.cons x (.cons a .nil))) ∧
      exprWork opW (mac o) (.cons x (.cons a .nil)) ≤ opCharge cw (mac o) := by
  intro o x a hx ha
  exact exprCert_of_aExpr w enc H hH opW cw hQ (mac o) _ _ ⟨hx, ha, trivial⟩ (hok o)

end Generic

section PerOp

open Computational.Proofs.ReductionDsl.Fig8Atomic (opGrp opPure opSym opPtEncPk appAux chainGenExpr
  unitsPowExpr lPubOfExpr optPtEqExpr optBytesEqExpr aeadDecExpr aeadEncExpr lctEqBody pkLitExpr
  idKeyLitExpr ckaInitAExpr ckaInitBExpr ckaSendExpr ckaRecvExpr prngInitExpr prngUpExpr
  fsInitSendExpr fsInitRecvExpr fsSendExpr fsRecvExpr eqPtExpr eqMExpr eqEExpr lamIExpr defaultEExpr
  smEqCtExpr smBlankExpr)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (fitB ofB lenCap overrideHooks)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (ofCapAndNat sessPureShp isSessPureOverride)

/-- Two-slot abstract environment (macro argument, aux) with uniform bit cap `K` and nat cap `N`. -/
@[expose] def fig8Env {ℓ : ℕ} {Pt : Type} (K N : ℕ) (a b : Ty (atomicSig ℓ Pt)) : AEnv [a, b] :=
  .cons (ofCapAndNat K N a) (.cons (ofCapAndNat K N b) .nil)

/-- Word budget for the `Fig8Atomic` operator walkers: `64 ≤ w`, and the caps and per-op I/O fits
reduce to these two word-fit facts (linear in `K`, `N`, `ℓ`). -/
@[expose] def Fig8Budget (w K N ℓ : ℕ) : Prop :=
  64 ≤ w ∧ Fits w (768 * (K + ℓ) + N + 16 * w * 64 + 2 ^ 20) ∧ 16 * w * (8 * K + ℓ + 4096) < 2 ^ w

/-- Satisfiability at `w = 64` (regime A) for `K, N, ℓ ≤ 2^40`. -/
theorem fig8Budget_w64 (K N ℓ : ℕ) (hK : K ≤ 2 ^ 40) (hN : N ≤ 2 ^ 40) (hl : ℓ ≤ 2 ^ 40) :
    Fig8Budget 64 K N ℓ := by
  unfold Fig8Budget Fits
  simp only [Nat.reducePow, Nat.reduceMul] at *
  refine ⟨by omega, ?_, ?_⟩ <;> omega

/-- Satisfiability at `w = 192` (regime B, `n = 2^130`) for `K, N, ℓ ≤ 2^140`. -/
theorem fig8Budget_w192 (K N ℓ : ℕ) (hK : K ≤ 2 ^ 140) (hN : N ≤ 2 ^ 140) (hl : ℓ ≤ 2 ^ 140) :
    Fig8Budget 192 K N ℓ := by
  unfold Fig8Budget Fits
  simp only [Nat.reducePow, Nat.reduceMul] at *
  refine ⟨by omega, ?_, ?_⟩ <;> omega

private theorem aenv_get_liftRen {S : Sig} {Γ Δ : List (Ty S)}
    {ξ : ∀ ⦃u⦄, ReductionDsl.Var Γ u → ReductionDsl.Var Δ u}
    {ε₁ : AEnv Γ} {ε₂ : AEnv Δ}
    (hξ : ∀ ⦃u⦄ (v : ReductionDsl.Var Γ u), ε₂.get (ξ v) = ε₁.get v)
    {a : Ty S} (x : Shp a) ⦃u : Ty S⦄ (v : ReductionDsl.Var (a :: Γ) u) :
    (AEnv.cons x ε₂).get (ReductionDsl.liftRen ξ v) = (AEnv.cons x ε₁).get v := by
  cases v with
  | zero => rfl
  | succ v => exact hξ v

private theorem aExpr_renameM {S : Sig} {O : Ops S} (w : ℕ) (H : OpHooks O) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (e : Expr O Γ t)
      (ξ : ∀ ⦃u⦄, ReductionDsl.Var Γ u → ReductionDsl.Var Δ u)
      (ε₁ : AEnv Γ) (ε₂ : AEnv Δ),
      (∀ ⦃u⦄ (v : ReductionDsl.Var Γ u), ε₂.get (ξ v) = ε₁.get v) →
      aExpr w H ε₂ (Expr.renameM ξ e) = aExpr w H ε₁ e := by
  intro Γ Δ t e
  induction e generalizing Δ with
  | var v => intro ξ ε₁ ε₂ hξ; dsimp only [Expr.renameM, aExpr]; rw [hξ v]
  | unit | bool _ | nat _ | none | nil => intro _ _ _ _; rfl
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | tget _ _ iha ihb =>
    intro ξ ε₁ ε₂ hξ; dsimp only [Expr.renameM, aExpr]; rw [iha _ _ _ hξ, ihb _ _ _ hξ]
  | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha
  | inl _ iha | inr _ iha | some _ iha | op _ _ iha | len _ iha | tconst _ iha =>
    intro ξ ε₁ ε₂ hξ; dsimp only [Expr.renameM, aExpr]; rw [iha _ _ _ hξ]
  | ite _ _ _ ihc iha ihb | tset _ _ _ ihc iha ihb =>
    intro ξ ε₁ ε₂ hξ; dsimp only [Expr.renameM, aExpr]
    rw [ihc _ _ _ hξ, iha _ _ _ hξ, ihb _ _ _ hξ]
  | caseOpt _ _ _ ihe ihn ihs =>
    intro ξ ε₁ ε₂ hξ; dsimp only [Expr.renameM, aExpr]
    rw [ihe _ _ _ hξ, ihn _ _ _ hξ, ihs _ _ _ (aenv_get_liftRen hξ _)]
  | caseSum _ _ _ ihe ihl ihr =>
    intro ξ ε₁ ε₂ hξ; dsimp only [Expr.renameM, aExpr]
    rw [ihe _ _ _ hξ, ihl _ _ _ (aenv_get_liftRen hξ _), ihr _ _ _ (aenv_get_liftRen hξ _)]
  | letE _ _ ihe ihb | findB _ _ _ ihe ihb | anyB _ _ _ ihe ihb | mapB _ _ _ ihe ihb =>
    intro ξ ε₁ ε₂ hξ; dsimp only [Expr.renameM, aExpr]
    rw [ihe _ _ _ hξ, ihb _ _ _ (aenv_get_liftRen hξ _)]
  | foldrB K l z f ihl ihz ihf =>
    intro ξ ε₁ ε₂ hξ; dsimp only [Expr.renameM, aExpr]
    rw [ihl _ _ _ hξ, ihz _ _ _ hξ]
    have hB : (fun s => aExpr w H (.cons (aExpr w H ε₁ l).1.2 (.cons s ε₂))
          (Expr.renameM (ReductionDsl.liftRen (ReductionDsl.liftRen ξ)) f)) =
        (fun s => aExpr w H (.cons (aExpr w H ε₁ l).1.2 (.cons s ε₁)) f) := by
      funext s
      exact ihf _ _ _ (aenv_get_liftRen (aenv_get_liftRen hξ s) _)
    rw [hB]

private theorem aExpr_letE_ok {S : Sig} {O : Ops S} {w : ℕ} {H : OpHooks O}
    {Γ : List (Ty S)} {a b : Ty S} {ε : AEnv Γ} {e : Expr O Γ a} {body : Expr O (a :: Γ) b}
    (he : (aExpr w H ε e).2) (hb : (aExpr w H (.cons (aExpr w H ε e).1 ε) body).2) :
    (aExpr w H ε (.letE e body)).2 := ⟨he, hb⟩

private theorem aExpr_caseOpt_ok {S : Sig} {O : Ops S} {w : ℕ} {H : OpHooks O}
    {Γ : List (Ty S)} {a b : Ty S} {ε : AEnv Γ}
    {e : Expr O Γ (.opt a)} {n : Expr O Γ b} {s : Expr O (a :: Γ) b}
    (he : (aExpr w H ε e).2) (hn : (aExpr w H ε n).2)
    (hs : (aExpr w H (.cons (show Shp a from (aExpr w H ε e).1) ε) s).2) :
    (aExpr w H ε (.caseOpt e n s)).2 := ⟨he, hn, hs⟩

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (lam : Pt) {w K N : ℕ}

set_option linter.unusedSimpArgs false

macro "dsimp_fig8" : tactic => `(tactic| (
  dsimp only [aExpr, fig8Env, opGrp, opPure, opSym, opPtEncPk,
    fig8OpHooks, sumOpHooks, sessPureHooks, overrideHooks,
    sessPureShp, isSessPureOverride,
    Computational.Proofs.WordRAM.Session.SessLiftSOK.setBaseE,
    Shp.max, Shp.zero,
    ofCapAndNat, fitB, ofB, Caps, sessCap, lenCap, genOpHooks, Ty.ioCap,
    atomicFig8Ops, ReductionDsl.atomicFsOps, ReductionDsl.Ops.sum, Sum.elim,
    ReductionDsl.atomicPureOps, ReductionDsl.AtomicPureOp.cost, ReductionDsl.AtomicPureOp.dom,
    ReductionDsl.AtomicPureOp.cod,
    ReductionDsl.atomicGroupOps, ReductionDsl.AtomicGroupOp.cost, ReductionDsl.AtomicGroupOp.dom,
    ReductionDsl.AtomicGroupOp.cod,
    ReductionDsl.atomicSymOps, ReductionDsl.AtomicSymOp.cost, ReductionDsl.AtomicSymOp.dom,
    ReductionDsl.AtomicSymOp.cod,
    ReductionDsl.atomicPtEncOps,
    ReductionDsl.AtomicSort.ioCap, atomicSig, ReductionDsl.Sig.ioCap, opFitsK, Fits,
    ReductionDsl.fsSendStT, ReductionDsl.fsRecvStT, ReductionDsl.fig8HdrT, ReductionDsl.lpubT,
    ReductionDsl.PlainT, ReductionDsl.IdKey, ReductionDsl.lctT, ReductionDsl.wireSaltCtT,
    ReductionDsl.signalParsedT, ReductionDsl.BV256, ReductionDsl.BV128, ReductionDsl.PK,
    ReductionDsl.PtT, ReductionDsl.B, ReductionDsl.U32, ReductionDsl.U64, ReductionDsl.U8]
  try simp (config := { decide := false }) only [ite_self, ite_true, ite_false,
    Bool.false_eq_true, ↓reduceIte, AEnv.get_zero, AEnv.get_succ, PNat.val_ofNat,
    List.length_nil, Nat.max_self]))

/-- Fast non-exponential tactic for loop-free small `Fig8Atomic` expressions. -/
macro "fig8_small_aexpr" hB:term : tactic => `(tactic| (
  obtain ⟨hw, hF, hW⟩ := $hB
  simp only [Fits] at hF
  dsimp_fig8
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | omega
    | exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hW))

private theorem aExpr_appAux {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (ε : AEnv Γ)
    (f : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      [a, .prod ReductionDsl.IdKey ReductionDsl.IdKey] b)
    (arg : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ a)
    (vAux : ReductionDsl.Var Γ (.prod ReductionDsl.IdKey ReductionDsl.IdKey)) :
    aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε (appAux ℓ Pt C Dh encPt encT lam f arg vAux) =
      let rArg := aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε arg
      let rF := aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam)
        (.cons rArg.1 (.cons (ε.get vAux) .nil)) f
      (rF.1, rArg.2 ∧ rF.2) := by
  dsimp only [appAux, aExpr]
  rw [aExpr_renameM w (fig8OpHooks ℓ Pt C Dh encPt encT lam) f _
    (.cons (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε arg).1 (.cons (ε.get vAux) .nil))
    (.cons (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε arg).1 ε) ?_]
  intro u v
  cases v with
  | zero => rfl
  | succ v =>
    cases v with
    | zero => rfl
    | succ v => nomatch v

private theorem optBytesEqExpr_aOk {Γ : List (Ty (atomicSig ℓ Pt))}
    (hB : Fig8Budget w K N ℓ) (ε : AEnv Γ)
    (x y : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt (ReductionDsl.B 32)))
    (hx : (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε x).2)
    (hy : (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε y).2)
    (hxb : (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε x).1.1 ≤ K + 64)
    (hyb : (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε y).1.1 ≤ K + 64) :
    (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε
      (optBytesEqExpr ℓ Pt C Dh encPt encT lam x y)).2 := by
  obtain ⟨hw, hF, hW⟩ := hB
  dsimp only [optBytesEqExpr, opPure, aExpr]
  rw [aExpr_renameM w (fig8OpHooks ℓ Pt C Dh encPt encT lam) y (fun ⦃_⦄ v => ReductionDsl.Var.succ v)
    ε _ (fun _ _ => rfl)]
  refine ⟨hx, ⟨hy, trivial, trivial⟩, hy, trivial, ?_⟩
  generalize (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε x).1 = sx at hxb ⊢
  generalize (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε y).1 = sy at hyb ⊢
  dsimp_fig8
  refine ⟨⟨trivial, trivial⟩, trivial, ?_⟩
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hW


private theorem lctEqBody_aOk {Γ : List (Ty (atomicSig ℓ Pt))}
    (hB : Fig8Budget w K N ℓ) (ε : AEnv Γ)
    (c1 c2 : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ ReductionDsl.lctT)
    (h1 : (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε c1).2)
    (h2 : (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε c2).2)
    (hb1 : (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε c1).1.2.1.1.1 ≤ K + 64)
    (hb2 : (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε c2).1.2.1.1.1 ≤ K + 64) :
    (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε
      (lctEqBody ℓ Pt C Dh encPt encT lam c1 c2)).2 := by
  obtain ⟨hw, hF, hW⟩ := hB
  dsimp only [lctEqBody, opPure, aExpr]
  generalize (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε c1).1 = s1 at hb1 ⊢
  generalize (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε c2).1 = s2 at hb2 ⊢
  generalize (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε c1).2 = o1 at h1 ⊢
  generalize (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε c2).2 = o2 at h2 ⊢
  dsimp_fig8
  repeat' apply And.intro
  all_goals first
    | trivial
    | exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hW

private theorem pkLitExpr_aExpr {Γ : List (Ty (atomicSig ℓ Pt))}
    (hB : Fig8Budget w K N ℓ) (ε : AEnv Γ) (pk : PublicKey) :
    (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε
      (pkLitExpr ℓ Pt C Dh encPt encT lam pk)).1.1 ≤ 128 ∧
    (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε
      (pkLitExpr ℓ Pt C Dh encPt encT lam pk)).1.2 ≤ 2048 ∧
    (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε
      (pkLitExpr ℓ Pt C Dh encPt encT lam pk)).2 := by
  obtain ⟨hw, hF, hW⟩ := hB
  have hvlen : (CryptoVerification.E2E.vecU8 pk.bytes).length = 32 := by
    simp [CryptoVerification.E2E.vecU8, CryptoVerification.E2E.toU8, pk.bytes.toList_length]
  simp only [Fits] at hF
  dsimp only [pkLitExpr]
  dsimp_fig8
  simp only [hvlen]
  repeat' apply And.intro
  all_goals first
    | trivial
    | omega
    | exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hW

private theorem chainGenExpr_aExpr {Γ : List (Ty (atomicSig ℓ Pt))}
    (ε : AEnv Γ) (ck : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ ReductionDsl.BV256) :
    (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε
      (chainGenExpr ℓ Pt C Dh encPt encT lam ck)).1 =
      (let b := (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε ck).1.1
       ((max b 1 + 10, 768), (max b 1 + 10, 768))) ∧
    ((aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε ck).2 →
      Fits w 768 →
      Fits w (16 * w *
        ((max (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε ck).1.1 1 + 31) / 32 + 5)) →
      (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε
        (chainGenExpr ℓ Pt C Dh encPt encT lam ck)).2) := by
  dsimp only [chainGenExpr, aExpr]
  generalize (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε ck).1 = sck
  generalize (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε ck).2 = ock
  have h1 : ([CryptoGames.Ratchet.chainKeySeed] : List _).length = 1 := rfl
  have h2 : ([CryptoGames.Ratchet.messageKeySeed] : List _).length = 1 := rfl
  dsimp_fig8
  simp only [h1, h2]
  have hc1 : (1 + 1 - 1) / 1 = 1 := rfl
  have hc2 : 2 * ((1 + 63) / 64) + 8 = 10 := rfl
  have hc3 : 768 * 1 = 768 := rfl
  have hc4 : 9 * 1 + 1 = 10 := rfl
  simp only [hc1, hc2, hc3, hc4]
  refine ⟨trivial, fun hock hf768 hfio => ?_⟩
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | exact hock
    | exact hf768
    | omega
    | exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hfio

private theorem unitsPowExpr_aExpr : ∀ (k : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} (ε : AEnv Γ),
    Fits w (2 ^ k) →
    (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε
      (unitsPowExpr ℓ Pt C Dh encPt encT lam k)).1 = (2 ^ k, ()) ∧
    (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε
      (unitsPowExpr ℓ Pt C Dh encPt encT lam k)).2
  | 0, _, ε, hk => by
    dsimp only [unitsPowExpr, aExpr, Shp.max, Shp.zero]
    exact ⟨rfl, trivial, trivial, hk⟩
  | k + 1, _, ε, hk => by
    have hk0 : Fits w (2 ^ k) := by
      simp only [Fits] at hk ⊢
      have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    obtain ⟨hs, hok⟩ := unitsPowExpr_aExpr k ε hk0
    dsimp only [unitsPowExpr, aExpr]
    rw [hs]
    dsimp only [aExpr, Shp.max]
    simp only [AEnv.get_zero]
    have hmin : min (2 ^ (k + 1)) (2 ^ k + 2 ^ k) = 2 ^ (k + 1) := by
      have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
      omega
    exact ⟨Prod.ext hmin rfl, hok, hk, trivial, trivial⟩

private theorem lPubOfExpr_aExpr {Γ : List (Ty (atomicSig ℓ Pt))}
    (hB : Fig8Budget w K N ℓ) (ε : AEnv Γ)
    (cV : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ ReductionDsl.wireSaltCtT)
    (hc : (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε cV).2)
    (hb1 : (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε cV).1.1.1.1 ≤ K + 16)
    (he1 : (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε cV).1.1.1.2 ≤ K)
    (hb2 : (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε cV).1.2.1 ≤ K + 16)
    (he2 : (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε cV).1.2.2 ≤ K) :
    let r := aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε
      (lPubOfExpr ℓ Pt C Dh encPt encT lam cV)
    r.2 ∧ r.1.1.1 ≤ 4 ∧ r.1.1.2 ≤ 64 ∧
      r.1.2.1.1 ≤ K + 32 ∧ r.1.2.1.2 ≤ K + 72 ∧
      r.1.2.2.1.1 ≤ K + 16 ∧ r.1.2.2.1.2 ≤ K ∧
      r.1.2.2.2.1 ≤ K + 32 ∧ r.1.2.2.2.2 ≤ K + 72 := by
  obtain ⟨hw, hF, hW⟩ := hB
  simp only [Fits] at hF
  dsimp only [lPubOfExpr, aExpr]
  generalize (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε cV).1 = sc at hb1 he1 hb2 he2 ⊢
  generalize (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε cV).2 = oc at hc ⊢
  have hrep : (List.replicate 8 (0#8)).length = 8 := rfl
  dsimp_fig8
  simp only [hrep]
  repeat' apply And.intro
  all_goals first
    | trivial
    | omega
    | exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hW

theorem ckaInitAExpr_aOk (hB : Fig8Budget w K N ℓ) :
    (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) (fig8Env K N _ _)
      (ckaInitAExpr ℓ Pt C Dh encPt encT lam)).2 := by
  dsimp only [ckaInitAExpr]; fig8_small_aexpr hB

theorem ckaInitBExpr_aOk (hB : Fig8Budget w K N ℓ) :
    (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) (fig8Env K N _ _)
      (ckaInitBExpr ℓ Pt C Dh encPt encT lam)).2 := by
  let _ := hB; trivial

theorem ckaSendExpr_aOk (hB : Fig8Budget w K N ℓ) :
    (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) (fig8Env K N _ _)
      (ckaSendExpr ℓ Pt C Dh encPt encT lam)).2 := by
  dsimp only [ckaSendExpr]; fig8_small_aexpr hB

theorem ckaRecvExpr_aOk (hB : Fig8Budget w K N ℓ) :
    (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) (fig8Env K N _ _)
      (ckaRecvExpr ℓ Pt C Dh encPt encT lam)).2 := by
  dsimp only [ckaRecvExpr]; fig8_small_aexpr hB

theorem prngInitExpr_aOk (hB : Fig8Budget w K N ℓ) :
    (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) (fig8Env K N _ _)
      (prngInitExpr ℓ Pt C Dh encPt encT lam)).2 := by
  let _ := hB; trivial

theorem prngUpExpr_aOk (hB : Fig8Budget w K N ℓ) :
    (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) (fig8Env K N _ _)
      (prngUpExpr ℓ Pt C Dh encPt encT lam)).2 := by
  dsimp only [prngUpExpr]; fig8_small_aexpr hB

theorem fsInitSendExpr_aOk (hB : Fig8Budget w K N ℓ) :
    (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) (fig8Env K N _ _)
      (fsInitSendExpr ℓ Pt C Dh encPt encT lam)).2 := by
  dsimp only [fsInitSendExpr]; fig8_small_aexpr hB

theorem fsInitRecvExpr_aOk (hB : Fig8Budget w K N ℓ) :
    (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) (fig8Env K N _ _)
      (fsInitRecvExpr ℓ Pt C Dh encPt encT lam)).2 := by
  dsimp only [fsInitRecvExpr]; fig8_small_aexpr hB

theorem eqPtExpr_aOk (hB : Fig8Budget w K N ℓ) :
    (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) (fig8Env K N _ _)
      (eqPtExpr ℓ Pt C Dh encPt encT lam)).2 := by
  dsimp only [eqPtExpr]; fig8_small_aexpr hB

theorem lamIExpr_aOk (hB : Fig8Budget w K N ℓ) :
    (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) (fig8Env K N _ _)
      (lamIExpr ℓ Pt C Dh encPt encT lam)).2 := by
  dsimp only [lamIExpr]; fig8_small_aexpr hB

theorem eqMExpr_aOk (hB : Fig8Budget w K N ℓ) :
    (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) (fig8Env K N _ _)
      (eqMExpr ℓ Pt C Dh encPt encT lam)).2 := by
  dsimp only [eqMExpr, aExpr]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · fig8_small_aexpr hB
  · fig8_small_aexpr hB
  · fig8_small_aexpr hB
  · refine optBytesEqExpr_aOk ℓ Pt C Dh encPt encT lam hB _ _ _ trivial trivial ?_ ?_ <;>
      { simp only [fig8Env, ofCapAndNat, aExpr, AEnv.get_zero]; omega }
  · fig8_small_aexpr hB

theorem eqEExpr_aOk (hB : Fig8Budget w K N ℓ) :
    (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) (fig8Env K N _ _)
      (eqEExpr ℓ Pt C Dh encPt encT lam)).2 := by
  dsimp only [eqEExpr]
  refine lctEqBody_aOk ℓ Pt C Dh encPt encT lam hB _ _ _ trivial trivial ?_ ?_ <;>
    { simp only [fig8Env, ofCapAndNat, aExpr, AEnv.get_zero]; omega }

theorem defaultEExpr_aOk (hB : Fig8Budget w K N ℓ) :
    (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) (fig8Env K N _ _)
      (defaultEExpr ℓ Pt C Dh encPt encT lam)).2 := by
  dsimp only [defaultEExpr]; fig8_small_aexpr hB


theorem bits_le_div32_kit (n : ℕ) : ReductionDsl.bits n ≤ n / 32 + 6 := by
  unfold ReductionDsl.bits
  rcases Nat.lt_or_ge n 64 with h | h
  · have : Nat.log 2 n < 6 := Nat.log_lt_of_lt_pow' (by omega) (by simpa using h)
    omega
  · have hL : 6 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by omega) (by simpa using h)
    have hp : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hm : Nat.log 2 n - 5 < 2 ^ (Nat.log 2 n - 5) := Nat.lt_two_pow_self
    have he : 2 ^ Nat.log 2 n = 2 ^ (Nat.log 2 n - 5) * 32 := by
      rw [show (32 : ℕ) = 2 ^ 5 from rfl, ← Nat.pow_add]
      congr 1
      omega
    omega


/-- Extra loop budget for `fsRecvExpr` (bounded `maxForwardJumps = 25000` skip loop). -/
@[expose] def Fig8LoopBudget (w K ℓ : ℕ) : Prop :=
  16 * w * (8 * K + ℓ + 2 ^ 20) < 2 ^ w ∧ 768 * (K + ℓ) + 2 ^ 30 < 2 ^ w

theorem fig8LoopBudget_w64 (K ℓ : ℕ) (hK : K ≤ 2 ^ 40) (hl : ℓ ≤ 2 ^ 40) :
    Fig8LoopBudget 64 K ℓ := by
  unfold Fig8LoopBudget
  simp only [Nat.reducePow, Nat.reduceMul] at *
  constructor <;> omega

theorem fig8LoopBudget_w192 (K ℓ : ℕ) (hK : K ≤ 2 ^ 140) (hl : ℓ ≤ 2 ^ 140) :
    Fig8LoopBudget 192 K ℓ := by
  unfold Fig8LoopBudget
  simp only [Nat.reducePow, Nat.reduceMul] at *
  constructor <;> omega


private theorem bits_mono_le {a b : ℕ} (h : a ≤ b) :
    ReductionDsl.bits a ≤ ReductionDsl.bits b := by
  unfold ReductionDsl.bits
  exact Nat.succ_le_succ (Nat.log_mono_right h)

private theorem aeadEncExpr_aOk
    (hB : Fig8Budget w K N ℓ) (hNb : ReductionDsl.bits (N + 1) ≤ K)
    (sArg : Shp (.prod (ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt))
      (.prod (.prod (.prod .nat ReductionDsl.fig8HdrT) ReductionDsl.lpubT) ReductionDsl.PlainT)))
    (sAux : Shp (.prod (ReductionDsl.IdKey (ℓ := ℓ) (Pt := Pt)) ReductionDsl.IdKey))
    (hSeed : sArg.1.1 ≤ K + 32)
    (hIdx : sArg.2.1.1.1 ≤ N + 1)
    (_hHdrT : sArg.2.1.1.2.1 ≤ N)
    (hHdrPk : sArg.2.1.1.2.2.1 ≤ K + 16)
    (hPub1 : sArg.2.1.2.1.1 ≤ K + 16)
    (hPub2 : sArg.2.1.2.2.1.1 ≤ K + 32)
    (hPub3 : sArg.2.1.2.2.2.1.1 ≤ K + 32)
    (hPub4 : sArg.2.1.2.2.2.2.1 ≤ K + 32)
    (hPlain : sArg.2.2.1 ≤ K + 16)
    (hAux1 : sAux.1.1 ≤ K + 16) (hAux2 : sAux.2.1 ≤ K + 16) :
    (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) (.cons sArg (.cons sAux .nil))
      (aeadEncExpr ℓ Pt C Dh encPt encT lam)).2 := by
  obtain ⟨hw, hF, hW⟩ := hB
  have hB' : Fig8Budget w K N ℓ := ⟨hw, hF, hW⟩
  simp only [Fits] at hF
  let ε₀ : AEnv [_, _] := .cons sArg (.cons sAux .nil)
  dsimp only [aeadEncExpr]
  have hMks :
      let rMks := aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε₀
        (opSym ℓ Pt C Dh encPt encT lam .deriveMsgKeys
          (.pair (.fst (.var .zero))
            (.pair (opPure ℓ Pt C Dh encPt encT lam (.u32Lit 0#32) .unit)
              (.some (.fst (.snd (.snd (.snd (.fst (.snd (.var .zero)))))))))))
      rMks.2 ∧ rMks.1.1.1 ≤ K + 64 ∧ rMks.1.2.1.1 ≤ K + 64 ∧
        rMks.1.2.2.1.1 ≤ K + 64 ∧ rMks.1.2.2.2.1 ≤ K + 64 := by
    dsimp only [ε₀]
    dsimp_fig8
    repeat' apply And.intro
    all_goals first
      | exact True.intro
      | omega
  obtain ⟨hMksOk, hM1, hM2, hM3, hM4⟩ := hMks
  refine aExpr_letE_ok hMksOk ?_
  generalize (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε₀ _).1 = sMks at hM1 hM2 hM3 hM4 ⊢
  let argT : Ty (atomicSig ℓ Pt) :=
    .prod ReductionDsl.BV256
      (.prod (.prod (.prod .nat ReductionDsl.fig8HdrT) ReductionDsl.lpubT) ReductionDsl.PlainT)
  let auxT : Ty (atomicSig ℓ Pt) := .prod ReductionDsl.IdKey ReductionDsl.IdKey
  let mksT : Ty (atomicSig ℓ Pt) :=
    .prod ReductionDsl.BV256 (.prod ReductionDsl.BV256 (.prod ReductionDsl.BV128 ReductionDsl.U32))
  let ε₁ : AEnv [mksT, argT, auxT] := .cons (t := mksT) sMks ε₀
  have hPk := pkLitExpr_aExpr ℓ Pt C Dh encPt encT lam hB' ε₁ CryptoGames.Ratchet.LibsignalInst.dummyKey
  have hBitsIdx : ReductionDsl.bits sArg.2.1.1.1 ≤ K :=
    le_trans (bits_mono_le hIdx) hNb
  let srk : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [mksT, argT, auxT] ReductionDsl.PK :=
    Expr.caseOpt (.snd (.snd (.fst (.fst (.snd (.var (.succ .zero)))))))
      (pkLitExpr ℓ Pt C Dh encPt encT lam CryptoGames.Ratchet.LibsignalInst.dummyKey)
      (opPtEncPk ℓ Pt C Dh encPt encT lam (.var .zero))
  let ids : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [mksT, argT, auxT] auxT :=
    Expr.ite (.eqN (.modK 2 (.fst (.snd (.fst (.fst (.snd (.var (.succ .zero)))))))) (.nat 1))
      (.var (.succ (.succ .zero)))
      (.pair (.snd (.var (.succ (.succ .zero)))) (.fst (.var (.succ (.succ .zero)))))
  let ct : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [mksT, argT, auxT] (ReductionDsl.B 32) :=
    opSym ℓ Pt C Dh encPt encT lam .aes256CbcEnc
      (.pair (.fst (.var .zero)) (.pair (.fst (.snd (.snd (.var .zero)))) (.snd (.snd (.var (.succ .zero))))))
  have hSrk :
      let rS := aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε₁ srk
      rS.2 ∧ rS.1.1 ≤ K + 128 ∧ rS.1.2 ≤ 768 * K + 2 ^ 17 := by
    intro rS
    obtain ⟨hPk1, hPk2, hPkOk⟩ := hPk
    dsimp only [rS, srk, aExpr]
    generalize (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε₁
      (pkLitExpr ℓ Pt C Dh encPt encT lam CryptoGames.Ratchet.LibsignalInst.dummyKey)).1 = sPk
      at hPk1 hPk2 ⊢
    generalize (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε₁
      (pkLitExpr ℓ Pt C Dh encPt encT lam CryptoGames.Ratchet.LibsignalInst.dummyKey)).2 = oPk
      at hPkOk ⊢
    dsimp only [argT, auxT, mksT, ε₁, ε₀]
    dsimp_fig8
    repeat' apply And.intro
    all_goals first
      | exact True.intro
      | exact hPkOk
      | omega
  have hIds :
      let rI := aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε₁ ids
      rI.2 ∧ rI.1.1.1 ≤ K + 16 ∧ rI.1.2.1 ≤ K + 16 := by
    intro rI
    dsimp only [rI, ids, argT, auxT, mksT, ε₁, ε₀]
    dsimp_fig8
    repeat' apply And.intro
    all_goals first
      | exact True.intro
      | omega
  have hCt :
      let rC := aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε₁ ct
      rC.2 ∧ rC.1.1 ≤ K + ℓ / 8 + 80 := by
    intro rC
    dsimp only [rC, ct, argT, auxT, mksT, ε₁, ε₀]
    dsimp_fig8
    repeat' apply And.intro
    all_goals first
      | exact True.intro
      | omega
      | (refine lt_of_le_of_lt ?_ hW; refine Nat.mul_le_mul_left (16 * w) ?_; omega)
  have hRaw :
      let sHdr := Expr.pair (opPure ℓ Pt C Dh encPt encT lam (.u8Lit CryptoGames.LibsignalSession.currentVersion) .unit)
        (.pair srk
          (.pair (opPure ℓ Pt C Dh encPt encT lam .u32OfNat
              (.sub (.fst (.fst (.fst (.snd (.var (.succ .zero)))))) (.nat 1)))
            (.fst (.snd (.fst (.snd (.var (.succ .zero))))))))
      let raw := opSym ℓ Pt C Dh encPt encT lam .signalMsgEncode
        (.pair sHdr
          (.pair ct
            (.pair (.fst (.snd (.snd (.fst (.snd (.var (.succ .zero)))))))
              (.pair (.snd (.snd (.snd (.snd (.fst (.snd (.var (.succ .zero))))))))
                (.pair (.fst ids) (.pair (.snd ids) (.fst (.snd (.var .zero)))))))))
      let rRaw := aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε₁ raw
      rRaw.2 ∧ rRaw.1.1 ≤ K + ℓ / 4 + 800 ∧ rRaw.1.2 ≤ 768 * (K + ℓ) + 2 ^ 19 := by
    intro sHdr raw rRaw
    obtain ⟨hSrkOk, hSrk1, hSrk2⟩ := hSrk
    obtain ⟨hIdsOk, hIds1, hIds2⟩ := hIds
    obtain ⟨hCtOk, hCt1⟩ := hCt
    dsimp only [rRaw, raw, sHdr, opSym, opPure, aExpr]
    generalize (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε₁ srk).1 = sSrk at hSrk1 hSrk2 ⊢
    generalize (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε₁ srk).2 = oSrk at hSrkOk ⊢
    generalize (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε₁ ids).1 = sIds at hIds1 hIds2 ⊢
    generalize (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε₁ ids).2 = oIds at hIdsOk ⊢
    generalize (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε₁ ct).1 = sCt at hCt1 ⊢
    generalize (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε₁ ct).2 = oCt at hCtOk ⊢
    dsimp only [argT, auxT, mksT, ε₁, ε₀]
    dsimp only [aExpr, fig8Env, opGrp, opPure, opSym, opPtEncPk,
      fig8OpHooks, sumOpHooks, sessPureHooks, overrideHooks,
      sessPureShp, isSessPureOverride,
      Computational.Proofs.WordRAM.Session.SessLiftSOK.setBaseE,
      Shp.max, Shp.zero,
      ofCapAndNat, ofB, Caps, sessCap, lenCap, genOpHooks, Ty.ioCap,
      atomicFig8Ops, ReductionDsl.atomicFsOps, ReductionDsl.Ops.sum, Sum.elim,
      ReductionDsl.atomicPureOps, ReductionDsl.AtomicPureOp.cost, ReductionDsl.AtomicPureOp.dom,
      ReductionDsl.AtomicPureOp.cod,
      ReductionDsl.atomicGroupOps, ReductionDsl.AtomicGroupOp.cost, ReductionDsl.AtomicGroupOp.dom,
      ReductionDsl.AtomicGroupOp.cod,
      ReductionDsl.atomicSymOps, ReductionDsl.AtomicSymOp.cost, ReductionDsl.AtomicSymOp.dom,
      ReductionDsl.AtomicSymOp.cod,
      ReductionDsl.atomicPtEncOps,
      ReductionDsl.AtomicSort.ioCap, atomicSig, ReductionDsl.Sig.ioCap, opFitsK, Fits,
      ReductionDsl.fsSendStT, ReductionDsl.fsRecvStT, ReductionDsl.fig8HdrT, ReductionDsl.lpubT,
      ReductionDsl.PlainT, ReductionDsl.IdKey, ReductionDsl.lctT, ReductionDsl.wireSaltCtT,
      ReductionDsl.signalParsedT, ReductionDsl.BV256, ReductionDsl.BV128, ReductionDsl.PK,
      ReductionDsl.PtT, ReductionDsl.B, ReductionDsl.U32, ReductionDsl.U64, ReductionDsl.U8]
    simp (config := { decide := false }) only [ite_self, ite_true, ite_false,
      Bool.false_eq_true, ↓reduceIte, AEnv.get_zero, AEnv.get_succ, PNat.val_ofNat,
      List.length_nil, Nat.max_self]
    generalize hFit : fitB (ReductionDsl.signalHdrT.prod _) _ = mMax
    have hmMax : mMax ≤ K + ℓ / 8 + 128 := by
      rw [← hFit]
      dsimp only [fitB, Shp, ReductionDsl.signalHdrT]
      repeat' refine Nat.max_le.mpr ⟨?_, ?_⟩
      all_goals omega
    clear hFit
    dsimp only [fitB, Shp]
    have h4 : (32 * (mMax + (4 * (ℓ / 32 + 12) + 204)) + 31) / 32 + 1 ≤ K + ℓ / 4 + 400 := by
      omega
    repeat' apply And.intro
    all_goals first
      | exact True.intro
      | exact hSrkOk
      | exact hIdsOk
      | exact hCtOk
      | omega
      | (refine lt_of_le_of_lt ?_ hW; refine Nat.mul_le_mul_left (16 * w) ?_; omega)
  obtain ⟨hRawOk, hR1, hR2⟩ := hRaw
  refine aExpr_letE_ok hRawOk ?_
  generalize (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε₁ _).1 = sRaw at hR1 hR2 ⊢
  have hBitsRaw : ReductionDsl.bits (32 * sRaw.1) ≤ sRaw.1 + 6 := by
    have := bits_le_div32_kit (32 * sRaw.1)
    omega
  have hb32 : ReductionDsl.bits 32 = 6 := by decide
  dsimp_fig8
  repeat' apply And.intro
  all_goals first
    | exact True.intro
    | omega
    | (refine lt_of_le_of_lt ?_ hW; refine Nat.mul_le_mul_left (16 * w) ?_; omega)

set_option linter.unusedTactic false in
theorem fsSendExpr_aOk (hB : Fig8Budget w K N ℓ) (hNb : ReductionDsl.bits (N + 1) ≤ K) :
    (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) (fig8Env K N _ _)
      (fsSendExpr ℓ Pt C Dh encPt encT lam)).2 := by
  obtain ⟨hw, hF, hW⟩ := hB
  have hB' : Fig8Budget w K N ℓ := ⟨hw, hF, hW⟩
  let ε₀ := fig8Env (ℓ := ℓ) (Pt := Pt) K N
    (.prod ReductionDsl.fsSendStT
      (.prod ReductionDsl.fig8HdrT (.prod ReductionDsl.lpubT ReductionDsl.PlainT)))
    (.prod ReductionDsl.IdKey ReductionDsl.IdKey)
  change (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε₀
    (fsSendExpr ℓ Pt C Dh encPt encT lam)).2
  have hCg := chainGenExpr_aExpr ℓ Pt C Dh encPt encT lam (w := w) ε₀ (.fst (.fst (.var .zero)))
  have hCgOk : (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε₀
      (chainGenExpr ℓ Pt C Dh encPt encT lam (.fst (.fst (.var .zero))))).2 := by
    refine hCg.2 trivial ?_ ?_
    · simp only [Fits] at hF ⊢; omega
    · dsimp only [ε₀]; dsimp_fig8
      refine lt_of_le_of_lt ?_ hW; refine Nat.mul_le_mul_left (16 * w) ?_; omega
  dsimp only [fsSendExpr]
  refine aExpr_letE_ok hCgOk ?_
  rw [hCg.1]
  dsimp only [aExpr]
  rw [aExpr_appAux]
  dsimp only [ε₀]
  dsimp_fig8
  simp only [Fits] at hF
  refine ⟨?_, ?_, ?_,
    aeadEncExpr_aOk ℓ Pt C Dh encPt encT lam hB' hNb _ _
      (by dsimp (config := { failIfUnchanged := false }) only [Shp]; omega)
      (by dsimp (config := { failIfUnchanged := false }) only [Shp]; omega)
      (by dsimp (config := { failIfUnchanged := false }) only [Shp]; omega)
      (by dsimp (config := { failIfUnchanged := false }) only [Shp]; omega)
      (by dsimp (config := { failIfUnchanged := false }) only [Shp]; omega)
      (by dsimp (config := { failIfUnchanged := false }) only [Shp]; omega)
      (by dsimp (config := { failIfUnchanged := false }) only [Shp]; omega)
      (by dsimp (config := { failIfUnchanged := false }) only [Shp]; omega)
      (by dsimp (config := { failIfUnchanged := false }) only [Shp]; omega)
      (by dsimp (config := { failIfUnchanged := false }) only [Shp]; omega)
      (by dsimp (config := { failIfUnchanged := false }) only [Shp]; omega)⟩
  all_goals repeat' apply And.intro
  all_goals first | exact True.intro | (dsimp (config := { failIfUnchanged := false }) only [Shp]; omega)

set_option linter.unusedTactic false in
private theorem aeadDecTail_aOk
    (hB : Fig8Budget w K N ℓ) (hL : Fig8LoopBudget w K ℓ)
    (hNb : ReductionDsl.bits (N + 1) ≤ K)
    (sArg : Shp (.prod (ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt))
      (.prod (.prod (.prod .nat ReductionDsl.fig8HdrT) ReductionDsl.lpubT)
        ReductionDsl.wireSaltCtT)))
    (sAux : Shp (.prod (ReductionDsl.IdKey (ℓ := ℓ) (Pt := Pt)) ReductionDsl.IdKey))
    (sP : Shp (ReductionDsl.signalParsedT (ℓ := ℓ) (Pt := Pt)))
    (sMks : Shp (.prod (ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt))
      (.prod ReductionDsl.BV256 (.prod ReductionDsl.BV128 ReductionDsl.U32))))
    (hIdx : sArg.2.1.1.1 ≤ N)
    (hHdrPk : sArg.2.1.1.2.2.1 ≤ K + 16)
    (_hPub1 : sArg.2.1.2.1.1 ≤ K + 16)
    (hPub2 : sArg.2.1.2.2.1.1 ≤ K + 32)
    (hPub4 : sArg.2.1.2.2.2.2.1 ≤ K + 32)
    (hCtB : sArg.2.2.1.1.1 ≤ K + 16)
    (hCtE : sArg.2.2.1.1.2 ≤ K)
    (hTagB : sArg.2.2.1.2.1 ≤ K + 16)
    (hAux1 : sAux.1.1 ≤ K + 16) (hAux2 : sAux.2.1 ≤ K + 16)
    (_hP1 : sP.1.1.1 ≤ 4) (_hP2 : sP.1.2.1.1 ≤ 4) (_hP3 : sP.1.2.2.1.1 ≤ 4) (_hP4 : sP.1.2.2.2.1 ≤ 4)
    (hP5 : sP.2.1.1 ≤ K + 32) (hP6 : sP.2.2.1.1 ≤ K + 32) (hP7 : sP.2.2.2.1 ≤ K + 32)
    (hM1 : sMks.1.1 ≤ K + 271000) (hM2 : sMks.2.1.1 ≤ K + 271000)
    (hM3 : sMks.2.2.1.1 ≤ K + 271000) :
    let argT : Ty (atomicSig ℓ Pt) :=
      .prod ReductionDsl.BV256
        (.prod (.prod (.prod .nat ReductionDsl.fig8HdrT) ReductionDsl.lpubT) ReductionDsl.wireSaltCtT)
    let auxT : Ty (atomicSig ℓ Pt) := .prod ReductionDsl.IdKey ReductionDsl.IdKey
    let mksT : Ty (atomicSig ℓ Pt) :=
      .prod ReductionDsl.BV256 (.prod ReductionDsl.BV256 (.prod ReductionDsl.BV128 ReductionDsl.U32))
    let ε₂ : AEnv [mksT, ReductionDsl.signalParsedT, argT, auxT] :=
      .cons sMks (.cons sP (.cons sArg (.cons sAux .nil)))
    let vMks : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [mksT, ReductionDsl.signalParsedT, argT, auxT] mksT := .var .zero
    let vP2 : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [mksT, ReductionDsl.signalParsedT, argT, auxT] ReductionDsl.signalParsedT := .var (.succ .zero)
    let vArg2 : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [mksT, ReductionDsl.signalParsedT, argT, auxT] argT := .var (.succ (.succ .zero))
    let vAux2 : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [mksT, ReductionDsl.signalParsedT, argT, auxT] auxT := .var (.succ (.succ (.succ .zero)))
    let ad2 := Expr.fst (Expr.snd vArg2)
    let i2 := Expr.fst (Expr.fst ad2)
    let hdr2 := Expr.snd (Expr.fst ad2)
    let pub2 := Expr.snd ad2
    let w2 := Expr.fst (Expr.snd (Expr.snd vArg2))
    let ids := Expr.ite (.eqN (.modK 2 (Expr.fst hdr2)) (.nat 1))
      vAux2 (.pair (Expr.snd vAux2) (Expr.fst vAux2))
    let fullWire := opPure ℓ Pt C Dh encPt encT lam .bytesAppend8
      (.pair (Expr.fst w2) (opPure ℓ Pt C Dh encPt encT lam .u64LeBytes (Expr.snd w2)))
    let macOk := opSym ℓ Pt C Dh encPt encT lam .signalMsgVerifyMac
      (.pair fullWire
        (.pair (Expr.snd (Expr.snd (Expr.snd vP2)))
          (.pair (Expr.fst ids) (.pair (Expr.snd ids) (Expr.fst (Expr.snd vMks))))))
    let srk : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [mksT, ReductionDsl.signalParsedT, argT, auxT] ReductionDsl.PK :=
      Expr.caseOpt (Expr.snd hdr2)
        (pkLitExpr ℓ Pt C Dh encPt encT lam CryptoGames.Ratchet.LibsignalInst.dummyKey)
        (opPtEncPk ℓ Pt C Dh encPt encT lam (.var .zero))
    let hdrOk :=
      Expr.and (opPure ℓ Pt C Dh encPt encT lam .u8Eq
          (.pair (Expr.fst (Expr.fst vP2))
            (opPure ℓ Pt C Dh encPt encT lam (.u8Lit CryptoGames.LibsignalSession.currentVersion) .unit)))
        (.and (opPure ℓ Pt C Dh encPt encT lam .pkEq (.pair (Expr.fst (Expr.snd (Expr.fst vP2))) srk))
          (.and (opPure ℓ Pt C Dh encPt encT lam .u32Eq
              (.pair (Expr.fst (Expr.snd (Expr.snd (Expr.fst vP2))))
                (opPure ℓ Pt C Dh encPt encT lam .u32OfNat (.sub i2 (.nat 1)))))
            (.and (opPure ℓ Pt C Dh encPt encT lam .u32Eq
                (.pair (Expr.snd (Expr.snd (Expr.snd (Expr.fst vP2)))) (Expr.fst pub2)))
              (.and (opPure ℓ Pt C Dh encPt encT lam (.bytesEq 32 32)
                  (.pair (Expr.fst (Expr.snd (Expr.snd vP2))) (Expr.fst (Expr.snd pub2))))
                (optBytesEqExpr ℓ Pt C Dh encPt encT lam
                  (Expr.snd (Expr.snd (Expr.snd vP2))) (Expr.snd (Expr.snd (Expr.snd pub2))))))))
    (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε₂
      (.ite (.and macOk hdrOk)
        (opSym ℓ Pt C Dh encPt encT lam .aes256CbcDec
          (.pair (Expr.fst vMks) (.pair (Expr.fst (Expr.snd (Expr.snd vMks))) (Expr.fst (Expr.snd vP2)))))
        .none)).2 := by
  intro argT auxT mksT ε₂ vMks vP2 vArg2 vAux2 ad2 i2 hdr2 pub2 w2 ids fullWire macOk srk hdrOk
  obtain ⟨hw, hF, hW⟩ := hB
  obtain ⟨hLW, _⟩ := hL
  have hB' : Fig8Budget w K N ℓ := ⟨hw, hF, hW⟩
  simp only [Fits] at hF
  have hPk := pkLitExpr_aExpr ℓ Pt C Dh encPt encT lam hB' ε₂ CryptoGames.Ratchet.LibsignalInst.dummyKey
  have hSrk :
      let rS := aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε₂ srk
      rS.2 ∧ rS.1.1 ≤ K + 128 := by
    intro rS
    obtain ⟨hPk1, hPk2, hPkOk⟩ := hPk
    dsimp only [rS, srk, hdr2, ad2, aExpr]
    generalize (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε₂
      (pkLitExpr ℓ Pt C Dh encPt encT lam CryptoGames.Ratchet.LibsignalInst.dummyKey)).1 = sPk
      at hPk1 hPk2 ⊢
    generalize (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε₂
      (pkLitExpr ℓ Pt C Dh encPt encT lam CryptoGames.Ratchet.LibsignalInst.dummyKey)).2 = oPk
      at hPkOk ⊢
    dsimp only [vArg2, argT, auxT, mksT, ε₂]
    dsimp_fig8
    repeat' apply And.intro
    all_goals first
      | exact True.intro
      | exact hPkOk
      | omega
  have hIds :
      let rI := aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε₂ ids
      rI.2 ∧ rI.1.1.1 ≤ K + 16 ∧ rI.1.2.1 ≤ K + 16 := by
    intro rI
    dsimp only [rI, ids, hdr2, ad2, vArg2, vAux2, argT, auxT, mksT, ε₂]
    dsimp_fig8
    repeat' apply And.intro
    all_goals first
      | exact True.intro
      | omega
  have hOptB := optBytesEqExpr_aOk ℓ Pt C Dh encPt encT lam hB' ε₂
    (Expr.snd (Expr.snd (Expr.snd vP2)))
    (Expr.snd (Expr.snd (Expr.snd pub2)))
    trivial trivial
    (by simp only [vP2, ε₂, aExpr, AEnv.get_zero, AEnv.get_succ]; omega)
    (by simp only [pub2, ad2, vArg2, ε₂, aExpr, AEnv.get_zero, AEnv.get_succ]; omega)
  have hBitsIdx : ReductionDsl.bits sArg.2.1.1.1 ≤ K :=
    le_trans (bits_mono_le (le_trans hIdx (Nat.le_succ N))) hNb
  obtain ⟨hSrkOk, hSrk1⟩ := hSrk
  obtain ⟨hIdsOk, hIds1, hIds2⟩ := hIds
  dsimp only [hdrOk, aExpr]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, hOptB⟩, ?_, trivial⟩
  · dsimp only [macOk, fullWire, w2, opSym, opPure, aExpr]
    generalize (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε₂ ids).1 = sIds at hIds1 hIds2 ⊢
    generalize (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε₂ ids).2 = oIds at hIdsOk ⊢
    dsimp (config := { failIfUnchanged := false }) only [vMks, vP2, vArg2, argT, auxT, mksT, ε₂]
    dsimp_fig8
    repeat' apply And.intro
    all_goals first
      | exact True.intro
      | exact hIdsOk
      | omega
      | (refine lt_of_le_of_lt ?_ hW; refine Nat.mul_le_mul_left (16 * w) ?_; omega)
      | (refine lt_of_le_of_lt ?_ hLW; refine Nat.mul_le_mul_left (16 * w) ?_; omega)
  · dsimp (config := { failIfUnchanged := false }) only [vP2, argT, auxT, mksT, ε₂]
    dsimp_fig8
    repeat' apply And.intro
    all_goals first
      | exact True.intro
      | omega
  · dsimp only [opPure, aExpr]
    generalize (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε₂ srk).1 = sSrk at hSrk1 ⊢
    generalize (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε₂ srk).2 = oSrk at hSrkOk ⊢
    dsimp (config := { failIfUnchanged := false }) only [vP2, argT, auxT, mksT, ε₂]
    dsimp_fig8
    repeat' apply And.intro
    all_goals first
      | exact True.intro
      | exact hSrkOk
      | omega
  · dsimp (config := { failIfUnchanged := false }) only [i2, ad2, vP2, vArg2, argT, auxT, mksT, ε₂, Shp]
    dsimp_fig8
    repeat' apply And.intro
    all_goals first
      | exact True.intro
      | (dsimp (config := { failIfUnchanged := false }) only [Shp]; omega)
      | (refine lt_of_le_of_lt ?_ hW; refine Nat.mul_le_mul_left (16 * w) ?_;
         dsimp (config := { failIfUnchanged := false }) only [Shp]; omega)
  · dsimp (config := { failIfUnchanged := false }) only [pub2, ad2, vP2, vArg2, argT, auxT, mksT, ε₂]
    dsimp_fig8
    repeat' apply And.intro
    all_goals first
      | exact True.intro
      | omega
  · dsimp (config := { failIfUnchanged := false }) only [pub2, ad2, vP2, vArg2, argT, auxT, mksT, ε₂]
    dsimp_fig8
    repeat' apply And.intro
    all_goals first
      | exact True.intro
      | omega
      | (refine lt_of_le_of_lt ?_ hW; refine Nat.mul_le_mul_left (16 * w) ?_; omega)
  · dsimp (config := { failIfUnchanged := false }) only [vMks, vP2, argT, auxT, mksT, ε₂]
    dsimp_fig8
    repeat' apply And.intro
    all_goals first
      | exact True.intro
      | omega
      | (refine lt_of_le_of_lt ?_ hW; refine Nat.mul_le_mul_left (16 * w) ?_; omega)
      | (refine lt_of_le_of_lt ?_ hLW; refine Nat.mul_le_mul_left (16 * w) ?_; omega)

private theorem aeadDecExpr_aOk
    (hB : Fig8Budget w K N ℓ) (hL : Fig8LoopBudget w K ℓ)
    (hNb : ReductionDsl.bits (N + 1) ≤ K)
    (sArg : Shp (.prod (ReductionDsl.BV256 (ℓ := ℓ) (Pt := Pt))
      (.prod (.prod (.prod .nat ReductionDsl.fig8HdrT) ReductionDsl.lpubT)
        ReductionDsl.wireSaltCtT)))
    (sAux : Shp (.prod (ReductionDsl.IdKey (ℓ := ℓ) (Pt := Pt)) ReductionDsl.IdKey))
    (hSeed : sArg.1.1 ≤ K + 270000)
    (hIdx : sArg.2.1.1.1 ≤ N)
    (hHdrPk : sArg.2.1.1.2.2.1 ≤ K + 16)
    (hPub1 : sArg.2.1.2.1.1 ≤ K + 16)
    (hPub2 : sArg.2.1.2.2.1.1 ≤ K + 32)
    (hPub3 : sArg.2.1.2.2.2.1.1 ≤ K + 32)
    (hPub4 : sArg.2.1.2.2.2.2.1 ≤ K + 32)
    (hCtB : sArg.2.2.1.1.1 ≤ K + 16)
    (hCtE : sArg.2.2.1.1.2 ≤ K)
    (hTagB : sArg.2.2.1.2.1 ≤ K + 16)
    (_hSaltB : sArg.2.2.2.1 ≤ K + 16)
    (hAux1 : sAux.1.1 ≤ K + 16) (hAux2 : sAux.2.1 ≤ K + 16) :
    (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) (.cons sArg (.cons sAux .nil))
      (aeadDecExpr ℓ Pt C Dh encPt encT lam)).2 := by
  let _ := hPub3
  obtain ⟨hw, hF, hW⟩ := hB
  obtain ⟨hLW, hLF⟩ := hL
  have hB' : Fig8Budget w K N ℓ := ⟨hw, hF, hW⟩
  have hL' : Fig8LoopBudget w K ℓ := ⟨hLW, hLF⟩
  simp only [Fits] at hF
  let argT : Ty (atomicSig ℓ Pt) :=
    .prod ReductionDsl.BV256
      (.prod (.prod (.prod .nat ReductionDsl.fig8HdrT) ReductionDsl.lpubT) ReductionDsl.wireSaltCtT)
  let auxT : Ty (atomicSig ℓ Pt) := .prod ReductionDsl.IdKey ReductionDsl.IdKey
  let ε₀ : AEnv [argT, auxT] := .cons sArg (.cons sAux .nil)
  dsimp only [aeadDecExpr]
  refine ⟨?_, ?_, trivial⟩
  · dsimp_fig8
    refine ⟨⟨trivial, trivial⟩, trivial, ?_⟩
    refine lt_of_le_of_lt ?_ hW; refine Nat.mul_le_mul_left (16 * w) ?_; omega
  · have hParse :
        let rP := aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε₀
          (opPure ℓ Pt C Dh encPt encT lam .signalMsgParse
            (opPure ℓ Pt C Dh encPt encT lam .bytesAppend8
              (.pair (.fst (.fst (.snd (.snd (.var .zero)))))
                (opPure ℓ Pt C Dh encPt encT lam (.bytesLit 8 (List.replicate 8 0#8)) .unit))))
        rP.2 ∧ rP.1.1.1.1 ≤ 4 ∧ rP.1.1.2.1.1 ≤ 4 ∧ rP.1.1.2.2.1.1 ≤ 4 ∧ rP.1.1.2.2.2.1 ≤ 4 ∧
          rP.1.2.1.1 ≤ K + 32 ∧ rP.1.2.2.1.1 ≤ K + 32 ∧ rP.1.2.2.2.1 ≤ K + 32 := by
      intro rP
      dsimp only [rP, argT, auxT, ε₀]
      have hrep : (List.replicate 8 (0#8)).length = 8 := rfl
      dsimp_fig8
      simp only [hrep]
      repeat' apply And.intro
      all_goals first
        | exact True.intro
        | omega
        | (refine lt_of_le_of_lt ?_ hW; refine Nat.mul_le_mul_left (16 * w) ?_; omega)
    obtain ⟨hPOk, hP1, hP2, hP3, hP4, hP5, hP6, hP7⟩ := hParse
    refine ⟨hPOk, trivial, ?_⟩
    generalize (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε₀ _).1 = sP
      at hP1 hP2 hP3 hP4 hP5 hP6 hP7 ⊢
    let ε₁ : AEnv [ReductionDsl.signalParsedT, argT, auxT] :=
      .cons (t := ReductionDsl.signalParsedT) sP ε₀
    have hMks :
        let rM := aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε₁
          (opSym ℓ Pt C Dh encPt encT lam .deriveMsgKeys
            (.pair (.fst (.var (.succ .zero)))
              (.pair (opPure ℓ Pt C Dh encPt encT lam (.u32Lit 0#32) .unit)
                (.some (.fst (.snd (.snd (.snd (.fst (.snd (.var (.succ .zero))))))))))))
        rM.2 ∧ rM.1.1.1 ≤ K + 271000 ∧ rM.1.2.1.1 ≤ K + 271000 ∧
          rM.1.2.2.1.1 ≤ K + 271000 ∧ rM.1.2.2.2.1 ≤ K + 271000 := by
      intro rM
      dsimp only [rM, argT, auxT, ε₁, ε₀]
      dsimp_fig8
      repeat' apply And.intro
      all_goals first
        | exact True.intro
        | omega
    obtain ⟨hMOk, hM1, hM2, hM3, _⟩ := hMks
    refine aExpr_letE_ok hMOk ?_
    generalize (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε₁ _).1 = sMks at hM1 hM2 hM3 ⊢
    exact aeadDecTail_aOk ℓ Pt C Dh encPt encT lam hB' hL' hNb sArg sAux sP sMks
      hIdx hHdrPk hPub1 hPub2 hPub4 hCtB hCtE hTagB hAux1 hAux2
      hP1 hP2 hP3 hP4 hP5 hP6 hP7 hM1 hM2 hM3

private theorem fsRecvSkipFold_aOk (B0 : ℕ) (hB : Fig8Budget w K N ℓ)
    (hL : Fig8LoopBudget w K ℓ) (hB0 : B0 ≤ N)
    (sPub : Shp (ReductionDsl.lpubT (ℓ := ℓ) (Pt := Pt))) :
    let inT : Ty (atomicSig ℓ Pt) :=
      .prod ReductionDsl.fsRecvStT (.prod ReductionDsl.fig8HdrT ReductionDsl.lctT)
    let auxT : Ty (atomicSig ℓ Pt) := .prod ReductionDsl.IdKey ReductionDsl.IdKey
    let Γ₁ : List (Ty (atomicSig ℓ Pt)) := [ReductionDsl.lpubT, inT, auxT]
    let ε₀ := fig8Env (ℓ := ℓ) (Pt := Pt) K N inT auxT
    let ε₁ : AEnv Γ₁ := .cons (t := ReductionDsl.lpubT) sPub ε₀
    let vIn1 : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ₁ inT := .var (.succ .zero)
    let rs1 := Expr.fst vIn1
    let ck1 := Expr.fst rs1
    let last1 := Expr.fst (Expr.snd rs1)
    let sk1 := Expr.snd (Expr.snd rs1)
    let idx1 := Expr.fst (Expr.snd (Expr.snd vIn1))
    let nSkip1 := Expr.sub (Expr.sub idx1 last1) (.nat 1)
    let skipStep : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
        (.unit :: ReductionDsl.fsRecvStT :: Γ₁) ReductionDsl.fsRecvStT :=
      .letE (chainGenExpr ℓ Pt C Dh encPt encT lam (.fst (.var (.succ .zero))))
        (let st' := Expr.var (.succ (.succ .zero))
         let pNext := Expr.add (.fst (.snd st')) (.nat 1)
         .pair (.fst (.var .zero))
           (.pair pNext (.cons (.pair pNext (.snd (.var .zero))) (.snd (.snd st')))))
    let skipFold1 : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ₁ ReductionDsl.fsRecvStT :=
      .foldrB CryptoGames.LibsignalSession.maxForwardJumps
        (.take nSkip1 (unitsPowExpr ℓ Pt C Dh encPt encT lam 15))
        (.pair ck1 (.pair last1 (.take (.nat B0) sk1)))
        skipStep
    let rSk := aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε₁ skipFold1
    rSk.2 ∧ rSk.1.1.1 ≤ K + 260000 := by
  intro inT auxT Γ₁ ε₀ ε₁ vIn1 rs1 ck1 last1 sk1 idx1 nSkip1 skipStep skipFold1 rSk
  obtain ⟨_hw, hF, _hW⟩ := hB
  obtain ⟨hLW, _hLF⟩ := hL
  have hPow := unitsPowExpr_aExpr ℓ Pt C Dh encPt encT lam (w := w) 15 ε₁
    (by simp only [Fits] at hF ⊢; omega)
  have hSkipStep : ∀ (u : Shp .unit) (st : Shp (ReductionDsl.fsRecvStT (ℓ := ℓ) (Pt := Pt))),
      aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) (.cons u (.cons st ε₁)) skipStep =
        (let b := max st.1.1 1 + 10
         ((b, 768), (st.2.1 + 1, (st.2.2.1 + 1,
           (max (st.2.1 + 1) st.2.2.2.1, (max b st.2.2.2.2.1, max 768 st.2.2.2.2.2))))),
         (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) (.cons u (.cons st ε₁))
           (chainGenExpr ℓ Pt C Dh encPt encT lam (.fst (.var (.succ .zero))))).2 ∧
           True ∧
           (True ∧ Fits w 1 ∧ Fits w (st.2.1 + 1)) ∧
           ((True ∧ Fits w 1 ∧ Fits w (st.2.1 + 1)) ∧ True) ∧ True ∧ Fits w (st.2.2.1 + 1)) := by
    intro u st
    dsimp only [skipStep, aExpr]
    have hCg := chainGenExpr_aExpr ℓ Pt C Dh encPt encT lam (w := w)
      (.cons u (.cons st ε₁)) (.fst (.var (.succ .zero)))
    rw [hCg.1]
    dsimp only [aExpr, Shp.max]
    simp only [AEnv.get_zero, AEnv.get_succ]
  dsimp only [rSk, skipFold1, aExpr]
  rw [hPow.1]
  have hBSimp : (fun s => aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam)
        (.cons (t := .unit) () (.cons s ε₁)) skipStep) =
      (fun st : Shp (ReductionDsl.fsRecvStT (ℓ := ℓ) (Pt := Pt)) =>
        (let b := max st.1.1 1 + 10
         ((b, 768), (st.2.1 + 1, (st.2.2.1 + 1,
           (max (st.2.1 + 1) st.2.2.2.1, (max b st.2.2.2.2.1, max 768 st.2.2.2.2.2))))),
         (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) (.cons (t := .unit) () (.cons st ε₁))
           (chainGenExpr ℓ Pt C Dh encPt encT lam (.fst (.var (.succ .zero))))).2 ∧
           True ∧
           (True ∧ Fits w 1 ∧ Fits w (st.2.1 + 1)) ∧
           ((True ∧ Fits w 1 ∧ Fits w (st.2.1 + 1)) ∧ True) ∧ True ∧ Fits w (st.2.2.1 + 1))) := by
    funext st; exact hSkipStep () st
  rw [hBSimp]
  dsimp only [ck1, last1, sk1, rs1, idx1, nSkip1, vIn1, inT, auxT, ε₁, ε₀, fig8Env, ofCapAndNat,
    aExpr,
    Computational.Proofs.WordRAM.Compile.NatRange.loopShp,
    Computational.Proofs.WordRAM.Compile.NatRange.loopOk,
    Shp.max, Shp.sub, Shp.addMul, Shp.Le, Shp.zero,
    CryptoGames.LibsignalSession.maxForwardJumps]
  simp only [AEnv.get_zero, AEnv.get_succ]
  have hm1 : max (K + 2) 1 = K + 2 := by omega
  have hm2 : max (K + 2) (K + 2 + 10) = K + 12 := by omega
  have hm3 : max (K + 12) 1 = K + 12 := by omega
  have hm4 : max (N + 1) N = N + 1 := by omega
  have hm5 : max N (N + 1) = N + 1 := by omega
  have hm6 : max (K + 2 + 10) (K + 2) = K + 12 := by omega
  have hm7 : max (min B0 K) (min B0 K + 1) = min B0 K + 1 := by omega
  have hm8 : max (N + 1 + 1) (N + 1) = N + 2 := by omega
  have hm9 : max (K + 12 + 10) (K + 12) = K + 22 := by omega
  have hm10 : max 768 (max 768 K) = max 768 K := by omega
  have hm11 : max K (max 768 K) = max 768 K := by omega
  have hm12 : max K 768 = max 768 K := Nat.max_comm K 768
  simp only [hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11, hm12]
  have hs1 : K + 12 + 10 - (K + 12) = 10 := by omega
  have hs2 : 768 - max 768 K = 0 := by omega
  have hs3 : N + 1 + 1 - (N + 1) = 1 := by omega
  have hs4 : min B0 K + 1 + 1 - (min B0 K + 1) = 1 := by omega
  have hs5 : N + 2 - (N + 1) = 1 := by omega
  have hs6 : K + 22 - (K + 12) = 10 := by omega
  have hs7 : max 768 K - max 768 K = 0 := by omega
  simp only [hs1, hs2, hs3, hs4, hs5, hs6, hs7, Nat.mul_zero, Nat.add_zero, Nat.mul_one]
  have hmin25 : min 25000 (min N (2 ^ 15)) ≤ 25000 := Nat.min_le_left _ _
  simp only [Fits] at hF ⊢
  refine ⟨⟨by omega, ⟨⟨⟨trivial, trivial⟩, by omega⟩, hPow.2⟩, ?_,
    Or.inr ⟨trivial, fun j hj => ?_⟩⟩, by omega⟩
  · repeat' apply And.intro
    all_goals first | exact True.intro | omega
  · have hj25 : j < 25000 := lt_of_lt_of_le hj hmin25
    have hminBK : min B0 K ≤ N := le_trans (Nat.min_le_left B0 K) hB0
    let stJ : Shp (ReductionDsl.fsRecvStT (ℓ := ℓ) (Pt := Pt)) :=
      ((K + 12 + j * 10, max 768 K),
        (N + 1 + j, (min B0 K + 1 + j, (N + 1 + j, (K + 12 + j * 10, max 768 K)))))
    have hCgJ : (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam)
        (.cons (t := .unit) () (.cons (t := ReductionDsl.fsRecvStT) stJ ε₁))
        (chainGenExpr ℓ Pt C Dh encPt encT lam (.fst (.var (.succ .zero))))).2 := by
      refine (chainGenExpr_aExpr ℓ Pt C Dh encPt encT lam (w := w)
        (.cons (t := .unit) () (.cons (t := ReductionDsl.fsRecvStT) stJ ε₁))
        (.fst (.var (.succ .zero)))).2 trivial (by simp only [Fits]; omega) ?_
      simp only [stJ, aExpr, AEnv.get_zero, AEnv.get_succ, Fits]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hLW
    refine ⟨⟨hCgJ, ?_⟩, ?_⟩
    all_goals repeat' apply And.intro
    all_goals first | exact True.intro | omega

private theorem fsRecvInner_aOk (B0 : ℕ) (hB : Fig8Budget w K N ℓ)
    (hL : Fig8LoopBudget w K ℓ) (hB0 : B0 ≤ N)
    (sPub : Shp (ReductionDsl.lpubT (ℓ := ℓ) (Pt := Pt))) :
    let inT : Ty (atomicSig ℓ Pt) :=
      .prod ReductionDsl.fsRecvStT (.prod ReductionDsl.fig8HdrT ReductionDsl.lctT)
    let auxT : Ty (atomicSig ℓ Pt) := .prod ReductionDsl.IdKey ReductionDsl.IdKey
    let Γ₁ : List (Ty (atomicSig ℓ Pt)) := [ReductionDsl.lpubT, inT, auxT]
    let ε₀ := fig8Env (ℓ := ℓ) (Pt := Pt) K N inT auxT
    let ε₁ : AEnv Γ₁ := .cons (t := ReductionDsl.lpubT) sPub ε₀
    let vIn1 : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ₁ inT := .var (.succ .zero)
    let rs1 := Expr.fst vIn1
    let ck1 := Expr.fst rs1
    let last1 := Expr.fst (Expr.snd rs1)
    let sk1 := Expr.snd (Expr.snd rs1)
    let idx1 := Expr.fst (Expr.snd (Expr.snd vIn1))
    let found : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ₁
        (.opt (.prod .nat ReductionDsl.BV256)) :=
      .findB B0 sk1 (.eqN (.fst (.var .zero)) (.fst (.snd (.snd (.var (.succ (.succ .zero)))))))
    let filtSk : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (.prod .nat ReductionDsl.BV256 :: Γ₁)
        (.list (.prod .nat ReductionDsl.BV256)) :=
      .foldrB B0 (.snd (.snd (.fst (.var (.succ (.succ .zero)))))) .nil
        (.ite (.eqN (.fst (.var .zero))
            (.fst (.snd (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))))
          (.var (.succ .zero))
          (.cons (.var .zero) (.var (.succ .zero))))
    let someFound : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
        (.prod .nat ReductionDsl.BV256 :: Γ₁)
        (.opt (.prod ReductionDsl.BV256 ReductionDsl.fsRecvStT)) :=
      .some (.pair (.snd (.var .zero))
        (.pair (.fst (.fst (.var (.succ (.succ .zero)))))
          (.pair (.fst (.snd (.fst (.var (.succ (.succ .zero)))))) filtSk)))
    let nSkip1 := Expr.sub (Expr.sub idx1 last1) (.nat 1)
    let cond1 := Expr.and (.lt last1 idx1)
      (.not (.lt (.nat CryptoGames.LibsignalSession.maxForwardJumps) nSkip1))
    let skipStep : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
        (.unit :: ReductionDsl.fsRecvStT :: Γ₁) ReductionDsl.fsRecvStT :=
      .letE (chainGenExpr ℓ Pt C Dh encPt encT lam (.fst (.var (.succ .zero))))
        (let st' := Expr.var (.succ (.succ .zero))
         let pNext := Expr.add (.fst (.snd st')) (.nat 1)
         .pair (.fst (.var .zero))
           (.pair pNext (.cons (.pair pNext (.snd (.var .zero))) (.snd (.snd st')))))
    let skipFold1 : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ₁ ReductionDsl.fsRecvStT :=
      .foldrB CryptoGames.LibsignalSession.maxForwardJumps
        (.take nSkip1 (unitsPowExpr ℓ Pt C Dh encPt encT lam 15))
        (.pair ck1 (.pair last1 (.take (.nat B0) sk1)))
        skipStep
    let noneFound : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ₁
        (.opt (.prod ReductionDsl.BV256 ReductionDsl.fsRecvStT)) :=
      .ite cond1
        (.letE skipFold1
          (.letE (chainGenExpr ℓ Pt C Dh encPt encT lam (.fst (.var .zero)))
            (.some (.pair (.snd (.var .zero))
              (.pair (.fst (.var .zero))
                (.pair (.fst (.snd (.snd (.var (.succ (.succ (.succ .zero)))))))
                  (.snd (.snd (.var (.succ .zero))))))))))
        .none
    let rOpt := aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε₁
      (.caseOpt found noneFound someFound)
    rOpt.2 ∧ rOpt.1.1.1 ≤ K + 270000 := by
  intro inT auxT Γ₁ ε₀ ε₁ vIn1 rs1 ck1 last1 sk1 idx1 found filtSk someFound nSkip1 cond1
    skipStep skipFold1 noneFound rOpt
  have hSkipFold := fsRecvSkipFold_aOk ℓ Pt C Dh encPt encT lam B0 hB hL hB0 sPub
  obtain ⟨_hw, hF, _hW⟩ := hB
  obtain ⟨hLW, _hLF⟩ := hL
  have hFoundOk : (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε₁ found).2 ∧
      (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε₁ found).1 = (N, (K + 2, K)) := by
    dsimp only [found, sk1, rs1, vIn1, inT, auxT, ε₁, ε₀, fig8Env, ofCapAndNat, aExpr]
    simp only [AEnv.get_zero, AEnv.get_succ, Fits] at hF ⊢
    exact ⟨⟨by omega, trivial, trivial, trivial⟩, trivial⟩
  have hSomeOk :
      let rS := aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam)
        (.cons (N, (K + 2, K)) ε₁) someFound
      rS.2 ∧ rS.1.1.1 ≤ K + 2 := by
    intro rS
    dsimp only [rS, someFound, filtSk, inT, auxT, ε₁, ε₀, fig8Env, ofCapAndNat, aExpr,
      Computational.Proofs.WordRAM.Compile.NatRange.loopShp,
      Computational.Proofs.WordRAM.Compile.NatRange.loopOk,
      Shp.max, Shp.sub, Shp.addMul, Shp.Le, Shp.zero]
    have hstep1 : max 1 (1 + 1) - 1 = 1 := rfl
    simp only [AEnv.get_zero, AEnv.get_succ, Nat.max_zero, Nat.zero_max, Nat.max_self,
      Nat.zero_add, hstep1, Nat.sub_self, Nat.mul_zero, Nat.add_zero, Nat.mul_one, Fits] at hF ⊢
    refine ⟨⟨trivial, trivial, trivial, ?_, trivial, trivial, Or.inr ⟨trivial, fun j hj => ?_⟩⟩,
      by omega⟩
    · omega
    · have hjB : j < B0 := lt_of_lt_of_le hj (Nat.min_le_left B0 K)
      repeat' apply And.intro
      all_goals first | exact True.intro | omega
  obtain ⟨hSkOk, hSkB⟩ := hSkipFold
  obtain ⟨hSmOk, hSmB⟩ := hSomeOk
  dsimp only [rOpt, aExpr]
  rw [hFoundOk.2]
  refine ⟨⟨hFoundOk.1, ?_, hSmOk⟩, ?_⟩
  · dsimp only [noneFound, cond1, last1, idx1, nSkip1, rs1, vIn1, inT, auxT, ε₁, ε₀,
      fig8Env, ofCapAndNat, aExpr]
    have hSkBody : (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam)
        (.cons (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε₁ skipFold1).1 ε₁)
        (.letE (chainGenExpr ℓ Pt C Dh encPt encT lam (.fst (.var .zero)))
          (.some (.pair (.snd (.var .zero))
            (.pair (.fst (.var .zero))
              (.pair (.fst (.snd (.snd (.var (.succ (.succ (.succ .zero)))))))
                (.snd (.snd (.var (.succ .zero)))))))))).2 := by
      generalize (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε₁ skipFold1).1 = sSk at hSkB ⊢
      refine aExpr_letE_ok ?_ (by dsimp only [aExpr]; exact ⟨trivial, trivial, trivial, trivial⟩)
      refine (chainGenExpr_aExpr ℓ Pt C Dh encPt encT lam (w := w)
        (.cons sSk ε₁) (.fst (.var .zero))).2 trivial (by simp only [Fits] at hF ⊢; omega) ?_
      simp only [aExpr, AEnv.get_zero, Fits]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hLW
    simp only [AEnv.get_zero, AEnv.get_succ, Fits,
      CryptoGames.LibsignalSession.maxForwardJumps] at hF ⊢
    exact ⟨⟨⟨trivial, trivial⟩, by omega, ⟨trivial, trivial⟩, by omega⟩, ⟨hSkOk, hSkBody⟩, trivial⟩
  · dsimp only [noneFound, aExpr]
    generalize (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε₁ skipFold1).1 = sSk at hSkB ⊢
    have hCg2 := (chainGenExpr_aExpr ℓ Pt C Dh encPt encT lam (w := w)
      (.cons sSk ε₁) (.fst (.var .zero))).1
    rw [hCg2]
    dsimp only [aExpr, Shp.max, Shp.zero]
    simp only [AEnv.get_zero]
    omega

set_option linter.unusedTactic false in
theorem fsRecvExpr_aOk (B0 B : ℕ) (hB : Fig8Budget w K N ℓ) (hL : Fig8LoopBudget w K ℓ)
    (hNb : ReductionDsl.bits (N + 1) ≤ K) (hB0 : B0 ≤ N) (hBN : B ≤ N) :
    (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) (fig8Env K N _ _)
      (fsRecvExpr ℓ Pt C Dh encPt encT lam B0 B)).2 := by
  let _ := hBN
  obtain ⟨hw, hF, hW⟩ := hB
  obtain ⟨hLW, hLF⟩ := hL
  have hB' : Fig8Budget w K N ℓ := ⟨hw, hF, hW⟩
  have hL' : Fig8LoopBudget w K ℓ := ⟨hLW, hLF⟩
  let ε₀ := fig8Env (ℓ := ℓ) (Pt := Pt) K N
    (.prod ReductionDsl.fsRecvStT (.prod ReductionDsl.fig8HdrT ReductionDsl.lctT))
    (.prod ReductionDsl.IdKey ReductionDsl.IdKey)
  change (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε₀
    (fsRecvExpr ℓ Pt C Dh encPt encT lam B0 B)).2
  dsimp only [fsRecvExpr]
  have hLpub := lPubOfExpr_aExpr ℓ Pt C Dh encPt encT lam hB' ε₀
    (.snd (.snd (.snd (.var .zero)))) trivial
    (by simp only [ε₀, fig8Env, ofCapAndNat, aExpr, AEnv.get_zero]; omega)
    (by simp only [ε₀, fig8Env, ofCapAndNat, aExpr, AEnv.get_zero]; omega)
    (by simp only [ε₀, fig8Env, ofCapAndNat, aExpr, AEnv.get_zero]; omega)
    (by simp only [ε₀, fig8Env, ofCapAndNat, aExpr, AEnv.get_zero]; omega)
  obtain ⟨hLpOk, hLp1, _, hLp3, _, hLp5, _, hLp7, _⟩ := hLpub
  refine aExpr_caseOpt_ok hLpOk trivial ?_
  generalize (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε₀
    (lPubOfExpr ℓ Pt C Dh encPt encT lam (.snd (.snd (.snd (.var .zero)))))).1 = sPub
    at hLp1 hLp3 hLp5 hLp7 ⊢
  let _ := hLp1; let _ := hLp3; let _ := hLp5; let _ := hLp7
  let ε₁ : AEnv [ReductionDsl.lpubT, _, _] := .cons (t := ReductionDsl.lpubT) sPub ε₀
  obtain ⟨hInOk, hInB⟩ := fsRecvInner_aOk ℓ Pt C Dh encPt encT lam B0 hB' hL' hB0 sPub
  refine aExpr_caseOpt_ok hInOk trivial ?_
  generalize (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) ε₁ _).1 = sMkRs at hInB ⊢
  change (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam)
    (.cons (t := .prod ReductionDsl.BV256 ReductionDsl.fsRecvStT) sMkRs ε₁) _).2
  dsimp only [aExpr]
  rw [aExpr_appAux]
  dsimp only [ε₁, ε₀, fig8Env, ofCapAndNat, ofB, Caps, sessCap, lenCap, aExpr,
    ReductionDsl.fsRecvStT, ReductionDsl.fig8HdrT, ReductionDsl.lpubT, ReductionDsl.lctT,
    ReductionDsl.wireSaltCtT, ReductionDsl.IdKey, ReductionDsl.BV256, ReductionDsl.BV128,
    ReductionDsl.PK, ReductionDsl.PtT, ReductionDsl.B, ReductionDsl.U32, ReductionDsl.U64,
    ReductionDsl.U8]
  simp (config := { decide := false }) only [AEnv.get_zero, AEnv.get_succ, PNat.val_ofNat,
    Fits] at hF ⊢
  refine ⟨⟨?_, aeadDecExpr_aOk ℓ Pt C Dh encPt encT lam hB' hL' hNb _ _
    (by dsimp (config := { failIfUnchanged := false }) only [Shp]; omega)
    (by dsimp (config := { failIfUnchanged := false }) only [Shp]; omega)
    (by dsimp (config := { failIfUnchanged := false }) only [Shp]; omega)
    (by dsimp (config := { failIfUnchanged := false }) only [Shp]; omega)
    (by dsimp (config := { failIfUnchanged := false }) only [Shp]; omega)
    (by dsimp (config := { failIfUnchanged := false }) only [Shp]; omega)
    (by dsimp (config := { failIfUnchanged := false }) only [Shp]; omega)
    (by dsimp (config := { failIfUnchanged := false }) only [Shp]; omega)
    (by dsimp (config := { failIfUnchanged := false }) only [Shp]; omega)
    (by dsimp (config := { failIfUnchanged := false }) only [Shp]; omega)
    (by dsimp (config := { failIfUnchanged := false }) only [Shp]; omega)
    (by dsimp (config := { failIfUnchanged := false }) only [Shp]; omega)
    (by dsimp (config := { failIfUnchanged := false }) only [Shp]; omega)⟩, ?_⟩
  all_goals repeat' apply And.intro
  all_goals first | exact True.intro | (dsimp (config := { failIfUnchanged := false }) only [Shp]; omega)

open _root_.CryptoGames (Party)
open _root_.CryptoGames.CKA (CKAOp)
open _root_.CryptoGames.SM (SMOp)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8C)
open _root_.CryptoGames.LibsignalSession (IdentityKey)
open Computational.Proofs.SessionCostedFig8.Bundles (smOpMacro ckaOpMacro)


/-- **Family op cert for `ckaOpMacro`** on every `CKAOp` except the two FS-AEAD message ops
(`fsSend`, `fsReceive B`), whose walker goals are left to caller-specific certificates. -/
theorem ckaOpMacro_aOk [SampleableType Pt] (idOf : Party → IdentityKey) (B0 : ℕ)
    (hB : Fig8Budget w K N ℓ) (o : CKAOp) (hS : o ≠ .fsSend) (hR : ∀ B, o ≠ .fsReceive B) :
    (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) (fig8Env K N _ _)
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 o)).2 := by
  cases o with
  | ckaInitA => exact ckaInitAExpr_aOk ℓ Pt C Dh encPt encT lam hB
  | ckaInitB => exact ckaInitBExpr_aOk ℓ Pt C Dh encPt encT lam hB
  | ckaSend => exact ckaSendExpr_aOk ℓ Pt C Dh encPt encT lam hB
  | ckaReceive => exact ckaRecvExpr_aOk ℓ Pt C Dh encPt encT lam hB
  | prngInit => exact prngInitExpr_aOk ℓ Pt C Dh encPt encT lam hB
  | prngUp => exact prngUpExpr_aOk ℓ Pt C Dh encPt encT lam hB
  | fsInitSender => exact fsInitSendExpr_aOk ℓ Pt C Dh encPt encT lam hB
  | fsInitReceiver => exact fsInitRecvExpr_aOk ℓ Pt C Dh encPt encT lam hB
  | fsSend => exact absurd rfl hS
  | fsReceive B => exact absurd rfl (hR B)
  | eqT => exact eqPtExpr_aOk ℓ Pt C Dh encPt encT lam hB
  | eqI => exact eqPtExpr_aOk ℓ Pt C Dh encPt encT lam hB
  | eqM => exact eqMExpr_aOk ℓ Pt C Dh encPt encT lam hB
  | eqE => exact eqEExpr_aOk ℓ Pt C Dh encPt encT lam hB
  | lamI => exact lamIExpr_aOk ℓ Pt C Dh encPt encT lam hB
  | defaultE => exact defaultEExpr_aOk ℓ Pt C Dh encPt encT lam hB

/-- **Family op cert for `ckaOpMacro`** on every `CKAOp`, including the FS-AEAD message ops,
under the extra loop budget `Fig8LoopBudget` and the bounds `bits (N+1) ≤ K`, `B0 ≤ N`,
`B ≤ N` (for `fsReceive B`). -/
theorem ckaOpMacro_aOk_all [SampleableType Pt] (idOf : Party → IdentityKey) (B0 : ℕ)
    (hB : Fig8Budget w K N ℓ) (hL : Fig8LoopBudget w K ℓ) (hNb : ReductionDsl.bits (N + 1) ≤ K)
    (hB0 : B0 ≤ N) (o : CKAOp) (hBN : ∀ B, o = .fsReceive B → B ≤ N) :
    (aExpr w (fig8OpHooks ℓ Pt C Dh encPt encT lam) (fig8Env K N _ _)
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 o)).2 := by
  cases o with
  | fsSend => exact fsSendExpr_aOk ℓ Pt C Dh encPt encT lam hB hNb
  | fsReceive B => exact fsRecvExpr_aOk ℓ Pt C Dh encPt encT lam B0 B hB hL hNb hB0 (hBN B rfl)
  | _ => exact ckaOpMacro_aOk ℓ Pt C Dh encPt encT lam idOf B0 hB _ (by simp) (by simp)

open Computational.Proofs.ReductionDsl.MacroLift (toVal)
open Computational.Proofs.SessionCostedFig8.Bundles (fig8SmOpsShallow fSortSM toDenSM)
open _root_.ReductionDsl (IdKey)


/-- Per-ciphertext invariant: the lifted `Fig8C` value satisfies the `ofCapAndNat K N` shape. -/
@[expose] def smCtOK [BitCodec Pt] (K N : ℕ) (c : Fig8C Pt) : Prop :=
  Sat (aEnc ℓ Pt) (fSortSM ℓ Pt .ct) (ofCapAndNat K N _) (toDenSM ℓ Pt .ct c)


end PerOp

end Computational.Proofs.WordRAM.Session.Fig8OpCerts
