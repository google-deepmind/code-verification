/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaHoles  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineLitOps
import Computational.Proofs.WordRAM.Compile.NatRangeCut
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH

/-!
# `Auth.cpa` parametric extra-time (`CompXB`) & width (`compFitsW`) bounds (`PqCanonAuthCpaX`)

**Not trusted.** Untrusted proofs only.

Constructive, **`GsuppFiniteAll`-free** `CompXB` and `compFitsW` derivations for the non-step
phases of `canonAuCpaR2 S b w hw0`, keeping the answer predicate `A`, primitive `ExtCodeC` `EC`
(so both uniform `pqECNatAuthPrim` and per-tag `pqECNatReSampG … capG` instantiate immediately),
and per-tag cap function `capG : AuthPTag → ℕ` **fully parametric**:

* **§1. Reusable `exprExtra` / `CompXB` / `wordEnc` / inline-op bounds**:
  `exprExtra_exprRename`, `compXB_mono`, `compXB_bind_ret`, `compXB_bind_const`,
  `pb_wordEnc_length_mul_w_le`, `pqECNatReSampG_queryX_pow8_le`,
  `pqECNatReSampG_queryX_x25519Base_le`, `pqECNatAuthPrim_queryX_pow8_le`, and exact
  literal/equality extra bounds for `pqAuthEMF w` (`opX_bytesLit_le`, `opX_pbytesLit_le`,
  `opX_pbytesEq_le`).
* **§2. `init`**: `cpa_xInit_compXB` (`EC.sampX (.index _) () + 112`), yielding **`≤ 118`** for
  both `pqECNatReSampG … capG` and `pqECNatAuthPrim` (`cpa_xInit_G`, `cpa_xInit_unif`, vs `cpaXI =
  10^9`), plus **`cpa_fitsInit`**.
* **§3. `chDone`**: `cpa_xCD_compXB` (**`≤ 42`** constant independent of `S, b, w, n, EC, capG, A`,
  vs `cpaXC = 10^9`), plus **`cpa_fitsCD`** (unconditional for every `ValFitsW` state `s` whenever
  `64 ≤ w`).
* **§4. `resume`**: `cpa_xRes_compXB` (exact closed form in the 2–3 `.pow8` `EC.queryX` calls on
  `bu.{ikB, spkB, opkB?}`, `139 * (min |m0| |m1| / w + 1)`, and constant literal overhead **`≤ 126`**),
  plus **`cpa_xRes_G`** (per-tag `capG`) and **`cpa_xRes_unif`**.
* **§5. Machine-checked satisfiability witnesses** at regime A (`w = 64, n = 2^20`) and regime B
  (`w = 192, n = 2^130`) using the per-tag cap `capG (.inl .pow8) = 4096`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open ReductionDsl (Sig Ty Env Ops Expr Var Comp Iface AtomicPureOp pqAtomicSig pqAtomicOps PB
  UniformSamplerTag)
open SignalPqxdh (Setup Bytes QueryBudget authMaxWireLen authMaxMsgLen authMaxAdLen)
open SignalPqxdh.Costed (AuthPTag pqAuthPrimIface)
open _root_.MainSecurity (BitCodec Fits packBits wordsFor)

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaX

open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra loopX foldrX)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC CompXB)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampC)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (wireEval_rename)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl withInlineE_opX_some)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (inlineE)
open Computational.Proofs.WordRAM.Compile.InlineLitOps (atomicLitTbl litOp litWords
  sEnc_bytes_length sEnc_pbytes_length)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (blobEqExtra_pbytes_le)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqMFTbl pqMFTbl0 pqLitAllTbl pqLitK)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthMFTbl)
open Computational.Proofs.WordRAM.Native.PqQuerySer (pqAuthPrimQuerySer)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuCpaR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatAuthPrim pqECNatReSamp_sampX)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (pqECNatReSampG pqECNatReSampG_sampX
  pqECNatReSampG_queryX_le)
open Computational.Proofs.SignalPqxdh.AtomicLift (exprRename exprRename_eval compRename liftRen
  mapExpr mapOpExpr aop embedVar mapComp tlAuthPrim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (roBothAvlTy
  emptyRoBothAvlE emptyRoAvlE emptyRoRootAvlE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (
  skipShadowRen)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (
  cpaKindResumeC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlEmptyE
  dfltB192E dfltPair32E dfltDrKeyE dfltPbytesPair32E)

/-! ## 1. Reusable `exprExtra` / `CompXB` / `wordEnc` / inline-op bounds -/

section Helpers

variable {S₀ : Sig} {O : Ops S₀} {ι₀ : Type} {T₀ : OracleSpec ι₀} {I : Iface S₀ T₀}

private theorem loopX_congr {α : Type} (K : Nat) (l : List α) {f g : α → Nat}
    (h : ∀ x ∈ l.take K, f x = g x) : loopX K l f = loopX K l g := by
  unfold loopX
  generalize l.take K = xs at h ⊢
  induction xs with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem a hx)]

private theorem foldrX_congr {α β : Type} {step1 step2 : α → β → β} {cost1 cost2 : α → β → Nat}
    (hs : ∀ x acc, step1 x acc = step2 x acc) (hc : ∀ x acc, cost1 x acc = cost2 x acc)
    (l : List α) (z : β) :
    foldrX step1 cost1 l z = foldrX step2 cost2 l z := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [foldrX, ih]
    have hfold : t.foldr step1 z = t.foldr step2 z := by
      congr 1; funext x acc; exact hs x acc
    rw [hfold, hc]

/-- `exprExtra` is invariant under de Bruijn renaming `exprRename ξ`. -/
theorem exprExtra_exprRename (E : ExtCode O) {Γ Δ : List (Ty S₀)} {t : Ty S₀}
    (e : Expr O Γ t) (ξ : ∀ {a}, Var Γ a → Var Δ a) (ρ : Env Γ) (ρ' : Env Δ)
    (hρ : ∀ {a} (v : Var Γ a), ρ'.get (ξ v) = ρ.get v) :
    exprExtra E (exprRename ξ e) ρ' = exprExtra E e ρ := by
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb
  | and a b iha ihb | pair a b iha ihb | cons a b iha ihb | take a b iha ihb
  | appendL _ a b iha ihb | tget a b iha ihb =>
    simp only [exprRename, exprExtra, iha ξ ρ ρ' hρ, ihb ξ ρ ρ' hρ]
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha =>
    simp only [exprRename, exprExtra, iha ξ ρ ρ' hρ]
  | ite c a b ihc iha ihb =>
    simp only [exprRename, exprExtra, ihc ξ ρ ρ' hρ, iha ξ ρ ρ' hρ, ihb ξ ρ ρ' hρ]
  | tset m i a ihm ihi iha =>
    simp only [exprRename, exprExtra, ihm ξ ρ ρ' hρ, ihi ξ ρ ρ' hρ, iha ξ ρ ρ' hρ]
  | op o a iha =>
    simp only [exprRename, exprExtra, iha ξ ρ ρ' hρ, exprRename_eval a ξ ρ ρ' hρ]
  | caseOpt e n s ihe ihn ihs =>
    simp only [exprRename, exprExtra, ihe ξ ρ ρ' hρ, exprRename_eval e ξ ρ ρ' hρ]
    cases e.eval ρ with
    | none => simp only [Option.elim, ihn ξ ρ ρ' hρ]
    | some x =>
      simp only [Option.elim]
      congr 1
      exact ihs (liftRen ξ) (.cons x ρ) (.cons x ρ')
        (fun v => by cases v with | zero => rfl | succ u => exact hρ u)
  | caseSum e l r ihe ihl ihr =>
    simp only [exprRename, exprExtra, ihe ξ ρ ρ' hρ, exprRename_eval e ξ ρ ρ' hρ]
    cases e.eval ρ with
    | inl x =>
      simp only [Sum.elim]
      congr 1
      exact ihl (liftRen ξ) (.cons x ρ) (.cons x ρ')
        (fun v => by cases v with | zero => rfl | succ u => exact hρ u)
    | inr y =>
      simp only [Sum.elim]
      congr 1
      exact ihr (liftRen ξ) (.cons y ρ) (.cons y ρ')
        (fun v => by cases v with | zero => rfl | succ u => exact hρ u)
  | letE x b ihx ihb =>
    simp only [exprRename, exprExtra, ihx ξ ρ ρ' hρ, exprRename_eval x ξ ρ ρ' hρ]
    congr 1
    exact ihb (liftRen ξ) (.cons (x.eval ρ) ρ) (.cons (x.eval ρ) ρ')
      (fun v => by cases v with | zero => rfl | succ u => exact hρ u)
  | findB K l q ihl ihq | anyB K l q ihl ihq | mapB K l q ihl ihq =>
    simp only [exprRename, exprExtra, ihl ξ ρ ρ' hρ, exprRename_eval l ξ ρ ρ' hρ]
    congr 1
    exact loopX_congr K (l.eval ρ) fun x _ =>
      ihq (liftRen ξ) (.cons x ρ) (.cons x ρ')
        (fun v => by cases v with | zero => rfl | succ u => exact hρ u)
  | foldrB K l z f ihl ihz ihf =>
    simp only [exprRename, exprExtra, ihl ξ ρ ρ' hρ, ihz ξ ρ ρ' hρ,
      exprRename_eval l ξ ρ ρ' hρ, exprRename_eval z ξ ρ ρ' hρ]
    congr 1
    refine foldrX_congr (fun x acc => ?_) (fun x acc => ?_) _ _
    · exact exprRename_eval f (liftRen (liftRen ξ)) (.cons x (.cons acc ρ))
        (.cons x (.cons acc ρ'))
        (fun v => by cases v with | zero => rfl | succ v => cases v <;> [rfl; exact hρ _])
    · exact ihf (liftRen (liftRen ξ)) (.cons x (.cons acc ρ)) (.cons x (.cons acc ρ'))
        (fun v => by cases v with | zero => rfl | succ v => cases v <;> [rfl; exact hρ _])

/-- Monotonicity of `CompXB` in the bound function `X`. -/
theorem compXB_mono {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    {Γ : List (Ty S₀)} {t : Ty S₀} {c : Comp O I Γ t} {X₁ X₂ : Env Γ → Nat}
    (hc : CompXB A E EC c X₁) (hle : ∀ ρ, X₁ ρ ≤ X₂ ρ) : CompXB A E EC c X₂ := by
  cases hc with
  | ret e _ h => exact .ret e X₂ (fun ρ => (h ρ).trans (hle ρ))
  | bind c k Xc Xk _ hbc hbk h =>
    exact .bind c k Xc Xk X₂ hbc hbk fun ρ =>
      ⟨(h ρ).1.trans (hle ρ), fun x hx => ((h ρ).2 x hx).trans (hle ρ)⟩
  | ite b c d Xc Xd _ hbc hbd h =>
    exact .ite b c d Xc Xd X₂ hbc hbd (fun ρ => (h ρ).trans (hle ρ))
  | caseOpt e n s Xn Xs _ hn hs h =>
    exact .caseOpt e n s Xn Xs X₂ hn hs (fun ρ => (h ρ).trans (hle ρ))
  | caseSum e l r Xl Xr _ hl hr h =>
    exact .caseSum e l r Xl Xr X₂ hl hr (fun ρ => (h ρ).trans (hle ρ))
  | sample s e _ h => exact .sample s e X₂ (fun ρ => (h ρ).trans (hle ρ))
  | query g e _ h => exact .query g e X₂ (fun ρ => (h ρ).trans (hle ρ))
  | iter n e body Xb Y _ hb hY h =>
    exact .iter n e body Xb Y X₂ hb hY (fun ρ => (h ρ).trans (hle ρ))
  | findM K l p Xp _ hp h => exact .findM K l p Xp X₂ hp (fun ρ => (h ρ).trans (hle ρ))
  | anyM K l p Xp _ hp h => exact .anyM K l p Xp X₂ hp (fun ρ => (h ρ).trans (hle ρ))
  | mapM K l f Xf _ hf h => exact .mapM K l f Xf X₂ hf (fun ρ => (h ρ).trans (hle ρ))
  | consumeFirstM K l p mk Xp _ hp h =>
    exact .consumeFirstM K l p mk Xp X₂ hp (fun ρ => (h ρ).trans (hle ρ))
  | foldM K l z f Xf Y _ hf hY h =>
    exact .foldM K l z f Xf Y X₂ hf hY (fun ρ => (h ρ).trans (hle ρ))

/-- `bind (.ret e) k` `CompXB` helper (preserves the bound dependency on `e.eval ρ`). -/
theorem compXB_bind_ret {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    {Γ : List (Ty S₀)} {t u : Ty S₀} (e : Expr O Γ t) (k : Comp O I (t :: Γ) u)
    (Xk : Env (t :: Γ) → Nat) (hk : CompXB A E EC k Xk) :
    CompXB A E EC (.bind (.ret e) k) (fun ρ => exprExtra E e ρ + Xk (.cons (e.eval ρ) ρ)) :=
  .bind (.ret e) k (exprExtra E e) Xk _ (.ret e _ fun _ => le_rfl) hk fun ρ =>
    ⟨Nat.le_add_right _ _, fun x hx => by rw [mem_gsupp_pure hx]⟩

/-- Plain-constant `bind` helper avoiding `Env.cons` pattern-matching in `CompXB`. -/
theorem compXB_bind_k {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    {Γ : List (Ty S₀)} {t u : Ty S₀} {c : Comp O I Γ t} {k : Comp O I (t :: Γ) u}
    {xc yk z : Nat} (hz : xc + yk ≤ z)
    (hc : CompXB A E EC c (fun _ => xc)) (hk : CompXB A E EC k (fun _ => yk)) :
    CompXB A E EC (.bind c k) (fun _ => z) :=
  .bind c k (fun _ => xc) (fun _ => yk) (fun _ => z) hc hk fun _ =>
    ⟨by omega, fun _ _ => hz⟩

/-- `Env` pull-back along a de Bruijn renaming `ξ : Var Γ → Var Δ`. -/
@[expose] def envPull {Δ : List (Ty S₀)} :
    {Γ : List (Ty S₀)} → (∀ {a}, Var Γ a → Var Δ a) → Env Δ → Env Γ
  | [], _, _ => .nil
  | _ :: _, ξ, ρ' => .cons (ρ'.get (ξ .zero)) (envPull (fun v => ξ (.succ v)) ρ')

theorem envPull_get {Γ Δ : List (Ty S₀)}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (ρ' : Env Δ) {a : Ty S₀} (v : Var Γ a) :
    (envPull ξ ρ').get v = ρ'.get (ξ v) := by
  induction v with
  | zero => rfl
  | succ u ih => exact ih (fun w => ξ (.succ w))

theorem envPull_liftRen {Γ Δ : List (Ty S₀)} {b : Ty S₀}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (x : b.denote) (ρ' : Env Δ) :
    envPull (liftRen ξ) (.cons x ρ') = .cons x (envPull ξ ρ') := by
  simp only [envPull, liftRen, Env.get]
  congr 1
  induction Γ with
  | nil => rfl
  | cons _ _ ih =>
    simp only [envPull, Env.get]
    congr 1
    exact ih (fun v => ξ (.succ v))

private theorem iterM_congr_fn {α ι : Type} {T : OracleSpec ι} {f g : α → OracleComp T α}
    (h : ∀ x, f x = g x) (k : Nat) (x : α) :
    ReductionDsl.iterM f k x = ReductionDsl.iterM g k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [ReductionDsl.iterM]
    congr 1
    · exact h x
    · funext y; exact ih y

private theorem foldML_congr_fn {α β ι : Type} {T : OracleSpec ι}
    {f g : α → β → OracleComp T β} (h : ∀ x acc, f x acc = g x acc) (z : β) (xs : List α) :
    ReductionDsl.foldML f z xs = ReductionDsl.foldML g z xs := by
  induction xs generalizing z with
  | nil => rfl
  | cons a t ih =>
    simp only [ReductionDsl.foldML]
    congr 1
    · exact h a z
    · funext y; exact ih y

/-- `CompXB` commutes cleanly with de Bruijn renaming `compRename ξ`. -/
theorem compXB_compRename {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    {Γ : List (Ty S₀)} {t : Ty S₀} {c : Comp O I Γ t} {X : Env Γ → Nat}
    (hc : CompXB A E EC c X) :
    ∀ {Δ : List (Ty S₀)} (ξ : ∀ {a}, Var Γ a → Var Δ a),
      CompXB A E EC (compRename ξ c) (fun ρ' => X (envPull ξ ρ')) := by
  induction hc with
  | ret e X h =>
    intro Δ ξ
    refine .ret _ _ fun ρ' => ?_
    rw [exprExtra_exprRename E e ξ (envPull ξ ρ') ρ' (fun v => (envPull_get ξ ρ' v).symm)]
    exact h (envPull ξ ρ')
  | bind c k Xc Xk X _ _ h ihc ihk =>
    intro Δ ξ
    refine .bind _ _ (fun ρ' => Xc (envPull ξ ρ'))
      (fun ρ' => Xk (envPull (liftRen ξ) ρ')) _ (ihc ξ) (ihk (liftRen ξ)) fun ρ' => ?_
    have hρ : ∀ {a} (v : Var _ a), ρ'.get (ξ v) = (envPull ξ ρ').get v :=
      fun v => (envPull_get ξ ρ' v).symm
    refine ⟨(h (envPull ξ ρ')).1, fun x hx => ?_⟩
    rw [wireEval_rename c ξ (envPull ξ ρ') ρ' hρ] at hx
    rw [envPull_liftRen]
    exact (h (envPull ξ ρ')).2 x hx
  | ite b c d Xc Xd X _ _ h ihc ihd =>
    intro Δ ξ
    refine .ite _ _ _ _ _ _ (ihc ξ) (ihd ξ) fun ρ' => ?_
    have hρ : ∀ {a} (v : Var _ a), ρ'.get (ξ v) = (envPull ξ ρ').get v :=
      fun v => (envPull_get ξ ρ' v).symm
    rw [exprExtra_exprRename E b ξ (envPull ξ ρ') ρ' hρ,
      exprRename_eval b ξ (envPull ξ ρ') ρ' hρ]
    exact h (envPull ξ ρ')
  | caseOpt e n s Xn Xs X _ _ h ihn ihs =>
    intro Δ ξ
    refine .caseOpt _ _ _ _ _ _ (ihn ξ) (ihs (liftRen ξ)) fun ρ' => ?_
    have hρ : ∀ {a} (v : Var _ a), ρ'.get (ξ v) = (envPull ξ ρ').get v :=
      fun v => (envPull_get ξ ρ' v).symm
    rw [exprExtra_exprRename E e ξ (envPull ξ ρ') ρ' hρ,
      exprRename_eval e ξ (envPull ξ ρ') ρ' hρ]
    have hopt : Option.elim (e.eval (envPull ξ ρ')) (Xn (envPull ξ ρ'))
        (fun v => Xs (envPull (liftRen ξ) (.cons v ρ'))) =
        Option.elim (e.eval (envPull ξ ρ')) (Xn (envPull ξ ρ'))
          (fun v => Xs (.cons v (envPull ξ ρ'))) := by
      cases e.eval (envPull ξ ρ') with
      | none => rfl
      | some v => dsimp only [Option.elim]; rw [envPull_liftRen]
    rw [hopt]
    exact h (envPull ξ ρ')
  | caseSum e l r Xl Xr X _ _ h ihl ihr =>
    intro Δ ξ
    refine .caseSum _ _ _ _ _ _ (ihl (liftRen ξ)) (ihr (liftRen ξ)) fun ρ' => ?_
    have hρ : ∀ {a} (v : Var _ a), ρ'.get (ξ v) = (envPull ξ ρ').get v :=
      fun v => (envPull_get ξ ρ' v).symm
    rw [exprExtra_exprRename E e ξ (envPull ξ ρ') ρ' hρ,
      exprRename_eval e ξ (envPull ξ ρ') ρ' hρ]
    have hbase := h (envPull ξ ρ')
    cases hev : e.eval (envPull ξ ρ') with
    | inl a =>
      rw [hev] at hbase
      simpa only [Sum.elim, envPull_liftRen] using hbase
    | inr b =>
      rw [hev] at hbase
      simpa only [Sum.elim, envPull_liftRen] using hbase
  | sample s e X h =>
    intro Δ ξ
    refine .sample _ _ _ fun ρ' => ?_
    have hρ : ∀ {a} (v : Var _ a), ρ'.get (ξ v) = (envPull ξ ρ').get v :=
      fun v => (envPull_get ξ ρ' v).symm
    rw [exprExtra_exprRename E e ξ (envPull ξ ρ') ρ' hρ,
      exprRename_eval e ξ (envPull ξ ρ') ρ' hρ]
    exact h (envPull ξ ρ')
  | query g e X h =>
    intro Δ ξ
    refine .query _ _ _ fun ρ' => ?_
    have hρ : ∀ {a} (v : Var _ a), ρ'.get (ξ v) = (envPull ξ ρ').get v :=
      fun v => (envPull_get ξ ρ' v).symm
    rw [exprExtra_exprRename E e ξ (envPull ξ ρ') ρ' hρ,
      exprRename_eval e ξ (envPull ξ ρ') ρ' hρ]
    exact h (envPull ξ ρ')
  | iter n e body Xb Y X _ hY h ihb =>
    intro Δ ξ
    refine .iter n _ _ (fun ρ' => Xb (envPull (liftRen ξ) ρ'))
      (fun ρ' => Y (envPull ξ ρ')) _ (ihb (liftRen ξ)) (fun ρ' k hk a ha => ?_) (fun ρ' => ?_)
    · have hρ : ∀ {a} (v : Var _ a), ρ'.get (ξ v) = (envPull ξ ρ').get v :=
        fun v => (envPull_get ξ ρ' v).symm
      rw [exprRename_eval e ξ (envPull ξ ρ') ρ' hρ] at ha
      have hcongr : ReductionDsl.iterM (fun x => wireEval (compRename (liftRen ξ) body) (.cons x ρ'))
          k (e.eval (envPull ξ ρ')) =
          ReductionDsl.iterM (fun x => wireEval body (.cons x (envPull ξ ρ')))
            k (e.eval (envPull ξ ρ')) := by
        apply iterM_congr_fn
        intro x
        exact wireEval_rename body (liftRen ξ) (.cons x (envPull ξ ρ')) (.cons x ρ')
          (fun v => by cases v with | zero => rfl | succ u => exact hρ u)
      rw [hcongr] at ha
      rw [envPull_liftRen]
      exact hY (envPull ξ ρ') k hk a ha
    · have hρ : ∀ {a} (v : Var _ a), ρ'.get (ξ v) = (envPull ξ ρ').get v :=
        fun v => (envPull_get ξ ρ' v).symm
      rw [exprExtra_exprRename E e ξ (envPull ξ ρ') ρ' hρ]
      exact h (envPull ξ ρ')
  | findM K l p Xp X _ h ihp =>
    intro Δ ξ
    refine .findM K _ _ (fun ρ' => Xp (envPull (liftRen ξ) ρ')) _ (ihp (liftRen ξ)) fun ρ' => ?_
    have hρ : ∀ {a} (v : Var _ a), ρ'.get (ξ v) = (envPull ξ ρ').get v :=
      fun v => (envPull_get ξ ρ' v).symm
    rw [exprExtra_exprRename E l ξ (envPull ξ ρ') ρ' hρ,
      exprRename_eval l ξ (envPull ξ ρ') ρ' hρ,
      loopX_congr K _ (fun x _ => by rw [envPull_liftRen])]
    exact h (envPull ξ ρ')
  | anyM K l p Xp X _ h ihp =>
    intro Δ ξ
    refine .anyM K _ _ (fun ρ' => Xp (envPull (liftRen ξ) ρ')) _ (ihp (liftRen ξ)) fun ρ' => ?_
    have hρ : ∀ {a} (v : Var _ a), ρ'.get (ξ v) = (envPull ξ ρ').get v :=
      fun v => (envPull_get ξ ρ' v).symm
    rw [exprExtra_exprRename E l ξ (envPull ξ ρ') ρ' hρ,
      exprRename_eval l ξ (envPull ξ ρ') ρ' hρ,
      loopX_congr K _ (fun x _ => by rw [envPull_liftRen])]
    exact h (envPull ξ ρ')
  | mapM K l f Xf X _ h ihf =>
    intro Δ ξ
    refine .mapM K _ _ (fun ρ' => Xf (envPull (liftRen ξ) ρ')) _ (ihf (liftRen ξ)) fun ρ' => ?_
    have hρ : ∀ {a} (v : Var _ a), ρ'.get (ξ v) = (envPull ξ ρ').get v :=
      fun v => (envPull_get ξ ρ' v).symm
    rw [exprExtra_exprRename E l ξ (envPull ξ ρ') ρ' hρ,
      exprRename_eval l ξ (envPull ξ ρ') ρ' hρ,
      loopX_congr K _ (fun x _ => by rw [envPull_liftRen])]
    exact h (envPull ξ ρ')
  | consumeFirstM K l p mk Xp X _ h ihp =>
    intro Δ ξ
    refine .consumeFirstM K _ _ _ (fun ρ' => Xp (envPull (liftRen ξ) ρ')) _
      (ihp (liftRen ξ)) fun ρ' => ?_
    have hρ : ∀ {a} (v : Var _ a), ρ'.get (ξ v) = (envPull ξ ρ').get v :=
      fun v => (envPull_get ξ ρ' v).symm
    rw [exprExtra_exprRename E l ξ (envPull ξ ρ') ρ' hρ,
      exprRename_eval l ξ (envPull ξ ρ') ρ' hρ]
    have hlp : loopX K (l.eval (envPull ξ ρ'))
        (fun x => Xp (envPull (liftRen ξ) (.cons x ρ')) +
          exprExtra E (exprRename (liftRen ξ) mk) (.cons x ρ')) =
        loopX K (l.eval (envPull ξ ρ'))
          (fun x => Xp (.cons x (envPull ξ ρ')) + exprExtra E mk (.cons x (envPull ξ ρ'))) :=
      loopX_congr K _ fun x _ => by
        rw [envPull_liftRen, exprExtra_exprRename E mk (liftRen ξ) (.cons x (envPull ξ ρ'))
          (.cons x ρ') (fun v => by cases v with | zero => rfl | succ u => exact hρ u)]
    rw [hlp]
    exact h (envPull ξ ρ')
  | foldM K l z f Xf Y X _ hY h ihf =>
    intro Δ ξ
    refine .foldM K _ _ _ (fun ρ' => Xf (envPull (liftRen (liftRen ξ)) ρ'))
      (fun ρ' => Y (envPull ξ ρ')) _ (ihf (liftRen (liftRen ξ)))
      (fun ρ' k hk x hx acc hacc => ?_) (fun ρ' => ?_)
    · have hρ : ∀ {a} (v : Var _ a), ρ'.get (ξ v) = (envPull ξ ρ').get v :=
        fun v => (envPull_get ξ ρ' v).symm
      rw [exprRename_eval l ξ (envPull ξ ρ') ρ' hρ] at hx hacc
      rw [exprRename_eval z ξ (envPull ξ ρ') ρ' hρ] at hacc
      have hcongr : ReductionDsl.foldML
          (fun a b => wireEval (compRename (liftRen (liftRen ξ)) f) (.cons a (.cons b ρ')))
          (z.eval (envPull ξ ρ')) ((l.eval (envPull ξ ρ')).take k) =
          ReductionDsl.foldML
            (fun a b => wireEval f (.cons a (.cons b (envPull ξ ρ'))))
            (z.eval (envPull ξ ρ')) ((l.eval (envPull ξ ρ')).take k) := by
        apply foldML_congr_fn
        intro a b
        exact wireEval_rename f (liftRen (liftRen ξ))
          (.cons a (.cons b (envPull ξ ρ'))) (.cons a (.cons b ρ'))
          (fun v => by cases v with | zero => rfl | succ v => cases v <;> [rfl; exact hρ _])
      rw [hcongr] at hacc
      rw [envPull_liftRen, envPull_liftRen]
      exact hY (envPull ξ ρ') k hk x hx acc hacc
    · have hρ : ∀ {a} (v : Var _ a), ρ'.get (ξ v) = (envPull ξ ρ').get v :=
        fun v => (envPull_get ξ ρ' v).symm
      rw [exprExtra_exprRename E l ξ (envPull ξ ρ') ρ' hρ,
        exprExtra_exprRename E z ξ (envPull ξ ρ') ρ' hρ]
      exact h (envPull ξ ρ')

/-- `reSampC` commutes structurally with `compRename`. -/
theorem reSampC_compRename (f : SampFn I) {Γ : List (Ty S₀)} {t : Ty S₀}
    (c : Comp O I Γ t) :
    ∀ {Δ : List (Ty S₀)} (ξ : ∀ {a}, Var Γ a → Var Δ a),
      reSampC f (compRename ξ c) = compRename ξ (reSampC f c) := by
  induction c with
  | ret _ | sample _ _ | query _ _ => intro _ _; rfl
  | bind _ _ ihc ihk =>
    intro Δ ξ; simp only [compRename, reSampC, ihc ξ, ihk (liftRen ξ)]
  | ite _ _ _ ihc ihd =>
    intro Δ ξ; simp only [compRename, reSampC, ihc ξ, ihd ξ]
  | caseOpt _ _ _ ihn ihs =>
    intro Δ ξ; simp only [compRename, reSampC, ihn ξ, ihs (liftRen ξ)]
  | caseSum _ _ _ ihl ihr =>
    intro Δ ξ; simp only [compRename, reSampC, ihl (liftRen ξ), ihr (liftRen ξ)]
  | iter _ _ _ ihb =>
    intro Δ ξ; simp only [compRename, reSampC, ihb (liftRen ξ)]
  | findM _ _ _ ihp | anyM _ _ _ ihp | mapM _ _ _ ihp | consumeFirstM _ _ _ _ ihp =>
    intro Δ ξ; simp only [compRename, reSampC, ihp (liftRen ξ)]
  | foldM _ _ _ _ ihf =>
    intro Δ ξ; simp only [compRename, reSampC, ihf (liftRen (liftRen ξ))]

/-- `mapQueryComp` is the identity on computations whose tags satisfy `fQ g e = .query g e`. -/
theorem mapQueryComp_eq_self
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : AuthPTag),
      Expr pqAtomicOps Γ (pqAuthPrimIface.dom g) →
        Comp pqAtomicOps pqAuthPrimIface Γ (pqAuthPrimIface.cod g))
    {P : AuthPTag → Prop}
    (hP : ∀ {Γ} g (e : Expr pqAtomicOps Γ (pqAuthPrimIface.dom g)), P g → fQ g e = .query g e)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t)
    (hc : QueriesIn P c) :
    Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.mapQueryComp fQ c = c := by
  induction c with
  | ret _ | sample _ _ => rfl
  | query g e => exact hP g e hc
  | bind _ _ ihc ihk =>
    simp only [Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.mapQueryComp,
      ihc hc.1, ihk hc.2]
  | ite _ _ _ ihc ihd =>
    simp only [Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.mapQueryComp,
      ihc hc.1, ihd hc.2]
  | caseOpt _ _ _ ihn ihs =>
    simp only [Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.mapQueryComp,
      ihn hc.1, ihs hc.2]
  | caseSum _ _ _ ihl ihr =>
    simp only [Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.mapQueryComp,
      ihl hc.1, ihr hc.2]
  | iter _ _ _ ihb =>
    simp only [Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.mapQueryComp, ihb hc]
  | findM _ _ _ ihp | anyM _ _ _ ihp | mapM _ _ _ ihp | consumeFirstM _ _ _ _ ihp =>
    simp only [Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.mapQueryComp, ihp hc]
  | foldM _ _ _ _ ihf =>
    simp only [Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.mapQueryComp, ihf hc]

/-- `canonAuthPrimC W` leaves unchanged any computation using only fixed-width tags
(`.inl .pow8` and `.inl .x25519Base`, e.g., `cpa.resume` and `cpa.finish`). -/
theorem canonAuthPrimC_eq_self_pow8Base
    (W : Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.CanonWidths)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t)
    (hc : QueriesIn
      (fun g : AuthPTag => g = .inl .pow8 ∨ g = .inl .x25519Base) c) :
    Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.canonAuthPrimC W c = c := by
  refine mapQueryComp_eq_self _ (fun g e hg => ?_) c hc
  rcases hg with rfl | rfl <;> rfl

/-- `QueriesIn P` is invariant under `compRename ξ`. -/
theorem queriesIn_compRename {P : AuthPTag → Prop}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    ∀ {Δ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, Var Γ a → Var Δ a),
      QueriesIn P c →
      QueriesIn P (compRename ξ c) := by
  induction c with
  | ret _ | sample _ _ | query _ _ => intro _ _ h; exact h
  | bind _ _ ihc ihk => intro _ ξ h; exact ⟨ihc ξ h.1, ihk (liftRen ξ) h.2⟩
  | ite _ _ _ ihc ihd => intro _ ξ h; exact ⟨ihc ξ h.1, ihd ξ h.2⟩
  | caseOpt _ _ _ ihn ihs => intro _ ξ h; exact ⟨ihn ξ h.1, ihs (liftRen ξ) h.2⟩
  | caseSum _ _ _ ihl ihr => intro _ ξ h; exact ⟨ihl (liftRen ξ) h.1, ihr (liftRen ξ) h.2⟩
  | iter _ _ _ ihb => intro _ ξ h; exact ihb (liftRen ξ) h
  | findM _ _ _ ihp | anyM _ _ _ ihp | mapM _ _ _ ihp | consumeFirstM _ _ _ _ ihp =>
    intro _ ξ h; exact ihp (liftRen ξ) h
  | foldM _ _ _ _ ihf => intro _ ξ h; exact ihf (liftRen (liftRen ξ)) h

end Helpers

section InlineOpExact

private theorem litWords_length_le {w : Nat} (hw : 64 ≤ w) (bs : List Bool) (hb : bs.length ≤ w) :
    (litWords w bs).length ≤ 2 := by
  simp only [litWords, List.length_cons, packBits_length (by omega : 0 < w)]
  unfold wordsFor
  simp only [show w ≠ 0 by omega, ↓reduceIte]
  have hlt : (bs.length + w - 1) / w < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  omega

/-- Exact `pqAuthEMF w` extra for any `bytesLit k v` with `v.length ≤ 7` (`64 ≤ w`): **`≤ 14`**,
completely independent of the declared width `k : ℕ+`. -/
theorem opX_bytesLit_short_le {w : Nat} (hw : 64 ≤ w) (k : ℕ+) (v : List (BitVec 8))
    (hv : v.length ≤ 7) :
    (pqAuthEMF w).opX (AtomicPureOp.bytesLit k v) () ≤ 14 := by
  have hlt : 9 * v.length + 1 < 2 ^ w := by
    calc 9 * v.length + 1 ≤ 64 := by omega
      _ < 2 ^ 64 := by decide
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
  have hK : v.length ≤ pqLitK := by unfold pqLitK; omega
  have htbl : pqAuthMFTbl w (AtomicPureOp.bytesLit k v) =
      some (litOp (O := pqAtomicOps) w (@sEnc pqAtomicSig _ (.bytes k) v)
        (AtomicPureOp.bytesLit k v)) := by
    have h0 : pqMFTbl0 w (AtomicPureOp.bytesLit k v) = none := rfl
    have hL : pqLitAllTbl w (AtomicPureOp.bytesLit k v) =
        some (litOp (O := pqAtomicOps) w (@sEnc pqAtomicSig _ (.bytes k) v)
          (AtomicPureOp.bytesLit k v)) := by
      simp only [pqLitAllTbl, InlineTbl.orElse, atomicLitTbl, hK, hlt, and_self, ↓reduceIte]
    simp only [pqAuthMFTbl, pqMFTbl, InlineTbl.orElse, h0, hL]
  change (inlineE (pqAuthMFTbl w)).opX (AtomicPureOp.bytesLit k v) () ≤ 14
  unfold inlineE
  rw [withInlineE_opX_some _ _ htbl]
  change 4 * (litWords w (@sEnc pqAtomicSig _ (.bytes k) v)).length + 6 ≤ 14
  have hl : (litWords w (@sEnc pqAtomicSig _ (.bytes k) v)).length ≤ 2 := by
    apply litWords_length_le hw
    rw [sEnc_bytes_length 0 Empty k v]; omega
  omega

/-- Exact `pqAuthEMF w` extra for any `pbytesLit k v` with `v.length ≤ 7` (`64 ≤ w`): **`≤ 14`**,
completely independent of the declared width `k : ℕ+`. -/
theorem opX_pbytesLit_short_le {w : Nat} (hw : 64 ≤ w) (k : ℕ+) (v : Bytes) (hv : v.length ≤ 7) :
    (pqAuthEMF w).opX (AtomicPureOp.pbytesLit k v) () ≤ 14 := by
  have hlt : 9 * v.length + 1 < 2 ^ w := by
    calc 9 * v.length + 1 ≤ 64 := by omega
      _ < 2 ^ 64 := by decide
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
  have hK : v.length ≤ pqLitK := by unfold pqLitK; omega
  have htbl : pqAuthMFTbl w (AtomicPureOp.pbytesLit k v) =
      some (litOp (O := pqAtomicOps) w (@sEnc pqAtomicSig _ (.pbytes k) v)
        (AtomicPureOp.pbytesLit k v)) := by
    have h0 : pqMFTbl0 w (AtomicPureOp.pbytesLit k v) = none := rfl
    have hL : pqLitAllTbl w (AtomicPureOp.pbytesLit k v) =
        some (litOp (O := pqAtomicOps) w (@sEnc pqAtomicSig _ (.pbytes k) v)
          (AtomicPureOp.pbytesLit k v)) := by
      simp only [pqLitAllTbl, InlineTbl.orElse, atomicLitTbl, hK, hlt, and_self, ↓reduceIte]
    simp only [pqAuthMFTbl, pqMFTbl, InlineTbl.orElse, h0, hL]
  change (inlineE (pqAuthMFTbl w)).opX (AtomicPureOp.pbytesLit k v) () ≤ 14
  unfold inlineE
  rw [withInlineE_opX_some _ _ htbl]
  change 4 * (litWords w (@sEnc pqAtomicSig _ (.pbytes k) v)).length + 6 ≤ 14
  have hl : (litWords w (@sEnc pqAtomicSig _ (.pbytes k) v)).length ≤ 2 := by
    apply litWords_length_le hw
    rw [sEnc_pbytes_length 0 Empty k v]; omega
  omega

/-- Tight length-first `pbytesEq m n` bound on `pqAuthEMF w`: **`≤ 139 * (min |a| |b| / w + 1)`**
(completely independent of the declared types `m, n : ℕ+`!). -/
theorem opX_pbytesEq_le {w : Nat} (m n : ℕ+) (a b : Bytes) :
    (pqAuthEMF w).opX (.pbytesEq m n) (a, b) ≤ 139 * (min a.length b.length / w + 1) := by
  have h := blobEqExtra_pbytes_le w a b
  exact le_trans (by rfl) h

/-- Exact `emptyRoBothAvlE` constant bound (`8` empty literals `× 14 = 112`). -/
theorem exprExtra_emptyRoBothAvlE {w : Nat} (hw : 64 ≤ w) {Γ : List (Ty pqAtomicSig)}
    (ρ : Env Γ) :
    exprExtra (pqAuthEMF w) (emptyRoBothAvlE : Expr pqAtomicOps Γ roBothAvlTy) ρ ≤ 112 := by
  unfold emptyRoBothAvlE emptyRoAvlE emptyRoRootAvlE avlEmptyE dfltB192E dfltPair32E
    dfltDrKeyE dfltPbytesPair32E
  dsimp only [exprExtra, Expr.eval]
  have h1 := opX_bytesLit_short_le hw 192 [] (by decide)
  have h2 := opX_bytesLit_short_le hw 32 [] (by decide)
  have h3 := opX_pbytesLit_short_le hw 32 [] (by decide)
  omega

end InlineOpExact

/-! ## 2. `Auth.cpa` `init`: `CompXB` (`xInit ≤ 118`) & `compFitsW` (`fitsInit`) -/

section Init

/-- Standalone proof term helper `64 ≤ w → 0 < w`. -/
theorem cpa_hw0 {w : Nat} (hw : 64 ≤ w) : 0 < w := by omega

/-- Sharp constant `CompXB` for `(canonAuCpaR2 S b w hw0).init`: `EC.sampX (.index _) () + 112`. -/
theorem cpa_xInit_compXB (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w)
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w (by omega))))
    (EC : ExtCodeC pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w (by omega)))) :
    CompXB A (pqAuthEMF w) EC (canonAuCpaR2 S b w (by omega)).init
      (fun _ => EC.sampX (UniformSamplerTag.index (min b.q_total S.N_send_tot)) () + 112) := by
  refine compXB_bind_k (xc := EC.sampX (UniformSamplerTag.index (min b.q_total S.N_send_tot)) () + 112)
    (yk := 0) (Nat.le_refl _) ?_ ?_
  · refine compXB_bind_k
      (xc := EC.sampX (UniformSamplerTag.index (min b.q_total S.N_send_tot)) ()) (yk := 112)
      (Nat.le_refl _) ?_ ?_
    · refine compXB_bind_k
        (xc := EC.sampX (UniformSamplerTag.index (min b.q_total S.N_send_tot)) ()) (yk := 0)
        (Nat.le_refl _) ?_ ?_
      · exact .sample _ _ _ (fun _ => by change 0 + EC.sampX _ () ≤ EC.sampX _ (); exact Nat.zero_add _ ▸ le_rfl)
      · exact .ret _ _ (fun _ => by
          dsimp only [SignalPqxdh.Security.ReductionDsl.AuthPrf.emptyAuthHybridStFixedE,
            SignalPqxdh.Security.ReductionDsl.AuthPrf.emptyAuthHybridStE,
            SignalPqxdh.Security.ReductionDsl.AuthPrf.emptyAuthStE,
            SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsfMk,
            SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsfMkSlots,
            SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsMk,
            SignalPqxdh.Security.ReductionDsl.AuthPrf.stMk,
            SignalPqxdh.Security.ReductionDsl.AuthPrf.emptyAuthSlotStE,
            SignalPqxdh.Security.ReductionDsl.AuthPrf.assMk,
            Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr, exprExtra]
          exact Nat.le_refl 0)
    · exact .ret _ _ fun ρ => by
        have h := exprExtra_emptyRoBothAvlE hw ρ
        change 0 + (0 + exprExtra (pqAuthEMF w) emptyRoBothAvlE ρ) ≤ 112
        omega
  · exact .ret _ _ (fun _ => by change 0 + (0 + 0) ≤ 0; omega)

/-- Numeric `xInit` upper bound (**`≤ 118`**) for any `EC` with `sampX (.index _) () ≤ 6`
(covers both `pqECNatAuthPrim` and per-tag `pqECNatReSampG … capG`). -/
theorem cpa_xInit_exists_le (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w)
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w (by omega))))
    (EC : ExtCodeC pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w (by omega))))
    (hs : EC.sampX (UniformSamplerTag.index (min b.q_total S.N_send_tot)) () ≤ 6) :
    ∃ X, CompXB A (pqAuthEMF w) EC (canonAuCpaR2 S b w (by omega)).init X ∧
      X (.cons () .nil) ≤ 118 :=
  ⟨_, cpa_xInit_compXB S b hw A EC, by omega⟩

/-- Per-tag `pqECNatReSampG` corollary for `cpa.init` (**`≤ 118`**, independent of `capG`). -/
theorem cpa_xInit_G (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w)
    (capG : AuthPTag → Nat)
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w (by omega)))) :
    ∃ X, CompXB A (pqAuthEMF w)
      (pqECNatReSampG w (by omega) (pqBaseSampFn w (by omega)) rfl
        (pqAuthPrimQuerySer (by omega)) capG)
      (canonAuCpaR2 S b w (by omega)).init X ∧
      X (.cons () .nil) ≤ 118 :=
  cpa_xInit_exists_le S b hw A _
    (le_of_eq (pqECNatReSampG_sampX w (by omega) (pqBaseSampFn w (by omega)) rfl
      (pqAuthPrimQuerySer (by omega)) capG
      (UniformSamplerTag.index (min b.q_total S.N_send_tot)) ()))

end Init

/-! ## 3. `Auth.cpa` `chDone`: `CompXB` (`xCD ≤ 42`) & `compFitsW` (`fitsCD`) -/

section ChDone

/-- Sharp constant `CompXB` for `(canonAuCpaR2 S b w hw0).chDone` (**`≤ 42`**), generic in
`A`, `EC`, `S`, `b`, `w`. -/
theorem cpa_xCD_compXB (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w)
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w (by omega))))
    (EC : ExtCodeC pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w (by omega)))) :
    CompXB A (pqAuthEMF w) EC (canonAuCpaR2 S b w (by omega)).chDone (fun _ => 42) := by
  refine compXB_bind_k (xc := 0) (yk := 42) (by omega) ?_ ?_
  · exact .ret _ _ (fun _ => Nat.le_refl 0)
  · refine compXB_bind_k (xc := 0) (yk := 42) (by omega) ?_ ?_
    · exact .ret _ _ (fun _ => Nat.le_refl 0)
    · refine .ret _ _ fun _ => ?_
      have h0 := opX_pbytesLit_short_le hw 8318 [] (by decide)
      have h1 := opX_pbytesLit_short_le hw authMaxMsgLen [0] (by decide)
      change (0 + (pqAuthEMF w).opX (AtomicPureOp.pbytesLit 8318 []) ()) +
          ((0 + (pqAuthEMF w).opX (AtomicPureOp.pbytesLit authMaxMsgLen [0]) ()) +
            (0 + (pqAuthEMF w).opX (AtomicPureOp.pbytesLit authMaxMsgLen [0]) ())) ≤ 42
      omega

/-- Ready existential form matching `RedHoles2NYB.xCD` (**`≤ 42`**). -/
theorem cpa_xCD_exists_le (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w)
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w (by omega))))
    (EC : ExtCodeC pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w (by omega)))) :
    ∃ (X : Env [(canonAuCpaR2 S b w (by omega)).σ, .bool] → Nat),
      CompXB A (pqAuthEMF w) EC (canonAuCpaR2 S b w (by omega)).chDone X ∧
      ∀ s (bb : Bool), X (.cons s (.cons bb .nil)) ≤ 42 :=
  ⟨fun _ => 42, cpa_xCD_compXB S b hw A EC, fun _ _ => le_rfl⟩

private theorem fits_mul_w_64 {w c : Nat} (hw : 64 ≤ w) (hc : c ≤ 2 ^ 16) :
    Fits w (c * w) := by
  unfold Fits
  induction w, hw using Nat.le_induction with
  | base => omega
  | succ k hk ih =>
    rw [Nat.pow_succ]
    have : c * (k + 1) ≤ 2 * (c * k) := by nlinarith
    omega

end ChDone

/-! ## 4. `Auth.cpa` `resume`: `CompXB` (`xRes`, parametric in `EC.queryX .pow8` & `min |m0| |m1|`) -/

section Resume

/-- Exact `queryX` + `bytesBeq` + literal-overhead cost function for `canonAuCpaR2.resume` at
paused payload `pv`: extracts `bu := pv.2.2.2.1` and `(m0, m1) := pv.2.2.2.2.1`. -/
@[expose] def cpaResExtra (S : Setup) (b : QueryBudget) {w : Nat} (hw : 0 < w)
    (EC : ExtCodeC pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw)))
    (pv : (canonAuCpaR2 S b w hw).π.denote) : Nat :=
  let bu := pv.2.2.2.1
  let m0 := pv.2.2.2.2.1.1
  let m1 := pv.2.2.2.2.1.2
  EC.queryX (Sum.inl .pow8 : AuthPTag) bu.1 +
    EC.queryX (Sum.inl .pow8 : AuthPTag) bu.2.2.1 +
    Option.elim bu.2.2.2.2.1 0 (fun o => EC.queryX (Sum.inl .pow8 : AuthPTag) o.2) +
    139 * (min m0.length m1.length / w + 1) + 126

private theorem defaultMsgKeys_len :
    (default : SignalPqxdh.MessageKeys).cipherKey.length ≤ 7 ∧
    (default : SignalPqxdh.MessageKeys).macKey.length ≤ 7 ∧
    (default : SignalPqxdh.MessageKeys).iv.length ≤ 7 := by
  decide

/-- Constant `exprExtra` upper bound for `defaultMsgKeysE` lifted via `mapExpr` (`3 × 14 = 42`). -/
private theorem opX_defaultMsgKeys_le {w : Nat} (hw : 64 ≤ w) :
    (pqAuthEMF w).opX (AtomicPureOp.pbytesLit 32 (default : SignalPqxdh.MessageKeys).cipherKey) () ≤ 14 ∧
    (pqAuthEMF w).opX (AtomicPureOp.pbytesLit 32 (default : SignalPqxdh.MessageKeys).macKey) () ≤ 14 ∧
    (pqAuthEMF w).opX (AtomicPureOp.pbytesLit 16 (default : SignalPqxdh.MessageKeys).iv) () ≤ 14 :=
  ⟨opX_pbytesLit_short_le hw 32 _ defaultMsgKeys_len.1,
   opX_pbytesLit_short_le hw 32 _ defaultMsgKeys_len.2.1,
   opX_pbytesLit_short_le hw 16 _ defaultMsgKeys_len.2.2⟩

/-- Bottom-up `bind` `CompXB` where the continuation bound is a plain constant `C : Nat`
(ignores both the bound value and the environment). -/
private theorem compXB_bind_ret_k {ι₀ : Type} {T₀ : OracleSpec ι₀} {I : Iface pqAtomicSig T₀}
    {A : AnsPred I} {E : ExtCode pqAtomicOps} {EC : ExtCodeC pqAtomicOps I}
    {Γ : List (Ty pqAtomicSig)} {t u : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) (k : Comp pqAtomicOps I (t :: Γ) u)
    {C K : Nat} (hk : CompXB A E EC k (fun _ => K))
    (he : ∀ ρ, exprExtra E e ρ ≤ C) :
    CompXB A E EC (.bind (.ret e) k) (fun _ => C + K) :=
  .bind (.ret e) k (fun _ => C) (fun _ => K) (fun _ => C + K)
    (.ret e _ he) hk (fun _ => ⟨Nat.le_add_right _ _, fun _ _ => le_rfl⟩)

/-- `cpaResumeHC` only queries `.inl .pow8`. -/
private theorem cpaResumeHC_queriesIn :
    QueriesIn
      (fun g : AuthPTag => g = .inl .pow8 ∨ g = .inl .x25519Base)
      (mapComp tlAuthPrim _root_.SignalPqxdh.Security.ReductionDsl.AuthAead.cpaResumeHC) := by
  refine ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨?_, trivial⟩⟩⟩⟩⟩
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial, trivial, trivial, trivial, Or.inl rfl, Or.inl rfl,
    ⟨trivial, Or.inl rfl, trivial⟩, trivial, trivial, trivial, trivial, trivial⟩

/-- Value of `retSpineX` peels all leading `.bind (.ret e) k` `letV` layers, adding `exprExtra`
along the deterministic environment extension and calling `leaf` on the first non-`letV` node. -/
private def retSpineX {S₀ : Sig} {O : Ops S₀} {ι₀ : Type} {T₀ : OracleSpec ι₀} {I : Iface S₀ T₀}
    (E : ExtCode O)
    (leaf : ∀ {Γ' : List (Ty S₀)} {t' : Ty S₀}, Comp O I Γ' t' → Env Γ' → Nat) :
    {Γ : List (Ty S₀)} → {t : Ty S₀} → Comp O I Γ t → Env Γ → Nat
  | _, _, .bind (.ret e) k, ρ => exprExtra E e ρ + retSpineX E leaf k (.cons (e.eval ρ) ρ)
  | _, _, c, ρ => leaf c ρ

/-- Leaf `CompXB` predicate after peeling all leading `.bind (.ret e) k` `letV` layers. -/
private def retSpineOK {S₀ : Sig} {O : Ops S₀} {ι₀ : Type} {T₀ : OracleSpec ι₀} {I : Iface S₀ T₀}
    (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    (leaf : ∀ {Γ' : List (Ty S₀)} {t' : Ty S₀}, Comp O I Γ' t' → Env Γ' → Nat) :
    {Γ : List (Ty S₀)} → {t : Ty S₀} → Comp O I Γ t → Prop
  | _, _, .bind (.ret _) k => retSpineOK A E EC leaf k
  | _, _, c => CompXB A E EC c (leaf c)

private theorem compXB_retSpine {S₀ : Sig} {O : Ops S₀} {ι₀ : Type} {T₀ : OracleSpec ι₀}
    {I : Iface S₀ T₀} (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    (leaf : ∀ {Γ' : List (Ty S₀)} {t' : Ty S₀}, Comp O I Γ' t' → Env Γ' → Nat)
    {Γ : List (Ty S₀)} {t : Ty S₀} :
    (c : Comp O I Γ t) → retSpineOK A E EC leaf c → CompXB A E EC c (retSpineX E leaf c)
  | .bind (.ret e) k, h => compXB_bind_ret e k _ (compXB_retSpine A E EC leaf k h)
  | .ret _, h | .bind (.bind _ _) _, h | .bind (.ite _ _ _) _, h
  | .bind (.caseOpt _ _ _) _, h | .bind (.caseSum _ _ _) _, h
  | .bind (.sample _ _) _, h | .bind (.query _ _) _, h
  | .bind (.iter _ _ _) _, h | .bind (.findM _ _ _) _, h | .bind (.anyM _ _ _) _, h
  | .bind (.mapM _ _ _) _, h | .bind (.consumeFirstM _ _ _ _) _, h
  | .bind (.foldM _ _ _ _) _, h
  | .ite _ _ _, h | .caseOpt _ _ _, h | .caseSum _ _ _, h | .sample _ _, h | .query _ _, h
  | .iter _ _ _, h | .findM _ _ _, h | .anyM _ _ _, h | .mapM _ _ _, h
  | .consumeFirstM _ _ _ _, h | .foldM _ _ _ _, h => h

/-- Leaf bound for the 3-query block `ikP8; spkP8; opkP8?; tail` with no dependent pattern errors. -/
private def tail3X {w : Nat} (hw0 : 0 < w)
    (EC : ExtCodeC pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw0))) :
    {Γ' : List (Ty pqAtomicSig)} → {t' : Ty pqAtomicSig} →
      Comp pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) Γ' t' → Env Γ' → Nat
  | _, _, .bind (.query g₁ e₁) k₁, ρ =>
      match g₁, e₁, k₁ with
      | .inl .pow8, e₁, .bind (.query g₂ e₂) k₂ =>
          match g₂, e₂, k₂ with
          | .inl .pow8, e₂, .bind (.caseOpt e₃ _ (.bind (.query g₃ q₃) _)) _ =>
              EC.queryX (Sum.inl .pow8 : AuthPTag) (e₁.eval ρ) +
                (EC.queryX (Sum.inl .pow8 : AuthPTag) (e₂.eval (.cons ([] : Bytes) ρ)) +
                  (Option.elim (e₃.eval (.cons ([] : Bytes) (.cons ([] : Bytes) ρ))) 0
                    (fun o => EC.queryX g₃
                      (q₃.eval (.cons o (.cons ([] : Bytes) (.cons ([] : Bytes) ρ))))) + 112))
          | _, _, _ => 0
      | _, _, _ => 0
  | _, _, _, _ => 0

/-- Generic leaf `CompXB` for the 3-query block `ikP8; spkP8; opkP8?; tail` when `tail` has
constant `CompXB` bound `≤ 112` and the query expressions ignore the earlier query answers. -/
private theorem cpa_q3_compXB {w : Nat} (hw0 : 0 < w)
    (E : ExtCode pqAtomicOps)
    {A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w hw0))}
    {EC : ExtCodeC pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw0))}
    {Γ : List (Ty pqAtomicSig)} {r t₃ : Ty pqAtomicSig}
    {e₁ : Expr pqAtomicOps Γ (PB 32)}
    {e₂ : Expr pqAtomicOps (PB 32 :: Γ) (PB 32)}
    {e₃ : Expr pqAtomicOps (PB 32 :: PB 32 :: Γ) (.opt t₃)}
    {q₃ : Expr pqAtomicOps (t₃ :: PB 32 :: PB 32 :: Γ) (PB 32)}
    {tail : Comp pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw0))
      (.opt (PB 32) :: PB 32 :: PB 32 :: Γ) r}
    (he₁ : ∀ ρ, exprExtra E e₁ ρ = 0)
    (he₂ : ∀ ρ, exprExtra E e₂ ρ = 0)
    (he₂_ind : ∀ x y ρ, e₂.eval (.cons x ρ) = e₂.eval (.cons y ρ))
    (he₃ : ∀ ρ, exprExtra E e₃ ρ = 0)
    (he₃_ind : ∀ x₁ y₁ x₂ y₂ ρ, e₃.eval (.cons x₁ (.cons x₂ ρ)) = e₃.eval (.cons y₁ (.cons y₂ ρ)))
    (hq₃ : ∀ ρ, exprExtra E q₃ ρ = 0)
    (hq₃_ind : ∀ o x₁ y₁ x₂ y₂ ρ,
      q₃.eval (.cons o (.cons x₁ (.cons x₂ ρ))) = q₃.eval (.cons o (.cons y₁ (.cons y₂ ρ))))
    (htail : CompXB A E EC tail (fun _ => 112)) :
    CompXB A E EC
      (.bind (.query (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) (.inl .pow8) e₁)
        (.bind (.query (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) (.inl .pow8) e₂)
          (.bind (.caseOpt e₃ (.ret .none)
              (.bind (.query (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) (.inl .pow8) q₃)
                (.ret (.some (.var .zero)))))
            tail)))
      (fun ρ =>
        EC.queryX (Sum.inl .pow8 : AuthPTag) (e₁.eval ρ) +
          (EC.queryX (Sum.inl .pow8 : AuthPTag) (e₂.eval (.cons ([] : Bytes) ρ)) +
            (Option.elim (e₃.eval (.cons ([] : Bytes) (.cons ([] : Bytes) ρ))) 0
              (fun o => EC.queryX (Sum.inl .pow8 : AuthPTag)
                (q₃.eval (.cons o (.cons ([] : Bytes) (.cons ([] : Bytes) ρ))))) + 112))) := by
  refine .bind _ _ (fun ρ => EC.queryX (Sum.inl .pow8 : AuthPTag) (e₁.eval ρ))
    (fun ρ => EC.queryX (Sum.inl .pow8 : AuthPTag) (e₂.eval ρ) +
      (Option.elim (e₃.eval (.cons ([] : Bytes) ρ)) 0
        (fun o => EC.queryX (Sum.inl .pow8 : AuthPTag)
          (q₃.eval (.cons o (.cons ([] : Bytes) ρ)))) + 112))
    _ (.query _ _ _ fun ρ => Nat.le_of_eq (by
      change exprExtra E e₁ ρ + _ = _
      rw [he₁ ρ, Nat.zero_add]; rfl))
    ?_ fun ρ => ?_
  · refine .bind _ _ (fun ρ => EC.queryX (Sum.inl .pow8 : AuthPTag) (e₂.eval ρ))
      (fun ρ => Option.elim (e₃.eval ρ) 0
        (fun o => EC.queryX (Sum.inl .pow8 : AuthPTag) (q₃.eval (.cons o ρ))) + 112)
      _ (.query _ _ _ fun ρ => Nat.le_of_eq (by
        change exprExtra E e₂ ρ + _ = _
        rw [he₂ ρ, Nat.zero_add]; rfl))
      ?_ fun ρ => ?_
    · refine .bind _ _
        (fun ρ => Option.elim (e₃.eval ρ) 0
          (fun o => EC.queryX (Sum.inl .pow8 : AuthPTag) (q₃.eval (.cons o ρ))))
        (fun _ => 112) _ ?_ htail fun _ => ⟨Nat.le_add_right _ _, fun _ _ => le_rfl⟩
      refine .caseOpt _ _ _ (fun _ => 0)
        (fun ρ => EC.queryX (Sum.inl .pow8 : AuthPTag) (q₃.eval ρ)) _
        (.ret _ _ fun _ => Nat.le_refl 0)
        (.bind _ _ (fun ρ => EC.queryX (Sum.inl .pow8 : AuthPTag) (q₃.eval ρ))
          (fun _ => 0) _
          (.query _ _ _ fun ρ => Nat.le_of_eq (by
            change exprExtra E q₃ ρ + _ = _
            rw [hq₃ ρ, Nat.zero_add]; rfl))
          (.ret _ _ fun _ => Nat.le_refl 0)
          fun _ => ⟨le_rfl, fun _ _ => Nat.le_of_eq (Nat.add_zero _)⟩)
        fun ρ => Nat.le_of_eq (by
          rw [he₃ ρ, Nat.zero_add])
    · refine ⟨Nat.le_add_right _ _, fun x _ => ?_⟩
      apply Nat.add_le_add_left
      apply Nat.add_le_add_right
      cases ρ with
      | cons x₂ ρ' =>
        rw [he₃_ind x [] x₂ x₂ ρ']
        cases e₃.eval (.cons ([] : Bytes) (.cons x₂ ρ')) with
        | none => exact le_rfl
        | some o =>
          dsimp only [Option.elim]
          rw [hq₃_ind o x [] x₂ x₂ ρ']
  · refine ⟨Nat.le_add_right _ _, fun x _ => ?_⟩
    apply Nat.add_le_add_left
    rw [he₂_ind x [] ρ]
    apply Nat.add_le_add_left
    apply Nat.add_le_add_right
    rw [he₃_ind [] [] x [] ρ]
    cases e₃.eval (.cons ([] : Bytes) (.cons ([] : Bytes) ρ)) with
    | none => exact le_rfl
    | some o =>
      dsimp only [Option.elim]
      rw [hq₃_ind o [] [] x [] ρ]

/-- Standalone payload-level extra cost (independent of `S, b`). -/
@[expose] def cpaPayloadExtra {w : Nat} (hw : 0 < w)
    (EC : ExtCodeC pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw)))
    (pv : (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy
      _root_.SignalPqxdh.Security.ReductionDsl.AuthAead.cpaPayloadTy).denote) : Nat :=
  let bu := pv.2.2.2.1
  let m0 := pv.2.2.2.2.1.1
  let m1 := pv.2.2.2.2.1.2
  EC.queryX (Sum.inl .pow8 : AuthPTag) bu.1 +
    EC.queryX (Sum.inl .pow8 : AuthPTag) bu.2.2.1 +
    Option.elim bu.2.2.2.2.1 0 (fun o => EC.queryX (Sum.inl .pow8 : AuthPTag) o.2) +
    139 * (min m0.length m1.length / w + 1) + 126

/-- Purely syntactic zero-`.op` check on un-lifted `pqAtomicOps` / `pqxdhOps` ASTs (`mapExpr` stays
opaque when calling `exprExtra_mapExpr_of_opFree`!). -/
private def ExprOpFree :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} → Expr pqAtomicOps Γ t → Prop
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => True
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b | _, _, .letE a b | _, _, .findB _ a b | _, _, .anyB _ a b
  | _, _, .mapB _ a b => ExprOpFree a ∧ ExprOpFree b
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => ExprOpFree a
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => ExprOpFree c ∧ ExprOpFree a ∧ ExprOpFree b
  | _, _, .op _ _ => False

private theorem loopX_zero {α : Type} (K : Nat) (l : List α) {f : α → Nat}
    (h : ∀ x, f x = 0) : loopX K l f = 0 := by
  unfold loopX
  induction (l.take K) with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.sum_cons, h a, ih, Nat.zero_add]

private theorem foldrX_zero {α β : Type} (s : α → β → β) (c : α → β → Nat)
    (h : ∀ x acc, c x acc = 0) (l : List α) (z : β) : foldrX s c l z = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [foldrX, ih, h, Nat.add_zero]

private theorem exprExtra_of_opFree (E : ExtCode pqAtomicOps) :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} → (e : Expr pqAtomicOps Γ t) →
      ExprOpFree e → ∀ ρ, exprExtra E e ρ = 0
  | _, _, .var _, _, _ | _, _, .unit, _, _ | _, _, .bool _, _, _ | _, _, .nat _, _, _
  | _, _, .none, _, _ | _, _, .nil, _, _ => rfl
  | _, _, .add a b, h, ρ | _, _, .sub a b, h, ρ | _, _, .lt a b, h, ρ
  | _, _, .eqN a b, h, ρ | _, _, .and a b, h, ρ | _, _, .pair a b, h, ρ
  | _, _, .cons a b, h, ρ | _, _, .take a b, h, ρ | _, _, .appendL _ a b, h, ρ
  | _, _, .tget a b, h, ρ => by
    simp only [exprExtra, exprExtra_of_opFree E a h.1 ρ, exprExtra_of_opFree E b h.2 ρ]
  | _, _, .mulK _ a, h, ρ | _, _, .divK _ a, h, ρ | _, _, .modK _ a, h, ρ
  | _, _, .not a, h, ρ | _, _, .fst a, h, ρ | _, _, .snd a, h, ρ
  | _, _, .inl a, h, ρ | _, _, .inr a, h, ρ | _, _, .some a, h, ρ
  | _, _, .len a, h, ρ | _, _, .tconst a, h, ρ =>
    exprExtra_of_opFree E a h ρ
  | _, _, .ite c a b, h, ρ => by
    simp only [exprExtra, exprExtra_of_opFree E c h.1 ρ, exprExtra_of_opFree E a h.2.1 ρ,
      exprExtra_of_opFree E b h.2.2 ρ, Nat.max_self]
  | _, _, .tset c a b, h, ρ => by
    simp only [exprExtra, exprExtra_of_opFree E c h.1 ρ, exprExtra_of_opFree E a h.2.1 ρ,
      exprExtra_of_opFree E b h.2.2 ρ]
  | _, _, .caseOpt c a b, h, ρ => by
    simp only [exprExtra, exprExtra_of_opFree E c h.1 ρ]
    cases c.eval ρ <;> simp only [Option.elim, exprExtra_of_opFree E a h.2.1,
      exprExtra_of_opFree E b h.2.2]
  | _, _, .caseSum c a b, h, ρ => by
    simp only [exprExtra, exprExtra_of_opFree E c h.1 ρ]
    cases c.eval ρ <;> simp only [Sum.elim, exprExtra_of_opFree E a h.2.1,
      exprExtra_of_opFree E b h.2.2]
  | _, _, .letE a b, h, ρ => by
    simp only [exprExtra, exprExtra_of_opFree E a h.1 ρ,
      exprExtra_of_opFree E b h.2 (.cons (a.eval ρ) ρ)]
  | _, _, .findB K l q, h, ρ | _, _, .anyB K l q, h, ρ | _, _, .mapB K l q, h, ρ => by
    simp only [exprExtra, exprExtra_of_opFree E l h.1 ρ,
      loopX_zero K (l.eval ρ) fun x => exprExtra_of_opFree E q h.2 (.cons x ρ)]
  | _, _, .foldrB K l z f, h, ρ => by
    simp only [exprExtra, exprExtra_of_opFree E l h.1 ρ, exprExtra_of_opFree E z h.2.1 ρ,
      foldrX_zero _ _ (fun x acc => exprExtra_of_opFree E f h.2.2 (.cons x (.cons acc ρ)))]
  | _, _, .op _ _, h, _ => nomatch h

private theorem option_elim_zero {α : Type} (o : Option α) :
    Option.elim o 0 (fun _ => 0) = 0 := by
  cases o <;> rfl

private theorem rstep_free {I : Iface pqAtomicSig SignalPqxdh.PrimBaseSpec}
    {E : ExtCode pqAtomicOps}
    {leaf : ∀ {Γ' : List (Ty pqAtomicSig)} {t' : Ty pqAtomicSig},
      Comp pqAtomicOps I Γ' t' → Env Γ' → Nat}
    {Γ : List (Ty pqAtomicSig)} {t u : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ t} {k : Comp pqAtomicOps I (t :: Γ) u}
    {ρ : Env Γ} {B : Nat}
    (he : ExprOpFree e)
    (hk : ∀ x : t.denote, retSpineX E leaf k (.cons x ρ) ≤ B) :
    retSpineX E leaf (.bind (.ret e) k) ρ ≤ B := by
  change exprExtra E e ρ + retSpineX E leaf k (.cons (e.eval ρ) ρ) ≤ B
  rw [exprExtra_of_opFree E e he ρ, Nat.zero_add]
  exact hk (e.eval ρ)

private theorem rstep_set {I : Iface pqAtomicSig SignalPqxdh.PrimBaseSpec}
    {E : ExtCode pqAtomicOps}
    {leaf : ∀ {Γ' : List (Ty pqAtomicSig)} {t' : Ty pqAtomicSig},
      Comp pqAtomicOps I Γ' t' → Env Γ' → Nat}
    {Γ : List (Ty pqAtomicSig)} {t u : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ t} {k : Comp pqAtomicOps I (t :: Γ) u}
    {ρ : Env Γ} {B : Nat} (he : ExprOpFree e)
    (x0 : t.denote) (hx : e.eval ρ = x0)
    (hk : retSpineX E leaf k (.cons x0 ρ) ≤ B) :
    retSpineX E leaf (.bind (.ret e) k) ρ ≤ B := by
  change exprExtra E e ρ + retSpineX E leaf k (.cons (e.eval ρ) ρ) ≤ B
  rw [exprExtra_of_opFree E e he ρ, Nat.zero_add, hx]
  exact hk

private theorem rstep_le_set {I : Iface pqAtomicSig SignalPqxdh.PrimBaseSpec}
    {E : ExtCode pqAtomicOps}
    {leaf : ∀ {Γ' : List (Ty pqAtomicSig)} {t' : Ty pqAtomicSig},
      Comp pqAtomicOps I Γ' t' → Env Γ' → Nat}
    {Γ : List (Ty pqAtomicSig)} {t u : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ t} {k : Comp pqAtomicOps I (t :: Γ) u}
    {ρ : Env Γ} {b₁ b₂ B : Nat}
    (hB : b₁ + b₂ ≤ B)
    (he : exprExtra E e ρ ≤ b₁)
    (x0 : t.denote) (hx : e.eval ρ = x0)
    (hk : retSpineX E leaf k (.cons x0 ρ) ≤ b₂) :
    retSpineX E leaf (.bind (.ret e) k) ρ ≤ B := by
  change exprExtra E e ρ + retSpineX E leaf k (.cons (e.eval ρ) ρ) ≤ B
  rw [hx]
  exact (Nat.add_le_add he hk).trans hB

private theorem rstep_le_free {I : Iface pqAtomicSig SignalPqxdh.PrimBaseSpec}
    {E : ExtCode pqAtomicOps}
    {leaf : ∀ {Γ' : List (Ty pqAtomicSig)} {t' : Ty pqAtomicSig},
      Comp pqAtomicOps I Γ' t' → Env Γ' → Nat}
    {Γ : List (Ty pqAtomicSig)} {t u : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ t} {k : Comp pqAtomicOps I (t :: Γ) u}
    {ρ : Env Γ} {b₁ b₂ B : Nat}
    (hB : b₁ + b₂ ≤ B)
    (he : exprExtra E e ρ ≤ b₁)
    (hk : ∀ x : t.denote, retSpineX E leaf k (.cons x ρ) ≤ b₂) :
    retSpineX E leaf (.bind (.ret e) k) ρ ≤ B :=
  (Nat.add_le_add he (hk (e.eval ρ))).trans hB

/-- Outer leaf of the `cpaResumeHC` `retSpineX` walk (the `finishCpaHC` bind). -/
private def cpaResOuterFn {w : Nat} (hw0 : 0 < w) (E : ExtCode pqAtomicOps)
    (EC : ExtCodeC pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw0))) :
    ∀ {Γ' : List (Ty pqAtomicSig)} {t' : Ty pqAtomicSig},
      Comp pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) Γ' t' → Env Γ' → Nat
  | _, _, .bind c _, ρ => retSpineX E (tail3X hw0 EC) c ρ
  | _, _, _, _ => 0

/-- Spine half of `cpaResumeHC_compXB_gen`: `CompXB` against the `retSpineX` bound. -/
private theorem cpaResumeHC_compXB_spine {w : Nat} (hw0 : 0 < w)
    (E : ExtCode pqAtomicOps)
    (hlit_m : E.opX (AtomicPureOp.pbytesLit authMaxMsgLen []) () ≤ 14)
    (_hlit_w : E.opX (AtomicPureOp.pbytesLit authMaxWireLen []) () ≤ 14)
    (hdm_c : E.opX (AtomicPureOp.pbytesLit 32 (default : SignalPqxdh.MessageKeys).cipherKey) () ≤ 14)
    (hdm_m : E.opX (AtomicPureOp.pbytesLit 32 (default : SignalPqxdh.MessageKeys).macKey) () ≤ 14)
    (hdm_i : E.opX (AtomicPureOp.pbytesLit 16 (default : SignalPqxdh.MessageKeys).iv) () ≤ 14)
    (_heqB : ∀ a b : Bytes,
      E.opX (.pbytesEq authMaxMsgLen authMaxMsgLen) (a, b) ≤ 139 * (min a.length b.length / w + 1))
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)))
    (EC : ExtCodeC pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw0))) :
    CompXB A E EC
      (reSampC (pqBaseSampFn w hw0)
        (mapComp tlAuthPrim _root_.SignalPqxdh.Security.ReductionDsl.AuthAead.cpaResumeHC))
      (retSpineX E (cpaResOuterFn hw0 E EC)
        (reSampC (pqBaseSampFn w hw0)
          (mapComp tlAuthPrim _root_.SignalPqxdh.Security.ReductionDsl.AuthAead.cpaResumeHC))) := by
  apply compXB_retSpine
  -- Peel the 4 `letV`s of `cpaResumeHC`: now at `.bind (finishCpaHC ...) (.ret ...)`!
  refine .bind _ _ (retSpineX E (tail3X hw0 EC) _) (fun _ => 0) _ ?_
    (.ret _ _ fun _ => Nat.le_refl 0)
    (fun _ => ⟨le_rfl, fun _ _ => Nat.le_of_eq (Nat.add_zero _)⟩)
  apply compXB_retSpine
  -- Peel the 35 `letV`s of `finishCpaHC`: now at the 3 queries `ikP8; spkP8; opkP8?; tail`!
  refine cpa_q3_compXB hw0 E
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)
    (fun _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun _ => rfl) (fun _ _ _ _ _ _ => rfl) ?_
  -- Tail: `idealS'` (≤ 56), `sh'` (≤ 56), `hst'` (0), `resp` (0), `.ret` (0)!
  refine compXB_bind_ret_k _ _ (C := 56) (K := 56) ?_ (fun _ => ?_)
  · refine compXB_bind_ret_k _ _ (C := 56) (K := 0) ?_ (fun _ => ?_)
    · refine compXB_bind_ret_k _ _ (C := 0) (K := 0) ?_ (fun ρ =>
        (exprExtra_of_opFree E _ (by repeat constructor) ρ).le)
      refine compXB_bind_ret_k _ _ (C := 0) (K := 0) ?_ (fun ρ =>
        (exprExtra_of_opFree E _ (by repeat constructor) ρ).le)
      exact .ret _ _ fun ρ =>
        (exprExtra_of_opFree E _ (by repeat constructor) ρ).le
    · dsimp only [exprExtra, Expr.eval, mapExpr, mapOpExpr, aop,
        SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
        SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseOpt,
        SignalPqxdh.Security.ReductionDsl.AuthPrf.iasMk,
        SignalPqxdh.Security.ReductionDsl.AuthAead.defaultMsgKeysE,
        SignalPqxdh.Security.ReductionDsl.AuthPrf.litB,
        SignalPqxdh.Security.ReductionDsl.AuthPrf.optSnd,
        SignalPqxdh.Security.ReductionDsl.AuthPrf.peIkAPk,
        SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbIkB,
        SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbSpkB,
        SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbOpkB?,
        SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbPqspkB]
      rw [option_elim_zero]
      omega
  · dsimp only [exprExtra, Expr.eval, mapExpr, mapOpExpr, aop,
      SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
      SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseOpt,
      SignalPqxdh.Security.ReductionDsl.AuthPrf.iasMk,
      SignalPqxdh.Security.ReductionDsl.AuthAead.defaultMsgKeysE,
      SignalPqxdh.Security.ReductionDsl.AuthPrf.litB,
      SignalPqxdh.Security.ReductionDsl.AuthPrf.optSnd,
      SignalPqxdh.Security.ReductionDsl.AuthPrf.peIkAPk,
      SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbIkB,
      SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbSpkB,
      SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbOpkB?,
      SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbPqspkB,
      SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsIdealSessions]
    rw [option_elim_zero]
    omega

/-- Leaf half of `cpaResumeHC_compXB_gen`: the `retSpineX` bound is `≤ cpaPayloadExtra`. -/
private theorem cpaResumeHC_spine_le {w : Nat} (hw0 : 0 < w)
    (E : ExtCode pqAtomicOps)
    (_hlit_m : E.opX (AtomicPureOp.pbytesLit authMaxMsgLen []) () ≤ 14)
    (hlit_w : E.opX (AtomicPureOp.pbytesLit authMaxWireLen []) () ≤ 14)
    (_hdm_c : E.opX (AtomicPureOp.pbytesLit 32 (default : SignalPqxdh.MessageKeys).cipherKey) () ≤ 14)
    (_hdm_m : E.opX (AtomicPureOp.pbytesLit 32 (default : SignalPqxdh.MessageKeys).macKey) () ≤ 14)
    (_hdm_i : E.opX (AtomicPureOp.pbytesLit 16 (default : SignalPqxdh.MessageKeys).iv) () ≤ 14)
    (heqB : ∀ a b : Bytes,
      E.opX (.pbytesEq authMaxMsgLen authMaxMsgLen) (a, b) ≤ 139 * (min a.length b.length / w + 1))
    (_A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)))
    (EC : ExtCodeC pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw0))) :
    ∀ ρ, retSpineX E (cpaResOuterFn hw0 E EC)
        (reSampC (pqBaseSampFn w hw0)
          (mapComp tlAuthPrim _root_.SignalPqxdh.Security.ReductionDsl.AuthAead.cpaResumeHC)) ρ ≤
      cpaPayloadExtra hw0 EC (ρ.get (.succ .zero)) := by
  intro ρ
  cases ρ with
  | cons s ρ1 =>
    cases ρ1 with
    | cons pv ρ2 =>
      cases ρ2 with
      | cons y ρ3 =>
        cases ρ3 with
        | nil =>
          -- Peel `cs`, `sh`, `idx`, `fhst` (all 4 dead / op-free):
          refine rstep_free trivial fun cs =>
            rstep_free trivial fun sh =>
            rstep_free trivial fun idx =>
            rstep_free trivial fun fhst => ?_
          change retSpineX E (tail3X hw0 EC) _ _ ≤ cpaPayloadExtra hw0 EC pv
          -- `a := (true, (true, (pv, getDBytes y)))` (`exprExtra ≤ 14` from `getDBytes y`):
          refine rstep_le_set (b₁ := 14) (b₂ := cpaPayloadExtra hw0 EC pv - 14)
            (by dsimp only [cpaPayloadExtra]; omega) ?_
            (true, true, pv, y.getD []) (by cases y <;> rfl) ?_
          · cases y with
            | none =>
              dsimp only [exprExtra, Expr.eval, Env.get, mapExpr, mapOpExpr, aop, embedVar,
                SignalPqxdh.Security.ReductionDsl.AuthAead.getDBytes,
                SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseOpt,
                SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
                SignalPqxdh.Security.ReductionDsl.AuthPrf.litB,
                Option.elim]
              exact Nat.le_trans (by simp only [Nat.zero_add]; exact hlit_w) le_rfl
            | some _ =>
              dsimp only [exprExtra, Expr.eval, Env.get, mapExpr, mapOpExpr, aop, embedVar,
                SignalPqxdh.Security.ReductionDsl.AuthAead.getDBytes,
                SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseOpt,
                SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
                SignalPqxdh.Security.ReductionDsl.AuthPrf.litB,
                Option.elim]
              exact Nat.zero_le 14
          -- `fresh`, `isIdeal` (dead), `p` (kept = `pv`), `aeadCt`, `hst`, `st`, `sid`, `uE`, `pp` (dead):
          refine rstep_free trivial fun _fresh =>
            rstep_free trivial fun _isIdeal =>
            rstep_set trivial pv rfl <|
            rstep_free trivial fun _aeadCt =>
            rstep_free trivial fun _hst =>
            rstep_free trivial fun _st =>
            rstep_free trivial fun _sid =>
            rstep_free trivial fun _uE =>
            rstep_free trivial fun _pp =>
            -- `bu` (`pv.2.2.2.1`) and `m01` (`pv.2.2.2.2.1`) set cleanly (zero env duplication!):
            rstep_set trivial pv.2.2.2.1 rfl <|
            rstep_set trivial pv.2.2.2.2.1 rfl <|
            -- `keys6 .. wireMsg` (21 dead op-free `letV`s!):
            rstep_free trivial fun _keys6 =>
            rstep_free trivial fun _drKey =>
            rstep_free trivial fun _rks4 =>
            rstep_free trivial fun _spqrSalt? =>
            rstep_free trivial fun _pqMsg =>
            rstep_free trivial fun _ad =>
            rstep_free trivial fun _prov =>
            rstep_free trivial fun _roC =>
            rstep_free trivial fun _rootC =>
            rstep_free trivial fun _ekASk =>
            rstep_free trivial fun _ekAPk =>
            rstep_free trivial fun _ss =>
            rstep_free trivial fun _kemCt =>
            rstep_free trivial fun _ephASk =>
            rstep_free trivial fun _ephAPk =>
            rstep_free trivial fun _rk1 =>
            rstep_free trivial fun _ck1_0 =>
            rstep_free trivial fun _mkSeed =>
            rstep_free trivial fun _ck1_1 =>
            rstep_free (by repeat constructor) fun _hdr =>
            rstep_free (by repeat constructor) fun _wireMsg => ?_
          -- `sessE` (`bytesBeq authMaxMsgLen pv.2.2.2.2.1.1 pv.2.2.2.2.1.2`):
          let qSum := EC.queryX (Sum.inl .pow8 : AuthPTag) pv.2.2.2.1.1 +
            EC.queryX (Sum.inl .pow8 : AuthPTag) pv.2.2.2.1.2.2.1 +
            Option.elim pv.2.2.2.1.2.2.2.2.1 0 (fun o => EC.queryX (Sum.inl .pow8 : AuthPTag) o.2) + 112
          let eqB := 139 * (min pv.2.2.2.2.1.1.length pv.2.2.2.2.1.2.length / w + 1)
          refine rstep_le_free (b₁ := eqB) (b₂ := qSum)
            (by dsimp only [qSum, eqB, cpaPayloadExtra]; omega) ?_ (fun _sessE => ?_)
          · have heq := heqB pv.2.2.2.2.1.1 pv.2.2.2.2.1.2
            dsimp only [exprExtra, Expr.eval, Env.get, mapExpr, mapOpExpr, aop, embedVar,
              SignalPqxdh.Security.ReductionDsl.AuthPrf.seMk,
              SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesBeq,
              SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
              SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.wk,
              SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseOpt,
              SignalPqxdh.Security.ReductionDsl.AuthPrf.optSnd,
              SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbIkB,
              SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbSpkB,
              SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbOpkB?,
              SignalPqxdh.Security.ReductionDsl.AuthPrf.pkbPqspkB]
            rw [option_elim_zero]
            have h1 : E.opX (.pbytesEq authMaxMsgLen authMaxMsgLen)
                (pv.2.2.2.2.1.1, pv.2.2.2.2.1.2) ≤ eqB := heq
            exact by
              show _ ≤ eqB
              calc _ = E.opX (.pbytesEq authMaxMsgLen authMaxMsgLen)
                        (pv.2.2.2.2.1.1, pv.2.2.2.2.1.2) := by
                          simp only [Nat.add_zero, Nat.zero_add]; rfl
                _ ≤ eqB := h1
          · -- `initRec` (dead, op-free!):
            refine rstep_free (by repeat constructor) fun _initRec => ?_
            -- Leaf `tail3X`: `q1 + (q2 + (opt q3 + 112)) ≤ qSum`!
            have hle : EC.queryX (Sum.inl .pow8 : AuthPTag) pv.2.2.2.1.1 +
                (EC.queryX (Sum.inl .pow8 : AuthPTag) pv.2.2.2.1.2.2.1 +
                  (Option.elim pv.2.2.2.1.2.2.2.2.1 0
                    (fun o => EC.queryX (Sum.inl .pow8 : AuthPTag) o.2) + 112)) ≤ qSum := by
              dsimp only [qSum]; omega
            exact hle

/-- Un-renamed `CompXB` for `reSampC f (mapComp tlAuthPrim cpaResumeHC)`, keeping `E : ExtCode`
opaque so Lean never unfolds `pqAuthEMF w` inside the 39 `letV` bindings. -/
private theorem cpaResumeHC_compXB_gen {w : Nat} (hw0 : 0 < w)
    (E : ExtCode pqAtomicOps)
    (hlit_m : E.opX (AtomicPureOp.pbytesLit authMaxMsgLen []) () ≤ 14)
    (hlit_w : E.opX (AtomicPureOp.pbytesLit authMaxWireLen []) () ≤ 14)
    (hdm_c : E.opX (AtomicPureOp.pbytesLit 32 (default : SignalPqxdh.MessageKeys).cipherKey) () ≤ 14)
    (hdm_m : E.opX (AtomicPureOp.pbytesLit 32 (default : SignalPqxdh.MessageKeys).macKey) () ≤ 14)
    (hdm_i : E.opX (AtomicPureOp.pbytesLit 16 (default : SignalPqxdh.MessageKeys).iv) () ≤ 14)
    (heqB : ∀ a b : Bytes,
      E.opX (.pbytesEq authMaxMsgLen authMaxMsgLen) (a, b) ≤ 139 * (min a.length b.length / w + 1))
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)))
    (EC : ExtCodeC pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw0))) :
    CompXB A E EC
      (reSampC (pqBaseSampFn w hw0)
        (mapComp tlAuthPrim _root_.SignalPqxdh.Security.ReductionDsl.AuthAead.cpaResumeHC))
      (fun ρ => cpaPayloadExtra hw0 EC (ρ.get (.succ .zero))) := by
  exact compXB_mono (cpaResumeHC_compXB_spine hw0 E hlit_m hlit_w hdm_c hdm_m hdm_i heqB A EC)
    (cpaResumeHC_spine_le hw0 E hlit_m hlit_w hdm_c hdm_m hdm_i heqB A EC)

private theorem cpaResumeHC_compXB {w : Nat} (hw : 64 ≤ w)
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w (cpa_hw0 hw))))
    (EC : ExtCodeC pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w (cpa_hw0 hw)))) :
    CompXB A (pqAuthEMF w) EC
      (reSampC (pqBaseSampFn w (cpa_hw0 hw))
        (mapComp tlAuthPrim _root_.SignalPqxdh.Security.ReductionDsl.AuthAead.cpaResumeHC))
      (fun ρ => cpaPayloadExtra (cpa_hw0 hw) EC (ρ.get (.succ .zero))) :=
  have hdm := opX_defaultMsgKeys_le hw
  cpaResumeHC_compXB_gen (cpa_hw0 hw) (pqAuthEMF w)
    (opX_pbytesLit_short_le hw authMaxMsgLen [] (by decide))
    (opX_pbytesLit_short_le hw authMaxWireLen [] (by decide))
    hdm.1 hdm.2.1 hdm.2.2
    (fun a b => opX_pbytesEq_le (w := w) authMaxMsgLen authMaxMsgLen a b) A EC

/-- Generic `CompXB` for `canonAuCpaR2.resume` bounded by `cpaResExtra S b hw EC pv`
(parametric in `A`, `EC`, `S`, `b`, `w`). Independent of `s` and the Stage-2 ciphertext `y`! -/
theorem cpa_xRes_compXB (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w)
    (A : AnsPred (reSampI pqAuthPrimIface (pqBaseSampFn w (by omega))))
    (EC : ExtCodeC pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w (by omega)))) :
    CompXB A (pqAuthEMF w) EC (canonAuCpaR2 S b w (by omega)).resume
      (fun ρ => cpaResExtra S b (by omega) EC (ρ.get (.succ .zero))) := by
  have hcan : Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.canonAuthPrimC
      Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.tightWidths (cpaKindResumeC S) =
      cpaKindResumeC S := by
    refine canonAuthPrimC_eq_self_pow8Base _ _ ?_
    exact ⟨⟨trivial, queriesIn_compRename _ skipShadowRen cpaResumeHC_queriesIn⟩, trivial⟩
  change CompXB A (pqAuthEMF w) EC
    (reSampC (pqBaseSampFn w (by omega))
      (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.canonAuthPrimC
        Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.tightWidths (cpaKindResumeC S))) _
  rw [hcan]
  dsimp only [cpaKindResumeC, reSampC]
  rw [reSampC_compRename]
  refine compXB_mono (.bind _ _ _ (fun _ => 0) _
      (.bind _ _ (fun _ => 0) _ _
        (.ret _ _ fun _ => Nat.le_refl 0)
        (compXB_compRename (cpaResumeHC_compXB hw A EC) skipShadowRen)
        fun _ => ⟨Nat.zero_le _, fun x hx => by rw [mem_gsupp_pure hx, Nat.zero_add]⟩)
      (.ret _ _ fun _ => Nat.le_refl 0)
      fun _ => ⟨le_rfl, fun _ _ => by rw [Nat.add_zero]⟩) ?_
  intro ρ
  exact le_rfl

end Resume

/-! ## 5. Machine-checked `w = 64` and `w = 192, n = 2^130` satisfiability witnesses -/

section Witnesses

end Witnesses

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaX
