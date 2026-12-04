/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLevQ -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.GsuppFits

/-!
# Level-Preserving Post Checker (`AuthSigValLevQN`)

Untrusted proof module (`std3` axioms only).

`AuthSigValLevQ.checkCompPostQ` normalises the evaluated shape with `tyLevNormL4` before comparing
it with the post. Its soundness therefore only gives `ValLev 0 0 0 L4 post v`, so the `L1 .. L3`
coefficients are lost. This module adds a variant that keeps them:

* `BLen.leBN a b := a.leB b || a.normL4.leB b`, and its tree lift `tyLevLeBN`. Under
  `L1 + L2 + L3 ≤ L4`, either disjunct implies `a.eval ≤ b.eval` at the same levels.
* `checkCompPostQN`: `evalCompLevQ` result `tyLevLeBN` post (no normalisation).
* `CheckPostGenQN`: the structured certificate tree (`leaf` / `bind` / `letExpr` / `ite` /
  `caseSum`), with `rename`, `sound` (conclusion `ValLev L1 L2 L3 L4 post v`), and
  `checkPostGenQN_dispatchAuthQ`.
* `tyLevNoL123` and `valLev_zero_of_noL123`: on a shape with no `L1 .. L3` coefficients,
  `ValLev L1 L2 L3 L4` gives `ValLev 0 0 0 L4`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLevQN

open _root_.ReductionDsl (AtomicSort Comp Env Expr Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (BaseLev BLen EnvLev EnvLev_cons
  EnvLevShp evalExprLev evalExprLev_rename evalExprLev_sound TyLev ValLev)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLevQ (QOut QOutSound evalCompLevQ
  evalCompLevQ_rename evalCompLevQ_sound)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (dispatchAuthQ)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename)

/-! ## 1. Level-preserving order -/

/-- `a ≤ b` either coefficient-wise or after `L4`-normalising `a`. -/
@[expose] def BLen.leBN (a b : BLen) : Bool := a.leB b || a.normL4.leB b

theorem BLen.eval_le_of_leBN {L1 L2 L3 L4 : ℕ} (hsum : L1 + L2 + L3 ≤ L4) {a b : BLen}
    (h : BLen.leBN a b = true) : a.eval L1 L2 L3 L4 ≤ b.eval L1 L2 L3 L4 := by
  unfold BLen.leBN at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.BLen.eval_le_of_leB h _ _ _ _
  · exact le_trans
      (Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.BLen.eval_le_normL4 hsum a)
      (Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.BLen.eval_le_of_leB h _ _ _ _)

@[expose] def baseLevLeBN : (s : AtomicSort) → BaseLev s → BaseLev s → Bool
  | .pbytes _, a, b => BLen.leBN a b
  | .bytes _, a, b => BLen.leBN a b
  | .pu32, _, _ | .u8, _, _ | .u32, _, _ | .u64, _, _ | .bv128, _, _ | .bv256, _, _
  | .bv512, _, _ | .fin _, _, _ | .pk, _, _ | .idKey, _, _ | .plain, _, _
  | .pt, _, _ | .ghostSt, _, _ | .binSt, _, _ => true

@[expose] def tyLevLeBN : (t : Ty pqAtomicSig) → TyLev t → TyLev t → Bool
  | .base s, a, b => baseLevLeBN s a b
  | .unit, _, _ | .bool, _, _ => true
  | .nat, a, b => !b || a
  | .opt t, a, b => tyLevLeBN t a b
  | .prod t u, a, b => tyLevLeBN t a.1 b.1 && tyLevLeBN u a.2 b.2
  | .sum t u, a, b => tyLevLeBN t a.1 b.1 && tyLevLeBN u a.2 b.2
  | .list t, a, b => tyLevLeBN t a b
  | .tbl t, a, b => tyLevLeBN t a b

theorem valLev_of_leBN {L1 L2 L3 L4 : ℕ} (hsum : L1 + L2 + L3 ≤ L4) :
    ∀ (t : Ty pqAtomicSig) (a b : TyLev t) {v : t.denote},
      tyLevLeBN t a b = true → ValLev L1 L2 L3 L4 t a v → ValLev L1 L2 L3 L4 t b v
  | .base s, a, b, v, hle, hv => by
      cases s <;> first | exact hv | exact le_trans hv (BLen.eval_le_of_leBN hsum hle)
  | .unit, _, _, _, _, _ | .bool, _, _, _, _, _ => trivial
  | .nat, a, b, _, hle, hv => fun hb => by subst hb; simp [tyLevLeBN] at hle; exact hv hle
  | .opt _, _, _, none, _, _ => trivial
  | .opt t, a, b, some _, hle, hv => valLev_of_leBN hsum t a b hle hv
  | .prod t u, a, b, _, hle, hv => by
      simp only [tyLevLeBN, Bool.and_eq_true] at hle
      exact ⟨valLev_of_leBN hsum t a.1 b.1 hle.1 hv.1, valLev_of_leBN hsum u a.2 b.2 hle.2 hv.2⟩
  | .sum t _, a, b, .inl _, hle, hv => by
      simp only [tyLevLeBN, Bool.and_eq_true] at hle
      exact valLev_of_leBN hsum t a.1 b.1 hle.1 hv
  | .sum _ u, a, b, .inr _, hle, hv => by
      simp only [tyLevLeBN, Bool.and_eq_true] at hle
      exact valLev_of_leBN hsum u a.2 b.2 hle.2 hv
  | .list t, a, b, _, hle, hv => fun x hx => valLev_of_leBN hsum t a b hle (hv x hx)
  | .tbl t, a, b, _, hle, hv => fun i => valLev_of_leBN hsum t a b hle (hv i)

/-! ## 2. Shapes with no `L1 .. L3` coefficients -/

@[expose] def BLen.noL123 (b : BLen) : Bool := Nat.beq b.k1 0 && Nat.beq b.k2 0 && Nat.beq b.k3 0

@[expose] def baseLevNoL123 : (s : AtomicSort) → BaseLev s → Bool
  | .pbytes _, b => BLen.noL123 b
  | .bytes _, b => BLen.noL123 b
  | .pu32, _ | .u8, _ | .u32, _ | .u64, _ | .bv128, _ | .bv256, _ | .bv512, _
  | .fin _, _ | .pk, _ | .idKey, _ | .plain, _ | .pt, _ | .ghostSt, _ | .binSt, _ => true

@[expose] def tyLevNoL123 : (t : Ty pqAtomicSig) → TyLev t → Bool
  | .base s, a => baseLevNoL123 s a
  | .unit, _ | .bool, _ | .nat, _ => true
  | .opt t, a => tyLevNoL123 t a
  | .prod t u, a => tyLevNoL123 t a.1 && tyLevNoL123 u a.2
  | .sum t u, a => tyLevNoL123 t a.1 && tyLevNoL123 u a.2
  | .list t, a => tyLevNoL123 t a
  | .tbl t, a => tyLevNoL123 t a

theorem BLen.eval_of_noL123 {L1 L2 L3 L4 : ℕ} {b : BLen} (h : BLen.noL123 b = true) :
    b.eval L1 L2 L3 L4 = b.eval 0 0 0 L4 := by
  simp only [BLen.noL123, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  simp only [Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.BLen.eval, h1, h2, h3]
  omega

theorem valLev_zero_of_noL123 {L1 L2 L3 L4 : ℕ} :
    ∀ (t : Ty pqAtomicSig) (sh : TyLev t) {v : t.denote},
      tyLevNoL123 t sh = true → ValLev L1 L2 L3 L4 t sh v → ValLev 0 0 0 L4 t sh v
  | .base s, sh, v, hn, hv => by
      cases s <;> first | exact hv | exact le_of_le_of_eq hv (BLen.eval_of_noL123 hn)
  | .unit, _, _, _, _ | .bool, _, _, _, _ => trivial
  | .nat, _, _, _, hv => hv
  | .opt _, _, none, _, _ => trivial
  | .opt t, sh, some _, hn, hv => valLev_zero_of_noL123 t sh hn hv
  | .prod t u, sh, _, hn, hv => by
      simp only [tyLevNoL123, Bool.and_eq_true] at hn
      exact ⟨valLev_zero_of_noL123 t sh.1 hn.1 hv.1, valLev_zero_of_noL123 u sh.2 hn.2 hv.2⟩
  | .sum t _, sh, .inl _, hn, hv => by
      simp only [tyLevNoL123, Bool.and_eq_true] at hn
      exact valLev_zero_of_noL123 t sh.1 hn.1 hv
  | .sum _ u, sh, .inr _, hn, hv => by
      simp only [tyLevNoL123, Bool.and_eq_true] at hn
      exact valLev_zero_of_noL123 u sh.2 hn.2 hv
  | .list t, sh, _, hn, hv => fun x hx => valLev_zero_of_noL123 t sh hn (hv x hx)
  | .tbl t, sh, _, hn, hv => fun i => valLev_zero_of_noL123 t sh hn (hv i)

/-! ## 3. Leaf checker -/

/-- Post-shape check without `L4`-normalisation: `evalCompLevQ` result `tyLevLeBN` post. -/
@[expose] def checkCompPostQN (qOut : QOut) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (sh : EnvLevShp Γ) (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) (post : TyLev t) : Bool :=
  match evalCompLevQ qOut sh c with
  | some sc => tyLevLeBN t sc post
  | none => false

theorem checkCompPostQN_sound {L1 L2 L3 L4 : ℕ} (hL200 : L1 + L2 + L3 + L4 ≤ 2 ^ 194)
    (hsum : L1 + L2 + L3 ≤ L4) (A : AnsPred pqAuthSigAndDdhIface) (qOut : QOut)
    (hQ : QOutSound L1 L2 L3 L4 A qOut)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t)
    (sh : EnvLevShp Γ) (post : TyLev t) (ρ : Env Γ)
    (hchk : checkCompPostQN qOut sh c post = true) (hρ : EnvLev L1 L2 L3 L4 sh ρ) :
    ∀ v ∈ gsupp pqAuthSigAndDdhIface A (wireEval c ρ), ValLev L1 L2 L3 L4 t post v := by
  unfold checkCompPostQN at hchk
  rcases hc : evalCompLevQ qOut sh c with _ | sc
  · rw [hc] at hchk; cases hchk
  · rw [hc] at hchk
    intro v hv
    exact valLev_of_leBN hsum t _ post hchk
      (evalCompLevQ_sound hL200 hsum A qOut hQ c sh ρ hc hρ v hv)

theorem checkCompPostQN_rename (qOut : QOut)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t)
    {Δ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, Var Γ a → Var Δ a)
    (shΓ : EnvLevShp Γ) (shΔ : EnvLevShp Δ)
    (h : ∀ {a} (v : Var Γ a), shΔ.get (ξ v) = shΓ.get v) (post : TyLev t) :
    checkCompPostQN qOut shΔ (compRename ξ c) post = checkCompPostQN qOut shΓ c post := by
  unfold checkCompPostQN
  rw [evalCompLevQ_rename qOut c ξ shΓ shΔ h]

/-! ## 4. Structured certificates -/

/-- Structured `checkCompPostQN` certificate tree (`bind` / `letExpr` / `ite` / `caseSum`). -/
inductive CheckPostGenQN (qOut : QOut) :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    EnvLevShp Γ → Comp pqAtomicOps pqAuthSigAndDdhIface Γ t → TyLev t → Prop
  | leaf {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {sh : EnvLevShp Γ}
      {c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t} {post : TyLev t} :
      checkCompPostQN qOut sh c post = true → CheckPostGenQN qOut sh c post
  | bind {Γ : List (Ty pqAtomicSig)} {t0 t : Ty pqAtomicSig} {sh : EnvLevShp Γ}
      {c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t0}
      {k : Comp pqAtomicOps pqAuthSigAndDdhIface (t0 :: Γ) t}
      {mid : TyLev t0} {post : TyLev t} :
      CheckPostGenQN qOut sh c mid →
      CheckPostGenQN qOut (.cons mid sh) k post →
      CheckPostGenQN qOut sh (.bind c k) post
  | letExpr {Γ : List (Ty pqAtomicSig)} {t0 t : Ty pqAtomicSig} {sh : EnvLevShp Γ}
      {e : Expr pqAtomicOps Γ t0} {se : TyLev t0}
      {k : Comp pqAtomicOps pqAuthSigAndDdhIface (t0 :: Γ) t} {post : TyLev t} :
      evalExprLev sh e = some se →
      CheckPostGenQN qOut (.cons se sh) k post →
      CheckPostGenQN qOut sh (.bind (.ret e) k) post
  | ite {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {sh : EnvLevShp Γ}
      {b : Expr pqAtomicOps Γ .bool}
      {c d : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t} {post : TyLev t} :
      evalExprLev sh b = some () →
      CheckPostGenQN qOut sh c post →
      CheckPostGenQN qOut sh d post →
      CheckPostGenQN qOut sh (.ite b c d) post
  | caseSum {Γ : List (Ty pqAtomicSig)} {t1 t2 t : Ty pqAtomicSig} {sh : EnvLevShp Γ}
      {e : Expr pqAtomicOps Γ (.sum t1 t2)} {s1 : TyLev t1} {s2 : TyLev t2}
      {l : Comp pqAtomicOps pqAuthSigAndDdhIface (t1 :: Γ) t}
      {r : Comp pqAtomicOps pqAuthSigAndDdhIface (t2 :: Γ) t} {post : TyLev t} :
      evalExprLev sh e = some (s1, s2) →
      CheckPostGenQN qOut (.cons s1 sh) l post →
      CheckPostGenQN qOut (.cons s2 sh) r post →
      CheckPostGenQN qOut sh (.caseSum e l r) post

private theorem envLevShp_get_liftRenQN {Γ Δ : List (Ty pqAtomicSig)} (t0 : Ty pqAtomicSig)
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (s0 : TyLev t0) (shΓ : EnvLevShp Γ) (shΔ : EnvLevShp Δ)
    (h : ∀ {a} (v : Var Γ a), shΔ.get (ξ v) = shΓ.get v) :
    ∀ {a} (v : Var (t0 :: Γ) a),
      (EnvLevShp.cons (t := t0) s0 shΔ).get
        (Computational.Proofs.SignalPqxdh.AtomicLift.liftRen ξ v) =
      (EnvLevShp.cons (t := t0) s0 shΓ).get v
  | _, .zero => rfl
  | _, .succ v => h v

theorem CheckPostGenQN.rename {qOut : QOut}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {shΓ : EnvLevShp Γ}
    {c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t} {post : TyLev t}
    (hc : CheckPostGenQN qOut shΓ c post) :
    ∀ {Δ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, Var Γ a → Var Δ a) (shΔ : EnvLevShp Δ),
      (∀ {a} (v : Var Γ a), shΔ.get (ξ v) = shΓ.get v) →
      CheckPostGenQN qOut shΔ (compRename ξ c) post := by
  induction hc with
  | @leaf _ _ sh0 c0 post0 h =>
      intro Δ ξ shΔ hξ
      exact .leaf (by rw [checkCompPostQN_rename qOut c0 ξ sh0 shΔ hξ post0]; exact h)
  | @bind _ t0 _ _ _ _ mid _ _ _ ihc ihk =>
      intro Δ ξ shΔ hξ
      exact .bind (ihc ξ shΔ hξ)
        (ihk _ (.cons mid shΔ) (envLevShp_get_liftRenQN t0 ξ mid _ shΔ hξ))
  | @letExpr _ t0 _ _ _ se _ _ he _ ihk =>
      intro Δ ξ shΔ hξ
      exact .letExpr (by rw [evalExprLev_rename _ ξ _ shΔ hξ]; exact he)
        (ihk _ (.cons se shΔ) (envLevShp_get_liftRenQN t0 ξ se _ shΔ hξ))
  | ite hb _ _ ihc ihd =>
      intro Δ ξ shΔ hξ
      exact .ite (by rw [evalExprLev_rename _ ξ _ shΔ hξ]; exact hb) (ihc ξ shΔ hξ) (ihd ξ shΔ hξ)
  | @caseSum _ t1 t2 _ _ _ s1 s2 _ _ _ he _ _ ihl ihr =>
      intro Δ ξ shΔ hξ
      exact .caseSum (by rw [evalExprLev_rename _ ξ _ shΔ hξ]; exact he)
        (ihl _ (.cons s1 shΔ) (envLevShp_get_liftRenQN t1 ξ s1 _ shΔ hξ))
        (ihr _ (.cons s2 shΔ) (envLevShp_get_liftRenQN t2 ξ s2 _ shΔ hξ))

/-- `CheckPostGenQN` soundness over `gsupp A` under `QOutSound`, at the input levels. -/
theorem CheckPostGenQN.sound {L1 L2 L3 L4 : ℕ} (hL200 : L1 + L2 + L3 + L4 ≤ 2 ^ 194)
    (hsum : L1 + L2 + L3 ≤ L4) (A : AnsPred pqAuthSigAndDdhIface) {qOut : QOut}
    (hQ : QOutSound L1 L2 L3 L4 A qOut)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {sh : EnvLevShp Γ} {c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t} {post : TyLev t}
    (hchk : CheckPostGenQN qOut sh c post) :
    ∀ (ρ : Env Γ), EnvLev L1 L2 L3 L4 sh ρ →
      ∀ v ∈ gsupp pqAuthSigAndDdhIface A (wireEval c ρ), ValLev L1 L2 L3 L4 t post v := by
  induction hchk with
  | leaf h =>
      intro ρ hlev
      exact checkCompPostQN_sound hL200 hsum A qOut hQ _ _ _ ρ h hlev
  | @bind _ t0 _ _ c k mid _ _ _ ihc ihk =>
      intro ρ hlev v hv
      obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv
      exact ihk (.cons x ρ) (EnvLev_cons (ihc ρ hlev x hx) hlev) v hv'
  | letExpr he _ ihk =>
      intro ρ hlev v hv
      obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv
      rw [mem_gsupp_pure hx] at hv'
      exact ihk _ (EnvLev_cons (evalExprLev_sound hL200 hsum _ _ ρ he hlev) hlev) v hv'
  | @ite _ _ _ b _ _ _ _ _ _ ihc ihd =>
      intro ρ hlev v hv
      simp only [wireEval] at hv
      cases hbv : Expr.eval b ρ
      · simp only [hbv, Bool.false_eq_true, ↓reduceIte] at hv
        exact ihd ρ hlev v hv
      · simp only [hbv, ↓reduceIte] at hv
        exact ihc ρ hlev v hv
  | @caseSum _ _ _ _ _ e _ _ _ _ _ he _ _ ihl ihr =>
      intro ρ hlev v hv
      have hve := evalExprLev_sound hL200 hsum _ _ ρ he hlev
      simp only [wireEval] at hv
      rcases hex : Expr.eval e ρ with x | y
      · rw [hex] at hve hv
        exact ihl (.cons x ρ) (EnvLev_cons hve hlev) v hv
      · rw [hex] at hve hv
        exact ihr (.cons y ρ) (EnvLev_cons hve hlev) v hv

/-- Closes the variable-lookup side condition of `CheckPostGenQN.rename` for the `dispatchAuthQ`
weakening (three-variable context). -/
local macro "dispGetQN" : tactic =>
  `(tactic| (intro _ v
             cases v with
             | zero => rfl
             | succ v =>
               cases v with
               | zero => rfl
               | succ v =>
                 cases v with
                 | zero => rfl
                 | succ v => nomatch v))

/-- Splits `CheckPostGenQN` across `dispatchAuthQ` (any state type) and strips the
`compRename`s. -/
theorem checkPostGenQN_dispatchAuthQ {qOut : QOut}
    {out σ : Ty pqAtomicSig} {stShp : TyLev σ}
    {qShp : TyLev
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authQueryAtomicTy}
    {post : TyLev out}
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12}
    (h1 : CheckPostGenQN qOut (.cons qShp.1 (.cons stShp (.cons qShp .nil))) a1 post)
    (h2 : CheckPostGenQN qOut (.cons qShp.2.1 (.cons stShp (.cons qShp .nil))) a2 post)
    (h3 : CheckPostGenQN qOut (.cons qShp.2.2.1 (.cons stShp (.cons qShp .nil))) a3 post)
    (h4 : CheckPostGenQN qOut (.cons qShp.2.2.2.1 (.cons stShp (.cons qShp .nil))) a4 post)
    (h5 : CheckPostGenQN qOut (.cons qShp.2.2.2.2.1 (.cons stShp (.cons qShp .nil))) a5 post)
    (h6 : CheckPostGenQN qOut (.cons qShp.2.2.2.2.2.1 (.cons stShp (.cons qShp .nil))) a6 post)
    (h7 : CheckPostGenQN qOut (.cons qShp.2.2.2.2.2.2.1 (.cons stShp (.cons qShp .nil))) a7 post)
    (h8 : CheckPostGenQN qOut (.cons qShp.2.2.2.2.2.2.2.1 (.cons stShp (.cons qShp .nil))) a8
      post)
    (h9 : CheckPostGenQN qOut (.cons qShp.2.2.2.2.2.2.2.2.1 (.cons stShp (.cons qShp .nil))) a9
      post)
    (h10 : CheckPostGenQN qOut (.cons qShp.2.2.2.2.2.2.2.2.2.1 (.cons stShp (.cons qShp .nil)))
      a10 post)
    (h11 : CheckPostGenQN qOut
      (.cons qShp.2.2.2.2.2.2.2.2.2.2.1 (.cons stShp (.cons qShp .nil))) a11 post)
    (h12 : CheckPostGenQN qOut
      (.cons qShp.2.2.2.2.2.2.2.2.2.2.2 (.cons stShp (.cons qShp .nil))) a12 post) :
    CheckPostGenQN qOut (.cons stShp (.cons qShp .nil))
      (dispatchAuthQ .v1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) post := by
  dsimp only [dispatchAuthQ]
  refine .caseSum rfl h1 (.caseSum rfl ?_ (.caseSum rfl ?_
    (.caseSum rfl ?_ (.caseSum rfl ?_ (.caseSum rfl ?_
    (.caseSum rfl ?_ (.caseSum rfl ?_ (.caseSum rfl ?_
    (.caseSum rfl ?_ (.caseSum rfl ?_ ?_))))))))))
  all_goals
    first
    | exact h2.rename _ _ (by dispGetQN)
    | exact h3.rename _ _ (by dispGetQN)
    | exact h4.rename _ _ (by dispGetQN)
    | exact h5.rename _ _ (by dispGetQN)
    | exact h6.rename _ _ (by dispGetQN)
    | exact h7.rename _ _ (by dispGetQN)
    | exact h8.rename _ _ (by dispGetQN)
    | exact h9.rename _ _ (by dispGetQN)
    | exact h10.rename _ _ (by dispGetQN)
    | exact h11.rename _ _ (by dispGetQN)
    | exact h12.rename _ _ (by dispGetQN)

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLevQN
