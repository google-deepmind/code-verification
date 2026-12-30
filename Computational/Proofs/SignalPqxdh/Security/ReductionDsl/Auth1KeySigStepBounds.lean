/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeySigTotals
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeProofs
public import Computational.Proofs.SignalPqxdh.CostedTablesCompat -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeySig -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeySigBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeGapDhProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh
meta import Lean.Elab.Tactic.Basic

/-!
# Step-Level Bounds for the One-Key `Auth` Sig Program

**Checked by Lean.** Composes the dispatch-layer bounds of `Auth1KeySigBounds` with context-generic
bounds on `a1gStepC` into total cost and query bounds for `sigAuth1KeyProg`.
-/

public section

set_option autoImplicit false

namespace SignalPqxdh.Security.ReductionDsl.AuthHs

open _root_.ReductionDsl hiding
  B PTag U32 bundleOfV bundleT bundleV dhSecretsT drKeyOfV drKeyT drKeyV hdrOfV hdrT hdrV
  keyIndCodec keyIndQT keyIndQenc keyIndRT keyIndRdec keyIndRenc pqPrimIface pqSigAndDdhIface
  sampleIndex sidT sidV
open SignalPqxdh SignalPqxdh.LegacyCosted SignalPqxdh.Security SignalPqxdh.Security.ReductionDsl
open OracleSpec OracleComp

section
set_option allowUnsafeReducibility true
attribute [implicit_reducible] sigAndDdhOracle gapDhDdhOracle
end

/-- Context-generic cost bound on `a1gStepC`. -/
@[expose] def A1gStepCostUB (S : Setup) (K c : Nat) : Prop :=
  ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ] (st : Var Γ₁ a1gStTy)
    (q : Var Γ₂ authQueryTy), (a1gStepC S K (Δ := Δ) st q).costUB ≤ c

/-- Context-generic query bound on `a1gStepC` for weight `w`. -/
@[expose] def A1gStepQueries (S : Setup) (K : Nat) (w : pqSigAndDdhIface.Tag → ℕ) (c : Nat) : Prop :=
  ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ] (st : Var Γ₁ a1gStTy)
    (q : Var Γ₂ authQueryTy),
    (a1gStepC S K (Δ := Δ) st q).queries w SignalPqxdh.LegacyCosted.samplerZeroQueryWeight ≤ c

variable (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)}

theorem a1sDelegateC_costUB_le {c : Nat} (hG : A1gStepCostUB S K c)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (s : Var Γ₁ a1sStTy) (q : Var Γ₂ authQueryTy) :
    (a1sDelegateC S K (Δ := Δ) s q).costUB ≤ c + 1000 := by
  simp only [a1sDelegateC, bindV, letV, Comp.letC, a1sG, a1sMk, a1sTp, a1sTpk, a1sFg, v, Comp.costUB, Expr.costUB]
  have := hG (Γ₁ := a1gStTy :: Δ) (Γ₂ := Γ₂) (Δ := a1gStTy :: Δ) Var.vz q
  omega

theorem a1sDelegateC_queries_le (w : pqSigAndDdhIface.Tag → ℕ) {c : Nat} (hG : A1gStepQueries S K w c)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (s : Var Γ₁ a1sStTy) (q : Var Γ₂ authQueryTy) :
    (a1sDelegateC S K (Δ := Δ) s q).queries w SignalPqxdh.LegacyCosted.samplerZeroQueryWeight ≤ c := by
  simp only [a1sDelegateC, bindV, letV, Comp.letC, Comp.queries]
  have := hG (Γ₁ := a1gStTy :: Δ) (Γ₂ := Γ₂) (Δ := a1gStTy :: Δ) Var.vz q
  omega

theorem a1sStepC_costUB_le {c : Nat} (hG : A1gStepCostUB S K c)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (s : Var Γ₁ a1sStTy) (q : Var Γ₂ authQueryTy) :
    (a1sStepC S K (Δ := Δ) s q).costUB ≤ c + 27000 + 412 * S.N_dh + 8000 * K := by
  have := a1sPreC_costUB_le S K (Δ := Δ) s q
  have := a1sDelegateC_costUB_le S K hG (Δ := .unit :: (.sum a1sRS .unit) :: Δ) s q
  simp only [a1sStepC, bindV, caseSumV, isSomeE, a1sFg, aNone, v, Comp.costUB, Expr.costUB]
  omega

theorem a1sStepC_queries_le (w : pqSigAndDdhIface.Tag → ℕ) {c p : Nat} (hG : A1gStepQueries S K w c)
    (hPre : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ] (s : Var Γ₁ a1sStTy) (q : Var Γ₂ authQueryTy),
      (a1sPreC S K (Δ := Δ) s q).queries w SignalPqxdh.LegacyCosted.samplerZeroQueryWeight ≤ p)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (s : Var Γ₁ a1sStTy) (q : Var Γ₂ authQueryTy) :
    (a1sStepC S K (Δ := Δ) s q).queries w SignalPqxdh.LegacyCosted.samplerZeroQueryWeight ≤ p + c := by
  have := hPre (Δ := Δ) s q
  have := a1sDelegateC_queries_le S K w hG (Δ := .unit :: (.sum a1sRS .unit) :: Δ) s q
  simp only [a1sStepC, bindV, caseSumV, Comp.queries]
  omega

/-! ## Bridges from `a1gStep2C` to `a1gStepC` -/

section Step2Bridges

private theorem liftGdhComp_costUB_local :
    ∀ {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps pqGapDhIface Γ t),
      (KeyInd1KeyGapDh.liftGdhComp c).costUB = c.costUB := by
  intro Γ t c
  induction c with
  | ret _ | sample _ _ => rfl
  | query q _ => rcases q with _ | ⟨⟩ <;> rfl
  | bind _ _ ih1 ih2 => exact congrArg (· + 1) (congrArg₂ (· + ·) ih1 ih2)
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    exact congrArg (· + 1) (congrArg (_ + ·) (congrArg₂ (· + ·) ih1 ih2))
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | foldM _ _ _ _ ih =>
    exact congrArg (· + 1) (congrArg (_ + _ * ·) (congrArg (· + 1) ih))
  | consumeFirstM _ _ _ mk ih =>
    exact congrArg (· + 1) (congrArg (_ + _ * ·) (congrArg (· + 1) (congrArg (· + mk.costUB) ih)))

private theorem liftGdhComp_queries_any {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Γ t) (w : pqSigAndDdhIface.Tag → ℕ) (ws : PSamp → ℕ) :
    (KeyInd1KeyGapDh.liftGdhComp c).queries w ws =
      c.queries
    (fun g : pqGapDhIface.Tag => match g with
    | Sum.inl p => w (Sum.inl p)
    | Sum.inr () => w (Sum.inr (Sum.inr ()))) ws := by
  induction c with
  | ret _ | sample _ _ => rfl
  | query g _ => rcases g with _ | ⟨⟩ <;> rfl
  | bind _ _ ih1 ih2 => exact congrArg₂ (· + ·) ih1 ih2
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    exact congrArg₂ max ih1 ih2
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | foldM _ _ _ _ ih =>
    exact congrArg (_ * ·) ih
  | consumeFirstM _ _ _ _ ih =>
    exact congrArg (_ * ·) ih

private theorem liftChal_queries_any {C : ChallengerOracle} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) (w : (pqChalIface C).Tag → ℕ) (ws : PSamp → ℕ) :
    (Comp.liftChal (C := C) c).queries w ws = c.queries (fun p => w (Sum.inl p)) ws := by
  induction c with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 => exact congrArg₂ (· + ·) ih1 ih2
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    exact congrArg₂ max ih1 ih2
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | foldM _ _ _ _ ih =>
    exact congrArg (_ * ·) ih
  | consumeFirstM _ _ _ _ ih =>
    exact congrArg (_ * ·) ih

/-! ### Generic structural congruence helpers for `queries` and `costUB` -/

section RawCongr
variable {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
  {Γ₁ Γ₂ : List (Ty pqSig)} {a₁ a₂ b₁ b₂ t₁ t₂ : Ty pqSig} {w : I.Tag → ℕ} {ws : I.smp.Samp → ℕ}

private theorem q_ret {e₁ : Expr pqxdhOps Γ₁ t₁} {e₂ : Expr pqxdhOps Γ₂ t₂} :
    (Comp.ret (I := I) e₁).queries w ws = (Comp.ret (I := I) e₂).queries w ws := rfl
private theorem q_sampleBytes32C {C : ChallengerOracle} {w : (pqChalIface C).Tag → ℕ} {ws : PSamp → ℕ} :
    (Comp.sampleBytes32C (C := C) (Γ := Γ₁)).queries w ws = (Comp.sampleBytes32C (C := C) (Γ := Γ₂)).queries w ws := rfl
private theorem q_sampleRandom64C {C : ChallengerOracle} {w : (pqChalIface C).Tag → ℕ} {ws : PSamp → ℕ} :
    (Comp.sampleRandom64C (C := C) (Γ := Γ₁)).queries w ws = (Comp.sampleRandom64C (C := C) (Γ := Γ₂)).queries w ws := rfl
private theorem q_sampleDrKey96C {C : ChallengerOracle} {w : (pqChalIface C).Tag → ℕ} {ws : PSamp → ℕ} :
    (Comp.sampleDrKey96C (C := C) (Γ := Γ₁)).queries w ws = (Comp.sampleDrKey96C (C := C) (Γ := Γ₂)).queries w ws := rfl
private theorem q_queryPrimC {C : ChallengerOracle} {p : PTag}
    {e₁ : Expr pqxdhOps Γ₁ (pqPrimIface.dom p)} {e₂ : Expr pqxdhOps Γ₂ (pqPrimIface.dom p)}
    {w : (pqChalIface C).Tag → ℕ} {ws : PSamp → ℕ} :
    (Comp.queryPrimC (C := C) p e₁).queries w ws = (Comp.queryPrimC (C := C) p e₂).queries w ws := rfl
private theorem q_bindV {c₁ : Comp pqxdhOps I Γ₁ a₁} {k₁ : Var (a₁ :: Γ₁) a₁ → Comp pqxdhOps I (a₁ :: Γ₁) b₁}
    {c₂ : Comp pqxdhOps I Γ₂ a₂} {k₂ : Var (a₂ :: Γ₂) a₂ → Comp pqxdhOps I (a₂ :: Γ₂) b₂}
    (hc : c₁.queries w ws = c₂.queries w ws) (hk : (k₁ .vz).queries w ws = (k₂ .vz).queries w ws) :
    (bindV c₁ k₁).queries w ws = (bindV c₂ k₂).queries w ws := congrArg₂ (· + ·) hc hk
private theorem q_letV {e₁ : Expr pqxdhOps Γ₁ a₁} {k₁ : Var (a₁ :: Γ₁) a₁ → Comp pqxdhOps I (a₁ :: Γ₁) b₁}
    {e₂ : Expr pqxdhOps Γ₂ a₂} {k₂ : Var (a₂ :: Γ₂) a₂ → Comp pqxdhOps I (a₂ :: Γ₂) b₂}
    (hk : (k₁ .vz).queries w ws = (k₂ .vz).queries w ws) :
    (letV e₁ k₁).queries w ws = (letV e₂ k₂).queries w ws := congrArg (0 + ·) hk
private theorem q_ite {b₁ : Expr pqxdhOps Γ₁ .bool} {t₁' f₁ : Comp pqxdhOps I Γ₁ t₁}
    {b₂ : Expr pqxdhOps Γ₂ .bool} {t₂' f₂ : Comp pqxdhOps I Γ₂ t₂}
    (ht : t₁'.queries w ws = t₂'.queries w ws) (hf : f₁.queries w ws = f₂.queries w ws) :
    (Comp.iteC b₁ t₁' f₁).queries w ws = (Comp.iteC b₂ t₂' f₂).queries w ws := congrArg₂ max ht hf
private theorem q_caseSum {e₁ : Expr pqxdhOps Γ₁ (.sum a₁ b₁)}
    {l₁ : Var (a₁ :: Γ₁) a₁ → Comp pqxdhOps I (a₁ :: Γ₁) t₁} {r₁ : Var (b₁ :: Γ₁) b₁ → Comp pqxdhOps I (b₁ :: Γ₁) t₁}
    {e₂ : Expr pqxdhOps Γ₂ (.sum a₂ b₂)}
    {l₂ : Var (a₂ :: Γ₂) a₂ → Comp pqxdhOps I (a₂ :: Γ₂) t₂} {r₂ : Var (b₂ :: Γ₂) b₂ → Comp pqxdhOps I (b₂ :: Γ₂) t₂}
    (hl : (l₁ .vz).queries w ws = (l₂ .vz).queries w ws) (hr : (r₁ .vz).queries w ws = (r₂ .vz).queries w ws) :
    (caseSumV e₁ l₁ r₁).queries w ws = (caseSumV e₂ l₂ r₂).queries w ws := congrArg₂ max hl hr
private theorem q_liftChal {C : ChallengerOracle} {c₁ : Comp pqxdhOps pqPrimIface Γ₁ t₁}
    {c₂ : Comp pqxdhOps pqPrimIface Γ₂ t₂} {w : (pqChalIface C).Tag → ℕ} {ws : PSamp → ℕ}
    (hc : c₁.queries (fun p => w (Sum.inl p)) ws = c₂.queries (fun p => w (Sum.inl p)) ws) :
    (Comp.liftChal (C := C) c₁).queries w ws = (Comp.liftChal (C := C) c₂).queries w ws := by
  rw [liftChal_queries_any, liftChal_queries_any, hc]
private theorem q_liftGdh {c₁ : Comp pqxdhOps pqGapDhIface Γ₁ t₁} {c₂ : Comp pqxdhOps pqGapDhIface Γ₂ t₂}
    {w : pqSigAndDdhIface.Tag → ℕ} {ws : PSamp → ℕ}
    (hc : c₁.queries (fun g : pqGapDhIface.Tag => match g with
      | Sum.inl p => w (Sum.inl p) | Sum.inr () => w (Sum.inr (Sum.inr ()))) ws =
          c₂.queries (fun g : pqGapDhIface.Tag => match g with
      | Sum.inl p => w (Sum.inl p) | Sum.inr () => w (Sum.inr (Sum.inr ()))) ws) :
    (KeyInd1KeyGapDh.liftGdhComp c₁).queries w ws = (KeyInd1KeyGapDh.liftGdhComp c₂).queries w ws := by
  rw [liftGdhComp_queries_any, liftGdhComp_queries_any, hc]
private theorem c_ret_eq {e₁ : Expr pqxdhOps Γ₁ t₁} {e₂ : Expr pqxdhOps Γ₂ t₂} (he : e₁.costUB = e₂.costUB) :
    (Comp.ret (I := I) e₁).costUB = (Comp.ret (I := I) e₂).costUB := congrArg (· + 1) he
private theorem c_sampleBytes32C_eq {C : ChallengerOracle} :
    (Comp.sampleBytes32C (C := C) (Γ := Γ₁)).costUB = (Comp.sampleBytes32C (C := C) (Γ := Γ₂)).costUB := rfl
private theorem c_sampleRandom64C_eq {C : ChallengerOracle} :
    (Comp.sampleRandom64C (C := C) (Γ := Γ₁)).costUB = (Comp.sampleRandom64C (C := C) (Γ := Γ₂)).costUB := rfl
private theorem c_sampleDrKey96C_eq {C : ChallengerOracle} :
    (Comp.sampleDrKey96C (C := C) (Γ := Γ₁)).costUB = (Comp.sampleDrKey96C (C := C) (Γ := Γ₂)).costUB := rfl
private theorem c_queryPrimC_eq {C : ChallengerOracle} {p : PTag}
    {e₁ : Expr pqxdhOps Γ₁ (pqPrimIface.dom p)} {e₂ : Expr pqxdhOps Γ₂ (pqPrimIface.dom p)} (he : e₁.costUB = e₂.costUB) :
    (Comp.queryPrimC (C := C) p e₁).costUB = (Comp.queryPrimC (C := C) p e₂).costUB :=
  congrArg (· + (pqChalIface C).qCost (Sum.inl p)) he
private theorem c_bindV_eq {c₁ : Comp pqxdhOps I Γ₁ a₁} {k₁ : Var (a₁ :: Γ₁) a₁ → Comp pqxdhOps I (a₁ :: Γ₁) b₁}
    {c₂ : Comp pqxdhOps I Γ₂ a₂} {k₂ : Var (a₂ :: Γ₂) a₂ → Comp pqxdhOps I (a₂ :: Γ₂) b₂}
    (hc : c₁.costUB = c₂.costUB) (hk : (k₁ .vz).costUB = (k₂ .vz).costUB) :
    (bindV c₁ k₁).costUB = (bindV c₂ k₂).costUB := congrArg (· + 1) (congrArg₂ (· + ·) hc hk)
private theorem c_bindV_le_r {c₁ : Comp pqxdhOps I Γ₁ a₁} {k₁ : Var (a₁ :: Γ₁) a₁ → Comp pqxdhOps I (a₁ :: Γ₁) b₁}
    {c₂ : Comp pqxdhOps I Γ₂ a₂} {k₂ : Var (a₂ :: Γ₂) a₂ → Comp pqxdhOps I (a₂ :: Γ₂) b₂} {d : ℕ}
    (hc : c₁.costUB = c₂.costUB) (hk : (k₁ .vz).costUB ≤ (k₂ .vz).costUB + d) :
    (bindV c₁ k₁).costUB ≤ (bindV c₂ k₂).costUB + d := by
  change c₁.costUB + (k₁ .vz).costUB + 1 ≤ c₂.costUB + (k₂ .vz).costUB + 1 + d; omega
private theorem c_bindV_le_l {c₁ : Comp pqxdhOps I Γ₁ a₁} {k₁ : Var (a₁ :: Γ₁) a₁ → Comp pqxdhOps I (a₁ :: Γ₁) b₁}
    {c₂ : Comp pqxdhOps I Γ₂ a₂} {k₂ : Var (a₂ :: Γ₂) a₂ → Comp pqxdhOps I (a₂ :: Γ₂) b₂} {d : ℕ}
    (hc : c₁.costUB ≤ c₂.costUB + d) (hk : (k₁ .vz).costUB = (k₂ .vz).costUB) :
    (bindV c₁ k₁).costUB ≤ (bindV c₂ k₂).costUB + d := by
  change c₁.costUB + (k₁ .vz).costUB + 1 ≤ c₂.costUB + (k₂ .vz).costUB + 1 + d; omega
private theorem c_bindV_le {c₁ : Comp pqxdhOps I Γ₁ a₁} {k₁ : Var (a₁ :: Γ₁) a₁ → Comp pqxdhOps I (a₁ :: Γ₁) b₁}
    {c₂ : Comp pqxdhOps I Γ₂ a₂} {k₂ : Var (a₂ :: Γ₂) a₂ → Comp pqxdhOps I (a₂ :: Γ₂) b₂} {d₁ d₂ : ℕ}
    (hc : c₁.costUB ≤ c₂.costUB + d₁) (hk : (k₁ .vz).costUB ≤ (k₂ .vz).costUB + d₂) :
    (bindV c₁ k₁).costUB ≤ (bindV c₂ k₂).costUB + (d₁ + d₂) := by
  change c₁.costUB + (k₁ .vz).costUB + 1 ≤ c₂.costUB + (k₂ .vz).costUB + 1 + (d₁ + d₂); omega
private theorem c_letV_eq {e₁ : Expr pqxdhOps Γ₁ a₁} {k₁ : Var (a₁ :: Γ₁) a₁ → Comp pqxdhOps I (a₁ :: Γ₁) b₁}
    {e₂ : Expr pqxdhOps Γ₂ a₂} {k₂ : Var (a₂ :: Γ₂) a₂ → Comp pqxdhOps I (a₂ :: Γ₂) b₂}
    (he : e₁.costUB = e₂.costUB) (hk : (k₁ .vz).costUB = (k₂ .vz).costUB) :
    (letV e₁ k₁).costUB = (letV e₂ k₂).costUB := c_bindV_eq (congrArg (· + 1) he) hk
private theorem c_letV_le_r {e₁ : Expr pqxdhOps Γ₁ a₁} {k₁ : Var (a₁ :: Γ₁) a₁ → Comp pqxdhOps I (a₁ :: Γ₁) b₁}
    {e₂ : Expr pqxdhOps Γ₂ a₂} {k₂ : Var (a₂ :: Γ₂) a₂ → Comp pqxdhOps I (a₂ :: Γ₂) b₂} {d : ℕ}
    (he : e₁.costUB = e₂.costUB) (hk : (k₁ .vz).costUB ≤ (k₂ .vz).costUB + d) :
    (letV e₁ k₁).costUB ≤ (letV e₂ k₂).costUB + d := c_bindV_le_r (congrArg (· + 1) he) hk
private theorem c_letV_le_l {e₁ : Expr pqxdhOps Γ₁ a₁} {k₁ : Var (a₁ :: Γ₁) a₁ → Comp pqxdhOps I (a₁ :: Γ₁) b₁}
    {e₂ : Expr pqxdhOps Γ₂ a₂} {k₂ : Var (a₂ :: Γ₂) a₂ → Comp pqxdhOps I (a₂ :: Γ₂) b₂} {d : ℕ}
    (he : e₁.costUB ≤ e₂.costUB + d) (hk : (k₁ .vz).costUB = (k₂ .vz).costUB) :
    (letV e₁ k₁).costUB ≤ (letV e₂ k₂).costUB + d := c_bindV_le_l (by change e₁.costUB + 1 ≤ e₂.costUB + 1 + d; omega) hk
private theorem c_ite_eq {b₁ : Expr pqxdhOps Γ₁ .bool} {t₁' f₁ : Comp pqxdhOps I Γ₁ t₁}
    {b₂ : Expr pqxdhOps Γ₂ .bool} {t₂' f₂ : Comp pqxdhOps I Γ₂ t₂}
    (hb : b₁.costUB = b₂.costUB) (ht : t₁'.costUB = t₂'.costUB) (hf : f₁.costUB = f₂.costUB) :
    (Comp.iteC b₁ t₁' f₁).costUB = (Comp.iteC b₂ t₂' f₂).costUB :=
  congrArg (· + 1) (congrArg₂ (· + ·) hb (congrArg₂ (· + ·) ht hf))
private theorem c_ite_le_r {b₁ : Expr pqxdhOps Γ₁ .bool} {t₁' f₁ : Comp pqxdhOps I Γ₁ t₁}
    {b₂ : Expr pqxdhOps Γ₂ .bool} {t₂' f₂ : Comp pqxdhOps I Γ₂ t₂} {d : ℕ}
    (hb : b₁.costUB = b₂.costUB) (ht : t₁'.costUB = t₂'.costUB) (hf : f₁.costUB ≤ f₂.costUB + d) :
    (Comp.iteC b₁ t₁' f₁).costUB ≤ (Comp.iteC b₂ t₂' f₂).costUB + d := by
  change b₁.costUB + (t₁'.costUB + f₁.costUB) + 1 ≤ b₂.costUB + (t₂'.costUB + f₂.costUB) + 1 + d; omega
private theorem c_ite_le {b₁ : Expr pqxdhOps Γ₁ .bool} {t₁' f₁ : Comp pqxdhOps I Γ₁ t₁}
    {b₂ : Expr pqxdhOps Γ₂ .bool} {t₂' f₂ : Comp pqxdhOps I Γ₂ t₂} {db dt df : ℕ}
    (hb : b₁.costUB ≤ b₂.costUB + db) (ht : t₁'.costUB ≤ t₂'.costUB + dt) (hf : f₁.costUB ≤ f₂.costUB + df) :
    (Comp.iteC b₁ t₁' f₁).costUB ≤ (Comp.iteC b₂ t₂' f₂).costUB + (db + dt + df) := by
  change b₁.costUB + (t₁'.costUB + f₁.costUB) + 1 ≤ b₂.costUB + (t₂'.costUB + f₂.costUB) + 1 + (db + dt + df); omega
private theorem c_caseOpt_eq {e₁ : Expr pqxdhOps Γ₁ (.opt a₁)} {n₁ : Comp pqxdhOps I Γ₁ t₁}
    {s₁ : Var (a₁ :: Γ₁) a₁ → Comp pqxdhOps I (a₁ :: Γ₁) t₁}
    {e₂ : Expr pqxdhOps Γ₂ (.opt a₂)} {n₂ : Comp pqxdhOps I Γ₂ t₂}
    {s₂ : Var (a₂ :: Γ₂) a₂ → Comp pqxdhOps I (a₂ :: Γ₂) t₂}
    (he : e₁.costUB = e₂.costUB) (hn : n₁.costUB = n₂.costUB) (hs : (s₁ .vz).costUB = (s₂ .vz).costUB) :
    (caseOptV e₁ n₁ s₁).costUB = (caseOptV e₂ n₂ s₂).costUB :=
  congrArg (· + 1) (congrArg₂ (· + ·) he (congrArg₂ (· + ·) hn hs))
private theorem c_caseOpt_le_r {e₁ : Expr pqxdhOps Γ₁ (.opt a₁)} {n₁ : Comp pqxdhOps I Γ₁ t₁}
    {s₁ : Var (a₁ :: Γ₁) a₁ → Comp pqxdhOps I (a₁ :: Γ₁) t₁}
    {e₂ : Expr pqxdhOps Γ₂ (.opt a₂)} {n₂ : Comp pqxdhOps I Γ₂ t₂}
    {s₂ : Var (a₂ :: Γ₂) a₂ → Comp pqxdhOps I (a₂ :: Γ₂) t₂} {d : ℕ}
    (he : e₁.costUB = e₂.costUB) (hn : n₁.costUB = n₂.costUB) (hs : (s₁ .vz).costUB ≤ (s₂ .vz).costUB + d) :
    (caseOptV e₁ n₁ s₁).costUB ≤ (caseOptV e₂ n₂ s₂).costUB + d := by
  change e₁.costUB + (n₁.costUB + (s₁ .vz).costUB) + 1 ≤ e₂.costUB + (n₂.costUB + (s₂ .vz).costUB) + 1 + d; omega
private theorem c_caseSum_le {e₁ : Expr pqxdhOps Γ₁ (.sum a₁ b₁)}
    {l₁ : Var (a₁ :: Γ₁) a₁ → Comp pqxdhOps I (a₁ :: Γ₁) t₁} {r₁ : Var (b₁ :: Γ₁) b₁ → Comp pqxdhOps I (b₁ :: Γ₁) t₁}
    {e₂ : Expr pqxdhOps Γ₂ (.sum a₂ b₂)}
    {l₂ : Var (a₂ :: Γ₂) a₂ → Comp pqxdhOps I (a₂ :: Γ₂) t₂} {r₂ : Var (b₂ :: Γ₂) b₂ → Comp pqxdhOps I (b₂ :: Γ₂) t₂} {dl dr : ℕ}
    (he : e₁.costUB = e₂.costUB) (hl : (l₁ .vz).costUB ≤ (l₂ .vz).costUB + dl) (hr : (r₁ .vz).costUB ≤ (r₂ .vz).costUB + dr) :
    (caseSumV e₁ l₁ r₁).costUB ≤ (caseSumV e₂ l₂ r₂).costUB + (dl + dr) := by
  change e₁.costUB + ((l₁ .vz).costUB + (r₁ .vz).costUB) + 1 ≤ e₂.costUB + ((l₂ .vz).costUB + (r₂ .vz).costUB) + 1 + (dl + dr); omega
private theorem c_liftChal_eq {C : ChallengerOracle} {c₁ : Comp pqxdhOps pqPrimIface Γ₁ t₁}
    {c₂ : Comp pqxdhOps pqPrimIface Γ₂ t₂} (hc : c₁.costUB = c₂.costUB) :
    (Comp.liftChal (C := C) c₁).costUB = (Comp.liftChal (C := C) c₂).costUB := by
  rw [Comp.costUB_liftChal, Comp.costUB_liftChal, hc]
private theorem c_liftGdh_le {c₁ : Comp pqxdhOps pqGapDhIface Γ₁ t₁}
    {c₂ : Comp pqxdhOps pqGapDhIface Γ₂ t₂} {d : ℕ} (hc : c₁.costUB ≤ c₂.costUB + d) :
    (KeyInd1KeyGapDh.liftGdhComp c₁).costUB ≤ (KeyInd1KeyGapDh.liftGdhComp c₂).costUB + d := by
  rw [liftGdhComp_costUB_local, liftGdhComp_costUB_local]; exact hc
private theorem c_le_of_eq {a b : ℕ} (h : a = b) : a ≤ b + 0 := by omega
private theorem c_le_mono {a b d₁ d₂ : ℕ} (h : a ≤ b + d₁) (hd : d₁ ≤ d₂) : a ≤ b + d₂ :=
  Nat.le_trans h (Nat.add_le_add_left hd b)
end RawCongr

/-! ### Context-invariance of shared sub-handlers (zero unfolding into leaf arithmetic) -/

private theorem mkSecretPosC_queries_eq {Δ₁ Δ₂ : List (Ty pqSig)}
    (z₂ : Expr pqxdhOps Δ₂ (B 32)) (z₁ : Expr pqxdhOps Δ₁ (B 32))
    (w : pqGapDhIface.Tag → ℕ) (ws : PSamp → ℕ) :
    (mkSecretPosC z₂).queries w ws = (mkSecretPosC z₁).queries w ws := rfl

private theorem mkSecretPosC_costUB_eq {Δ₁ Δ₂ : List (Ty pqSig)}
    {z₂ : Expr pqxdhOps Δ₂ (B 32)} {z₁ : Expr pqxdhOps Δ₁ (B 32)}
    (hz : z₂.costUB = z₁.costUB) :
    (mkSecretPosC z₂).costUB = (mkSecretPosC z₁).costUB := by
  unfold mkSecretPosC; apply c_letV_eq hz; rfl

private theorem twoSideC_queries_eq {Δ₁ Δ₂ : List (Ty pqSig)}
    (a₂ : Expr pqxdhOps Δ₂ quadTy) (a₁ : Expr pqxdhOps Δ₁ quadTy)
    (w : pqGapDhIface.Tag → ℕ) (ws : PSamp → ℕ) :
    (twoSideC a₂).queries w ws = (twoSideC a₁).queries w ws := rfl

private theorem twoSideC_costUB_eq {Δ₁ Δ₂ : List (Ty pqSig)}
    {a₂ : Expr pqxdhOps Δ₂ quadTy} {a₁ : Expr pqxdhOps Δ₁ quadTy}
    (ha : a₂.costUB = a₁.costUB) :
    (twoSideC a₂).costUB = (twoSideC a₁).costUB := by
  unfold twoSideC; apply c_letV_eq ha; rfl

private theorem twoSideOptC_queries_eq {Δ₁ Δ₂ : List (Ty pqSig)}
    (o₂ : Expr pqxdhOps Δ₂ (.opt quadTy)) (o₁ : Expr pqxdhOps Δ₁ (.opt quadTy))
    (w : pqGapDhIface.Tag → ℕ) (ws : PSamp → ℕ) :
    (twoSideOptC o₂).queries w ws = (twoSideOptC o₁).queries w ws := rfl

private theorem twoSideOptC_costUB_eq {Δ₁ Δ₂ : List (Ty pqSig)}
    {o₂ : Expr pqxdhOps Δ₂ (.opt quadTy)} {o₁ : Expr pqxdhOps Δ₁ (.opt quadTy)}
    (ho : o₂.costUB = o₁.costUB) :
    (twoSideOptC o₂).costUB = (twoSideOptC o₁).costUB := by
  unfold twoSideOptC
  apply c_caseOpt_eq ho; · rfl
  apply c_bindV_eq; · exact twoSideC_costUB_eq rfl
  rfl

private theorem patchC_queries_eq (N : Nat) {Γ₁ Δ₁ Γ₂ Δ₂ : List (Ty pqSig)}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₂] (k₂ : Var Γ₂ patchKeyTy) (k₁ : Var Γ₁ patchKeyTy)
    (L₂ : Expr pqxdhOps Δ₂ (.list fgPatchEntryTy)) (L₁ : Expr pqxdhOps Δ₁ (.list fgPatchEntryTy))
    (w : pqGapDhIface.Tag → ℕ) (ws : PSamp → ℕ) :
    (patchC N (Δ := Δ₂) k₂ L₂).queries w ws = (patchC N (Δ := Δ₁) k₁ L₁).queries w ws := rfl

private theorem patchC_costUB_eq (N : Nat) {Γ₁ Δ₁ Γ₂ Δ₂ : List (Ty pqSig)}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₂] (k₂ : Var Γ₂ patchKeyTy) (k₁ : Var Γ₁ patchKeyTy)
    {L₂ : Expr pqxdhOps Δ₂ (.list fgPatchEntryTy)} {L₁ : Expr pqxdhOps Δ₁ (.list fgPatchEntryTy)}
    (hL : L₂.costUB = L₁.costUB) :
    (patchC N (Δ := Δ₂) k₂ L₂).costUB = (patchC N (Δ := Δ₁) k₁ L₁).costUB := by
  unfold patchC; apply c_letV_eq hL; rfl

private theorem rootPatchC_queries_eq (N : Nat) {Δ₁ Δ₂ : List (Ty pqSig)}
    (rk₂ : Expr pqxdhOps Δ₂ (B 32)) (pos₂ : Expr pqxdhOps Δ₂ fgPosTy)
    (L₂ : Expr pqxdhOps Δ₂ (.list rootEntryTy))
    (rk₁ : Expr pqxdhOps Δ₁ (B 32)) (pos₁ : Expr pqxdhOps Δ₁ fgPosTy)
    (L₁ : Expr pqxdhOps Δ₁ (.list rootEntryTy))
    (w : pqGapDhIface.Tag → ℕ) (ws : PSamp → ℕ) :
    (rootPatchC N rk₂ pos₂ L₂).queries w ws = (rootPatchC N rk₁ pos₁ L₁).queries w ws := rfl

private theorem rootPatchC_costUB_eq (N : Nat) {Δ₁ Δ₂ : List (Ty pqSig)}
    {rk₂ : Expr pqxdhOps Δ₂ (B 32)} {pos₂ : Expr pqxdhOps Δ₂ fgPosTy}
    {L₂ : Expr pqxdhOps Δ₂ (.list rootEntryTy)}
    {rk₁ : Expr pqxdhOps Δ₁ (B 32)} {pos₁ : Expr pqxdhOps Δ₁ fgPosTy}
    {L₁ : Expr pqxdhOps Δ₁ (.list rootEntryTy)}
    (hrk : rk₂.costUB = rk₁.costUB) (hpos : pos₂.costUB = pos₁.costUB) (hL : L₂.costUB = L₁.costUB) :
    (rootPatchC N rk₂ pos₂ L₂).costUB = (rootPatchC N rk₁ pos₁ L₁).costUB := by
  unfold rootPatchC
  apply c_letV_eq
  · change rk₂.costUB + (pos₂.costUB + L₂.costUB + 1) + 1 = rk₁.costUB + (pos₁.costUB + L₁.costUB + 1) + 1
    rw [hrk, hpos, hL]
  · rfl

private theorem findHonestC_queries_eq {Γ₁ Δ₁ Γ₂ Δ₂ : List (Ty pqSig)}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₂] (st₂ : Var Γ₂ authStateTy) (st₁ : Var Γ₁ authStateTy)
    (ik₂ : Expr pqxdhOps Δ₂ (B 32)) (ik₁ : Expr pqxdhOps Δ₁ (B 32))
    (w : pqPrimIface.Tag → ℕ) (ws : PSamp → ℕ) :
    (findHonestC S K (Δ := Δ₂) st₂ ik₂).queries w ws =
      (findHonestC S K (Δ := Δ₁) st₁ ik₁).queries w ws := rfl

private theorem findHonestC_costUB_eq {Γ₁ Δ₁ Γ₂ Δ₂ : List (Ty pqSig)}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₂] (st₂ : Var Γ₂ authStateTy) (st₁ : Var Γ₁ authStateTy)
    {ik₂ : Expr pqxdhOps Δ₂ (B 32)} {ik₁ : Expr pqxdhOps Δ₁ (B 32)}
    (hik : ik₂.costUB = ik₁.costUB) :
    (findHonestC S K (Δ := Δ₂) st₂ ik₂).costUB = (findHonestC S K (Δ := Δ₁) st₁ ik₁).costUB := by
  rw [findHonestC_costUB, findHonestC_costUB, hik]

private theorem resolveSigPkC_queries_eq {Γ₁ Δ₁ Γ₂ Δ₂ : List (Ty pqSig)}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₂] (st₂ : Var Γ₂ authStateTy) (st₁ : Var Γ₁ authStateTy)
    (ik₂ : Expr pqxdhOps Δ₂ (B 32)) (ik₁ : Expr pqxdhOps Δ₁ (B 32))
    (w : pqPrimIface.Tag → ℕ) (ws : PSamp → ℕ) :
    (resolveSigPkC S K (Δ := Δ₂) st₂ ik₂).queries w ws =
      (resolveSigPkC S K (Δ := Δ₁) st₁ ik₁).queries w ws := rfl

private theorem resolveSigPkC_costUB_eq {Γ₁ Δ₁ Γ₂ Δ₂ : List (Ty pqSig)}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₂] (st₂ : Var Γ₂ authStateTy) (st₁ : Var Γ₁ authStateTy)
    {ik₂ : Expr pqxdhOps Δ₂ (B 32)} {ik₁ : Expr pqxdhOps Δ₁ (B 32)}
    (hik : ik₂.costUB = ik₁.costUB) :
    (resolveSigPkC S K (Δ := Δ₂) st₂ ik₂).costUB = (resolveSigPkC S K (Δ := Δ₁) st₁ ik₁).costUB := by
  rw [resolveSigPkC_costUB, resolveSigPkC_costUB, hik]

private theorem koskBundleOkPowsC_queries_eq {Γ₁ Γ₂ Γ₃ Δ₁ Γ₁' Γ₂' Γ₃' Δ₂ : List (Ty pqSig)}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] [Ext Γ₃ Δ₁] [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂] [Ext Γ₃' Δ₂]
    (st₂ : Var Γ₁' authStateTy) (pows₂ : Var Γ₂' (.list (.prod (B 32) (B 32))))
    (bu₂ : Var Γ₃' preKeyBundleTy)
    (st₁ : Var Γ₁ authStateTy) (pows₁ : Var Γ₂ (.list (.prod (B 32) (B 32))))
    (bu₁ : Var Γ₃ preKeyBundleTy) (w : pqPrimIface.Tag → ℕ) (ws : PSamp → ℕ) :
    (koskBundleOkPowsC S K (Δ := Δ₂) st₂ pows₂ bu₂).queries w ws =
      (koskBundleOkPowsC S K (Δ := Δ₁) st₁ pows₁ bu₁).queries w ws := rfl

private theorem koskBundleOkPowsC_costUB_eq {Γ₁ Γ₂ Γ₃ Δ₁ Γ₁' Γ₂' Γ₃' Δ₂ : List (Ty pqSig)}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] [Ext Γ₃ Δ₁] [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂] [Ext Γ₃' Δ₂]
    (st₂ : Var Γ₁' authStateTy) (pows₂ : Var Γ₂' (.list (.prod (B 32) (B 32))))
    (bu₂ : Var Γ₃' preKeyBundleTy)
    (st₁ : Var Γ₁ authStateTy) (pows₁ : Var Γ₂ (.list (.prod (B 32) (B 32))))
    (bu₁ : Var Γ₃ preKeyBundleTy) :
    (koskBundleOkPowsC S K (Δ := Δ₂) st₂ pows₂ bu₂).costUB =
      (koskBundleOkPowsC S K (Δ := Δ₁) st₁ pows₁ bu₁).costUB := rfl

private theorem koskSenderOkPowsC_queries_eq {Γ₁ Γ₂ Δ₁ Γ₁' Γ₂' Δ₂ : List (Ty pqSig)}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂]
    (st₂ : Var Γ₁' authStateTy) (pows₂ : Var Γ₂' (.list (.prod (B 32) (B 32))))
    (ik₂ : Expr pqxdhOps Δ₂ (B 32))
    (st₁ : Var Γ₁ authStateTy) (pows₁ : Var Γ₂ (.list (.prod (B 32) (B 32))))
    (ik₁ : Expr pqxdhOps Δ₁ (B 32)) (w : pqPrimIface.Tag → ℕ) (ws : PSamp → ℕ) :
    (koskSenderOkPowsC S K (Δ := Δ₂) st₂ pows₂ ik₂).queries w ws =
      (koskSenderOkPowsC S K (Δ := Δ₁) st₁ pows₁ ik₁).queries w ws := rfl

private theorem koskSenderOkPowsC_costUB_eq {Γ₁ Γ₂ Δ₁ Γ₁' Γ₂' Δ₂ : List (Ty pqSig)}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂]
    (st₂ : Var Γ₁' authStateTy) (pows₂ : Var Γ₂' (.list (.prod (B 32) (B 32))))
    {ik₂ : Expr pqxdhOps Δ₂ (B 32)}
    (st₁ : Var Γ₁ authStateTy) (pows₁ : Var Γ₂ (.list (.prod (B 32) (B 32))))
    {ik₁ : Expr pqxdhOps Δ₁ (B 32)} (hik : ik₂.costUB = ik₁.costUB) :
    (koskSenderOkPowsC S K (Δ := Δ₂) st₂ pows₂ ik₂).costUB =
      (koskSenderOkPowsC S K (Δ := Δ₁) st₁ pows₁ ik₁).costUB := by
  unfold koskSenderOkPowsC; apply c_letV_eq hik; rfl

private theorem lookupSpkSkC_queries_eq {Γ₁ Γ₂ Δ₁ Γ₁' Γ₂' Δ₂ : List (Ty pqSig)}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂]
    (st₂ : Var Γ₁' authStateTy) (pows₂ : Var Γ₂' (.list (.prod (B 32) (B 32))))
    (pk₂ : Expr pqxdhOps Δ₂ (B 32))
    (st₁ : Var Γ₁ authStateTy) (pows₁ : Var Γ₂ (.list (.prod (B 32) (B 32))))
    (pk₁ : Expr pqxdhOps Δ₁ (B 32)) (w : pqPrimIface.Tag → ℕ) (ws : PSamp → ℕ) :
    (lookupSpkSkC S K (Δ := Δ₂) st₂ pows₂ pk₂).queries w ws =
      (lookupSpkSkC S K (Δ := Δ₁) st₁ pows₁ pk₁).queries w ws := rfl

private theorem lookupSpkSkC_costUB_eq {Γ₁ Γ₂ Δ₁ Γ₁' Γ₂' Δ₂ : List (Ty pqSig)}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂]
    (st₂ : Var Γ₁' authStateTy) (pows₂ : Var Γ₂' (.list (.prod (B 32) (B 32))))
    {pk₂ : Expr pqxdhOps Δ₂ (B 32)}
    (st₁ : Var Γ₁ authStateTy) (pows₁ : Var Γ₂ (.list (.prod (B 32) (B 32))))
    {pk₁ : Expr pqxdhOps Δ₁ (B 32)} (hpk : pk₂.costUB = pk₁.costUB) :
    (lookupSpkSkC S K (Δ := Δ₂) st₂ pows₂ pk₂).costUB =
      (lookupSpkSkC S K (Δ := Δ₁) st₁ pows₁ pk₁).costUB := by
  unfold lookupSpkSkC
  apply c_bindV_eq
  · exact congrArg (· + pqPrimIface.qCost .pow8) hpk
  · rfl

private theorem onBaseF_queries_eq {Γ₁ Δ₁ Γ₂ Δ₂ : List (Ty pqSig)} [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₂]
    (sim₂ : Var Γ₂ fgSimTy) (sim₁ : Var Γ₁ fgSimTy)
    (br₂ : Var (authStateTy :: Δ₂) authStateTy → Comp pqxdhOps pqPrimIface (authStateTy :: Δ₂) RS)
    (br₁ : Var (authStateTy :: Δ₁) authStateTy → Comp pqxdhOps pqPrimIface (authStateTy :: Δ₁) RS)
    (w : pqGapDhIface.Tag → ℕ) (ws : PSamp → ℕ)
    (hbr : (br₂ .vz).queries (fun p => w (Sum.inl p)) ws = (br₁ .vz).queries (fun p => w (Sum.inl p)) ws) :
    (onBaseF (Δ := Δ₂) sim₂ br₂).queries w ws = (onBaseF (Δ := Δ₁) sim₁ br₁).queries w ws := by
  unfold onBaseF
  exact q_bindV (q_liftChal (q_letV hbr)) q_ret

private theorem onBaseF_costUB_eq {Γ₁ Δ₁ Γ₂ Δ₂ : List (Ty pqSig)} [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₂]
    (sim₂ : Var Γ₂ fgSimTy) (sim₁ : Var Γ₁ fgSimTy)
    (br₂ : Var (authStateTy :: Δ₂) authStateTy → Comp pqxdhOps pqPrimIface (authStateTy :: Δ₂) RS)
    (br₁ : Var (authStateTy :: Δ₁) authStateTy → Comp pqxdhOps pqPrimIface (authStateTy :: Δ₁) RS)
    (hbr : (br₂ .vz).costUB = (br₁ .vz).costUB) :
    (onBaseF (Δ := Δ₂) sim₂ br₂).costUB = (onBaseF (Δ := Δ₁) sim₁ br₁).costUB := by
  unfold onBaseF
  apply c_bindV_eq
  · exact c_liftChal_eq (c_letV_eq rfl hbr)
  · rfl

private theorem corruptB_queries_eq {Γ₁ Γ₂ Δ₁ Γ₁' Γ₂' Δ₂ : List (Ty pqSig)}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂]
    (g₂ : Var Γ₁' authStateTy) (u₂ : Var Γ₂' .nat)
    (g₁ : Var Γ₁ authStateTy) (u₁ : Var Γ₂ .nat)
    (w : pqPrimIface.Tag → ℕ) (ws : PSamp → ℕ) :
    (corruptB K (Δ := Δ₂) g₂ u₂).queries w ws = (corruptB K (Δ := Δ₁) g₁ u₁).queries w ws := rfl

private theorem corruptB_costUB_eq {Γ₁ Γ₂ Δ₁ Γ₁' Γ₂' Δ₂ : List (Ty pqSig)}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂]
    (g₂ : Var Γ₁' authStateTy) (u₂ : Var Γ₂' .nat)
    (g₁ : Var Γ₁ authStateTy) (u₁ : Var Γ₂ .nat) :
    (corruptB K (Δ := Δ₂) g₂ u₂).costUB = (corruptB K (Δ := Δ₁) g₁ u₁).costUB := rfl

private theorem genOpkB_queries_eq {Γ₁ Γ₂ Δ₁ Γ₁' Γ₂' Δ₂ : List (Ty pqSig)}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂]
    (g₂ : Var Γ₁' authStateTy) (x₂ : Var Γ₂' (.prod .nat (.prod .nat .nat)))
    (g₁ : Var Γ₁ authStateTy) (x₁ : Var Γ₂ (.prod .nat (.prod .nat .nat)))
    (w : pqPrimIface.Tag → ℕ) (ws : PSamp → ℕ) :
    (genOpkB K (Δ := Δ₂) g₂ x₂).queries w ws = (genOpkB K (Δ := Δ₁) g₁ x₁).queries w ws := rfl

private theorem genOpkB_costUB_eq {Γ₁ Γ₂ Δ₁ Γ₁' Γ₂' Δ₂ : List (Ty pqSig)}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂]
    (g₂ : Var Γ₁' authStateTy) (x₂ : Var Γ₂' (.prod .nat (.prod .nat .nat)))
    (g₁ : Var Γ₁ authStateTy) (x₁ : Var Γ₂ (.prod .nat (.prod .nat .nat))) :
    (genOpkB K (Δ := Δ₂) g₂ x₂).costUB = (genOpkB K (Δ := Δ₁) g₁ x₁).costUB := rfl

private theorem fgRoC_queries_eq {Γ₁ Γ₂ Δ₁ Γ₁' Γ₂' Δ₂ : List (Ty pqSig)}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂]
    (sim₂ : Var Γ₁' fgSimTy) (sec₂ : Var Γ₂' (B 192))
    (sim₁ : Var Γ₁ fgSimTy) (sec₁ : Var Γ₂ (B 192))
    (w : pqGapDhIface.Tag → ℕ) (ws : PSamp → ℕ) :
    (fgRoC K (Δ := Δ₂) sim₂ sec₂).queries w ws = (fgRoC K (Δ := Δ₁) sim₁ sec₁).queries w ws := rfl

private theorem fgRoC_costUB_eq {Γ₁ Γ₂ Δ₁ Γ₁' Γ₂' Δ₂ : List (Ty pqSig)}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂]
    (sim₂ : Var Γ₁' fgSimTy) (sec₂ : Var Γ₂' (B 192))
    (sim₁ : Var Γ₁ fgSimTy) (sec₁ : Var Γ₂ (B 192)) :
    (fgRoC K (Δ := Δ₂) sim₂ sec₂).costUB = (fgRoC K (Δ := Δ₁) sim₁ sec₁).costUB := rfl

private theorem fgRoRootC_queries_eq {Γ₁ Γ₂ Δ₁ Γ₁' Γ₂' Δ₂ : List (Ty pqSig)}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂]
    (sim₂ : Var Γ₁' fgSimTy) (x₂ : Var Γ₂' (.prod (B 32) (B 32)))
    (sim₁ : Var Γ₁ fgSimTy) (x₁ : Var Γ₂ (.prod (B 32) (B 32)))
    (w : pqGapDhIface.Tag → ℕ) (ws : PSamp → ℕ) :
    (fgRoRootC K (Δ := Δ₂) sim₂ x₂).queries w ws = (fgRoRootC K (Δ := Δ₁) sim₁ x₁).queries w ws := rfl

private theorem fgRoRootC_costUB_eq {Γ₁ Γ₂ Δ₁ Γ₁' Γ₂' Δ₂ : List (Ty pqSig)}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂]
    (sim₂ : Var Γ₁' fgSimTy) (x₂ : Var Γ₂' (.prod (B 32) (B 32)))
    (sim₁ : Var Γ₁ fgSimTy) (x₁ : Var Γ₂ (.prod (B 32) (B 32))) :
    (fgRoRootC K (Δ := Δ₂) sim₂ x₂).costUB = (fgRoRootC K (Δ := Δ₁) sim₁ x₁).costUB := rfl

private theorem fgRegisterC_queries_eq {Γ₁ Γ₂ Δ₁ Γ₁' Γ₂' Δ₂ : List (Ty pqSig)}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂]
    (sim₂ : Var Γ₁' fgSimTy) (sk₂ : Var Γ₂' (B 32))
    (sim₁ : Var Γ₁ fgSimTy) (sk₁ : Var Γ₂ (B 32))
    (w : pqGapDhIface.Tag → ℕ) (ws : PSamp → ℕ) :
    (fgRegisterC (Δ := Δ₂) sim₂ sk₂).queries w ws = (fgRegisterC (Δ := Δ₁) sim₁ sk₁).queries w ws := rfl

private theorem fgRegisterC_costUB_eq {Γ₁ Γ₂ Δ₁ Γ₁' Γ₂' Δ₂ : List (Ty pqSig)}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂]
    (sim₂ : Var Γ₁' fgSimTy) (sk₂ : Var Γ₂' (B 32))
    (sim₁ : Var Γ₁ fgSimTy) (sk₁ : Var Γ₂ (B 32)) :
    (fgRegisterC (Δ := Δ₂) sim₂ sk₂).costUB = (fgRegisterC (Δ := Δ₁) sim₁ sk₁).costUB := rfl

private theorem q_bind_raw {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₁ Γ₂ : List (Ty pqSig)} {a₁ a₂ b₁ b₂ : Ty pqSig}
    {c₁ : Comp pqxdhOps I Γ₁ a₁} {k₁ : Comp pqxdhOps I (a₁ :: Γ₁) b₁}
    {c₂ : Comp pqxdhOps I Γ₂ a₂} {k₂ : Comp pqxdhOps I (a₂ :: Γ₂) b₂}
    {w : I.Tag → ℕ} {ws : I.smp.Samp → ℕ}
    (hc : c₁.queries w ws = c₂.queries w ws) (hk : k₁.queries w ws = k₂.queries w ws) :
    (Comp.bind c₁ k₁).queries w ws = (Comp.bind c₂ k₂).queries w ws :=
  congrArg₂ (· + ·) hc hk

private theorem q_ite_raw {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₁ Γ₂ : List (Ty pqSig)} {t₁' t₂' : Ty pqSig}
    {b₁ : Expr pqxdhOps Γ₁ .bool} {t₁ f₁ : Comp pqxdhOps I Γ₁ t₁'}
    {b₂ : Expr pqxdhOps Γ₂ .bool} {t₂ f₂ : Comp pqxdhOps I Γ₂ t₂'}
    {w : I.Tag → ℕ} {ws : I.smp.Samp → ℕ}
    (ht : t₁.queries w ws = t₂.queries w ws) (hf : f₁.queries w ws = f₂.queries w ws) :
    (Comp.ite b₁ t₁ f₁).queries w ws = (Comp.ite b₂ t₂ f₂).queries w ws :=
  congrArg₂ max ht hf

private theorem q_caseOpt_raw {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₁ Γ₂ : List (Ty pqSig)} {a₁ a₂ t₁ t₂ : Ty pqSig}
    {e₁ : Expr pqxdhOps Γ₁ (.opt a₁)} {n₁ : Comp pqxdhOps I Γ₁ t₁} {s₁ : Comp pqxdhOps I (a₁ :: Γ₁) t₁}
    {e₂ : Expr pqxdhOps Γ₂ (.opt a₂)} {n₂ : Comp pqxdhOps I Γ₂ t₂} {s₂ : Comp pqxdhOps I (a₂ :: Γ₂) t₂}
    {w : I.Tag → ℕ} {ws : I.smp.Samp → ℕ}
    (hn : n₁.queries w ws = n₂.queries w ws) (hs : s₁.queries w ws = s₂.queries w ws) :
    (Comp.caseOpt e₁ n₁ s₁).queries w ws = (Comp.caseOpt e₂ n₂ s₂).queries w ws :=
  congrArg₂ max hn hs

private theorem q_caseSum_raw {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₁ Γ₂ : List (Ty pqSig)} {a₁ b₁ a₂ b₂ t₁ t₂ : Ty pqSig}
    {e₁ : Expr pqxdhOps Γ₁ (.sum a₁ b₁)} {l₁ : Comp pqxdhOps I (a₁ :: Γ₁) t₁} {r₁ : Comp pqxdhOps I (b₁ :: Γ₁) t₁}
    {e₂ : Expr pqxdhOps Γ₂ (.sum a₂ b₂)} {l₂ : Comp pqxdhOps I (a₂ :: Γ₂) t₂} {r₂ : Comp pqxdhOps I (b₂ :: Γ₂) t₂}
    {w : I.Tag → ℕ} {ws : I.smp.Samp → ℕ}
    (hl : l₁.queries w ws = l₂.queries w ws) (hr : r₁.queries w ws = r₂.queries w ws) :
    (Comp.caseSum e₁ l₁ r₁).queries w ws = (Comp.caseSum e₂ l₂ r₂).queries w ws :=
  congrArg₂ max hl hr

private theorem c_bind_raw_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₁ Γ₂ : List (Ty pqSig)} {a₁ a₂ b₁ b₂ : Ty pqSig}
    {c₁ : Comp pqxdhOps I Γ₁ a₁} {k₁ : Comp pqxdhOps I (a₁ :: Γ₁) b₁}
    {c₂ : Comp pqxdhOps I Γ₂ a₂} {k₂ : Comp pqxdhOps I (a₂ :: Γ₂) b₂}
    (hc : c₁.costUB = c₂.costUB) (hk : k₁.costUB = k₂.costUB) :
    (Comp.bind c₁ k₁).costUB = (Comp.bind c₂ k₂).costUB :=
  congrArg (· + 1) (congrArg₂ (· + ·) hc hk)

private theorem c_bind_raw_le_r {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₁ Γ₂ : List (Ty pqSig)} {a₁ a₂ b₁ b₂ : Ty pqSig}
    {c₁ : Comp pqxdhOps I Γ₁ a₁} {k₁ : Comp pqxdhOps I (a₁ :: Γ₁) b₁}
    {c₂ : Comp pqxdhOps I Γ₂ a₂} {k₂ : Comp pqxdhOps I (a₂ :: Γ₂) b₂} {d : ℕ}
    (hc : c₁.costUB = c₂.costUB) (hk : k₁.costUB ≤ k₂.costUB + d) :
    (Comp.bind c₁ k₁).costUB ≤ (Comp.bind c₂ k₂).costUB + d := by
  change c₁.costUB + k₁.costUB + 1 ≤ c₂.costUB + k₂.costUB + 1 + d; omega

private theorem c_bind_raw_le_l {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₁ Γ₂ : List (Ty pqSig)} {a₁ a₂ b₁ b₂ : Ty pqSig}
    {c₁ : Comp pqxdhOps I Γ₁ a₁} {k₁ : Comp pqxdhOps I (a₁ :: Γ₁) b₁}
    {c₂ : Comp pqxdhOps I Γ₂ a₂} {k₂ : Comp pqxdhOps I (a₂ :: Γ₂) b₂} {d : ℕ}
    (hc : c₁.costUB ≤ c₂.costUB + d) (hk : k₁.costUB = k₂.costUB) :
    (Comp.bind c₁ k₁).costUB ≤ (Comp.bind c₂ k₂).costUB + d := by
  change c₁.costUB + k₁.costUB + 1 ≤ c₂.costUB + k₂.costUB + 1 + d; omega

private theorem c_ret_le {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₁ Γ₂ : List (Ty pqSig)} {t₁ t₂ : Ty pqSig}
    {e₁ : Expr pqxdhOps Γ₁ t₁} {e₂ : Expr pqxdhOps Γ₂ t₂} {d : ℕ}
    (he : e₁.costUB ≤ e₂.costUB + d) :
    (Comp.ret (I := I) e₁).costUB ≤ (Comp.ret (I := I) e₂).costUB + d := by
  change e₁.costUB + 1 ≤ e₂.costUB + 1 + d; omega

private theorem c_ite_raw_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₁ Γ₂ : List (Ty pqSig)} {t₁' t₂' : Ty pqSig}
    {b₁ : Expr pqxdhOps Γ₁ .bool} {t₁ f₁ : Comp pqxdhOps I Γ₁ t₁'}
    {b₂ : Expr pqxdhOps Γ₂ .bool} {t₂ f₂ : Comp pqxdhOps I Γ₂ t₂'}
    (hb : b₁.costUB = b₂.costUB) (ht : t₁.costUB = t₂.costUB) (hf : f₁.costUB = f₂.costUB) :
    (Comp.ite b₁ t₁ f₁).costUB = (Comp.ite b₂ t₂ f₂).costUB :=
  congrArg (· + 1) (congrArg₂ (· + ·) hb (congrArg₂ (· + ·) ht hf))

private theorem c_ite_raw_le_r {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₁ Γ₂ : List (Ty pqSig)} {t₁' t₂' : Ty pqSig}
    {b₁ : Expr pqxdhOps Γ₁ .bool} {t₁ f₁ : Comp pqxdhOps I Γ₁ t₁'}
    {b₂ : Expr pqxdhOps Γ₂ .bool} {t₂ f₂ : Comp pqxdhOps I Γ₂ t₂'} {d : ℕ}
    (hb : b₁.costUB = b₂.costUB) (ht : t₁.costUB = t₂.costUB) (hf : f₁.costUB ≤ f₂.costUB + d) :
    (Comp.ite b₁ t₁ f₁).costUB ≤ (Comp.ite b₂ t₂ f₂).costUB + d := by
  change b₁.costUB + (t₁.costUB + f₁.costUB) + 1 ≤ b₂.costUB + (t₂.costUB + f₂.costUB) + 1 + d; omega

private theorem c_caseOpt_raw_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₁ Γ₂ : List (Ty pqSig)} {a₁ a₂ t₁ t₂ : Ty pqSig}
    {e₁ : Expr pqxdhOps Γ₁ (.opt a₁)} {n₁ : Comp pqxdhOps I Γ₁ t₁} {s₁ : Comp pqxdhOps I (a₁ :: Γ₁) t₁}
    {e₂ : Expr pqxdhOps Γ₂ (.opt a₂)} {n₂ : Comp pqxdhOps I Γ₂ t₂} {s₂ : Comp pqxdhOps I (a₂ :: Γ₂) t₂}
    (he : e₁.costUB = e₂.costUB) (hn : n₁.costUB = n₂.costUB) (hs : s₁.costUB = s₂.costUB) :
    (Comp.caseOpt e₁ n₁ s₁).costUB = (Comp.caseOpt e₂ n₂ s₂).costUB :=
  congrArg (· + 1) (congrArg₂ (· + ·) he (congrArg₂ (· + ·) hn hs))

private theorem c_caseOpt_raw_le_r {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₁ Γ₂ : List (Ty pqSig)} {a₁ a₂ t₁ t₂ : Ty pqSig}
    {e₁ : Expr pqxdhOps Γ₁ (.opt a₁)} {n₁ : Comp pqxdhOps I Γ₁ t₁} {s₁ : Comp pqxdhOps I (a₁ :: Γ₁) t₁}
    {e₂ : Expr pqxdhOps Γ₂ (.opt a₂)} {n₂ : Comp pqxdhOps I Γ₂ t₂} {s₂ : Comp pqxdhOps I (a₂ :: Γ₂) t₂} {d : ℕ}
    (he : e₁.costUB = e₂.costUB) (hn : n₁.costUB = n₂.costUB) (hs : s₁.costUB ≤ s₂.costUB + d) :
    (Comp.caseOpt e₁ n₁ s₁).costUB ≤ (Comp.caseOpt e₂ n₂ s₂).costUB + d := by
  change e₁.costUB + (n₁.costUB + s₁.costUB) + 1 ≤ e₂.costUB + (n₂.costUB + s₂.costUB) + 1 + d; omega

private meta def stepQOnce : Lean.Elab.Tactic.TacticM Bool := do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty ← Lean.instantiateMVars (← g.getType)
  let some (_, lhs, _) := ty.eq? | return false
  let lhs := lhs.cleanupAnnotations
  unless lhs.isAppOfArity ``Comp.queries 10 do return false
  let c := (lhs.getArg! 9).cleanupAnnotations
  let some fn := c.getAppFn.constName? | return false
  let lem? : Option Lean.Name := match fn with
    | ``mkSecretPosC => some ``mkSecretPosC_queries_eq
    | ``twoSideC => some ``twoSideC_queries_eq
    | ``twoSideOptC => some ``twoSideOptC_queries_eq
    | ``patchC => some ``patchC_queries_eq
    | ``rootPatchC => some ``rootPatchC_queries_eq
    | ``findHonestC => some ``findHonestC_queries_eq
    | ``resolveSigPkC => some ``resolveSigPkC_queries_eq
    | ``koskBundleOkPowsC => some ``koskBundleOkPowsC_queries_eq
    | ``koskSenderOkPowsC => some ``koskSenderOkPowsC_queries_eq
    | ``lookupSpkSkC => some ``lookupSpkSkC_queries_eq
    | ``Comp.sampleBytes32C => some ``q_sampleBytes32C
    | ``Comp.sampleRandom64C => some ``q_sampleRandom64C
    | ``Comp.sampleDrKey96C => some ``q_sampleDrKey96C
    | ``Comp.queryPrimC => some ``q_queryPrimC
    | ``Comp.ret => some ``q_ret
    | ``Comp.bind => some ``q_bind_raw
    | ``Comp.ite => some ``q_ite_raw
    | ``Comp.caseOpt => some ``q_caseOpt_raw
    | ``Comp.caseSum => some ``q_caseSum_raw
    | ``Comp.liftChal => some ``q_liftChal
    | ``KeyInd1KeyGapDh.liftGdhComp => some ``q_liftGdh
    | _ => none
  let some lem := lem? | return false
  let gs ← g.applyConst lem
  Lean.Elab.Tactic.replaceMainGoal gs
  return true

local elab "step_q_eq" : tactic => do
  let mut progress := true
  while progress do
    progress := false
    let gs ← Lean.Elab.Tactic.getGoals
    let mut next : List Lean.MVarId := []
    for g in gs do
      Lean.Elab.Tactic.setGoals [g]
      if ← stepQOnce then
        progress := true
      next := next ++ (← Lean.Elab.Tactic.getGoals)
    Lean.Elab.Tactic.setGoals next

private meta def stepCOnce : Lean.Elab.Tactic.TacticM Bool := do
  let g ← Lean.Elab.Tactic.getMainGoal
  let ty ← Lean.instantiateMVars (← g.getType)
  let some (_, lhs, _) := ty.eq? | return false
  let lhs := lhs.cleanupAnnotations
  if lhs.isAppOfArity ``Expr.costUB 5 then
    g.refl
    Lean.Elab.Tactic.replaceMainGoal []
    return true
  unless lhs.isAppOfArity ``Comp.costUB 8 do return false
  let c := (lhs.getArg! 7).cleanupAnnotations
  let some fn := c.getAppFn.constName? | return false
  let lem? : Option Lean.Name := match fn with
    | ``mkSecretPosC => some ``mkSecretPosC_costUB_eq
    | ``twoSideC => some ``twoSideC_costUB_eq
    | ``twoSideOptC => some ``twoSideOptC_costUB_eq
    | ``patchC => some ``patchC_costUB_eq
    | ``rootPatchC => some ``rootPatchC_costUB_eq
    | ``findHonestC => some ``findHonestC_costUB_eq
    | ``resolveSigPkC => some ``resolveSigPkC_costUB_eq
    | ``koskBundleOkPowsC => some ``koskBundleOkPowsC_costUB_eq
    | ``koskSenderOkPowsC => some ``koskSenderOkPowsC_costUB_eq
    | ``lookupSpkSkC => some ``lookupSpkSkC_costUB_eq
    | ``Comp.sampleBytes32C => some ``c_sampleBytes32C_eq
    | ``Comp.sampleRandom64C => some ``c_sampleRandom64C_eq
    | ``Comp.sampleDrKey96C => some ``c_sampleDrKey96C_eq
    | ``Comp.queryPrimC => some ``c_queryPrimC_eq
    | ``Comp.ret => some ``c_ret_eq
    | ``Comp.bind => some ``c_bind_raw_eq
    | ``Comp.ite => some ``c_ite_raw_eq
    | ``Comp.caseOpt => some ``c_caseOpt_raw_eq
    | ``Comp.liftChal => some ``c_liftChal_eq
    | _ => none
  let some lem := lem? | return false
  let gs ← g.applyConst lem
  Lean.Elab.Tactic.replaceMainGoal gs
  return true

local elab "step_c_eq" : tactic => do
  let mut progress := true
  while progress do
    progress := false
    let gs ← Lean.Elab.Tactic.getGoals
    let mut next : List Lean.MVarId := []
    for g in gs do
      Lean.Elab.Tactic.setGoals [g]
      if ← stepCOnce then
        progress := true
      next := next ++ (← Lean.Elab.Tactic.getGoals)
    Lean.Elab.Tactic.setGoals next

private theorem fgRecvC_queries_eq (opk : Bool) {Γ₁ Γ₂ Δ₁ Γ₁' Γ₂' Δ₂ : List (Ty pqSig)}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂]
    (sim₂ : Var Γ₁' fgSimTy) (x₂ : Var Γ₂' recvQTy)
    (sim₁ : Var Γ₁ fgSimTy) (x₁ : Var Γ₂ recvQTy)
    (w : pqGapDhIface.Tag → ℕ) (ws : PSamp → ℕ) :
    (fgRecvC S K opk (Δ := Δ₂) sim₂ x₂).queries w ws =
      (fgRecvC S K opk (Δ := Δ₁) sim₁ x₁).queries w ws := by
  dsimp only [fgRecvC, letV, bindV, caseOptV, caseSumV, Comp.iteC, Comp.letC, Comp.caseOptC, Comp.caseSumC]
  step_q_eq
  cases opk <;> rfl

private theorem fgRecvC_costUB_eq (opk : Bool) {Γ₁ Γ₂ Δ₁ Γ₁' Γ₂' Δ₂ : List (Ty pqSig)}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂]
    (sim₂ : Var Γ₁' fgSimTy) (x₂ : Var Γ₂' recvQTy)
    (sim₁ : Var Γ₁ fgSimTy) (x₁ : Var Γ₂ recvQTy) :
    (fgRecvC S K opk (Δ := Δ₂) sim₂ x₂).costUB =
      (fgRecvC S K opk (Δ := Δ₁) sim₁ x₁).costUB := by
  cases opk <;> (dsimp only [fgRecvC, letV, bindV, caseOptV, caseSumV, Comp.iteC, Comp.letC, Comp.caseOptC, Comp.caseSumC]; step_c_eq; rfl)

private theorem fgRecvB_queries_eq (opk : Bool) {Γ₁ Γ₂ Δ₁ Γ₁' Γ₂' Δ₂ : List (Ty pqSig)}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂]
    (sim₂ : Var Γ₁' fgSimTy) (x₂ : Var Γ₂' recvQTy)
    (sim₁ : Var Γ₁ fgSimTy) (x₁ : Var Γ₂ recvQTy)
    (w : pqGapDhIface.Tag → ℕ) (ws : PSamp → ℕ) :
    (fgRecvB S K opk (Δ := Δ₂) sim₂ x₂).queries w ws =
      (fgRecvB S K opk (Δ := Δ₁) sim₁ x₁).queries w ws := by
  unfold fgRecvB
  exact q_ite q_ret (q_letV (fgRecvC_queries_eq S K opk _ _ _ _ _ _))

private theorem fgRecvB_costUB_eq (opk : Bool) {Γ₁ Γ₂ Δ₁ Γ₁' Γ₂' Δ₂ : List (Ty pqSig)}
    [Ext Γ₁ Δ₁] [Ext Γ₂ Δ₁] [Ext Γ₁' Δ₂] [Ext Γ₂' Δ₂]
    (sim₂ : Var Γ₁' fgSimTy) (x₂ : Var Γ₂' recvQTy)
    (sim₁ : Var Γ₁ fgSimTy) (x₁ : Var Γ₂ recvQTy) :
    (fgRecvB S K opk (Δ := Δ₂) sim₂ x₂).costUB =
      (fgRecvB S K opk (Δ := Δ₁) sim₁ x₁).costUB := by
  unfold fgRecvB
  apply c_ite_eq; · rfl
  · rfl
  · apply c_letV_eq; · rfl
    exact fgRecvC_costUB_eq S K opk _ _ _ _

/-! ### Factored 2C-vs-C bridges for `fg*` and `a1g*` -/

private theorem fgInitPrin2C_queries_eq {Γp₁ Γs₁ Γu₁ Δ₁ Γp₂ Γs₂ Γu₂ Δ₂ : List (Ty pqSig)}
    [Ext Γp₁ Δ₁] [Ext Γs₁ Δ₁] [Ext Γu₁ Δ₁] [Ext Γp₂ Δ₂] [Ext Γs₂ Δ₂] [Ext Γu₂ Δ₂]
    (pa2 : Var Γp₂ a1gParams2Ty) (sim2 : Var Γs₂ fgSimTy) (u2 : Var Γu₂ .nat)
    (pa1 : Var Γp₁ paramsTy) (sim1 : Var Γs₁ fgSimTy) (u1 : Var Γu₁ .nat)
    (w : pqGapDhIface.Tag → ℕ) (ws : PSamp → ℕ) :
    (fgInitPrin2C K (Δ := Δ₂) pa2 sim2 u2).queries w ws =
      (fgInitPrinC K (Δ := Δ₁) pa1 sim1 u1).queries w ws := rfl

private theorem fgInitPrin2C_costUB_le {Γp₁ Γs₁ Γu₁ Δ₁ Γp₂ Γs₂ Γu₂ Δ₂ : List (Ty pqSig)}
    [Ext Γp₁ Δ₁] [Ext Γs₁ Δ₁] [Ext Γu₁ Δ₁] [Ext Γp₂ Δ₂] [Ext Γs₂ Δ₂] [Ext Γu₂ Δ₂]
    (pa2 : Var Γp₂ a1gParams2Ty) (sim2 : Var Γs₂ fgSimTy) (u2 : Var Γu₂ .nat)
    (pa1 : Var Γp₁ paramsTy) (sim1 : Var Γs₁ fgSimTy) (u1 : Var Γu₁ .nat) :
    (fgInitPrin2C K (Δ := Δ₂) pa2 sim2 u2).costUB ≤
      (fgInitPrinC K (Δ := Δ₁) pa1 sim1 u1).costUB + 10 := by
  unfold fgInitPrin2C fgInitPrinC
  apply c_letV_le_r; · rfl
  apply c_ite_le_r; · rfl
  · rfl
  apply c_letV_le_l
  · simp only [eCaseSum, pa2Role, paTI, natEq, v, Expr.costUB]; omega
  · rfl

private theorem fgGenSpk2C_queries_eq {Γp₁ Γs₁ Γx₁ Δ₁ Γp₂ Γs₂ Γx₂ Δ₂ : List (Ty pqSig)}
    [Ext Γp₁ Δ₁] [Ext Γs₁ Δ₁] [Ext Γx₁ Δ₁] [Ext Γp₂ Δ₂] [Ext Γs₂ Δ₂] [Ext Γx₂ Δ₂]
    (pa2 : Var Γp₂ a1gParams2Ty) (sim2 : Var Γs₂ fgSimTy) (x2 : Var Γx₂ (.prod .nat .nat))
    (pa1 : Var Γp₁ paramsTy) (sim1 : Var Γs₁ fgSimTy) (x1 : Var Γx₁ (.prod .nat .nat))
    (w : pqGapDhIface.Tag → ℕ) (ws : PSamp → ℕ) :
    (fgGenSpk2C K (Δ := Δ₂) pa2 sim2 x2).queries w ws =
      (fgGenSpkC S K (Δ := Δ₁) pa1 sim1 x1).queries w ws := rfl

private theorem fgGenSpk2C_costUB_le {Γp₁ Γs₁ Γx₁ Δ₁ Γp₂ Γs₂ Γx₂ Δ₂ : List (Ty pqSig)}
    [Ext Γp₁ Δ₁] [Ext Γs₁ Δ₁] [Ext Γx₁ Δ₁] [Ext Γp₂ Δ₂] [Ext Γs₂ Δ₂] [Ext Γx₂ Δ₂]
    (pa2 : Var Γp₂ a1gParams2Ty) (sim2 : Var Γs₂ fgSimTy) (x2 : Var Γx₂ (.prod .nat .nat))
    (pa1 : Var Γp₁ paramsTy) (sim1 : Var Γs₁ fgSimTy) (x1 : Var Γx₁ (.prod .nat .nat)) :
    (fgGenSpk2C K (Δ := Δ₂) pa2 sim2 x2).costUB ≤
      (fgGenSpkC S K (Δ := Δ₁) pa1 sim1 x1).costUB + 20 := by
  unfold fgGenSpk2C fgGenSpkC
  apply c_letV_le_r; · rfl
  apply c_ite_le_r; · rfl
  · rfl
  apply c_caseOpt_le_r; · rfl
  · rfl
  apply c_letV_le_l
  · simp only [eCaseOpt, pa2TS, nat2Eq, natEq, paTS, v, Expr.costUB]; omega
  · rfl

private theorem fgSend2C_queries_eq (opk : Bool) {Γp₁ Γs₁ Γx₁ Δ₁ Γp₂ Γs₂ Γx₂ Δ₂ : List (Ty pqSig)}
    [Ext Γp₁ Δ₁] [Ext Γs₁ Δ₁] [Ext Γx₁ Δ₁] [Ext Γp₂ Δ₂] [Ext Γs₂ Δ₂] [Ext Γx₂ Δ₂]
    (pa2 : Var Γp₂ a1gParams2Ty) (sim2 : Var Γs₂ fgSimTy) (x2 : Var Γx₂ sendQTy)
    (pa1 : Var Γp₁ paramsTy) (sim1 : Var Γs₁ fgSimTy) (x1 : Var Γx₁ sendQTy)
    (w : pqGapDhIface.Tag → ℕ) (ws : PSamp → ℕ) :
    (fgSend2C S K opk (Δ := Δ₂) pa2 sim2 x2).queries w ws =
      (fgSendC S K opk (Δ := Δ₁) pa1 sim1 x1).queries w ws := by
  dsimp only [fgSend2C, fgSendC, letV, bindV, caseOptV, caseSumV, Comp.iteC, Comp.letC, Comp.caseOptC, Comp.caseSumC]
  step_q_eq

private theorem fgSend2C_costUB_le (opk : Bool) {Γp₁ Γs₁ Γx₁ Δ₁ Γp₂ Γs₂ Γx₂ Δ₂ : List (Ty pqSig)}
    [Ext Γp₁ Δ₁] [Ext Γs₁ Δ₁] [Ext Γx₁ Δ₁] [Ext Γp₂ Δ₂] [Ext Γs₂ Δ₂] [Ext Γx₂ Δ₂]
    (pa2 : Var Γp₂ a1gParams2Ty) (sim2 : Var Γs₂ fgSimTy) (x2 : Var Γx₂ sendQTy)
    (pa1 : Var Γp₁ paramsTy) (sim1 : Var Γs₁ fgSimTy) (x1 : Var Γx₁ sendQTy) :
    (fgSend2C S K opk (Δ := Δ₂) pa2 sim2 x2).costUB ≤
      (fgSendC S K opk (Δ := Δ₁) pa1 sim1 x1).costUB + 40 := by
  dsimp only [fgSend2C, fgSendC, letV, bindV, caseOptV, caseSumV, Comp.iteC, Comp.letC, Comp.caseOptC, Comp.caseSumC]
  apply c_ite_raw_le_r; · (cases opk <;> rfl)
  · rfl
  apply c_bind_raw_le_r; · rfl
  apply c_bind_raw_le_r; · rfl
  apply c_bind_raw_le_r; · rfl
  apply c_bind_raw_le_r; · rfl
  apply c_bind_raw_le_r; · rfl
  apply c_bind_raw_le_r; · (cases opk <;> rfl)
  apply c_ite_raw_le_r; · rfl
  · rfl
  apply c_ite_raw_le_r; · rfl
  · rfl
  apply c_caseOpt_raw_le_r; · rfl
  · rfl
  apply c_bind_raw_le_r; · exact c_liftChal_eq (findHonestC_costUB_eq S K _ _ rfl)
  apply c_bind_raw_le_r; · rfl
  apply c_ite_raw_le_r; · rfl
  · rfl
  apply c_bind_raw_le_r; · exact c_liftChal_eq (koskBundleOkPowsC_costUB_eq S K _ _ _ _ _ _)
  apply c_ite_raw_le_r; · rfl
  · rfl
  apply c_bind_raw_le_l
  · apply c_ret_le
    cases opk
    · simp only [eCaseSum, pa2Role, paTI, nat2Eq, natEq, v, Expr.costUB, Bool.false_eq_true, ite_false]; omega
    · simp only [eCaseSum, pa2Role, paTI, nat2Eq, natEq, v, Expr.costUB, ite_true]; omega
  · step_c_eq

private theorem fgStep2C_queries_eq {Γp₁ Γs₁ Γq₁ Δ₁ Γp₂ Γs₂ Γq₂ Δ₂ : List (Ty pqSig)}
    [Ext Γp₁ Δ₁] [Ext Γs₁ Δ₁] [Ext Γq₁ Δ₁] [Ext Γp₂ Δ₂] [Ext Γs₂ Δ₂] [Ext Γq₂ Δ₂]
    (pa2 : Var Γp₂ a1gParams2Ty) (sim2 : Var Γs₂ fgSimTy) (q2 : Var Γq₂ authQueryTy)
    (pa1 : Var Γp₁ paramsTy) (sim1 : Var Γs₁ fgSimTy) (q1 : Var Γq₁ authQueryTy)
    (w : pqGapDhIface.Tag → ℕ) (ws : PSamp → ℕ) :
    (fgStep2C S K (Δ := Δ₂) pa2 sim2 q2).queries w ws =
      (fgStepC S K (Δ := Δ₁) pa1 sim1 q1).queries w ws := by
  unfold fgStep2C fgStepC
  apply q_caseSum; · exact fgInitPrin2C_queries_eq K _ _ _ _ _ _ _ _
  apply q_caseSum; · exact onBaseF_queries_eq _ _ _ _ _ _ (corruptB_queries_eq K _ _ _ _ _ _)
  apply q_caseSum; · exact fgGenSpk2C_queries_eq S K _ _ _ _ _ _ _ _
  apply q_caseSum; · exact onBaseF_queries_eq _ _ _ _ _ _ (genOpkB_queries_eq K _ _ _ _ _ _)
  apply q_caseSum; · exact fgSend2C_queries_eq S K true _ _ _ _ _ _ _ _
  apply q_caseSum; · exact fgSend2C_queries_eq S K false _ _ _ _ _ _ _ _
  apply q_caseSum; · exact fgRecvB_queries_eq S K true _ _ _ _ _ _
  apply q_caseSum; · exact fgRecvB_queries_eq S K false _ _ _ _ _ _
  apply q_caseSum; · exact fgRoC_queries_eq K _ _ _ _ _ _
  apply q_caseSum; · exact fgRoRootC_queries_eq K _ _ _ _ _ _
  apply q_caseSum; · exact q_ret
  exact fgRegisterC_queries_eq _ _ _ _ _ _

private theorem fgStep2C_costUB_le {Γp₁ Γs₁ Γq₁ Δ₁ Γp₂ Γs₂ Γq₂ Δ₂ : List (Ty pqSig)}
    [Ext Γp₁ Δ₁] [Ext Γs₁ Δ₁] [Ext Γq₁ Δ₁] [Ext Γp₂ Δ₂] [Ext Γs₂ Δ₂] [Ext Γq₂ Δ₂]
    (pa2 : Var Γp₂ a1gParams2Ty) (sim2 : Var Γs₂ fgSimTy) (q2 : Var Γq₂ authQueryTy)
    (pa1 : Var Γp₁ paramsTy) (sim1 : Var Γs₁ fgSimTy) (q1 : Var Γq₁ authQueryTy) :
    (fgStep2C S K (Δ := Δ₂) pa2 sim2 q2).costUB ≤ (fgStepC S K (Δ := Δ₁) pa1 sim1 q1).costUB + 150 := by
  unfold fgStep2C fgStepC
  refine c_le_mono ?_ (by decide : 10 + (0 + (20 + (0 + (40 + (40 + (0 + (0 + (0 + (0 + (0 + 0)))))))))) ≤ 150)
  apply c_caseSum_le; · rfl
  · exact fgInitPrin2C_costUB_le K _ _ _ _ _ _
  apply c_caseSum_le; · rfl
  · exact c_le_of_eq (onBaseF_costUB_eq _ _ _ _ (corruptB_costUB_eq K _ _ _ _))
  apply c_caseSum_le; · rfl
  · exact fgGenSpk2C_costUB_le S K _ _ _ _ _ _
  apply c_caseSum_le; · rfl
  · exact c_le_of_eq (onBaseF_costUB_eq _ _ _ _ (genOpkB_costUB_eq K _ _ _ _))
  apply c_caseSum_le; · rfl
  · exact fgSend2C_costUB_le S K true _ _ _ _ _ _
  apply c_caseSum_le; · rfl
  · exact fgSend2C_costUB_le S K false _ _ _ _ _ _
  apply c_caseSum_le; · rfl
  · exact c_le_of_eq (fgRecvB_costUB_eq S K true _ _ _ _)
  apply c_caseSum_le; · rfl
  · exact c_le_of_eq (fgRecvB_costUB_eq S K false _ _ _ _)
  apply c_caseSum_le; · rfl
  · exact c_le_of_eq (fgRoC_costUB_eq K _ _ _ _)
  apply c_caseSum_le; · rfl
  · exact c_le_of_eq (fgRoRootC_costUB_eq K _ _ _ _)
  apply c_caseSum_le; · rfl
  · exact c_le_of_eq rfl
  · exact c_le_of_eq (fgRegisterC_costUB_eq _ _ _ _)

private theorem a1gInitPrin2C_queries_eq {Γp₁ Γs₁ Γu₁ Δ₁ Γp₂ Γs₂ Γu₂ Δ₂ : List (Ty pqSig)}
    [Ext Γp₁ Δ₁] [Ext Γs₁ Δ₁] [Ext Γu₁ Δ₁] [Ext Γp₂ Δ₂] [Ext Γs₂ Δ₂] [Ext Γu₂ Δ₂]
    (pa2 : Var Γp₂ a1gParams2Ty) (sim2 : Var Γs₂ fgSimTy) (u2 : Var Γu₂ .nat)
    (pa1 : Var Γp₁ paramsTy) (sim1 : Var Γs₁ fgSimTy) (u1 : Var Γu₁ .nat)
    (w : pqGapDhIface.Tag → ℕ) (ws : PSamp → ℕ) :
    (a1gInitPrin2C K (Δ := Δ₂) pa2 sim2 u2).queries w ws =
      (a1gInitPrinC K (Δ := Δ₁) pa1 sim1 u1).queries w ws := rfl

private theorem a1gInitPrin2C_costUB_le {Γp₁ Γs₁ Γu₁ Δ₁ Γp₂ Γs₂ Γu₂ Δ₂ : List (Ty pqSig)}
    [Ext Γp₁ Δ₁] [Ext Γs₁ Δ₁] [Ext Γu₁ Δ₁] [Ext Γp₂ Δ₂] [Ext Γs₂ Δ₂] [Ext Γu₂ Δ₂]
    (pa2 : Var Γp₂ a1gParams2Ty) (sim2 : Var Γs₂ fgSimTy) (u2 : Var Γu₂ .nat)
    (pa1 : Var Γp₁ paramsTy) (sim1 : Var Γs₁ fgSimTy) (u1 : Var Γu₁ .nat) :
    (a1gInitPrin2C K (Δ := Δ₂) pa2 sim2 u2).costUB ≤
      (a1gInitPrinC K (Δ := Δ₁) pa1 sim1 u1).costUB + 10 := by
  unfold a1gInitPrin2C a1gInitPrinC
  apply c_letV_le_r; · rfl
  apply c_ite_le_r; · rfl
  · rfl
  apply c_letV_le_l
  · simp only [eCaseSum, pa2Role, paTI, natEq, v, Expr.costUB]; omega
  · rfl

private theorem a1gGenSpk2C_queries_eq {Γp₁ Γs₁ Γb₁ Γx₁ Δ₁ Γp₂ Γs₂ Γb₂ Γx₂ Δ₂ : List (Ty pqSig)}
    [Ext Γp₁ Δ₁] [Ext Γs₁ Δ₁] [Ext Γb₁ Δ₁] [Ext Γx₁ Δ₁]
    [Ext Γp₂ Δ₂] [Ext Γs₂ Δ₂] [Ext Γb₂ Δ₂] [Ext Γx₂ Δ₂]
    (pa2 : Var Γp₂ a1gParams2Ty) (sim2 : Var Γs₂ fgSimTy) (sigB2 : Var Γb₂ .nat)
    (x2 : Var Γx₂ (.prod .nat .nat))
    (pa1 : Var Γp₁ paramsTy) (sim1 : Var Γs₁ fgSimTy) (sigB1 : Var Γb₁ .nat)
    (x1 : Var Γx₁ (.prod .nat .nat))
    (w : pqSigAndDdhIface.Tag → ℕ) (ws : PSamp → ℕ) :
    (a1gGenSpk2C K (Δ := Δ₂) pa2 sim2 sigB2 x2).queries w ws =
      (a1gGenSpkC S K (Δ := Δ₁) pa1 sim1 sigB1 x1).queries w ws := rfl

private theorem a1gGenSpk2C_costUB_le {Γp₁ Γs₁ Γb₁ Γx₁ Δ₁ Γp₂ Γs₂ Γb₂ Γx₂ Δ₂ : List (Ty pqSig)}
    [Ext Γp₁ Δ₁] [Ext Γs₁ Δ₁] [Ext Γb₁ Δ₁] [Ext Γx₁ Δ₁]
    [Ext Γp₂ Δ₂] [Ext Γs₂ Δ₂] [Ext Γb₂ Δ₂] [Ext Γx₂ Δ₂]
    (pa2 : Var Γp₂ a1gParams2Ty) (sim2 : Var Γs₂ fgSimTy) (sigB2 : Var Γb₂ .nat)
    (x2 : Var Γx₂ (.prod .nat .nat))
    (pa1 : Var Γp₁ paramsTy) (sim1 : Var Γs₁ fgSimTy) (sigB1 : Var Γb₁ .nat)
    (x1 : Var Γx₁ (.prod .nat .nat)) :
    (a1gGenSpk2C K (Δ := Δ₂) pa2 sim2 sigB2 x2).costUB ≤
      (a1gGenSpkC S K (Δ := Δ₁) pa1 sim1 sigB1 x1).costUB + 20 := by
  unfold a1gGenSpk2C a1gGenSpkC
  apply c_letV_le_r; · rfl
  apply c_ite_le_r; · rfl
  · rfl
  apply c_caseOpt_le_r; · rfl
  · rfl
  apply c_ite_le_r; · rfl
  · rfl
  apply c_letV_le_l
  · simp only [eCaseOpt, pa2TS, nat2Eq, natEq, paTS, v, Expr.costUB]; omega
  · rfl

private theorem a1gPre2C_queries_eq {Γp₁ Γs₁ Γb₁ Γq₁ Δ₁ Γp₂ Γs₂ Γb₂ Γq₂ Δ₂ : List (Ty pqSig)}
    [Ext Γp₁ Δ₁] [Ext Γs₁ Δ₁] [Ext Γb₁ Δ₁] [Ext Γq₁ Δ₁]
    [Ext Γp₂ Δ₂] [Ext Γs₂ Δ₂] [Ext Γb₂ Δ₂] [Ext Γq₂ Δ₂]
    (pa2 : Var Γp₂ a1gParams2Ty) (sim2 : Var Γs₂ fgSimTy) (sigB2 : Var Γb₂ .nat) (q2 : Var Γq₂ authQueryTy)
    (pa1 : Var Γp₁ paramsTy) (sim1 : Var Γs₁ fgSimTy) (sigB1 : Var Γb₁ .nat) (q1 : Var Γq₁ authQueryTy)
    (w : pqSigAndDdhIface.Tag → ℕ) (ws : PSamp → ℕ) :
    (a1gPre2C K (Δ := Δ₂) pa2 sim2 sigB2 q2).queries w ws =
      (a1gPreC S K (Δ := Δ₁) pa1 sim1 sigB1 q1).queries w ws := by
  unfold a1gPre2C a1gPreC
  apply q_caseSum
  · apply q_bindV (q_liftGdh (a1gInitPrin2C_queries_eq K _ _ _ _ _ _ _ _)); exact q_ret
  apply q_caseSum; · exact q_ret
  apply q_caseSum
  · apply q_ite
    · apply q_bindV (a1gGenSpk2C_queries_eq S K _ _ _ _ _ _ _ _ _ _); exact q_ret
    · exact q_ret
  exact q_ret

private theorem a1gPre2C_costUB_le {Γp₁ Γs₁ Γb₁ Γq₁ Δ₁ Γp₂ Γs₂ Γb₂ Γq₂ Δ₂ : List (Ty pqSig)}
    [Ext Γp₁ Δ₁] [Ext Γs₁ Δ₁] [Ext Γb₁ Δ₁] [Ext Γq₁ Δ₁]
    [Ext Γp₂ Δ₂] [Ext Γs₂ Δ₂] [Ext Γb₂ Δ₂] [Ext Γq₂ Δ₂]
    (pa2 : Var Γp₂ a1gParams2Ty) (sim2 : Var Γs₂ fgSimTy) (sigB2 : Var Γb₂ .nat) (q2 : Var Γq₂ authQueryTy)
    (pa1 : Var Γp₁ paramsTy) (sim1 : Var Γs₁ fgSimTy) (sigB1 : Var Γb₁ .nat) (q1 : Var Γq₁ authQueryTy) :
    (a1gPre2C K (Δ := Δ₂) pa2 sim2 sigB2 q2).costUB ≤ (a1gPreC S K (Δ := Δ₁) pa1 sim1 sigB1 q1).costUB + 70 := by
  unfold a1gPre2C a1gPreC
  refine c_le_mono ?_ (by decide : 10 + (0 + ((10 + 20 + 0) + 0)) ≤ 70)
  apply c_caseSum_le; · rfl
  · apply c_bindV_le_l (c_liftGdh_le (a1gInitPrin2C_costUB_le K _ _ _ _ _ _)); rfl
  apply c_caseSum_le; · rfl
  · exact c_le_of_eq rfl
  apply c_caseSum_le; · rfl
  · apply c_ite_le
    · simp only [eCaseSum, pa2Role, paTI, natEq, v, Expr.costUB]; omega
    · apply c_bindV_le_l (a1gGenSpk2C_costUB_le S K _ _ _ _ _ _ _ _); rfl
    · exact c_le_of_eq rfl
  · exact c_le_of_eq rfl

private theorem a1gStep2C_queries_eq_a1gStepC {Γs₁ Γq₁ Δ₁ Γs₂ Γq₂ Δ₂ : List (Ty pqSig)}
    [Ext Γs₁ Δ₁] [Ext Γq₁ Δ₁] [Ext Γs₂ Δ₂] [Ext Γq₂ Δ₂]
    (st2 : Var Γs₂ a1g2StTy) (q2 : Var Γq₂ authQueryTy) (st1 : Var Γs₁ a1gStTy) (q1 : Var Γq₁ authQueryTy)
    (w : pqSigAndDdhIface.Tag → ℕ) (ws : PSamp → ℕ) :
    (a1gStep2C S K (Δ := Δ₂) st2 q2).queries w ws = (a1gStepC S K (Δ := Δ₁) st1 q1).queries w ws := by
  unfold a1gStep2C a1gStepC
  apply q_letV; apply q_letV; apply q_letV
  apply q_ite; · exact q_ret
  apply q_bindV; · exact a1gPre2C_queries_eq S K _ _ _ _ _ _ _ _ _ _
  apply q_caseSum; · exact q_ret
  apply q_bindV; · exact q_liftGdh (fgStep2C_queries_eq S K _ _ _ _ _ _ _ _)
  exact q_ret

private theorem a1gStep2C_costUB_le_a1gStepC_add {Γs₁ Γq₁ Δ₁ Γs₂ Γq₂ Δ₂ : List (Ty pqSig)}
    [Ext Γs₁ Δ₁] [Ext Γq₁ Δ₁] [Ext Γs₂ Δ₂] [Ext Γq₂ Δ₂]
    (st2 : Var Γs₂ a1g2StTy) (q2 : Var Γq₂ authQueryTy) (st1 : Var Γs₁ a1gStTy) (q1 : Var Γq₁ authQueryTy) :
    (a1gStep2C S K (Δ := Δ₂) st2 q2).costUB ≤ (a1gStepC S K (Δ := Δ₁) st1 q1).costUB + 300 := by
  unfold a1gStep2C a1gStepC
  apply c_letV_le_r; · rfl
  apply c_letV_le_r; · rfl
  apply c_letV_le_r; · rfl
  refine c_le_mono ?_ (by decide : 10 + 0 + (70 + (0 + 150)) ≤ 300)
  apply c_ite_le
  · simp only [eCaseSum, eCaseOpt, eFind, pa2Role, paTI, stPrin, fsBase, peCorrupted, natEq, v, Expr.costUB]
    omega
  · exact c_le_of_eq rfl
  · apply c_bindV_le (a1gPre2C_costUB_le S K _ _ _ _ _ _ _ _)
    apply c_caseSum_le; · rfl
    · exact c_le_of_eq rfl
    · apply c_bindV_le_l (c_liftGdh_le (fgStep2C_costUB_le S K _ _ _ _ _ _)); rfl

end Step2Bridges

private theorem a1sDelegate2C_costUB_le {c : Nat} (hG : A1gStepCostUB S K c)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (s : Var Γ₁ a1sStTy) (q : Var Γ₂ authQueryTy) :
    (a1sDelegate2C S K (Δ := Δ) s q).costUB ≤ c + 1000 := by
  simp only [a1sDelegate2C, a1sCaseAPa2, bindV, letV, Comp.letC, a1sG, a1sMk, a1sTp, a1sTpk, a1sFg, v, Comp.costUB,
    Expr.costUB]
  have := a1gStep2C_costUB_le_a1gStepC_add S K (Γs₂ := a1g2StTy :: Δ) (Γq₂ := Γ₂) (Δ₂ := a1g2StTy :: Δ)
    (Γs₁ := a1gStTy :: Δ) (Γq₁ := Γ₂) (Δ₁ := a1gStTy :: Δ) Var.vz q Var.vz q
  have := hG (Γ₁ := a1gStTy :: Δ) (Γ₂ := Γ₂) (Δ := a1gStTy :: Δ) Var.vz q
  omega

private theorem a1sDelegate2C_queries_le (w : pqSigAndDdhIface.Tag → ℕ) {c : Nat} (hG : A1gStepQueries S K w c)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (s : Var Γ₁ a1sStTy) (q : Var Γ₂ authQueryTy) :
    (a1sDelegate2C S K (Δ := Δ) s q).queries w SignalPqxdh.LegacyCosted.samplerZeroQueryWeight ≤ c := by
  simp only [a1sDelegate2C, bindV, letV, Comp.letC, Comp.queries]
  rw [a1gStep2C_queries_eq_a1gStepC S K (Γs₂ := a1g2StTy :: Δ) (Γq₂ := Γ₂) (Δ₂ := a1g2StTy :: Δ)
    (Γs₁ := a1gStTy :: Δ) (Γq₁ := Γ₂) (Δ₁ := a1gStTy :: Δ) Var.vz q Var.vz q]
  have := hG (Γ₁ := a1gStTy :: Δ) (Γ₂ := Γ₂) (Δ := a1gStTy :: Δ) Var.vz q
  omega

private theorem a1sStep2C_costUB_le {c : Nat} (hG : A1gStepCostUB S K c)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (s : Var Γ₁ a1sStTy) (q : Var Γ₂ authQueryTy) :
    (a1sStep2C S K (Δ := Δ) s q).costUB ≤ c + 27000 + 412 * S.N_dh + 8000 * K := by
  have := a1sPreC_costUB_le S K (Δ := Δ) s q
  have := a1sDelegate2C_costUB_le S K hG (Δ := .unit :: (.sum a1sRS .unit) :: Δ) s q
  simp only [a1sStep2C, bindV, caseSumV, isSomeE, a1sFg, aNone, v, Comp.costUB, Expr.costUB]
  omega

private theorem a1sStep2C_queries_le (w : pqSigAndDdhIface.Tag → ℕ) {c p : Nat} (hG : A1gStepQueries S K w c)
    (hPre : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ] (s : Var Γ₁ a1sStTy) (q : Var Γ₂ authQueryTy),
      (a1sPreC S K (Δ := Δ) s q).queries w SignalPqxdh.LegacyCosted.samplerZeroQueryWeight ≤ p)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (s : Var Γ₁ a1sStTy) (q : Var Γ₂ authQueryTy) :
    (a1sStep2C S K (Δ := Δ) s q).queries w SignalPqxdh.LegacyCosted.samplerZeroQueryWeight ≤ p + c := by
  have := hPre (Δ := Δ) s q
  have := a1sDelegate2C_queries_le S K w hG (Δ := .unit :: (.sum a1sRS .unit) :: Δ) s q
  simp only [a1sStep2C, bindV, caseSumV, Comp.queries]
  omega

/-! ## Handler and total bounds -/

theorem a1s_handle_cost_le {c : Nat} (hG : A1gStepCostUB S K c) :
    (sigAuth1KeyProg S K).handle.cost ≤ c + 27000 + 412 * S.N_dh + 8000 * K :=
  Nat.le_trans (Comp.cost_le_costUB _) (a1sStep2C_costUB_le S K hG (Δ := [a1sStTy, authQueryTy]) _ _)

theorem a1s_handle_sig_le {c : Nat}
    (hG : A1gStepQueries S K SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight c) :
    (sigAuth1KeyProg S K).handle.queries SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight
      SignalPqxdh.LegacyCosted.samplerZeroQueryWeight ≤ c := by
  have := a1sStep2C_queries_le S K SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight (p := 0) hG
    (fun s q => (a1sPreC_sigQueries S K s q).le) (Δ := [a1sStTy, authQueryTy])
    (.vz : Var [a1sStTy, authQueryTy] a1sStTy) (.vs .vz : Var [a1sStTy, authQueryTy] authQueryTy)
  rw [Nat.zero_add] at this
  exact this

theorem a1s_handle_ddh_le {c : Nat}
    (hG : A1gStepQueries S K SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight c) :
    (sigAuth1KeyProg S K).handle.queries SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight
      SignalPqxdh.LegacyCosted.samplerZeroQueryWeight ≤ c := by
  have := a1sStep2C_queries_le S K SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight (p := 0) hG
    (fun s q => (a1sPreC_ddhQueries S K s q).le) (Δ := [a1sStTy, authQueryTy])
    (.vz : Var [a1sStTy, authQueryTy] a1sStTy) (.vs .vz : Var [a1sStTy, authQueryTy] authQueryTy)
  rw [Nat.zero_add] at this
  exact this

theorem a1s_handle_prim_le {c : Nat}
    (hG : A1gStepQueries S K SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight c) :
    (sigAuth1KeyProg S K).handle.queries SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight
      SignalPqxdh.LegacyCosted.samplerZeroQueryWeight ≤ 2 * S.N_dh + 2 + c :=
  a1sStep2C_queries_le S K SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight (p := 2 * S.N_dh + 2) hG
    (fun s q => a1sPreC_primQueries_le S K s q) (Δ := [a1sStTy, authQueryTy])
    (.vz : Var [a1sStTy, authQueryTy] a1sStTy) (.vs .vz : Var [a1sStTy, authQueryTy] authQueryTy)

theorem sigAuth1KeyProg_totalCost_le_of (b : QueryBudget)
    (hG : A1gStepCostUB S b.q_total (365000 + 30000 * b.q_total + 10000 * S.N_dh)) :
    (sigAuth1KeyProg S b.q_total).totalCost b.q_total ≤ SignalPqxdh.LegacyCosted.stepCostBudget S b := by
  have hH := a1s_handle_cost_le S b.q_total hG
  have hF := a1s_finish_cost_le S b.q_total
  have hI := a1s_init_cost_le S b.q_total
  change (sigAuth1KeyProg S b.q_total).init.cost +
      b.q_total * max 1 ((sigAuth1KeyProg S b.q_total).handle.cost + 32) +
      (sigAuth1KeyProg S b.q_total).finish.cost ≤ SignalPqxdh.LegacyCosted.stepCostBudget S b
  rw [show max 1 ((sigAuth1KeyProg S b.q_total).handle.cost + 32) =
    (sigAuth1KeyProg S b.q_total).handle.cost + 32 by omega]
  refine le_trans ?_ (SignalPqxdh.LegacyCosted.legacy_le_stepCostBudget_of_lead_le
    _root_.SignalPqxdh.Security.stepCostLead_floor_le S b)
  have := Nat.mul_le_mul_left b.q_total (show (sigAuth1KeyProg S b.q_total).handle.cost + 32 ≤
    392032 + 38000 * b.q_total + 10412 * S.N_dh by omega)
  nlinarith [Nat.zero_le (b.q_total * S.N_dh), Nat.zero_le (b.q_total * S.N_sess_tot),
    Nat.zero_le (S.N_dh * S.N_sess_tot)]

theorem sigAuth1KeyProg_totalSigQueries_le_of (b : QueryBudget)
    (hG : A1gStepQueries S b.q_total SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight 2) :
    (sigAuth1KeyProg S b.q_total).totalQueries SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight
      SignalPqxdh.LegacyCosted.samplerZeroQueryWeight b.q_total ≤ 2 * b.q_total := by
  dsimp only [CostedReduction.totalQueries]
  have hI : (sigAuth1KeyProg S b.q_total).init.queries SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight
    SignalPqxdh.LegacyCosted.samplerZeroQueryWeight = 0 := a1s_init_queries S b.q_total _
  have hF : (sigAuth1KeyProg S b.q_total).finish.queries SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight
    SignalPqxdh.LegacyCosted.samplerZeroQueryWeight = 0 := a1s_finish_queries S b.q_total _
  have := Nat.mul_le_mul_left b.q_total (a1s_handle_sig_le S b.q_total hG)
  omega

theorem sigAuth1KeyProg_totalDdhQueries_syn_le_of (b : QueryBudget)
    (hG : A1gStepQueries S b.q_total SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight (5 * b.q_total)) :
    (sigAuth1KeyProg S b.q_total).totalQueries SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight
      SignalPqxdh.LegacyCosted.samplerZeroQueryWeight b.q_total ≤
        5 * b.q_total ^ 2 + b.q_total + S.N_dh + S.N_sess_tot := by
  dsimp only [CostedReduction.totalQueries]
  have hI : (sigAuth1KeyProg S b.q_total).init.queries SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight
    SignalPqxdh.LegacyCosted.samplerZeroQueryWeight = 0 := a1s_init_queries S b.q_total _
  have hF : (sigAuth1KeyProg S b.q_total).finish.queries SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight
    SignalPqxdh.LegacyCosted.samplerZeroQueryWeight = 0 := a1s_finish_queries S b.q_total _
  have := Nat.mul_le_mul_left b.q_total (a1s_handle_ddh_le S b.q_total hG)
  have : b.q_total * (5 * b.q_total) = 5 * b.q_total ^ 2 := by ring
  omega

theorem sigAuth1KeyProg_totalDdhQueries_le_of (b : QueryBudget)
    (hG : A1gStepQueries S b.q_total SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight (5 * b.q_total)) :
    (sigAuth1KeyProg S b.q_total).totalQueries SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight
      SignalPqxdh.LegacyCosted.samplerZeroQueryWeight b.q_total ≤
        5 * b.q_total ^ 2 + b.q_total + S.N_dh + S.N_sess_tot :=
  sigAuth1KeyProg_totalDdhQueries_syn_le_of S b hG

theorem sigAuth1KeyProg_totalPrimQueries_le_of (b : QueryBudget)
    (hG : A1gStepQueries S b.q_total SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight (174 + S.N_dh * 30)) :
    (sigAuth1KeyProg S b.q_total).totalQueries SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight
      SignalPqxdh.LegacyCosted.samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b := by
  dsimp only [CostedReduction.totalQueries]
  have hI : (sigAuth1KeyProg S b.q_total).init.queries SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight
    SignalPqxdh.LegacyCosted.samplerZeroQueryWeight = 0 := a1s_init_queries S b.q_total _
  have hF : (sigAuth1KeyProg S b.q_total).finish.queries SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight
    SignalPqxdh.LegacyCosted.samplerZeroQueryWeight = 0 := a1s_finish_queries S b.q_total _
  unfold primQueryBudget
  have := Nat.mul_le_mul_left b.q_total (a1s_handle_prim_le S b.q_total hG)
  nlinarith

end SignalPqxdh.Security.ReductionDsl.AuthHs
