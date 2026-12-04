/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KEOK`, `KCOK` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (`drIe`, `drOO`, `drHooks`, `liftDrC`, `bLen` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem
-- proof-setup: allow-public-import (`drSendC` in exported statements)
public import Computational.Proofs.E2E.Dsl.DrSessionSimSend
-- proof-setup: allow-public-import (`drSendStageCallC`, `drSendInOracleCtx`, `wkSend6Ren`, `e2eOracleSendCtx`, `e2eSendCallInTy` in exported signatures)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppLift
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo
import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping
import Computational.Proofs.ReductionDsl.SM.GameCosted

/-!
# `KCOK` statement and stage-call wrappers for the lifted DR send (`HaltedKindDrSendKCOK`, #67)

Untrusted, statements and structural stage-call wrappers (`0` `sorry`).

1. **`DrSendKCOK Bds Wct`:** the fits + cost (`KCOK`) analogue of `HaltedKindDrSendSem.drSend_ghost`
   and `drSend_wire`. If the argument `(g, m, rCoins)` has `GhostSnapWFW epMax` on `g`, then the
   lifted `drSendC` has `KindOK` at budget `Be + Bds ℓ`, and every result `(g', ct)` satisfies
   `GhostSnapWFW (epMax + 1) g' ∧ bLen ℓ Pt ct ≤ Wct ℓ` (where `bLen ℓ Pt ct` is definitionally
   `(aEnc ℓ Pt (.bytes 32) ct).length`, and `drSendWct ℓ := 9 * (2 * ℓ + 130000) + 1`).
2. **Stage-call & weakening wrappers (`B = Bds ℓ`, zero structural overhead):**
   * `KCOK.lift_renComp` and `KCOK.lift_wk1Comp`: commute `KCOK` across `liftDrC (renComp …)` and
     `liftDrC (wk1Comp …)`.
   * `drSendInOracleCtx_kcok_of`, `drSendInOracleCtx_ren_kcok_of`, `drSendStageCallC_kcok_of`, and
     `wk1_drSendStageCallC_kcok_of`: lift `DrSendKCOK` across `drSendInOracleCtx`, `wkSend6Ren`,
     `drSendStageCallC`'s 6 structural `ret`-`bind`s, and the outer `wk1Comp` used at
     `drTrSendStageC` and `drChSendStageC`, with zero budget overhead (`Bds ℓ`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendKCOK

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Comp Env Expr Ty Var atomicE2EOps atomicSig e2eKeyIndTargetIface)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK KCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (KCOK.bind KCOK.renComp
  KCOK.ret)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppLift (liftE2ECoinComp_renComp
  liftE2ECoinComp_wk1Comp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo (KEOK.struct isStruct)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy liftVar
  renComp wk1Comp wk1Ren)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (liftE2ECoinComp liftE2EExpr)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eGsSt)
open Computational.Proofs.E2E.Dsl.DrSessionSimSend (drSendC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux (drSendInOracleCtx drSendStageCallC
  e2eOracleSendCtx e2eSendCallInTy wkSend6Ren)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem (bLen drHooks drIe drOO
  liftDrC)

/-- Encoded bit-length cap for the `drSendC` output wire (`9 * (2 * ℓ + 130000) + 1 = 18 * ℓ + 1170001`),
corresponding to `y.2.length ≤ 2 * ℓ + 130000` (`HaltedKindDrSendSem.drSend_wire`). -/
@[expose] def drSendWct (ℓ : ℕ) : ℕ := 9 * (2 * ℓ + 130000) + 1

section Stmts

variable (S : Setup) (ℓ w cap : ℕ) (Pt : Type) [BitCodec Pt]
  (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
  (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
  (Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop)

/-- **DrSendKCOK.** If the argument `(g, m, rCoins)` has `GhostSnapWFW epMax` on `g`, then the
lifted `drSendC` has `KindOK` with bound `Be + Bds ℓ`, and every result `(g', ct)` satisfies
`GhostSnapWFW (epMax + 1) g' ∧ bLen ℓ Pt ct ≤ Wct ℓ`. -/
@[expose] def DrSendKCOK (Bds : ℕ → ℕ) (Wct : ℕ → ℕ) : Prop :=
  ∀ (epMax : ℕ), Fits w (epMax + 1) → epMax + 1 ≤ 2 ^ 144 →
  ∀ (Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)))
    (P : Env (liftCtx (Pt := Pt) Γ) → Prop)
    (e : Expr (drOO ℓ MP) Γ (.prod CryptoVerification.E2E.Costed.GhostStT
      (.prod CryptoVerification.E2E.Costed.PlainT CryptoVerification.E2E.Costed.BV512)))
    (Be : ℕ),
    KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr e)
      (fun _ x => GhostSnapWFW epMax x.1) Be →
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (liftDrC S ℓ MP (drSendC (drHooks ℓ MP) (drIe ℓ) e))
      (fun _ y => GhostSnapWFW (epMax + 1) y.1 ∧ bLen ℓ Pt y.2 ≤ Wct ℓ)
      (Be + Bds ℓ)

end Stmts

/-! ## Renaming & stage-call wrappers (`B = Bds ℓ`) -/

section Wrappers

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
  {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

/-- `KCOK` of a lifted renamed computation, from `KCOK` of the renamed lifted one. -/
theorem KCOK.lift_renComp {Γ₁ Γ₂ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    {c : Comp (drOO ℓ MP) (drIe ℓ) Γ₁ t}
    (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u)
    (g : ∀ {u}, Var (liftCtx (Pt := Pt) Γ₁) u → Var (liftCtx (Pt := Pt) Γ₂) u)
    (hg : ∀ {u} (v : Var Γ₁ u), g (liftVar v) = liftVar (f v))
    {P : Env (liftCtx (Pt := Pt) Γ₂) → Prop}
    {Q : Env (liftCtx (Pt := Pt) Γ₂) → (liftTy (Pt := Pt) t).denote → Prop} {B : ℕ}
    (h : KCOK S ℓ w cap MP hWin qc Q_dom P (renComp g (liftDrC S ℓ MP c)) Q B) :
    KCOK S ℓ w cap MP hWin qc Q_dom P (liftDrC S ℓ MP (renComp f c)) Q B := by
  rw [liftDrC, liftE2ECoinComp_renComp _ rfl c f g hg]
  exact h

/-- `KCOK` of a lifted `wk1Comp`, from `KCOK` of the lifted single-variable computation. -/
theorem KCOK.lift_wk1Comp {a b : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {c : Comp (drOO ℓ MP) (drIe ℓ) [a] b}
    {P₀ : Env [liftTy (Pt := Pt) a] → Prop}
    {Q₀ : Env [liftTy (Pt := Pt) a] → (liftTy (Pt := Pt) b).denote → Prop}
    {P : Env (liftCtx (Pt := Pt) (a :: Γ)) → Prop}
    {Q : Env (liftCtx (Pt := Pt) (a :: Γ)) → (liftTy (Pt := Pt) b).denote → Prop} {B : ℕ}
    (hc : KCOK S ℓ w cap MP hWin qc Q_dom P₀ (liftDrC S ℓ MP c) Q₀ B)
    (hpull : ∀ ρ', P ρ' → EnvFitsW w (aEnc ℓ Pt) ρ' →
      P₀ (.cons (envHd ρ') .nil) ∧ ∀ y, Q₀ (.cons (envHd ρ') .nil) y → Q ρ' y) :
    KCOK S ℓ w cap MP hWin qc Q_dom P (liftDrC S ℓ MP (wk1Comp (Γ := Γ) c)) Q B := by
  rw [liftDrC, liftE2ECoinComp_wk1Comp, wk1Comp]
  refine KCOK.renComp wk1Ren hc fun ρ' hp' hρ' => ?_
  match ρ' with
  | .cons x ρ =>
    have hp0 := hpull (.cons x ρ) hp' hρ'
    refine ⟨.cons x .nil, hp0.1, ⟨hρ'.1, trivial⟩, ?_, hp0.2⟩
    intro u v
    cases v with
    | zero => rfl
    | succ v' => exact nomatch v'

private theorem bind_ret_struct {Γ : List (Ty (atomicSig ℓ Pt))}
    {a b : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (ea : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ a)
    (ha : isStruct ea = true)
    {k : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (a :: Γ) b}
    {Qb : Env Γ → b.denote → Prop} {Bk : ℕ}
    (hk : KCOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ' => P (envTl ρ') ∧ envHd ρ' = ea.eval (envTl ρ')) k
      (fun ρ' y => Qb (envTl ρ') y) Bk) :
    KCOK S ℓ w cap MP hWin qc Q_dom P (.bind (.ret ea) k) Qb Bk := by
  simpa only [Nat.zero_add] using
    KCOK.bind (Qa := fun ρ x => x = ea.eval ρ) (Bc := 0)
      (KCOK.ret (KEOK.struct ea ha fun _ _ => rfl)) hk

omit [BitCodec Pt] in
private theorem liftDrC_bind {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {a b : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    (c : Comp (drOO ℓ MP) (drIe ℓ) Γ a)
    (k : Comp (drOO ℓ MP) (drIe ℓ) (a :: Γ) b) :
    liftDrC S ℓ MP (.bind c k) = .bind (liftDrC S ℓ MP c) (liftDrC S ℓ MP k) :=
  rfl

omit [BitCodec Pt] in
private theorem liftDrC_ret {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {a : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    (ea : Expr (drOO ℓ MP) Γ a) :
    liftDrC S ℓ MP (.ret ea) = .ret (liftE2EExpr (Pt := Pt) ea) :=
  rfl

omit [BitCodec Pt] in
private theorem wkSend6Ren_liftVar {a b c d e f : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    {Δ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {u : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    (v : Var [a, b, c, d, e, f] u) :
    wkSend6Ren (Δ := liftCtx (Pt := Pt) Δ) (liftVar (Pt := Pt) v) =
      liftVar (Pt := Pt) (wkSend6Ren (Δ := Δ) v) := by
  rcases v with _ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | v6⟩⟩⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact nomatch v6

/-- `KCOK` of `liftDrC (drSendInOracleCtx …)` at budget `Bds ℓ` from `DrSendKCOK`. -/
theorem drSendInOracleCtx_kcok_of {Bds Wct : ℕ → ℕ}
    (hSend : DrSendKCOK S ℓ w cap Pt MP hWin qc Q_dom Bds Wct)
    {epMax : ℕ} (hFep : Fits w (epMax + 1)) (hEp : epMax + 1 ≤ 2 ^ 144)
    {P : Env (liftCtx (Pt := Pt) (e2eOracleSendCtx ℓ)) → Prop}
    (hP : ∀ ρ, P ρ →
      GhostSnapWFW epMax
        (if (envHd (envTl (envTl ρ))).2.1 then (envHd ρ).1.2 else (envHd ρ).1.1)) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (liftDrC S ℓ MP (drSendInOracleCtx MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT))
      (fun _ y => GhostSnapWFW (epMax + 1) y.1 ∧ bLen ℓ Pt y.2 ≤ Wct ℓ)
      (Bds ℓ) := by
  unfold drSendInOracleCtx
  simpa only [Nat.zero_add] using
    hSend epMax hFep hEp (e2eOracleSendCtx ℓ) P _ 0
      (KEOK.struct _ rfl fun ρ hp => by
        match ρ with
        | .cons v0 (.cons v1 (.cons v2 (.cons v3 (.cons v4 (.cons v5 .nil))))) =>
          exact hP _ hp)

/-- `KCOK` of `liftDrC (renComp wkSend6Ren (drSendInOracleCtx …))` in any extended frame `Δ`. -/
theorem drSendInOracleCtx_ren_kcok_of {Bds Wct : ℕ → ℕ}
    (hSend : DrSendKCOK S ℓ w cap Pt MP hWin qc Q_dom Bds Wct)
    {epMax : ℕ} (hFep : Fits w (epMax + 1)) (hEp : epMax + 1 ≤ 2 ^ 144)
    {Δ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) (e2eOracleSendCtx ℓ ++ Δ)) → Prop}
    (hP : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      GhostSnapWFW epMax
        (if (envHd (envTl (envTl ρ))).2.1 then (envHd ρ).1.2 else (envHd ρ).1.1)) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (liftDrC S ℓ MP
        (renComp (wkSend6Ren (Δ := Δ))
          (drSendInOracleCtx MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)))
      (fun _ y => GhostSnapWFW (epMax + 1) y.1 ∧ bLen ℓ Pt y.2 ≤ Wct ℓ)
      (Bds ℓ) := by
  apply KCOK.lift_renComp (wkSend6Ren (Δ := Δ)) (wkSend6Ren (Δ := liftCtx (Pt := Pt) Δ))
    wkSend6Ren_liftVar
  refine KCOK.renComp (wkSend6Ren (Δ := liftCtx (Pt := Pt) Δ))
    (drSendInOracleCtx_kcok_of hSend hFep hEp
      (P := fun ρ0 =>
        GhostSnapWFW epMax
          (if (envHd (envTl (envTl ρ0))).2.1 then (envHd ρ0).1.2 else (envHd ρ0).1.1))
      (fun _ h => h))
    fun ρ' hp' hρ' => ?_
  match ρ' with
  | .cons v0 (.cons v1 (.cons v2 (.cons v3 (.cons v4 (.cons v5 ρ))))) =>
    refine ⟨.cons v0 (.cons v1 (.cons v2 (.cons v3 (.cons v4 (.cons v5 .nil))))),
      hP _ hp' hρ',
      ⟨hρ'.1, hρ'.2.1, hρ'.2.2.1, hρ'.2.2.2.1, hρ'.2.2.2.2.1, hρ'.2.2.2.2.2.1, trivial⟩,
      ?_, fun _ h => h⟩
    intro u v
    rcases v with _ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | v6⟩⟩⟩⟩⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact nomatch v6

/-- `KCOK` of `liftDrC (drSendStageCallC …)` at budget `Bds ℓ` from `DrSendKCOK`. -/
theorem drSendStageCallC_kcok_of {Bds Wct : ℕ → ℕ}
    (hSend : DrSendKCOK S ℓ w cap Pt MP hWin qc Q_dom Bds Wct)
    {epMax : ℕ} (hFep : Fits w (epMax + 1)) (hEp : epMax + 1 ≤ 2 ^ 144)
    {P : Env [liftTy (Pt := Pt) (e2eSendCallInTy ℓ)] → Prop}
    (hP : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      GhostSnapWFW epMax
        (if (envHd ρ).2.1 then (envHd ρ).1.1.2 else (envHd ρ).1.1.1)) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (liftDrC S ℓ MP (drSendStageCallC MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT))
      (fun _ y => GhostSnapWFW (epMax + 1) y.1 ∧ bLen ℓ Pt y.2 ≤ Wct ℓ)
      (Bds ℓ) := by
  unfold drSendStageCallC
  rw [liftDrC_bind, liftDrC_ret, liftDrC_bind, liftDrC_ret, liftDrC_bind, liftDrC_ret,
    liftDrC_bind, liftDrC_ret, liftDrC_bind, liftDrC_ret, liftDrC_bind, liftDrC_ret]
  apply bind_ret_struct; · rfl
  apply bind_ret_struct; · rfl
  apply bind_ret_struct; · rfl
  apply bind_ret_struct; · rfl
  apply bind_ret_struct; · rfl
  apply bind_ret_struct; · rfl
  refine drSendInOracleCtx_ren_kcok_of hSend hFep hEp (Δ := [e2eSendCallInTy ℓ]) ?_
  intro ρ' hp' hρ'
  match ρ' with
  | .cons v0 (.cons v1 (.cons v2 (.cons v3 (.cons v4 (.cons v5 (.cons x .nil)))))) =>
    rcases hp' with ⟨⟨⟨⟨⟨⟨hPx, _⟩, _⟩, h3⟩, h2⟩, _⟩, h0⟩
    change P (.cons x .nil) at hPx
    change v3 = (x.2.1, (x.2.2.1, none)) at h3
    change v2 = (x.1, v3) at h2
    change v0 = x.1 at h0
    change GhostSnapWFW epMax (if v2.2.1 = true then v0.1.2 else v0.1.1)
    rw [h0, h2, h3]
    exact hP (.cons x .nil) hPx hρ'.2.2.2.2.2.2

/-- `KCOK` of `liftDrC (wk1Comp (drSendStageCallC …))` in any outer frame `Γ` (the exact subterm
bound in `drTrSendStageC` and `drChSendStageC`), at budget `Bds ℓ`. -/
theorem wk1_drSendStageCallC_kcok_of {Bds Wct : ℕ → ℕ}
    (hSend : DrSendKCOK S ℓ w cap Pt MP hWin qc Q_dom Bds Wct)
    {epMax : ℕ} (hFep : Fits w (epMax + 1)) (hEp : epMax + 1 ≤ 2 ^ 144)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) (e2eSendCallInTy ℓ :: Γ)) → Prop}
    (hP : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      GhostSnapWFW epMax
        (if (envHd ρ).2.1 then (envHd ρ).1.1.2 else (envHd ρ).1.1.1)) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (liftDrC S ℓ MP
        (wk1Comp (Γ := Γ) (drSendStageCallC MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)))
      (fun _ y => GhostSnapWFW (epMax + 1) y.1 ∧ bLen ℓ Pt y.2 ≤ Wct ℓ)
      (Bds ℓ) :=
  KCOK.lift_wk1Comp
    (drSendStageCallC_kcok_of hSend hFep hEp
      (P := fun ρ0 =>
        GhostSnapWFW epMax
          (if (envHd ρ0).2.1 then (envHd ρ0).1.1.2 else (envHd ρ0).1.1.1))
      (fun _ h _ => h))
    fun ρ' hp' hρ' => ⟨hP ρ' hp' hρ', fun _ h => h⟩

end Wrappers

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendKCOK
