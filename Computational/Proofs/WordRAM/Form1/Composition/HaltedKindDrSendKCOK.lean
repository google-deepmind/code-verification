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

/-!
# `KCOK` statement and stage-call wrappers for the lifted DR send (`HaltedKindDrSendKCOK`, #67)

Untrusted, statements and structural stage-call wrappers (`0` `sorry`).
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
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (liftE2EExpr)
open Computational.Proofs.E2E.Dsl.DrSessionSimSend (drSendC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux (drSendInOracleCtx drSendStageCallC
  e2eOracleSendCtx e2eSendCallInTy wkSend6Ren)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem (bLen drHooks drIe drOO
  liftDrC)

@[expose] def drSendWct (ℓ : ℕ) : ℕ := 9 * (2 * ℓ + 130000) + 1

section Stmts

variable (S : Setup) (ℓ w cap : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
  (hWin : RAMWordWindow w) (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
  (Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop)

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

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
  {hWin : RAMWordWindow w} {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

theorem KCOK.lift_wk1Comp {a b : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))} {c : Comp (drOO ℓ MP) (drIe ℓ) [a] b}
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
  match ρ', hp', hρ' with
  | .cons x ρ, hp', hρ' =>
    obtain ⟨hp0, hq0⟩ := hpull (.cons x ρ) hp' hρ'
    refine ⟨.cons x .nil, hp0, ⟨hρ'.1, trivial⟩, ?_, hq0⟩
    intro _ v; cases v with | zero => rfl | succ v' => exact nomatch v'

private theorem bind_ret_struct {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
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
    (c : Comp (drOO ℓ MP) (drIe ℓ) Γ a) (k : Comp (drOO ℓ MP) (drIe ℓ) (a :: Γ) b) :
    liftDrC S ℓ MP (.bind c k) = .bind (liftDrC S ℓ MP c) (liftDrC S ℓ MP k) := rfl

omit [BitCodec Pt] in
private theorem liftDrC_ret {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {a : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)} (e : Expr (drOO ℓ MP) Γ a) :
    liftDrC S ℓ MP (.ret e) = .ret (liftE2EExpr (Pt := Pt) e) := rfl

private theorem drSendInOracleCtx_ren_kcok_of {Bds Wct : ℕ → ℕ}
    (hSend : DrSendKCOK S ℓ w cap Pt MP hWin qc Q_dom Bds Wct)
    {epMax : ℕ} (hFep : Fits w (epMax + 1)) (hEp : epMax + 1 ≤ 2 ^ 144)
    {Δ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) (e2eOracleSendCtx ℓ ++ Δ)) → Prop}
    (hP : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      GhostSnapWFW epMax (if (envHd (envTl (envTl ρ))).2.1 then (envHd ρ).1.2 else (envHd ρ).1.1)) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (liftDrC S ℓ MP (renComp (wkSend6Ren (Δ := Δ))
        (drSendInOracleCtx MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)))
      (fun _ y => GhostSnapWFW (epMax + 1) y.1 ∧ bLen ℓ Pt y.2 ≤ Wct ℓ) (Bds ℓ) := by
  rw [liftDrC, liftE2ECoinComp_renComp _ rfl _ (wkSend6Ren (Δ := Δ))
    (wkSend6Ren (Δ := liftCtx (Pt := Pt) Δ))
    (fun {_} v => by
      rcases v with _ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | v6⟩⟩⟩⟩⟩
      all_goals first | rfl | exact nomatch v6)]
  have hBase : KCOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ0 : Env (liftCtx (Pt := Pt) (e2eOracleSendCtx ℓ)) =>
        GhostSnapWFW epMax (if (envHd (envTl (envTl ρ0))).2.1 then (envHd ρ0).1.2 else (envHd ρ0).1.1))
      (liftDrC S ℓ MP (drSendInOracleCtx MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT))
      (fun _ y => GhostSnapWFW (epMax + 1) y.1 ∧ bLen ℓ Pt y.2 ≤ Wct ℓ) (Bds ℓ) := by
    unfold drSendInOracleCtx
    simpa only [Nat.zero_add] using hSend epMax hFep hEp (e2eOracleSendCtx ℓ) _ _ 0
      (KEOK.struct _ rfl fun | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil))))), hp => hp)
  refine KCOK.renComp (wkSend6Ren (Δ := liftCtx (Pt := Pt) Δ)) hBase fun ρ' hp' hρ' => ?_
  match ρ' with
  | .cons v0 (.cons v1 (.cons v2 (.cons v3 (.cons v4 (.cons v5 ρ))))) =>
    refine ⟨.cons v0 (.cons v1 (.cons v2 (.cons v3 (.cons v4 (.cons v5 .nil))))),
      hP _ hp' hρ',
      ⟨hρ'.1, hρ'.2.1, hρ'.2.2.1, hρ'.2.2.2.1, hρ'.2.2.2.2.1, hρ'.2.2.2.2.2.1, trivial⟩,
      ?_, fun _ h => h⟩
    intro _ v
    rcases v with _ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | v6⟩⟩⟩⟩⟩
    all_goals first | rfl | exact nomatch v6

private theorem drSendStageCallC_kcok_of {Bds Wct : ℕ → ℕ}
    (hSend : DrSendKCOK S ℓ w cap Pt MP hWin qc Q_dom Bds Wct)
    {epMax : ℕ} (hFep : Fits w (epMax + 1)) (hEp : epMax + 1 ≤ 2 ^ 144)
    {P : Env [liftTy (Pt := Pt) (e2eSendCallInTy ℓ)] → Prop}
    (hP : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      GhostSnapWFW epMax (if (envHd ρ).2.1 then (envHd ρ).1.1.2 else (envHd ρ).1.1.1)) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (liftDrC S ℓ MP (drSendStageCallC MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT))
      (fun _ y => GhostSnapWFW (epMax + 1) y.1 ∧ bLen ℓ Pt y.2 ≤ Wct ℓ) (Bds ℓ) := by
  unfold drSendStageCallC
  rw [liftDrC_bind, liftDrC_ret, liftDrC_bind, liftDrC_ret, liftDrC_bind, liftDrC_ret,
    liftDrC_bind, liftDrC_ret, liftDrC_bind, liftDrC_ret, liftDrC_bind, liftDrC_ret]
  iterate 6 (apply bind_ret_struct; · rfl)
  refine drSendInOracleCtx_ren_kcok_of hSend hFep hEp (Δ := [e2eSendCallInTy ℓ]) fun ρ' hp' hρ' => ?_
  match ρ' with
  | .cons v0 (.cons v1 (.cons v2 (.cons v3 (.cons v4 (.cons v5 (.cons x .nil)))))) =>
    rcases hp' with ⟨⟨⟨⟨⟨⟨hPx, _⟩, _⟩, h3⟩, h2⟩, _⟩, h0⟩
    change P (.cons x .nil) at hPx
    change v3 = (x.2.1, (x.2.2.1, none)) at h3; change v2 = (x.1, v3) at h2; change v0 = x.1 at h0
    change GhostSnapWFW epMax (if v2.2.1 = true then v0.1.2 else v0.1.1)
    rw [h0, h2, h3]; exact hP (.cons x .nil) hPx hρ'.2.2.2.2.2.2

theorem wk1_drSendStageCallC_kcok_of {Bds Wct : ℕ → ℕ}
    (hSend : DrSendKCOK S ℓ w cap Pt MP hWin qc Q_dom Bds Wct)
    {epMax : ℕ} (hFep : Fits w (epMax + 1)) (hEp : epMax + 1 ≤ 2 ^ 144)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) (e2eSendCallInTy ℓ :: Γ)) → Prop}
    (hP : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      GhostSnapWFW epMax (if (envHd ρ).2.1 then (envHd ρ).1.1.2 else (envHd ρ).1.1.1)) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (liftDrC S ℓ MP
        (wk1Comp (Γ := Γ) (drSendStageCallC MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)))
      (fun _ y => GhostSnapWFW (epMax + 1) y.1 ∧ bLen ℓ Pt y.2 ≤ Wct ℓ) (Bds ℓ) :=
  KCOK.lift_wk1Comp
    (drSendStageCallC_kcok_of hSend hFep hEp
      (P := fun ρ0 => GhostSnapWFW epMax (if (envHd ρ0).2.1 then (envHd ρ0).1.1.2 else (envHd ρ0).1.1.1))
      (fun _ h _ => h))
    fun ρ' hp' hρ' => ⟨hP ρ' hp' hρ', fun _ h => h⟩

end Wrappers

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendKCOK
