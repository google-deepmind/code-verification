/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonTransfer -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonRecvRej -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore

/-!
# Send-arm length reject on the Auth GDH `handle` (`AuthGdhHonSendRej`)

Untrusted proof module (`std3` axioms only).

* `fgSend2_lenRej`: the lifted hoisted send body `fgSend2ShadowCH` returns `aNone`
  deterministically when `|m0| ≠ |m1|` (the length guard precedes every oracle call).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonSendRej

open OracleComp OracleSpec
open _root_.SignalPqxdh (AuthQuery QueryBudget Setup)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqGapDhIface)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (fgSimTy sendQTy a1gParams2Ty)
open _root_.ReductionDsl (Comp Env Expr Ty pqAtomicOps pqAtomicSig)
open Computational.Proofs.WordRAM.Compile.Interface (gsupp wireEval)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedEnv embedVal mapComp mapExpr_eval
  tlAuthSigDdh embedTy projVal embedVal_projVal)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (sessAuxLegTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (fgSend2ShadowCH)

/-! ## Lifted-evaluation steps through `mapComp tlAuthSigDdh ∘ liftGdhComp` -/

section Lift

variable {Γ : List (Ty pqSig)} {t u : Ty pqSig}

theorem wl_letC (e : Expr pqxdhOps Γ t) (k : Comp pqxdhOps pqGapDhIface (t :: Γ) u)
    (ρ : Env Γ) :
    wireEval (mapComp tlAuthSigDdh (liftGdhComp (Comp.letC e k))) (embedEnv ρ) =
      wireEval (mapComp tlAuthSigDdh (liftGdhComp k)) (embedEnv (.cons (e.eval ρ) ρ)) := by
  simp only [Comp.letC, liftGdhComp, mapComp, wireEval, mapExpr_eval, pure_bind, embedEnv]

theorem wl_ite (b : Expr pqxdhOps Γ .bool) (c d : Comp pqxdhOps pqGapDhIface Γ u)
    (ρ : Env Γ) :
    wireEval (mapComp tlAuthSigDdh (liftGdhComp (Comp.ite b c d))) (embedEnv ρ) =
      if b.eval ρ then wireEval (mapComp tlAuthSigDdh (liftGdhComp c)) (embedEnv ρ)
      else wireEval (mapComp tlAuthSigDdh (liftGdhComp d)) (embedEnv ρ) := by
  simp only [liftGdhComp, mapComp, wireEval, mapExpr_eval]
  rfl

theorem wl_ret (e : Expr pqxdhOps Γ u) (ρ : Env Γ) :
    wireEval (mapComp tlAuthSigDdh (liftGdhComp (Comp.ret (I := pqGapDhIface) e)))
        (embedEnv ρ) = pure (embedVal u (e.eval ρ)) := by
  simp only [liftGdhComp, mapComp, wireEval, mapExpr_eval]

end Lift

/-! ## Length reject of the hoisted send body -/

private theorem ite_true' {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  simp [h]

/-- **Send length reject.** With `|m0| ≠ |m1|`, the lifted `fgSend2ShadowCH` body returns
deterministically with response `aNone` (`.inl ()`). -/
theorem fgSend2_lenRej (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (inp : (Ty.prod a1gParams2Ty (.prod fgSimTy (.prod sessAuxLegTy sendQTy))).denote)
    (hlen : inp.2.2.2.2.2.2.1.length ≠ inp.2.2.2.2.2.2.2.length) :
    ∃ r, wireEval (mapComp tlAuthSigDdh (liftGdhComp (fgSend2ShadowCH S F opk)))
        (embedEnv (.cons inp .nil)) = pure r ∧ r.1 = .inl () := by
  simp only [fgSend2ShadowCH, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV,
    Comp.iteC]
  rw [wl_letC, wl_letC, wl_letC, wl_letC, wl_ite]
  split
  · exact ⟨_, wl_ret _ _, rfl⟩
  · rw [wl_ite]
    split
    · exact ⟨_, wl_ret _ _, rfl⟩
    · rw [wl_letC, wl_letC, wl_letC, wl_letC, wl_letC, wl_letC, wl_ite]
      rw [ite_true' ?_]
      · exact ⟨_, wl_ret _ _, rfl⟩
      · cases opk <;>
          (simp [Expr.eval, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v,
            _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.natEq, Expr.bytesLen]
           exact (decide_eq_false hlen :
             decide (inp.2.2.2.2.2.2.1.length = inp.2.2.2.2.2.2.2.length) = false))

/-- `fgSend2_lenRej` on an atomic-side argument (via `embedVal_projVal`). -/
theorem fgSend2_lenRejA (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (a : (embedTy (Ty.prod a1gParams2Ty (.prod fgSimTy (.prod sessAuxLegTy sendQTy)))).denote)
    (hlen : a.2.2.2.2.2.2.1.length ≠ a.2.2.2.2.2.2.2.length) :
    ∃ r, wireEval (mapComp tlAuthSigDdh (liftGdhComp (fgSend2ShadowCH S F opk)))
        (.cons a .nil) = pure r ∧ r.1 = .inl () := by
  have h := fgSend2_lenRej S F opk (projVal _ a) hlen
  simpa only [embedEnv, embedVal_projVal] using h

/-- `fgSend2_lenRejA` as a guarded-support statement on `pqAuthSigAndDdhIface`. -/
theorem fgSend2_lenRejG (A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred
      _root_.SignalPqxdh.Costed.pqAuthSigAndDdhIface) (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (a : (embedTy (Ty.prod a1gParams2Ty (.prod fgSimTy (.prod sessAuxLegTy sendQTy)))).denote)
    (hlen : a.2.2.2.2.2.2.1.length ≠ a.2.2.2.2.2.2.2.length) :
    ∀ z ∈ gsupp _root_.SignalPqxdh.Costed.pqAuthSigAndDdhIface A
        (wireEval (mapComp tlAuthSigDdh (liftGdhComp (fgSend2ShadowCH S F opk))) (.cons a .nil)),
      z.1 = .inl () := by
  intro z hz
  obtain ⟨r, hr, hr1⟩ := fgSend2_lenRejA S F opk a hlen
  have hz' : z ∈ gsupp _root_.SignalPqxdh.Costed.pqAuthSigAndDdhIface A (pure r) :=
    Eq.mp (congrArg (fun w => z ∈ gsupp _root_.SignalPqxdh.Costed.pqAuthSigAndDdhIface A w) hr) hz
  rw [Computational.Proofs.WordRAM.Compile.GsuppFits.mem_gsupp_pure hz']
  exact hr1

/-! ## Lifting through the send core arm, the wrapper, and the dispatch -/

open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (authQueryAtomicTy
  authSendQAtomicTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1g2ShadowStTy
  fgAuthShadowAuxTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (fgCoreArm_sendH
  a1gArm_sendH a1g2KindProgH)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface authCodec)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonRecvRej (gsupp_liftGdh1 gsupp_wrapCoreArm
  rawHandle_sendOpk_of_arm rawHandle_sendNoOpk_of_arm)

/-- **Send core arm reject.** If the send query's plaintexts differ in length, every guarded
output of `fgCoreArm_sendH` has response `aNone`. -/
theorem fgCoreArm_sendH_aNone (A : AnsPred pqAuthSigAndDdhIface) (S : Setup) (F : AuthKindFuels)
    (opk : Bool) {Γ : List (Ty pqAtomicSig)}
    (paE : Expr pqAtomicOps Γ (embedTy a1gParams2Ty))
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat)
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (xE : Expr pqAtomicOps Γ authSendQAtomicTy) (ρ : Env Γ)
    (hlen : (xE.eval ρ).2.2.2.1.length ≠ (xE.eval ρ).2.2.2.2.length) :
    ∀ y ∈ gsupp pqAuthSigAndDdhIface A
        (wireEval (fgCoreArm_sendH S F opk paE simE sigBE auxE xE) ρ), y.1 = .inl () := by
  intro y hy
  unfold fgCoreArm_sendH at hy
  simp only [wireEval] at hy
  obtain ⟨p, hp, hy⟩ := mem_gsupp_bind hy
  obtain rfl := mem_gsupp_pure hp
  obtain ⟨z, hz, hy⟩ := mem_gsupp_bind hy
  rw [mem_gsupp_pure hy]
  have hz' := gsupp_liftGdh1 _ _ _ hz
  refine fgSend2_lenRejG A S F opk _ ?_ z hz'
  have hx : ∀ {t : Ty pqAtomicSig} (h : t.denote),
      (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename
        (fun {_} v => _root_.ReductionDsl.Var.succ (u := t) v) xE).eval (Env.cons h ρ)
        = xE.eval ρ := fun {t} h =>
    Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval xE
      (fun {_} v => _root_.ReductionDsl.Var.succ (u := t) v) ρ (Env.cons h ρ)
      (fun _ => rfl)
  simp only [Expr.eval]
  rw [hx]
  exact hlen

/-- **Send arm reject.** -/
theorem a1gArm_sendH_aNone (A : AnsPred pqAuthSigAndDdhIface) (S : Setup) (F : AuthKindFuels)
    (opk : Bool) (x : authSendQAtomicTy.denote) (s : a1g2ShadowStTy.denote)
    (q : authQueryAtomicTy.denote) (hlen : x.2.2.2.1.length ≠ x.2.2.2.2.length) :
    ∀ v ∈ gsupp pqAuthSigAndDdhIface A
        (wireEval (a1gArm_sendH S F opk) (.cons x (.cons s (.cons q .nil)))), v.1 = .inl () :=
  by
    unfold a1gArm_sendH
    exact gsupp_wrapCoreArm (P := fun r => r = Sum.inl ()) F _ _ _ rfl
      (fgCoreArm_sendH_aNone A S F opk _ _ _ _ _ _ (by exact hlen))

/-- Send queries whose two plaintexts differ in length. -/
@[expose] def SendBadLen {S : Setup} : AuthQuery S → Prop
  | .sendOPK _ _ _ m0 m1 => m0.length ≠ m1.length
  | .sendNoOPK _ _ _ m0 m1 => m0.length ≠ m1.length
  | _ => False

/-- **Raw handle send reject.** On a send query with `|m0| ≠ |m1|`, every guarded output of the
raw `handle` has response `aNone`. -/
theorem auTGdh_sendRej_aNone_raw (S : Setup) (b : QueryBudget) (A : AnsPred pqAuthSigAndDdhIface)
    (s : (a1g2KindProgH S b).σ.denote) (t : AuthQuery S) (ht : SendBadLen t) :
    ∀ v ∈ gsupp pqAuthSigAndDdhIface A (wireEval (clampIn1 (a1g2KindProgH S b)).handle
        (.cons s (.cons ((authCodec S).qenc t) .nil))), v.1 = .inl () := by
  cases t with
  | sendOPK u i bu m0 m1 =>
    refine rawHandle_sendOpk_of_arm S b (A := A) (P := fun r => r = Sum.inl ()) s
      ((authCodec S).qenc (.sendOPK u i bu m0 m1)) _ rfl ?_
    exact a1gArm_sendH_aNone A S _ true _ s _ ht
  | sendNoOPK u i bu m0 m1 =>
    refine rawHandle_sendNoOpk_of_arm S b (A := A) (P := fun r => r = Sum.inl ()) s
      ((authCodec S).qenc (.sendNoOPK u i bu m0 m1)) _ rfl ?_
    exact a1gArm_sendH_aNone A S _ false _ s _ ht
  | _ => exact ht.elim

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonSendRej
