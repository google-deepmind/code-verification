/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKHRefine -- proof-setup: allow-public-import

/-!
# `liftSt`-Equivariance of the Shared `KemShCr` Legs (E8 lane A1)

The hoisted handlers `KeyIndCoreKH` keep `P.pow8` images of the session peer keys
(`liftSt P`). The legs shared verbatim between `KeyIndCoreK` and `KeyIndCoreKH` never read those
fields except through `seUpd` defaults, so running a leg on a lifted state yields the lifted
result. This file proves that, branch by branch and then leg by leg.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKHLegsLift

open OracleSpec OracleComp
open _root_.SignalPqxdh (Primitives)
open _root_.ReductionDsl (Ty Var Expr Comp Env)
open _root_.SignalPqxdh.LegacyCosted (pqxdhOps pqPrimIface B sidT)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  Ext PT v bindV letV caseOptV keyIndStateTy RS SCS shcrStTy onBase initPrinB corruptB genSpkB
  genOpkB testB revealB revealDhB registerB revealSpkB scBase scUpd shcrGenSpkB)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (
  shcrInitPrin1KeyLeg shcrInitPrin2KeyLeg shcrCorruptLeg shcrGenOpkLeg shcrTestLeg shcrRevSessLeg
  shcrRevDhLeg shcrRegKeyLeg shcrRevSpkLeg shcrGenSpkLeg shcrActiveGenSpkLeg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndHoistRefine (
  liftSe liftSt v_eval_cons' v_zero_eval')
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKHRefine (
  liftSc liftScs sidEq_congr)

/-- `liftSt` on the state half of a base-branch result. -/
@[expose] def liftRs (P : Primitives) (r : RS.denote) : RS.denote := (r.1, liftSt P r.2)

open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (eAny eFind eMap eLet eLet2 eCaseOpt eCaseSum
  natEq nat2Eq nat3Eq sidEq lenB eqB u32OfNat encEC encKEM rs rNone rInitPrin rCorr rBundle rPk
  rDrKey rDh rSpkSk freshE initPrin1KeyB stPrin stSess sBytes32 sRandom64 qX25519Base qSigPkGen qSigSign qKemKeyGen
  qPow8 stUpd stResps keyIndRespTy)

/-! ## Environment-free normal forms of the primitive calls -/

/-- A one-argument primitive call evaluated on a value. -/
@[expose] def evQ {t u : PT} (c : Comp pqxdhOps pqPrimIface [t] u) (a : t.denote) :=
  c.eval (.cons a .nil)

section Norm

variable {Γ : List PT} (ρ : Env Γ)

@[simp] theorem sBytes32_eval : (sBytes32 (Γ := Γ)).eval ρ = (sBytes32 (Γ := [])).eval .nil := rfl
@[simp] theorem sRandom64_eval : (sRandom64 (Γ := Γ)).eval ρ = (sRandom64 (Γ := [])).eval .nil :=
  rfl
@[simp] theorem qX25519Base_eval (e : Expr pqxdhOps Γ (B 32)) :
    (qX25519Base e).eval ρ = evQ (qX25519Base (v (Var.zero (Γ := [])))) (e.eval ρ) := rfl
@[simp] theorem qSigPkGen_eval (e : Expr pqxdhOps Γ (B 32)) :
    (qSigPkGen e).eval ρ = evQ (qSigPkGen (v (Var.zero (Γ := [])))) (e.eval ρ) := rfl
@[simp] theorem qPow8_eval (e : Expr pqxdhOps Γ (B 32)) :
    (qPow8 e).eval ρ = evQ (qPow8 (v (Var.zero (Γ := [])))) (e.eval ρ) := rfl
@[simp] theorem qKemKeyGen_eval (e : Expr pqxdhOps Γ (B 64)) :
    (qKemKeyGen e).eval ρ = evQ (qKemKeyGen (v (Var.zero (Γ := [])))) (e.eval ρ) := rfl
@[simp] theorem qSigSign_eval (m : ℕ+) (e : Expr pqxdhOps Γ (.prod (B 32) (.prod (B m) (B 64)))) :
    (qSigSign m e).eval ρ = evQ (qSigSign m (v (Var.zero (Γ := [])))) (e.eval ρ) := rfl

/-- A one-argument expression evaluated on a value. -/
@[expose] def evE {t u : PT} (f : Expr pqxdhOps [t] u) (a : t.denote) : u.denote :=
  f.eval (.cons a .nil)

@[simp] theorem u32OfNat_eval (e : Expr pqxdhOps Γ .nat) :
    (u32OfNat e).eval ρ = evE (u32OfNat (v (Var.zero (Γ := [])))) (e.eval ρ) := rfl
@[simp] theorem lenB_eval {w : ℕ+} (e : Expr pqxdhOps Γ (B w)) :
    (lenB e).eval ρ = evE (lenB (v (Var.zero : Var [B w] (B w)))) (e.eval ρ) := rfl
@[simp] theorem encEC_eval (e : Expr pqxdhOps Γ (B 32)) :
    (encEC e).eval ρ = evE (encEC (v (Var.zero (Γ := [])))) (e.eval ρ) := rfl
@[simp] theorem encKEM_eval (e : Expr pqxdhOps Γ (B 1568)) :
    (encKEM e).eval ρ = evE (encKEM (v (Var.zero (Γ := [])))) (e.eval ρ) := rfl
@[simp] theorem eqB_eval {m n : ℕ+} (a : Expr pqxdhOps Γ (B m)) (b : Expr pqxdhOps Γ (B n)) :
    (eqB a b).eval ρ =
      evE (t := .prod (B m) (B n)) (eqB (.fst (v (Var.zero : Var [.prod (B m) (B n)] _))) (.snd (v (Var.zero : Var [.prod (B m) (B n)] _))))
        (a.eval ρ, b.eval ρ) :=
  rfl

end Norm

/-! ## Compositional lift rules for `Comp.eval` -/

section Rules

variable {Γ : List PT} {σ t u : PT} (ρ ρ' : Env Γ)

theorem lift_ret (e : Expr pqxdhOps Γ t) (g : t.denote → t.denote) (h : e.eval ρ' = g (e.eval ρ)) :
    (Comp.ret (I := pqPrimIface) e).eval ρ' = g <$> (Comp.ret (I := pqPrimIface) e).eval ρ := by
  simp only [Comp.eval, map_pure, h]

theorem lift_bind (c : Comp pqxdhOps pqPrimIface Γ t) (k : Comp pqxdhOps pqPrimIface (t :: Γ) u)
    (g : u.denote → u.denote) (h1 : c.eval ρ' = c.eval ρ)
    (h2 : ∀ x, k.eval (.cons x ρ') = g <$> k.eval (.cons x ρ)) :
    (Comp.bind c k).eval ρ' = g <$> (Comp.bind c k).eval ρ := by
  simp only [Comp.eval, h1, map_bind, h2]

theorem lift_bindR (f : t.denote → t.denote) (c : Comp pqxdhOps pqPrimIface Γ t)
    (k : Comp pqxdhOps pqPrimIface (t :: Γ) u) (g : u.denote → u.denote)
    (h1 : c.eval ρ' = f <$> c.eval ρ)
    (h2 : ∀ x, k.eval (.cons (f x) ρ') = g <$> k.eval (.cons x ρ)) :
    (Comp.bind c k).eval ρ' = g <$> (Comp.bind c k).eval ρ := by
  simp only [Comp.eval, h1, map_bind, bind_map_left, h2]

theorem lift_ite (b : Expr pqxdhOps Γ .bool) (c d : Comp pqxdhOps pqPrimIface Γ t)
    (g : t.denote → t.denote) (h : b.eval ρ' = b.eval ρ) (h1 : c.eval ρ' = g <$> c.eval ρ)
    (h2 : d.eval ρ' = g <$> d.eval ρ) :
    (Comp.ite b c d).eval ρ' = g <$> (Comp.ite b c d).eval ρ := by
  simp only [Comp.eval, h]
  split <;> assumption

theorem lift_caseOpt (f : σ.denote → σ.denote) (e : Expr pqxdhOps Γ (.opt σ))
    (n : Comp pqxdhOps pqPrimIface Γ t) (s : Comp pqxdhOps pqPrimIface (σ :: Γ) t)
    (g : t.denote → t.denote) (h : e.eval ρ' = (e.eval ρ).map f) (hn : n.eval ρ' = g <$> n.eval ρ)
    (hs : ∀ x, s.eval (.cons (f x) ρ') = g <$> s.eval (.cons x ρ)) :
    (Comp.caseOpt e n s).eval ρ' = g <$> (Comp.caseOpt e n s).eval ρ := by
  simp only [Comp.eval, h]
  cases e.eval ρ
  · exact hn
  · exact hs _

theorem lift_caseOptEq (e : Expr pqxdhOps Γ (.opt σ))
    (n : Comp pqxdhOps pqPrimIface Γ t) (s : Comp pqxdhOps pqPrimIface (σ :: Γ) t)
    (g : t.denote → t.denote) (h : e.eval ρ' = e.eval ρ) (hn : n.eval ρ' = g <$> n.eval ρ)
    (hs : ∀ x, s.eval (.cons x ρ') = g <$> s.eval (.cons x ρ)) :
    (Comp.caseOpt e n s).eval ρ' = g <$> (Comp.caseOpt e n s).eval ρ :=
  lift_caseOpt ρ ρ' id e n s g (by rw [h, Option.map_id]; rfl) hn hs

/-- `findB` over a list whose elements are mapped by `f`, with an `f`-invariant predicate. -/
theorem findB_map (K : Nat) (l : Expr pqxdhOps Γ (.list σ)) (p : Expr pqxdhOps (σ :: Γ) .bool)
    (f : σ.denote → σ.denote) (hl : l.eval ρ' = (l.eval ρ).map f)
    (hp : ∀ x, p.eval (.cons (f x) ρ') = p.eval (.cons x ρ)) :
    (Expr.findB K l p).eval ρ' = ((Expr.findB K l p).eval ρ).map f := by
  simp only [Expr.eval, hl, ← List.map_take, List.find?_map, Function.comp_def, hp]

/-- `mapB` commutes with element maps `f`/`f'` when the body does. -/
theorem mapB_map (K : Nat) (l : Expr pqxdhOps Γ (.list σ)) (g : Expr pqxdhOps (σ :: Γ) t)
    (f : σ.denote → σ.denote) (f' : t.denote → t.denote) (hl : l.eval ρ' = (l.eval ρ).map f)
    (hg : ∀ x, g.eval (.cons (f x) ρ') = f' (g.eval (.cons x ρ))) :
    (Expr.mapB K l g).eval ρ' = ((Expr.mapB K l g).eval ρ).map f' := by
  simp only [Expr.eval, hl, ← List.map_take, List.map_map, Function.comp_def, hg]

/-- Expression-level `ite` commutes with `f` when both arms do and the guard is invariant. -/
theorem iteE_map (c : Expr pqxdhOps Γ .bool) (a b : Expr pqxdhOps Γ t) (f : t.denote → t.denote)
    (hc : c.eval ρ' = c.eval ρ) (ha : a.eval ρ' = f (a.eval ρ)) (hb : b.eval ρ' = f (b.eval ρ)) :
    (Expr.ite c a b).eval ρ' = f ((Expr.ite c a b).eval ρ) := by
  simp only [Expr.eval, hc]
  cases c.eval ρ
  · exact hb
  · exact ha

end Rules

section RsUpd

variable (P : Primitives) {Γ : List PT} (ρ ρ' : Env Γ)

/-- A result whose state only rewrites the session list is lifted when its parts are. -/
theorem rs_stUpdSess_lift (R : Expr pqxdhOps Γ keyIndRespTy) (st : Expr pqxdhOps Γ keyIndStateTy)
    (S : Expr pqxdhOps Γ (.list _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndSessionEntryTy))
    (hR : R.eval ρ' = R.eval ρ) (hst : st.eval ρ' = liftSt P (st.eval ρ))
    (hS : S.eval ρ' = (S.eval ρ).map (liftSe P)) :
    (rs R (stUpd st (sess := S))).eval ρ' = liftRs P ((rs R (stUpd st (sess := S))).eval ρ) := by
  simp only [rs, stUpd, Expr.eval, hR, hS, hst, liftRs, liftSt]

end RsUpd

/-- Closes a side condition by unfolding expression evaluation. -/
syntax "lift_close" " [" (Lean.Parser.Tactic.simpLemma),* "]" : tactic
macro_rules
  | `(tactic| lift_close [$ts,*]) => `(tactic| (simp only [Expr.eval, natEq, nat2Eq, nat3Eq, rs, rNone,
      rInitPrin, rCorr, rBundle, rPk, rDrKey, rDh, rSpkSk, sidEq, eLet, eLet2, eCaseOpt, eCaseSum,
      eAny, eFind, eMap, u32OfNat_eval, encEC_eval, encKEM_eval, lenB_eval, eqB_eval, sBytes32_eval, sRandom64_eval,
      qX25519Base_eval, qSigPkGen_eval, qSigSign_eval, qKemKeyGen_eval, qPow8_eval, v_eval_cons',
      v_zero_eval', liftRs, liftSt, liftSe, ← List.map_take, List.find?_map, List.any_map,
      List.map_map, Function.comp_def, Option.map_map, $ts,*]; first | done | rfl))

/-- Runs the compositional lift rules, closing side conditions with `lift_close`. -/
syntax "lift_auto" " [" (Lean.Parser.Tactic.simpLemma),* "]" : tactic
macro_rules
  | `(tactic| lift_auto [$ts,*]) => `(tactic| repeat' (first
      | refine lift_ret _ _ _ _ (by lift_close [$ts,*])
      | refine lift_ite _ _ _ _ _ _ (by lift_close [$ts,*]) ?_ ?_
      | refine lift_bind _ _ _ _ _ (by lift_close [$ts,*]) (fun _ => ?_)
      | refine lift_caseOptEq _ _ _ _ _ _ (by lift_close [$ts,*]) ?_ (fun _ => ?_)))

section Branches

variable (P : Primitives) (K : Nat) {Γ₁ Γ₂ Δ : List PT}

theorem initPrinB_lift (st : Var Γ₁ keyIndStateTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (env env' : Env Δ) (hst : (v st).eval env' = liftSt P ((v st).eval env))
    (hu : (v u).eval env' = (v u).eval env) :
    (initPrinB K st u).eval env' = liftRs P <$> (initPrinB K st u).eval env := by
  simp only [initPrinB, bindV]
  lift_auto [hst, hu]

theorem corruptB_lift (st : Var Γ₁ keyIndStateTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (env env' : Env Δ) (hst : (v st).eval env' = liftSt P ((v st).eval env))
    (hu : (v u).eval env' = (v u).eval env) :
    (corruptB K st u).eval env' = liftRs P <$> (corruptB K st u).eval env := by
  simp only [corruptB, caseOptV]
  lift_auto [hst, hu]

theorem genSpkB_lift (st : Var Γ₁ keyIndStateTy) (x : Var Γ₂ (.prod .nat .nat)) [Ext Γ₁ Δ]
    [Ext Γ₂ Δ] (env env' : Env Δ) (hst : (v st).eval env' = liftSt P ((v st).eval env))
    (hx : (v x).eval env' = (v x).eval env) :
    (genSpkB K st x).eval env' = liftRs P <$> (genSpkB K st x).eval env := by
  simp only [genSpkB, bindV, caseOptV]
  lift_auto [hst, hx]

theorem genOpkB_lift (st : Var Γ₁ keyIndStateTy) (x : Var Γ₂ (.prod .nat (.prod .nat .nat)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (env env' : Env Δ)
    (hst : (v st).eval env' = liftSt P ((v st).eval env))
    (hx : (v x).eval env' = (v x).eval env) :
    (genOpkB K st x).eval env' = liftRs P <$> (genOpkB K st x).eval env := by
  simp only [genOpkB, bindV]
  lift_auto [hst, hx]

theorem registerB_lift (st : Var Γ₁ keyIndStateTy) (sk : Var Γ₂ (B 32)) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (env env' : Env Δ) (hst : (v st).eval env' = liftSt P ((v st).eval env))
    (hsk : (v sk).eval env' = (v sk).eval env) :
    (registerB st sk).eval env' = liftRs P <$> (registerB st sk).eval env := by
  simp only [registerB, bindV]
  lift_auto [hst, hsk]

theorem revealSpkB_lift (st : Var Γ₁ keyIndStateTy) (x : Var Γ₂ (.prod .nat .nat)) [Ext Γ₁ Δ]
    [Ext Γ₂ Δ] (env env' : Env Δ) (hst : (v st).eval env' = liftSt P ((v st).eval env))
    (hx : (v x).eval env' = (v x).eval env) :
    (revealSpkB K st x).eval env' = liftRs P <$> (revealSpkB K st x).eval env := by
  simp only [revealSpkB, caseOptV]
  lift_auto [hst, hx]

theorem revealDhB_lift (useRo : Bool) (st : Var Γ₁ keyIndStateTy) [Ext Γ₁ Δ]
    (env env' : Env Δ) (hst : (v st).eval env' = liftSt P ((v st).eval env)) :
    (revealDhB useRo K st).eval env' = liftRs P <$> (revealDhB useRo K st).eval env := by
  cases useRo <;> simp only [revealDhB, Bool.false_eq_true, ↓reduceIte] <;> lift_auto [hst]

theorem initPrin1KeyB_lift (st : Var Γ₁ keyIndStateTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (env env' : Env Δ) (hst : (v st).eval env' = liftSt P ((v st).eval env))
    (hu : (v u).eval env' = (v u).eval env) :
    (initPrin1KeyB K st u).eval env' = liftRs P <$> (initPrin1KeyB K st u).eval env := by
  simp only [initPrin1KeyB, bindV]
  lift_auto [hst, hu]

theorem eval_letE {Γ : List PT} {τ₁ τ₂ : PT} (e : Expr pqxdhOps Γ τ₁) (b : Expr pqxdhOps (τ₁ :: Γ) τ₂)
    (ρ : Env Γ) : (Expr.letE e b).eval ρ = b.eval (.cons (e.eval ρ) ρ) := rfl

theorem caseOpt_lift {Γ : List PT} {σ τ : PT} (e : Expr pqxdhOps Γ (.opt σ)) (n : Expr pqxdhOps Γ τ)
    (s : Expr pqxdhOps (σ :: Γ) τ) (ρ ρ' : Env Γ) (f : σ.denote → σ.denote)
    (h : e.eval ρ' = (e.eval ρ).map f) (hn : n.eval ρ' = n.eval ρ)
    (hs : ∀ x, s.eval (.cons (f x) ρ') = s.eval (.cons x ρ)) :
    (Expr.caseOpt e n s).eval ρ' = (Expr.caseOpt e n s).eval ρ := by
  simp only [Expr.eval, h]
  cases e.eval ρ
  · exact hn
  · exact hs _

theorem freshE_lift (st : Var Γ₁ keyIndStateTy) (sid : Var Γ₂ sidT) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (env env' : Env Δ) (hst : (v st).eval env' = liftSt P ((v st).eval env))
    (hsid : (v sid).eval env' = (v sid).eval env) :
    (freshE K (v st) (v sid)).eval env' = (freshE K (v st) (v sid)).eval env := by
  simp only [freshE, eLet2, eLet, eCaseOpt, eval_letE]
  refine caseOpt_lift _ _ _ _ _ (liftSe P) ?_ ?_ (fun _ => rfl)
  · refine findB_map _ _ K _ _ (liftSe P) ?_ (fun _ => sidEq_congr _ _ _ _ _ _ rfl ?_)
    · simp only [Expr.eval, v_eval_cons', v_zero_eval', hst, liftSt]
    · simp only [Expr.eval, v_eval_cons', v_zero_eval', hsid]
  · refine caseOpt_lift _ _ _ _ _ id ?_ rfl
      (fun _ => by simp only [Expr.eval, v_zero_eval', id_eq])
    refine findB_map _ _ K _ _ id ?_ (fun _ => sidEq_congr _ _ _ _ _ _ rfl ?_)
    · simp only [Expr.eval, v_eval_cons', v_zero_eval', hst, liftSt, List.map_id_fun, id_eq]
    · simp only [Expr.eval, v_eval_cons', v_zero_eval', hsid]

theorem testB_lift (st : Var Γ₁ keyIndStateTy) (sid : Var Γ₂ sidT) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (env env' : Env Δ) (hst : (v st).eval env' = liftSt P ((v st).eval env))
    (hsid : (v sid).eval env' = (v sid).eval env) :
    (testB K st sid).eval env' = liftRs P <$> (testB K st sid).eval env := by
  simp only [testB, caseOptV]
  refine lift_ite _ _ _ _ _ _ (by simp only [Expr.eval, freshE_lift P K st sid env env' hst hsid])
    (by lift_auto [hst, hsid]) ?_
  refine lift_caseOpt _ _ (liftSe P) _ _ _ _ (by lift_close [hst, hsid]) ?_ (fun _ => ?_)
  · lift_auto [hst, hsid]
  · refine lift_ret _ _ _ _ ?_
    refine rs_stUpdSess_lift P _ _ _ (v st) _ ?_ ?_ ?_
    · simp only [rDrKey, Expr.eval, v_eval_cons', v_zero_eval', hst, liftSt, liftSe]
      first | done | rfl
    · simp only [v_eval_cons', hst]
    · refine mapB_map _ _ K _ _ (liftSe P) (liftSe P)
        (by simp only [Expr.eval, v_eval_cons', hst, liftSt]) (fun _ => ?_)
      refine iteE_map _ _ _ _ _ _ (sidEq_congr _ _ _ _ _ _ ?_ ?_) ?_ ?_
      · simp only [Expr.eval, v_zero_eval', liftSe]
      · simp only [v_eval_cons', hsid]
      · simp only [Expr.eval, v_zero_eval', liftSe]
      · simp only [v_zero_eval']

theorem revealB_lift (st : Var Γ₁ keyIndStateTy) (sid : Var Γ₂ sidT) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (env env' : Env Δ) (hst : (v st).eval env' = liftSt P ((v st).eval env))
    (hsid : (v sid).eval env' = (v sid).eval env) :
    (revealB K st sid).eval env' = liftRs P <$> (revealB K st sid).eval env := by
  simp only [revealB, caseOptV]
  refine lift_caseOpt _ _ (liftSe P) _ _ _ _ (by lift_close [hst, hsid]) ?_ (fun _ => ?_)
  · lift_auto [hst, hsid]
  · refine lift_ite _ _ _ _ _ _ (by lift_close [hst, hsid]) (by lift_auto [hst, hsid]) ?_
    refine lift_ret _ _ _ _ ?_
    refine rs_stUpdSess_lift P _ _ _ (v st) _ ?_ ?_ ?_
    · simp only [rDrKey, Expr.eval, v_zero_eval', liftSe]
    · simp only [v_eval_cons', hst]
    · refine mapB_map _ _ K _ _ (liftSe P) (liftSe P)
        (by simp only [Expr.eval, v_eval_cons', hst, liftSt]) (fun _ => ?_)
      refine iteE_map _ _ _ _ _ _ (sidEq_congr _ _ _ _ _ _ ?_ ?_) ?_ ?_
      · simp only [Expr.eval, v_zero_eval', liftSe]
      · simp only [v_eval_cons', hsid]
      · simp only [Expr.eval, v_zero_eval', liftSe]
      · simp only [v_zero_eval']

end Branches

/-! ## Leg-level lifts (`onBase` and the `shcr*Leg` programs) -/

section Legs

variable (P : Primitives) (K : Nat)

theorem onBase_lift {Γ₁ Δ : List PT} (s : Var Γ₁ shcrStTy) [Ext Γ₁ Δ]
    (br : Var (keyIndStateTy :: Δ) keyIndStateTy → Comp pqxdhOps pqPrimIface (keyIndStateTy :: Δ) RS)
    (env env' : Env Δ) (hs : (v s).eval env' = liftSc P ((v s).eval env))
    (hbr : ∀ stv, (br .zero).eval (.cons (liftSt P stv) env') =
      liftRs P <$> (br .zero).eval (.cons stv env)) :
    (onBase s br).eval env' = liftScs P <$> (onBase s br).eval env := by
  simp only [onBase, bindV, letV]
  refine lift_bindR _ _ (liftRs P) _ _ _ ?_ (fun r => ?_)
  · refine lift_bindR _ _ (liftSt P) _ _ _ ?_ (fun stv => hbr stv)
    simp only [Comp.eval, Expr.eval, hs, liftSc, map_pure]
  · refine lift_ret _ _ _ _ ?_
    simp only [Expr.eval, v_zero_eval', v_eval_cons', hs, liftRs, liftScs, liftSc]

/-- The leg hypotheses: the state slot is lifted, the query slot is unchanged. -/
abbrev LegHyp {X : PT} (env env' : Env [shcrStTy, X]) : Prop :=
  (v (Var.zero : Var [shcrStTy, X] shcrStTy)).eval env' =
      liftSc P ((v (Var.zero : Var [shcrStTy, X] shcrStTy)).eval env) ∧
    (v (.succ .zero : Var [shcrStTy, X] X)).eval env' = (v (.succ .zero : Var [shcrStTy, X] X)).eval env

theorem shcrInitPrin1KeyLeg_lift (env env' : Env [shcrStTy, .nat]) (h : LegHyp P env env') :
    (shcrInitPrin1KeyLeg K).eval env' = liftScs P <$> (shcrInitPrin1KeyLeg K).eval env :=
  onBase_lift P _ _ _ _ h.1 fun _ => initPrin1KeyB_lift P K _ _ _ _ rfl (by exact h.2)

theorem shcrInitPrin2KeyLeg_lift (env env' : Env [shcrStTy, .nat]) (h : LegHyp P env env') :
    (shcrInitPrin2KeyLeg K).eval env' = liftScs P <$> (shcrInitPrin2KeyLeg K).eval env :=
  onBase_lift P _ _ _ _ h.1 fun _ => initPrinB_lift P K _ _ _ _ rfl (by exact h.2)

theorem shcrCorruptLeg_lift (env env' : Env [shcrStTy, .nat]) (h : LegHyp P env env') :
    (shcrCorruptLeg K).eval env' = liftScs P <$> (shcrCorruptLeg K).eval env :=
  onBase_lift P _ _ _ _ h.1 fun _ => corruptB_lift P K _ _ _ _ rfl (by exact h.2)

theorem shcrGenOpkLeg_lift (env env' : Env [shcrStTy, .prod .nat (.prod .nat .nat)])
    (h : LegHyp P env env') :
    (shcrGenOpkLeg K).eval env' = liftScs P <$> (shcrGenOpkLeg K).eval env :=
  onBase_lift P _ _ _ _ h.1 fun _ => genOpkB_lift P K _ _ _ _ rfl (by exact h.2)

theorem shcrTestLeg_lift (env env' : Env [shcrStTy, sidT]) (h : LegHyp P env env') :
    (shcrTestLeg K).eval env' = liftScs P <$> (shcrTestLeg K).eval env :=
  onBase_lift P _ _ _ _ h.1 fun _ => testB_lift P K _ _ _ _ rfl (by exact h.2)

theorem shcrRevSessLeg_lift (env env' : Env [shcrStTy, sidT]) (h : LegHyp P env env') :
    (shcrRevSessLeg K).eval env' = liftScs P <$> (shcrRevSessLeg K).eval env :=
  onBase_lift P _ _ _ _ h.1 fun _ => revealB_lift P K _ _ _ _ rfl (by exact h.2)

theorem shcrRevDhLeg_lift (env env' : Env [shcrStTy, .unit]) (h : LegHyp P env env') :
    (shcrRevDhLeg K).eval env' = liftScs P <$> (shcrRevDhLeg K).eval env :=
  onBase_lift P _ _ _ _ h.1 fun _ => revealDhB_lift P K true _ _ _ rfl

theorem shcrRegKeyLeg_lift (env env' : Env [shcrStTy, B 32]) (h : LegHyp P env env') :
    shcrRegKeyLeg.eval env' = liftScs P <$> shcrRegKeyLeg.eval env :=
  onBase_lift P _ _ _ _ h.1 fun _ => registerB_lift P _ _ _ _ rfl (by exact h.2)

theorem shcrRevSpkLeg_lift (env env' : Env [shcrStTy, .prod .nat .nat]) (h : LegHyp P env env') :
    (shcrRevSpkLeg K).eval env' = liftScs P <$> (shcrRevSpkLeg K).eval env :=
  onBase_lift P _ _ _ _ h.1 fun _ => revealSpkB_lift P K _ _ _ _ rfl (by exact h.2)

theorem shcrGenSpkLeg_lift (S : _root_.SignalPqxdh.Setup) (env env' : Env [shcrStTy, .prod .nat .nat])
    (h : LegHyp P env env') :
    (shcrGenSpkLeg S K).eval env' = liftScs P <$> (shcrGenSpkLeg S K).eval env := by
  obtain ⟨hs, hx⟩ := h
  have hOn : (onBase (Γ₁ := [shcrStTy, .prod .nat .nat]) .zero fun g =>
      genSpkB K g (.succ .zero : Var [shcrStTy, .prod .nat .nat] (.prod .nat .nat))).eval env' =
      liftScs P <$> (onBase (Γ₁ := [shcrStTy, .prod .nat .nat]) .zero fun g =>
      genSpkB K g (.succ .zero : Var [shcrStTy, .prod .nat .nat] (.prod .nat .nat))).eval env :=
    onBase_lift P _ _ _ _ hs fun _ => genSpkB_lift P K _ _ _ _ rfl (by exact hx)
  simp only [shcrGenSpkLeg, shcrGenSpkB, caseOptV]
  refine lift_caseOptEq _ _ _ _ _ _ (by lift_close [hs, hx, liftSc]) hOn (fun _ => ?_)
  refine lift_ite _ _ _ _ _ _ (by lift_close [hs, hx, liftSc]) ?_ ?_
  · exact onBase_lift P _ _ _ _ (by simp only [v_eval_cons', hs])
      fun _ => genSpkB_lift P K _ _ _ _ rfl (by simp only [v_eval_cons', hx])
  · lift_auto [hs, hx, liftSc, liftScs]

theorem shcrActiveGenSpkLeg_lift (S : _root_.SignalPqxdh.Setup)
    (env env' : Env [shcrStTy, .prod .nat .nat]) (h : LegHyp P env env') :
    (shcrActiveGenSpkLeg S K).eval env' = liftScs P <$> (shcrActiveGenSpkLeg S K).eval env := by
  obtain ⟨hs, hx⟩ := h
  simp only [shcrActiveGenSpkLeg, caseOptV]
  refine lift_caseOptEq _ _ _ _ _ _ (by lift_close [hs, hx, liftSc])
    (onBase_lift P _ _ _ _ (by simp only [hs])
      fun _ => genSpkB_lift P K _ _ _ _ rfl (by simp only [v_eval_cons', hx])) (fun _ => ?_)
  refine lift_ite _ _ _ _ _ _ (by lift_close [hs, hx, liftSc])
    (by lift_auto [hs, hx, liftSc, liftScs]) ?_
  refine lift_caseOptEq _ _ _ _ _ _ (by lift_close [hs, hx, liftSc])
    (by lift_auto [hs, hx, liftSc, liftScs]) (fun _ => ?_)
  refine lift_ite _ _ _ _ _ _ (by lift_close [hs, hx, liftSc])
    (onBase_lift P _ _ _ _ (by simp only [v_eval_cons', hs])
      fun _ => genSpkB_lift P K _ _ _ _ rfl (by simp only [v_eval_cons', hx])) ?_
  lift_auto [hs, hx, liftSc, liftScs]

end Legs

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKHLegsLift
