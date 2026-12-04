/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndHoist -- proof-setup: allow-public-import

/-!
# Refinement of the Hoisted `KeyInd` Helpers (E8 lane A1)

Under pure primitive elimination (`primElim0 P`), each hoisted helper of `KeyIndHoist` agrees with
its `KeyIndCore` original, provided the supplied `pow8` values are `P.pow8` of the original wire
keys and session entries are related by `liftSe P` (the `sePeerIk`/`sePeerSpk`/`sePeerOpk` slots
hold `P.pow8` of the original peer keys).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndHoistRefine

open OracleSpec OracleComp
open _root_.SignalPqxdh (Primitives PrimBaseSpec)
open _root_.ReductionDsl (Ty Var Expr Comp Env)
open _root_.SignalPqxdh.LegacyCosted (pqxdhOps pqPrimIface PTag B bundleT)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  Ext PT v bindV letV caseOptV findMV anyMV keyIndStateTy keyIndSessionEntryTy keyIndRespEntryTy
  qPow8 findHonestC findHonestHC isGameSpkC isGameSpkHC isGameOpkC isGameOpkHC stPrin stSpks
  honestPeerC honestPeerHC resolveSigPkC resolveSigPkHC partnerC partnerHC recordRespC recordRespHC
  checkProvC checkProvHC sDrKey96 buIkB eAny natEq bundleP8C koskSenderOkPowsHC eqB optBytesEq eCaseOpt getDBytes eLet2 eLet
  stOpks)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (koskSenderOkPowsC orE isSomeE isAdvPowsE koskBundleOkPowsC lookupSpkSkC
  koskBundleOkPowsHC lookupSpkSkHC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (
  primElim0 primVal)

/-! ## Generic simulation lemmas -/

theorem simulateQ_findML {ι₁ ι₂ : Type} {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    (qi : QueryImpl S₁ (OracleComp S₂)) {α : Type} (p : α → OracleComp S₁ Bool) :
    ∀ l : List α,
      simulateQ qi (_root_.ReductionDsl.findML p l) =
        _root_.ReductionDsl.findML (fun x => simulateQ qi (p x)) l
  | [] => by simp [_root_.ReductionDsl.findML]
  | x :: xs => by
    simp only [_root_.ReductionDsl.findML, simulateQ_bind]
    refine congrArg _ (funext fun b => ?_)
    cases b <;> simp [simulateQ_findML qi p xs]

theorem simulateQ_anyML {ι₁ ι₂ : Type} {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    (qi : QueryImpl S₁ (OracleComp S₂)) {α : Type} (p : α → OracleComp S₁ Bool) :
    ∀ l : List α,
      simulateQ qi (_root_.ReductionDsl.anyML p l) =
        _root_.ReductionDsl.anyML (fun x => simulateQ qi (p x)) l
  | [] => by simp [_root_.ReductionDsl.anyML]
  | x :: xs => by
    simp only [_root_.ReductionDsl.anyML, simulateQ_bind]
    refine congrArg _ (funext fun b => ?_)
    cases b <;> simp [simulateQ_anyML qi p xs]

theorem findML_congr {m : Type → Type} [Monad m] {α : Type} {p q : α → m Bool}
    (h : ∀ x, p x = q x) (l : List α) :
    _root_.ReductionDsl.findML p l = _root_.ReductionDsl.findML q l := by
  rw [funext h]

theorem anyML_congr {m : Type → Type} [Monad m] {α : Type} {p q : α → m Bool}
    (h : ∀ x, p x = q x) (l : List α) :
    _root_.ReductionDsl.anyML p l = _root_.ReductionDsl.anyML q l := by
  rw [funext h]

theorem findML_map {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} (f : α → β)
    (p : β → m Bool) :
    ∀ l : List α, _root_.ReductionDsl.findML p (l.map f) =
      Option.map f <$> _root_.ReductionDsl.findML (fun x => p (f x)) l
  | [] => by simp [_root_.ReductionDsl.findML]
  | x :: xs => by
    simp only [List.map_cons, _root_.ReductionDsl.findML, map_bind]
    refine congrArg _ (funext fun b => ?_)
    cases b <;> simp [findML_map f p xs]

@[simp] theorem v_eval_cons' {Γ Δ : List PT} {σ τ : PT} [Ext Γ Δ]
    (x : Var Γ τ) (a : σ.denote) (env : Env Δ) :
    (@v Γ (σ :: Δ) τ Ext.step x).eval (.cons a env) = (v x).eval env := rfl

@[simp] theorem v_zero_eval' {Γ : List PT} {τ : PT} (a : τ.denote) (env : Env Γ) :
    (@v (τ :: Γ) (τ :: Γ) τ Ext.refl .zero).eval (.cons a env) = a := rfl

/-- A `pow8` query is answered purely by `primElim0 P`. -/
@[simp] theorem qPow8_eval_elim (P : Primitives) {Γ : List PT} (e : Expr pqxdhOps Γ (B 32))
    (env : Env Γ) :
    simulateQ (primElim0 P) ((qPow8 e).eval env) = pure (P.pow8 (e.eval env)) := by
  simp [qPow8, Comp.eval, pqPrimIface, PTag.enc, PTag.dec, primElim0, primVal]

/-! ## Value-level lifts -/

/-- `sePeerIk`/`sePeerSpk`/`sePeerOpk` replaced by their `P.pow8` images. -/
@[expose] def liftSe (P : Primitives) (s : keyIndSessionEntryTy.denote) :
    keyIndSessionEntryTy.denote :=
  (s.1, (s.2.1, (P.pow8 s.2.2.1, (P.pow8 s.2.2.2.1, (s.2.2.2.2.1.map P.pow8, s.2.2.2.2.2)))))

/-- `liftSe` on every session entry of a `keyIndStateTy` value. -/
@[expose] def liftSt (P : Primitives) (st : keyIndStateTy.denote) : keyIndStateTy.denote :=
  (st.1, (st.2.1, (st.2.2.1, (st.2.2.2.1, (st.2.2.2.2.1.map (liftSe P), st.2.2.2.2.2)))))

/-! ## Helper refinements -/

section Helpers

variable (P : Primitives) (S : _root_.SignalPqxdh.Setup) (K : Nat)
  {Γ Γ' Δ Δ' : List PT}

theorem findHonest_refine (st : Var Γ keyIndStateTy) [Ext Γ Δ]
    (st' : Var Γ' keyIndStateTy) [Ext Γ' Δ']
    (ik : Expr pqxdhOps Δ (B 32)) (ikP8 : Expr pqxdhOps Δ' (B 32))
    (env : Env Δ) (env' : Env Δ')
    (hPrin : (stPrin (v st)).eval env = (stPrin (v st')).eval env')
    (hIk : ikP8.eval env' = P.pow8 (ik.eval env)) :
    simulateQ (primElim0 P) ((findHonestC S K st ik).eval env) =
      simulateQ (primElim0 P) ((findHonestHC S K st' ikP8).eval env') := by
  simp only [findHonestC, findHonestHC, letV, findMV, bindV, Comp.eval, pure_bind,
    simulateQ_findML]
  have hPrin' : (Expr.eval (stPrin (v st)) (Env.cons (ik.eval env) env)) =
      (Expr.eval (stPrin (v st')) (Env.cons (ikP8.eval env') env')) := hPrin
  rw [hPrin']
  refine findML_congr (fun e => ?_) _
  simp only [simulateQ_bind]
  rw [qPow8_eval_elim, pure_bind, qPow8_eval_elim, qPow8_eval_elim]
  simp only [hIk]
  rfl

theorem isGameSpk_refine (st : Var Γ keyIndStateTy) [Ext Γ Δ]
    (st' : Var Γ' keyIndStateTy) [Ext Γ' Δ']
    (pk : Expr pqxdhOps Δ (B 32)) (pkP8 : Expr pqxdhOps Δ' (B 32))
    (env : Env Δ) (env' : Env Δ')
    (hSpks : (stSpks (v st)).eval env = (stSpks (v st')).eval env')
    (hPk : pkP8.eval env' = P.pow8 (pk.eval env)) :
    simulateQ (primElim0 P) ((isGameSpkC S K st pk).eval env) =
      simulateQ (primElim0 P) ((isGameSpkHC S K st' pkP8).eval env') := by
  simp only [isGameSpkC, isGameSpkHC, letV, anyMV, bindV, Comp.eval, pure_bind,
    simulateQ_anyML]
  have hSpks' : (Expr.eval (stSpks (v st)) (Env.cons (pk.eval env) env)) =
      (Expr.eval (stSpks (v st')) (Env.cons (pkP8.eval env') env')) := hSpks
  rw [hSpks']
  refine anyML_congr (fun e => ?_) _
  simp only [simulateQ_bind]
  rw [qPow8_eval_elim, pure_bind, qPow8_eval_elim, pure_bind, qPow8_eval_elim, pure_bind]
  simp only [hPk]
  rfl

theorem isGameOpk_refine (st : Var Γ keyIndStateTy) [Ext Γ Δ]
    (st' : Var Γ' keyIndStateTy) [Ext Γ' Δ']
    (pk : Expr pqxdhOps Δ (B 32)) (pkP8 : Expr pqxdhOps Δ' (B 32))
    (env : Env Δ) (env' : Env Δ')
    (hOpks : (stOpks (v st)).eval env = (stOpks (v st')).eval env')
    (hPk : pkP8.eval env' = P.pow8 (pk.eval env)) :
    simulateQ (primElim0 P) ((isGameOpkC S K st pk).eval env) =
      simulateQ (primElim0 P) ((isGameOpkHC S K st' pkP8).eval env') := by
  simp only [isGameOpkC, isGameOpkHC, letV, anyMV, bindV, Comp.eval, pure_bind,
    simulateQ_anyML]
  have hOpks' : (Expr.eval (stOpks (v st)) (Env.cons (pk.eval env) env)) =
      (Expr.eval (stOpks (v st')) (Env.cons (pkP8.eval env') env')) := hOpks
  rw [hOpks']
  refine anyML_congr (fun e => ?_) _
  simp only [simulateQ_bind]
  rw [qPow8_eval_elim, pure_bind, qPow8_eval_elim, pure_bind, qPow8_eval_elim, pure_bind]
  simp only [hPk]
  rfl

theorem honestPeer_refine (st : Var Γ keyIndStateTy) [Ext Γ Δ]
    (st' : Var Γ' keyIndStateTy) [Ext Γ' Δ']
    (ik : Expr pqxdhOps Δ (B 32)) (ikP8 : Expr pqxdhOps Δ' (B 32))
    (env : Env Δ) (env' : Env Δ')
    (hPrin : (stPrin (v st)).eval env = (stPrin (v st')).eval env')
    (hIk : ikP8.eval env' = P.pow8 (ik.eval env)) :
    simulateQ (primElim0 P) ((honestPeerC S K st ik).eval env) =
      simulateQ (primElim0 P) ((honestPeerHC S K st' ikP8).eval env') := by
  simp only [honestPeerC, honestPeerHC, bindV, Comp.eval, simulateQ_bind]
  rw [findHonest_refine P S K st st' ik ikP8 env env' hPrin hIk]
  rfl

theorem resolveSigPk_refine {Γ₁ : List PT} (st : Var Γ keyIndStateTy) [Ext Γ Δ]
    (st' : Var Γ' keyIndStateTy) (ikP8 : Var Γ₁ (B 32)) [Ext Γ' Δ'] [Ext Γ₁ Δ']
    (ik : Expr pqxdhOps Δ (B 32)) (ik' : Expr pqxdhOps Δ' (B 32))
    (env : Env Δ) (env' : Env Δ')
    (hPrin : (stPrin (v st)).eval env = (stPrin (v st')).eval env')
    (hIkEq : ik'.eval env' = ik.eval env)
    (hIk : (v ikP8).eval env' = P.pow8 (ik.eval env)) :
    simulateQ (primElim0 P) ((resolveSigPkC S K st ik).eval env) =
      simulateQ (primElim0 P) ((resolveSigPkHC S K st' ikP8 ik').eval env') := by
  simp only [resolveSigPkC, resolveSigPkHC, letV, bindV, Comp.eval, pure_bind, simulateQ_bind]
  rw [findHonest_refine P S K st st' (v Var.zero) (v ikP8) (Env.cons (ik.eval env) env)
    (Env.cons (ik'.eval env') env') (by exact hPrin) (by exact hIk)]
  simp only [hIkEq]
  rfl

theorem partner_refine {Γ₁ Γ₂ Γ₁' Γ₂' : List PT}
    (s : Var Γ₁ keyIndSessionEntryTy) (r : Var Γ₂ keyIndRespEntryTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (s' : Var Γ₁' keyIndSessionEntryTy) (r' : Var Γ₂' keyIndRespEntryTy)
    [Ext Γ₁' Δ'] [Ext Γ₂' Δ'] (env : Env Δ) (env' : Env Δ')
    (hs : (v s').eval env' = liftSe P ((v s).eval env))
    (hr : (v r').eval env' = (v r).eval env) :
    simulateQ (primElim0 P) ((partnerC s r).eval env) =
      simulateQ (primElim0 P) ((partnerHC s' r').eval env') := by
  simp only [partnerC, partnerHC, bindV, Comp.eval, simulateQ_bind]
  repeat (first | rw [qPow8_eval_elim] | rw [pure_bind])
  refine congrArg pure ?_
  have hs' := congrArg (fun x => x) hs
  simp only [liftSe] at hs'
  simp only [eqB, optBytesEq, eCaseOpt, getDBytes, eLet2,
    eLet, Expr.eval, v_eval_cons', v_zero_eval', hs', hr]
  cases ((v s).eval env).2.2.2.2.1 <;> cases ((v r).eval env).2.2.2.1 <;> rfl

theorem recordResp_refine (p : Expr pqxdhOps Δ (.prod keyIndRespEntryTy keyIndStateTy))
    (p' : Expr pqxdhOps Δ' (.prod keyIndRespEntryTy keyIndStateTy))
    (env : Env Δ) (env' : Env Δ')
    (hp : p'.eval env' = ((p.eval env).1, liftSt P (p.eval env).2)) :
    liftSt P <$> simulateQ (primElim0 P) ((recordRespC S K p).eval env) =
      simulateQ (primElim0 P) ((recordRespHC S K p').eval env') := by
  simp only [recordRespC, recordRespHC, letV, findMV, bindV, caseOptV, Comp.eval, pure_bind,
    simulateQ_bind, simulateQ_findML]
  rw [hp]
  generalize p.eval env = pv
  obtain ⟨rv, sv⟩ := pv
  simp only [Expr.eval, v_eval_cons', v_zero_eval', liftSt]
  rw [← List.map_take, findML_map]
  simp only [map_bind, bind_map_left]
  refine congr (congrArg (· >>= ·) (findML_congr (fun x => ?_) _)) (funext fun o => ?_)
  · exact partner_refine P _ _ _ _ _ _ rfl rfl
  · cases o
    · simp only [Option.map_none, simulateQ_pure, map_pure]
      rfl
    · simp only [Option.map_some, simulateQ_pure, pure_bind, map_pure]
      rfl

theorem checkProv_refine {Γ₁ Γ₂ Γ₁' Γ₂' Γ₃ Γ₄ : List PT}
    (st : Var Γ₁ keyIndStateTy) (bu : Var Γ₂ bundleT) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (st' : Var Γ₁' keyIndStateTy) (bu' : Var Γ₂' bundleT) (ikP8 : Var Γ₃ (B 32))
    (spkP8 : Var Γ₄ (B 32)) (opkP8 : Expr pqxdhOps Δ' (.opt (B 32)))
    [Ext Γ₁' Δ'] [Ext Γ₂' Δ'] [Ext Γ₃ Δ'] [Ext Γ₄ Δ'] (env : Env Δ) (env' : Env Δ')
    (hPrin : (stPrin (v st)).eval env = (stPrin (v st')).eval env')
    (hSpks : (stSpks (v st)).eval env = (stSpks (v st')).eval env')
    (hOpks : (stOpks (v st)).eval env = (stOpks (v st')).eval env')
    (hbu : (v bu').eval env' = (v bu).eval env)
    (hIk : (v ikP8).eval env' = P.pow8 ((v bu).eval env).1)
    (hSpk : (v spkP8).eval env' = P.pow8 ((v bu).eval env).2.2.1)
    (hOpk : opkP8.eval env' = ((v bu).eval env).2.2.2.2.1.map (fun o => P.pow8 o.2)) :
    simulateQ (primElim0 P) ((checkProvC S K st bu).eval env) =
      simulateQ (primElim0 P) ((checkProvHC S K st' bu' ikP8 spkP8 opkP8).eval env') := by
  simp only [checkProvC, checkProvHC, letV, bindV, caseOptV, anyMV, Comp.eval, pure_bind,
    simulateQ_bind]
  rw [findHonest_refine P S K st st' (buIkB (v bu)) (v ikP8) env
    (Env.cons (opkP8.eval env') env') (by exact hPrin) (by exact hIk)]
  refine congrArg (_ >>= ·) (funext fun f => ?_)
  cases f
  · rfl
  · simp only [Expr.eval] at hSpks hOpks
    simp only [v_zero_eval', simulateQ_bind, simulateQ_anyML, Expr.eval, eAny, natEq, eqB,
      v_eval_cons', hbu, hOpk, ← hSpks, ← hOpks]
    refine congr (congrArg (· >>= ·) (anyML_congr (fun e => ?_) _)) (funext fun spkHon => ?_)
    · rw [qPow8_eval_elim, pure_bind, qPow8_eval_elim, pure_bind, qPow8_eval_elim, pure_bind]
      simp only [Expr.eval, v_eval_cons', v_zero_eval', hSpk]
      rfl
    · cases ((v bu).eval env).2.2.2.2.1 with
      | none => rfl
      | some o =>
        simp only [Option.map_some, simulateQ_bind, simulateQ_anyML]
        refine congr (congrArg (· >>= ·) (anyML_congr (fun e => ?_) _)) (funext fun _ => rfl)
        rw [qPow8_eval_elim, pure_bind, qPow8_eval_elim, pure_bind, qPow8_eval_elim, pure_bind]
        rfl

/-- The bundle's three wire-side `pow8` values under `primElim0 P`. -/
theorem bundleP8_elim (bu : Expr pqxdhOps Δ bundleT) (env : Env Δ) :
    simulateQ (primElim0 P) ((bundleP8C bu).eval env) =
      pure (P.pow8 (bu.eval env).1, P.pow8 (bu.eval env).2.2.1,
        (bu.eval env).2.2.2.2.1.map (fun o => P.pow8 o.2)) := by
  simp only [bundleP8C, letV, bindV, caseOptV, Comp.eval, pure_bind, simulateQ_bind]
  rw [qPow8_eval_elim, pure_bind, qPow8_eval_elim, pure_bind]
  simp only [Expr.eval, v_eval_cons', v_zero_eval']
  cases (bu.eval env).2.2.2.2.1 with
  | none => simp only [simulateQ_pure, pure_bind, Option.map_none]
  | some o =>
    simp only [simulateQ_bind]
    rw [qPow8_eval_elim, pure_bind]
    simp only [simulateQ_pure, pure_bind, Option.map_some]
    rfl

theorem koskSenderOkPows_refine {Γ₁ Γ₁' Γ₂ : List PT}
    (st : Var Γ₁ keyIndStateTy) [Ext Γ₁ Δ] (st' : Var Γ₁' keyIndStateTy) (ikP8 : Var Γ₂ (B 32))
    [Ext Γ₁' Δ'] [Ext Γ₂ Δ']
    (pows : Expr pqxdhOps Δ (.list (.prod (B 32) (B 32))))
    (pows' : Expr pqxdhOps Δ' (.list (.prod (B 32) (B 32))))
    (ik : Expr pqxdhOps Δ (B 32)) (env : Env Δ) (env' : Env Δ')
    (hPrin : (stPrin (v st)).eval env = (stPrin (v st')).eval env')
    (hPows : pows'.eval env' = pows.eval env)
    (hIk : (v ikP8).eval env' = P.pow8 (ik.eval env)) :
    simulateQ (primElim0 P) ((koskSenderOkPowsC S K st pows ik).eval env) =
      simulateQ (primElim0 P) ((koskSenderOkPowsHC S K st' pows' ikP8).eval env') := by
  simp only [koskSenderOkPowsC, koskSenderOkPowsHC, letV, bindV, Comp.eval, pure_bind,
    simulateQ_bind]
  refine congr (congrArg (· >>= ·)
    (findHonest_refine P S K st st' _ _ _ _ hPrin hIk)) (funext fun hp => ?_)
  rw [qPow8_eval_elim, pure_bind]
  simp only [orE, isSomeE, isAdvPowsE, eLet, eAny, eqB, Expr.eval, v_eval_cons', v_zero_eval',
    hIk, hPows]
  rfl

theorem koskBundleOkPows_refine {Γ₁ Γ₂ Γ₁' Γ₃ Γ₄ Γ₅ : List PT}
    (st : Var Γ₁ keyIndStateTy) (bu : Var Γ₂ bundleT) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (st' : Var Γ₁' keyIndStateTy) (ikP8 : Var Γ₃ (B 32)) (spkP8 : Var Γ₄ (B 32))
    (opkP8 : Var Γ₅ (.opt (B 32))) [Ext Γ₁' Δ'] [Ext Γ₃ Δ'] [Ext Γ₄ Δ'] [Ext Γ₅ Δ']
    (pows : Expr pqxdhOps Δ (.list (.prod (B 32) (B 32))))
    (pows' : Expr pqxdhOps Δ' (.list (.prod (B 32) (B 32))))
    (env : Env Δ) (env' : Env Δ')
    (hPrin : (stPrin (v st)).eval env = (stPrin (v st')).eval env')
    (hSpks : (stSpks (v st)).eval env = (stSpks (v st')).eval env')
    (hOpks : (stOpks (v st)).eval env = (stOpks (v st')).eval env')
    (hPows : pows'.eval env' = pows.eval env)
    (hIk : (v ikP8).eval env' = P.pow8 ((v bu).eval env).1)
    (hSpk : (v spkP8).eval env' = P.pow8 ((v bu).eval env).2.2.1)
    (hOpk : (v opkP8).eval env' = ((v bu).eval env).2.2.2.2.1.map (fun o => P.pow8 o.2)) :
    simulateQ (primElim0 P) ((koskBundleOkPowsC S K st pows bu).eval env) =
      simulateQ (primElim0 P)
        ((koskBundleOkPowsHC S K st' pows' ikP8 spkP8 opkP8).eval env') := by
  simp only [koskBundleOkPowsC, koskBundleOkPowsHC, letV, bindV, caseOptV, Comp.eval, pure_bind,
    simulateQ_bind]
  refine congr (congrArg (· >>= ·)
    (findHonest_refine P S K st st' _ _ _ _ (by exact hPrin) (by exact hIk))) (funext fun hp => ?_)
  rw [qPow8_eval_elim, pure_bind]
  refine congr (congrArg (· >>= ·)
    (isGameSpk_refine P S K st st' _ _ _ _ (by exact hSpks) (by exact hSpk)))
    (funext fun gSpk => ?_)
  rw [qPow8_eval_elim, pure_bind]
  have hOpk' := hOpk
  simp only [Expr.eval, v_eval_cons', v_zero_eval'] at hIk hSpk hOpk' hPows ⊢
  rw [hOpk']
  cases ((v bu).eval env).2.2.2.2.1 with
  | none =>
    simp only [Option.map_none, simulateQ_pure, pure_bind, orE, isSomeE, isAdvPowsE, eLet, eAny,
      eqB, Expr.eval, v_eval_cons', v_zero_eval', hIk, hSpk, hPows]
    rfl
  | some o =>
    simp only [Option.map_some, simulateQ_bind]
    refine congr (congrArg (· >>= ·) ?inner) (funext fun opkOk => ?outer)
    case inner =>
      refine congr (congrArg (· >>= ·)
        (isGameOpk_refine P S K st st' _ _ _ _ (by exact hOpks) ?hpk)) (funext fun gOpk => ?_)
      case hpk => rfl
      rw [qPow8_eval_elim, pure_bind]
      simp only [orE, isAdvPowsE, eLet, eAny, eqB, Expr.eval, v_eval_cons', v_zero_eval', hPows]
      rfl
    case outer =>
      simp only [simulateQ_pure, orE, isSomeE, isAdvPowsE, eLet, eAny,
        eqB, Expr.eval, v_eval_cons', v_zero_eval', hIk, hSpk, hPows]
      rfl

theorem lookupSpkSk_refine {Γ₁ Γ₁' : List PT}
    (st : Var Γ₁ keyIndStateTy) [Ext Γ₁ Δ] (st' : Var Γ₁' keyIndStateTy) [Ext Γ₁' Δ']
    (pows : Expr pqxdhOps Δ (.list (.prod (B 32) (B 32))))
    (pows' : Expr pqxdhOps Δ' (.list (.prod (B 32) (B 32))))
    (spk : Expr pqxdhOps Δ (B 32)) (spkP8 : Expr pqxdhOps Δ' (B 32))
    (env : Env Δ) (env' : Env Δ')
    (hSpks : (stSpks (v st)).eval env = (stSpks (v st')).eval env')
    (hPows : pows'.eval env' = pows.eval env)
    (hSpk : spkP8.eval env' = P.pow8 (spk.eval env)) :
    simulateQ (primElim0 P) ((lookupSpkSkC S K st pows spk).eval env) =
      simulateQ (primElim0 P) ((lookupSpkSkHC S K st' pows' spkP8).eval env') := by
  simp only [lookupSpkSkC, lookupSpkSkHC, letV, bindV, findMV, Comp.eval, pure_bind,
    simulateQ_bind, simulateQ_findML]
  rw [qPow8_eval_elim, pure_bind]
  simp only [Expr.eval] at hSpks
  simp only [Expr.eval, v_eval_cons', v_zero_eval', hSpk, hPows, ← hSpks]
  refine congr (congrArg (· >>= ·) (findML_congr (fun x => ?_) _)) (funext fun o => ?_)
  · rw [qPow8_eval_elim, pure_bind, qPow8_eval_elim, pure_bind]
    rfl
  · rfl

end Helpers

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndHoistRefine
