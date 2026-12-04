/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndHoistRefine -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhStep -- proof-setup: allow-public-import

/-!
# Refinement of the Hoisted `KeyInd` Gap-DH Helpers (E8 lane A1)

Under pure primitive elimination on `PrimBaseSpec + gapDhOracleSpec` (`primElimL`), the hoisted
`pqGapDhIface` helpers of `KeyIndHoist` agree with their `KeyIndGapDh` originals when the state is
related by `liftSt P` and the supplied `pow8` values are `P.pow8` of the original wire keys.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHRefine

open OracleSpec OracleComp
open _root_.SignalPqxdh (Primitives PrimBaseSpec gapDhOracleSpec)
open _root_.ReductionDsl (Ty Var Expr Comp Env)
open _root_.SignalPqxdh.LegacyCosted (pqxdhOps pqPrimIface pqGapDhIface B)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  Ext PT v bindV letV caseOptV findMV keyIndStateTy keyIndSessionEntryTy keyIndRespEntryTy
  simTy gPrim sDrKey96 partnerC partnerHC chooseInitRandC chooseInitRandHC chooseRespRandC
  chooseRespRandHC stResps stSess stPrin initDh1CandC initDh1CandHC lookupFromPowsE qX25519
  finishAcceptGdhC finishAcceptGdhHC eCaseOpt eFind eqB litB)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (
  primElim0 primElimL primVal)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndHoistRefine (
  liftSe liftSt v_eval_cons' v_zero_eval' partner_refine simulateQ_findML findML_congr findML_map
  qPow8_eval_elim findHonest_refine)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh (gPrim_eval embedPrim_bind'
  embedPrim_pure')

/-! ## Primitive elimination through `embedPrim` -/

theorem embedPrim_query {ι : Type} {X : OracleSpec.{0, 0} ι} (q : (ℕ ⊕ _root_.SignalPqxdh.PrimQuery)) :
    _root_.SignalPqxdh.Security.embedPrim (spec := X)
        (liftM (OracleSpec.query (spec := PrimBaseSpec) q)) =
      liftM (OracleSpec.query (spec := PrimBaseSpec + X) (Sum.inl q)) := by
  change (liftM (OracleSpec.query (spec := PrimBaseSpec + X) (Sum.inl q)) >>= fun u =>
    _root_.SignalPqxdh.Security.embedPrim (spec := X) (pure u)) = _
  simp only [embedPrim_pure', bind_pure]

/-- `primElimL X P` on an embedded `PrimBaseSpec` computation is `primElim0 P` underneath. -/
theorem simulateQ_primElimL_embedPrim {ι : Type} {X : OracleSpec.{0, 0} ι} (P : Primitives)
    {α : Type} (m : OracleComp PrimBaseSpec α) :
    simulateQ (primElimL X P) (_root_.SignalPqxdh.Security.embedPrim (spec := X) m) =
      _root_.SignalPqxdh.Security.embedPrim (spec := X) (simulateQ (primElim0 P) m) := by
  induction m using OracleComp.inductionOn with
  | pure a => simp only [embedPrim_pure', simulateQ_pure]
  | query_bind q r ih =>
    rw [embedPrim_bind', embedPrim_query, simulateQ_bind, simulateQ_bind, embedPrim_bind']
    simp only [ih]
    rcases q with n | q
    · simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
        primElimL, primElim0]
      rfl
    · simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
        primElimL, primElim0, embedPrim_pure', pure_bind]

/-- `gPrim` legs refine whenever the underlying `pqPrimIface` computations refine. -/
theorem gPrim_refine (P : Primitives) {Γ Γ' : List PT} {τ : PT}
    (c : Comp pqxdhOps pqPrimIface Γ τ) (c' : Comp pqxdhOps pqPrimIface Γ' τ)
    (env : Env Γ) (env' : Env Γ')
    (h : simulateQ (primElim0 P) (c.eval env) = simulateQ (primElim0 P) (c'.eval env')) :
    simulateQ (primElimL gapDhOracleSpec P) ((gPrim c).eval env) =
      simulateQ (primElimL gapDhOracleSpec P) ((gPrim c').eval env') := by
  rw [gPrim_eval, gPrim_eval, simulateQ_primElimL_embedPrim, simulateQ_primElimL_embedPrim, h]

/-- Mapped form of `gPrim_refine`. -/
theorem gPrim_refine_map (P : Primitives) {Γ Γ' : List PT} {τ : PT}
    (c : Comp pqxdhOps pqPrimIface Γ τ) (c' : Comp pqxdhOps pqPrimIface Γ' τ)
    (env : Env Γ) (env' : Env Γ') (f : τ.denote → τ.denote)
    (h : f <$> simulateQ (primElim0 P) (c.eval env) = simulateQ (primElim0 P) (c'.eval env')) :
    f <$> simulateQ (primElimL gapDhOracleSpec P) ((gPrim c).eval env) =
      simulateQ (primElimL gapDhOracleSpec P) ((gPrim c').eval env') := by
  rw [gPrim_eval, gPrim_eval, simulateQ_primElimL_embedPrim, simulateQ_primElimL_embedPrim, ← h,
    map_eq_bind_pure_comp, map_eq_bind_pure_comp, embedPrim_bind']
  rfl

/-! ## Value lifts for the Gap-DH simulator state -/

/-- `liftSt` on the base of a `simTy` value. -/
@[expose] def liftSm (P : Primitives) (s : simTy.denote) : simTy.denote := (liftSt P s.1, s.2)

section Helpers

variable (P : Primitives) (S : _root_.SignalPqxdh.Setup) (K : Nat) {Γ Δ Δ' : List PT}

theorem stResps_lift (e : Expr pqxdhOps Δ keyIndStateTy) (e' : Expr pqxdhOps Δ' keyIndStateTy)
    (env : Env Δ) (env' : Env Δ') (h : e'.eval env' = liftSt P (e.eval env)) :
    (stResps e).eval env = (stResps e').eval env' := by
  simp only [Expr.eval, h, liftSt]

theorem stSess_lift (e : Expr pqxdhOps Δ keyIndStateTy) (e' : Expr pqxdhOps Δ' keyIndStateTy)
    (env : Env Δ) (env' : Env Δ') (h : e'.eval env' = liftSt P (e.eval env)) :
    (stSess e').eval env' = ((stSess e).eval env).map (liftSe P) := by
  simp only [Expr.eval, h, liftSt]

theorem chooseInitRand_refine {Γ' : List PT} (st : Var Γ keyIndStateTy) [Ext Γ Δ]
    (s : Var Δ keyIndSessionEntryTy) (st' : Var Γ' keyIndStateTy) [Ext Γ' Δ']
    (s' : Var Δ' keyIndSessionEntryTy) (env : Env Δ) (env' : Env Δ')
    (hst : (v st').eval env' = liftSt P ((v st).eval env))
    (hs : (v s').eval env' = liftSe P ((v s).eval env)) :
    simulateQ (primElimL gapDhOracleSpec P) ((chooseInitRandC S K st s).eval env) =
      simulateQ (primElimL gapDhOracleSpec P) ((chooseInitRandHC S K st' s').eval env') := by
  simp only [chooseInitRandC, chooseInitRandHC, bindV, caseOptV, Comp.eval, simulateQ_bind]
  refine congr (congrArg (· >>= ·) (gPrim_refine P _ _ _ _ ?_)) (funext fun o => ?_)
  · simp only [findMV, Comp.eval, simulateQ_findML]
    rw [← stResps_lift P _ _ env env' hst]
    exact findML_congr (fun r => partner_refine P s Var.zero s' Var.zero (Env.cons r env)
      (Env.cons r env') (by exact hs) rfl) _
  · cases o <;> rfl

theorem chooseRespRand_refine {Γ' : List PT} (st : Var Γ keyIndStateTy) [Ext Γ Δ]
    (r : Var Δ keyIndRespEntryTy) (st' : Var Γ' keyIndStateTy) [Ext Γ' Δ']
    (r' : Var Δ' keyIndRespEntryTy) (env : Env Δ) (env' : Env Δ')
    (hst : (v st').eval env' = liftSt P ((v st).eval env))
    (hr : (v r').eval env' = (v r).eval env) :
    simulateQ (primElimL gapDhOracleSpec P) ((chooseRespRandC S K st r).eval env) =
      simulateQ (primElimL gapDhOracleSpec P) ((chooseRespRandHC S K st' r').eval env') := by
  have hF : Option.map (liftSe P) <$> simulateQ (primElimL gapDhOracleSpec P)
        ((gPrim (findMV (min K S.N_dh) (stSess (v st)) fun s => partnerC s r)).eval env) =
      simulateQ (primElimL gapDhOracleSpec P)
        ((gPrim (findMV (min K S.N_dh) (stSess (v st')) fun s => partnerHC s r')).eval env') := by
    refine gPrim_refine_map (τ := .opt keyIndSessionEntryTy) P _ _ env env'
      (Option.map (liftSe P)) ?_
    simp only [findMV, Comp.eval, simulateQ_findML]
    rw [stSess_lift P _ _ env env' hst, ← List.map_take, findML_map]
    refine congrArg _ (findML_congr (fun s => ?_) _)
    exact partner_refine P Var.zero r Var.zero r' (Env.cons s env) (Env.cons (liftSe P s) env') rfl
      (by exact hr)
  simp only [chooseRespRandC, chooseRespRandHC, bindV, caseOptV, Comp.eval, simulateQ_bind]
  rw [← hF, bind_map_left]
  refine congrArg _ (funext fun o => ?_)
  cases o <;> rfl

theorem stPrin_lift (e : Expr pqxdhOps Δ keyIndStateTy) (e' : Expr pqxdhOps Δ' keyIndStateTy)
    (env : Env Δ) (env' : Env Δ') (h : e'.eval env' = liftSt P (e.eval env)) :
    (stPrin e).eval env = (stPrin e').eval env' := by
  simp only [Expr.eval, h, liftSt]

theorem qX25519_eval_eq (e : Expr pqxdhOps Δ (.prod (B 32) (B 32))) (env : Env Δ) :
    (qX25519 e).eval env =
      (qX25519 (Γ := [.prod (B 32) (B 32)])
        (v (Γ := [.prod (B 32) (B 32)]) (Δ := [.prod (B 32) (B 32)]) Var.zero)).eval (Env.cons (e.eval env) Env.nil) :=
  rfl

theorem qX25519_eval_congr (e : Expr pqxdhOps Δ (.prod (B 32) (B 32)))
    (e' : Expr pqxdhOps Δ' (.prod (B 32) (B 32))) (env : Env Δ) (env' : Env Δ')
    (h : e.eval env = e'.eval env') : (qX25519 e).eval env = (qX25519 e').eval env' := by
  rw [qX25519_eval_eq e env, qX25519_eval_eq e' env', h]

/-- `initDh1CandHC` reads the hoisted `pow8 spk` from the lifted session entry. -/
theorem initDh1Cand_refine {Γ₁ Γ₂ Γ₁' Γ₂' : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₁' Δ'] [Ext Γ₂' Δ']
    (spkPows : Var Γ₁ (.list (.prod (B 32) (B 32))))
    (advPows : Var Γ₂ (.list (.prod (B 32) (B 32)))) (s : Var Δ keyIndSessionEntryTy)
    (spkPows' : Var Γ₁' (.list (.prod (B 32) (B 32))))
    (advPows' : Var Γ₂' (.list (.prod (B 32) (B 32)))) (s' : Var Δ' keyIndSessionEntryTy)
    (env : Env Δ) (env' : Env Δ')
    (hsp : (v spkPows').eval env' = (v spkPows).eval env)
    (hap : (v advPows').eval env' = (v advPows).eval env)
    (hs : (v s').eval env' = liftSe P ((v s).eval env)) :
    simulateQ (primElimL gapDhOracleSpec P) ((initDh1CandC S K spkPows advPows s).eval env) =
      simulateQ (primElimL gapDhOracleSpec P)
        ((initDh1CandHC S K spkPows' advPows' s').eval env') := by
  simp only [initDh1CandC, initDh1CandHC, letV, bindV, Comp.eval, simulateQ_bind, pure_bind]
  rw [gPrim_eval, simulateQ_primElimL_embedPrim, qPow8_eval_elim, embedPrim_pure', pure_bind]
  refine gPrim_refine P _ _ _ _ (congrArg _ (qX25519_eval_congr _ _ _ _ ?_))
  simp only [lookupFromPowsE, eCaseOpt, eFind, eqB, litB, Expr.eval, v_eval_cons', v_zero_eval',
    hsp, hap, hs, liftSe]

end Helpers

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHRefine
