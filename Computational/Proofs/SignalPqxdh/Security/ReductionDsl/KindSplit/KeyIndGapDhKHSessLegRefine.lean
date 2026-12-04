/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHAcceptRefine -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhEvalEq

/-!
# Refinement of the Hoisted Gap-DH One-Key Session Legs (E8 lane A1)

Under `primElimL sigAndDdhSpec P`, the hoisted session legs `gdhKind*SessLegH` of
`KeyInd1KeyKindProgsH` run on a `liftAS P`-lifted state equal the `KeyInd1KeyKindProgs` legs
followed by `liftAR P` on the output. The legs differ only in the wrapped Gap-DH body, whose
refinement is `initiateGdhActive_refine` / `acceptOpkGdh2_refine` / `acceptNoOpkGdh_refine`;
`liftGdhToSign` commutes with pure primitive elimination.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHSessLegRefine

open OracleSpec OracleComp
open _root_.SignalPqxdh (Primitives CryptoWellFormedPrimitivesδ PrimBaseSpec gapDhOracleSpec
  sigAndDdhSpec Setup)
open _root_.ReductionDsl (Ty Var Expr Comp Env)
open _root_.SignalPqxdh.Security.FgGapDh (GdhSimSpec)
open _root_.SignalPqxdh.Security.FgGapDh1Key (liftGdhToSign GdhSignSimSpec)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp_eval
  liftGdhToSign_bind liftGdhToSign_pure liftGdhToSign_map liftGdhToSign_query_inl
  liftGdhToSign_query_inr)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (PT initQTy accQTy keyIndRespTy letV bindV
  simTy paramsTy keyIndStateTy v smBase)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (gdh1KeyStateTy)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (gdh1KeyActiveStateTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (
  KeyIndKFuels fgSessCtrTy)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (
  gdhKindInitiateSessLeg gdhKindAcceptOpkSessLeg gdhKindAcceptNoOpkSessLeg)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (
  gdhKindInitiateSessLegH gdhKindAcceptOpkSessLegH gdhKindAcceptNoOpkSessLegH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (primElimL)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHRefine (liftSm)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndHoistRefine (liftSt
  v_eval_cons' v_zero_eval')
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHLegRefine (
  CoinDropRel coinImplX BaseKeysInv initiateGdh2_refine initiateGdhActive_refine
  ref_letG ref_letG_eq ref_bind ref_ret)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHAcceptRefine (
  acceptOpkGdh2_refine acceptNoOpkGdh_refine)

variable (P : Primitives)

/-! ## `liftGdhToSign` commutes with pure primitive elimination -/

theorem simulateQ_primElimL_liftGdhToSign {α : Type} (mx : OracleComp GdhSimSpec α) :
    simulateQ (primElimL sigAndDdhSpec P) (liftGdhToSign mx) =
      liftGdhToSign (simulateQ (primElimL gapDhOracleSpec P) mx) := by
  induction mx using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    rcases q with (n | pq) | dq
    · change simulateQ (primElimL sigAndDdhSpec P)
          (liftM (OracleSpec.query (spec := GdhSignSimSpec) (Sum.inl (Sum.inl n))) >>=
            fun u => liftGdhToSign (k u)) =
        liftGdhToSign (simulateQ (primElimL gapDhOracleSpec P)
          (liftM (OracleSpec.query (spec := GdhSimSpec) (Sum.inl (Sum.inl n))) >>= k))
      rw [simulateQ_bind, simulateQ_bind, liftGdhToSign_bind]
      have hq : simulateQ (primElimL sigAndDdhSpec P)
          (liftM (OracleSpec.query (spec := GdhSignSimSpec) (Sum.inl (Sum.inl n)))) =
          liftGdhToSign (simulateQ (primElimL gapDhOracleSpec P)
            (liftM (OracleSpec.query (spec := GdhSimSpec) (Sum.inl (Sum.inl n))))) := by
        simp [primElimL]
        exact (liftGdhToSign_query_inl _).symm
      rw [hq]
      congr 1; funext u; exact ih u
    · change simulateQ (primElimL sigAndDdhSpec P)
          (liftM (OracleSpec.query (spec := GdhSignSimSpec) (Sum.inl (Sum.inr pq))) >>=
            fun u => liftGdhToSign (k u)) =
        liftGdhToSign (simulateQ (primElimL gapDhOracleSpec P)
          (liftM (OracleSpec.query (spec := GdhSimSpec) (Sum.inl (Sum.inr pq))) >>= k))
      rw [simulateQ_bind, simulateQ_bind, liftGdhToSign_bind]
      have hq : simulateQ (primElimL sigAndDdhSpec P)
          (liftM (OracleSpec.query (spec := GdhSignSimSpec) (Sum.inl (Sum.inr pq)))) =
          liftGdhToSign (simulateQ (primElimL gapDhOracleSpec P)
            (liftM (OracleSpec.query (spec := GdhSimSpec) (Sum.inl (Sum.inr pq))))) := by
        simp [primElimL]
      rw [hq]
      congr 1; funext u; exact ih u
    · change simulateQ (primElimL sigAndDdhSpec P)
          (liftM (OracleSpec.query (spec := GdhSignSimSpec) (Sum.inr (Sum.inr dq))) >>=
            fun u => liftGdhToSign (k u)) =
        liftGdhToSign (simulateQ (primElimL gapDhOracleSpec P)
          (liftM (OracleSpec.query (spec := GdhSimSpec) (Sum.inr dq)) >>= k))
      rw [simulateQ_bind, simulateQ_bind, liftGdhToSign_bind]
      have hq : simulateQ (primElimL sigAndDdhSpec P)
          (liftM (OracleSpec.query (spec := GdhSignSimSpec) (Sum.inr (Sum.inr dq)))) =
          liftGdhToSign (simulateQ (primElimL gapDhOracleSpec P)
            (liftM (OracleSpec.query (spec := GdhSimSpec) (Sum.inr dq)))) := by
        simp [primElimL]
        exact (liftGdhToSign_query_inr _).symm
      rw [hq]
      congr 1; funext u; exact ih u


/-! ## Session legs -/

/-- The active-state lift: `liftSm` on the simulator state. -/
@[expose] def liftAS (s : gdh1KeyActiveStateTy.denote) : gdh1KeyActiveStateTy.denote :=
  (((s.1.1.1, liftSm P s.1.1.2), s.1.2), s.2)

/-- The session-leg output type. -/
abbrev sessOutTy : PT := .prod keyIndRespTy (.prod gdh1KeyActiveStateTy fgSessCtrTy)

/-- The session-leg output lift. -/
@[expose] def liftAR (r : sessOutTy.denote) : sessOutTy.denote :=
  (r.1, (liftAS P r.2.1, r.2.2))

theorem liftGdhToSign_coinImpl {β : Type} (u : ProbComp β) :
    liftGdhToSign (simulateQ (coinImplX gapDhOracleSpec) u) =
      simulateQ (coinImplX sigAndDdhSpec) u := by
  induction u using OracleComp.inductionOn with
  | pure b => rfl
  | query_bind n k ih =>
    simp only [simulateQ_bind, simulateQ_query, coinImplX, OracleQuery.input_query,
      OracleQuery.cont_query, id_map]
    change liftGdhToSign
        (liftM (OracleSpec.query (spec := GdhSimSpec) (Sum.inl (Sum.inl n))) >>=
          fun x => simulateQ (coinImplX gapDhOracleSpec) (k x)) = _
    rw [liftGdhToSign_bind, liftGdhToSign_query_inl]
    exact congrArg _ (funext ih)

theorem liftGdhToSign_support_mem {α : Type} {m : OracleComp GdhSimSpec α} {x : α}
    (hx : x ∈ support (liftGdhToSign m)) : x ∈ support m := by
  induction m using OracleComp.inductionOn with
  | pure a =>
    rw [liftGdhToSign_pure, support_pure] at hx
    simpa [support_pure] using hx
  | query_bind q k ih =>
    rcases q with (n | pq) | dq
    · change x ∈ support
          (liftM (OracleSpec.query (spec := GdhSignSimSpec) (Sum.inl (Sum.inl n))) >>=
            fun u => liftGdhToSign (k u)) at hx
      rw [mem_support_bind_iff] at hx ⊢
      obtain ⟨u, _, hx'⟩ := hx
      exact ⟨u, by simp, ih u hx'⟩
    · change x ∈ support
          (liftM (OracleSpec.query (spec := GdhSignSimSpec) (Sum.inl (Sum.inr pq))) >>=
            fun u => liftGdhToSign (k u)) at hx
      rw [mem_support_bind_iff] at hx ⊢
      obtain ⟨u, _, hx'⟩ := hx
      exact ⟨u, by simp, ih u hx'⟩
    · change x ∈ support
          (liftM (OracleSpec.query (spec := GdhSignSimSpec) (Sum.inr (Sum.inr dq))) >>=
            fun u => liftGdhToSign (k u)) at hx
      rw [mem_support_bind_iff] at hx ⊢
      obtain ⟨u, _, hx'⟩ := hx
      exact ⟨u, by simp, ih u hx'⟩

theorem liftGdhToSign_coinDropRel {α : Type} {m₁ m₂ : OracleComp GdhSimSpec α}
    (h : CoinDropRel m₁ m₂) : CoinDropRel (liftGdhToSign m₁) (liftGdhToSign m₂) := by
  induction h with
  | refl m => exact .refl (liftGdhToSign m)
  | dropUnif u m₁ m₂ _ ih =>
    rw [liftGdhToSign_bind, liftGdhToSign_coinImpl]
    exact .dropUnif u (liftGdhToSign m₁) (liftGdhToSign m₂) ih
  | bind c k₁ k₂ _ ih =>
    rw [liftGdhToSign_bind, liftGdhToSign_bind]
    exact .bind (liftGdhToSign c) (fun x => liftGdhToSign (k₁ x)) (fun x => liftGdhToSign (k₂ x))
      fun x hx => ih x (liftGdhToSign_support_mem hx)
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

theorem gdhKindInitiateSessLeg_ref (hP : CryptoWellFormedPrimitivesδ P)
    (S : Setup) (f : KeyIndKFuels) (hasOpk : Bool)
    (st : gdh1KeyActiveStateTy.denote) (fg : fgSessCtrTy.denote) (x : initQTy.denote)
    (hInv : BaseKeysInv P st.1.1.2.1 st.1.1.2.2.2.2.2) :
    CoinDropRel
      (simulateQ (primElimL sigAndDdhSpec P)
        ((gdhKindInitiateSessLegH S f hasOpk).eval (.cons (liftAS P st, fg) (.cons x .nil))))
      (liftAR P <$> simulateQ (primElimL sigAndDdhSpec P)
        ((gdhKindInitiateSessLeg S f hasOpk).eval (.cons (st, fg) (.cons x .nil)))) := by
  simp only [gdhKindInitiateSessLeg, gdhKindInitiateSessLegH, letV, bindV, Comp.eval, pure_bind,
    simulateQ_bind, map_bind, simulateQ_pure, map_pure]
  rw [liftGdhComp_eval, liftGdhComp_eval, simulateQ_primElimL_liftGdhToSign,
    simulateQ_primElimL_liftGdhToSign]
  let fOut : ((.prod keyIndRespTy (.prod (.prod simTy fgSessCtrTy) .nat) : PT)).denote →
      sessOutTy.denote :=
    fun r => (r.1, ((((st.1.1.1, r.2.1.1), st.1.2), (st.2.1, r.2.2)), r.2.1.2))
  let Δ0 : List PT := [.nat, keyIndStateTy, simTy, paramsTy, gdh1KeyStateTy, fgSessCtrTy,
    gdh1KeyActiveStateTy, .prod gdh1KeyActiveStateTy fgSessCtrTy, initQTy]
  let env0 : Env Δ0 :=
    .cons st.2.2 (.cons st.1.1.2.1 (.cons st.1.1.2 (.cons st.1.1.1
      (.cons st.1 (.cons fg (.cons st (.cons (st, fg) (.cons x .nil))))))))
  let env0' : Env Δ0 :=
    .cons st.2.2 (.cons (liftSt P st.1.1.2.1) (.cons (liftSm P st.1.1.2) (.cons st.1.1.1
      (.cons (liftAS P st).1 (.cons fg (.cons (liftAS P st) (.cons (liftAS P st, fg) (.cons x .nil))))))))
  have hInner := liftGdhToSign_coinDropRel
    (initiateGdhActive_refine P S f hP
      (Γ₁ := [paramsTy, gdh1KeyStateTy, fgSessCtrTy, gdh1KeyActiveStateTy, .prod gdh1KeyActiveStateTy fgSessCtrTy, initQTy])
      (Γ₂ := [simTy, paramsTy, gdh1KeyStateTy, fgSessCtrTy, gdh1KeyActiveStateTy, .prod gdh1KeyActiveStateTy fgSessCtrTy, initQTy])
      (Γ₃ := [keyIndStateTy, simTy, paramsTy, gdh1KeyStateTy, fgSessCtrTy, gdh1KeyActiveStateTy, .prod gdh1KeyActiveStateTy fgSessCtrTy, initQTy])
      (Γ₄ := [.prod gdh1KeyActiveStateTy fgSessCtrTy, initQTy])
      (Γ₅ := Δ0)
      (Γ₆ := [fgSessCtrTy, gdh1KeyActiveStateTy, .prod gdh1KeyActiveStateTy fgSessCtrTy, initQTy])
      .zero .zero .zero .zero .zero hasOpk (.succ .zero)
      env0 env0' rfl rfl rfl rfl rfl rfl hInv)
  rw [liftGdhToSign_map] at hInner
  simpa only [fOut, env0, env0', smBase, v_eval_cons', v_zero_eval', map_eq_bind_pure_comp,
    bind_assoc, pure_bind, Function.comp_def, liftAR, liftAS, liftSm, Expr.eval, Env.get] using
    hInner.map fOut

theorem gdhKindAcceptOpkSessLeg_ref (S : Setup) (f : KeyIndKFuels)
    (st : gdh1KeyActiveStateTy.denote) (fg : fgSessCtrTy.denote) (x : accQTy.denote) :
    liftAR P <$> simulateQ (primElimL sigAndDdhSpec P)
        ((gdhKindAcceptOpkSessLeg S f).eval (.cons (st, fg) (.cons x .nil))) =
      simulateQ (primElimL sigAndDdhSpec P)
        ((gdhKindAcceptOpkSessLegH S f).eval (.cons (liftAS P st, fg) (.cons x .nil))) := by
  simp only [gdhKindAcceptOpkSessLeg, gdhKindAcceptOpkSessLegH, letV, bindV]
  refine ref_letG _ _ (liftAS P) _ _ _ _ _ _ rfl fun _ => ?_
  refine ref_letG_eq _ _ _ _ _ _ _ _ rfl fun _ => ?_
  refine ref_letG _ _ (fun s : gdh1KeyStateTy.denote => ((s.1.1, liftSm P s.1.2), s.2)) _ _ _ _ _ _ rfl fun _ => ?_
  refine ref_letG_eq _ _ _ _ _ _ _ _ rfl fun _ => ?_
  refine ref_letG_eq _ _ _ _ _ _ _ _ rfl fun _ => ?_
  refine ref_letG _ _ (liftSm P) _ _ _ _ _ _ rfl fun _ => ?_
  refine ref_letG _ _ (liftSt P) _ _ _ _ _ _ rfl fun _ => ?_
  refine ref_bind _ _ (fun r : ((.prod keyIndRespTy (.prod simTy fgSessCtrTy) : PT)).denote =>
    (r.1, (liftSm P r.2.1, r.2.2))) _ _ _ _ _ _ ?_
    fun _ => ref_ret _ _ _ _ _ _ rfl
  rw [liftGdhComp_eval, liftGdhComp_eval, simulateQ_primElimL_liftGdhToSign,
    simulateQ_primElimL_liftGdhToSign, ← liftGdhToSign_map]
  exact congrArg liftGdhToSign
    (acceptOpkGdh2_refine P S f _ _ _ _ _ _ _ rfl rfl rfl rfl rfl)

theorem gdhKindAcceptNoOpkSessLeg_ref (S : Setup) (f : KeyIndKFuels)
    (st : gdh1KeyActiveStateTy.denote) (fg : fgSessCtrTy.denote) (x : accQTy.denote) :
    liftAR P <$> simulateQ (primElimL sigAndDdhSpec P)
        ((gdhKindAcceptNoOpkSessLeg S f).eval (.cons (st, fg) (.cons x .nil))) =
      simulateQ (primElimL sigAndDdhSpec P)
        ((gdhKindAcceptNoOpkSessLegH S f).eval (.cons (liftAS P st, fg) (.cons x .nil))) := by
  simp only [gdhKindAcceptNoOpkSessLeg, gdhKindAcceptNoOpkSessLegH, letV, bindV]
  refine ref_letG _ _ (liftAS P) _ _ _ _ _ _ rfl fun _ => ?_
  refine ref_letG_eq _ _ _ _ _ _ _ _ rfl fun _ => ?_
  refine ref_letG _ _ (fun s : gdh1KeyStateTy.denote => ((s.1.1, liftSm P s.1.2), s.2)) _ _ _ _ _ _ rfl fun _ => ?_
  refine ref_letG_eq _ _ _ _ _ _ _ _ rfl fun _ => ?_
  refine ref_letG _ _ (liftSm P) _ _ _ _ _ _ rfl fun _ => ?_
  refine ref_letG _ _ (liftSt P) _ _ _ _ _ _ rfl fun _ => ?_
  refine ref_bind _ _ (fun r : ((.prod keyIndRespTy (.prod simTy fgSessCtrTy) : PT)).denote =>
    (r.1, (liftSm P r.2.1, r.2.2))) _ _ _ _ _ _ ?_
    fun _ => ref_ret _ _ _ _ _ _ rfl
  rw [liftGdhComp_eval, liftGdhComp_eval, simulateQ_primElimL_liftGdhToSign,
    simulateQ_primElimL_liftGdhToSign, ← liftGdhToSign_map]
  exact congrArg liftGdhToSign
    (acceptNoOpkGdh_refine P S f _ _ _ _ _ _ rfl rfl rfl rfl)

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHSessLegRefine
