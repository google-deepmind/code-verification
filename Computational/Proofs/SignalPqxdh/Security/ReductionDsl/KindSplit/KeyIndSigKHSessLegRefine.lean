/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHAcceptRefine -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeySigEval

/-!
# Refinement of the Hoisted Sig One-Key Session Legs (E8 lane A1)

Under `primElimL sigAndDdhSpec P`, the hoisted session legs `sigKind*SessLegH` of
`KeyInd1KeyKindProgsH` run on a `liftSA P`-lifted state equal the `KeyInd1KeyKindProgs` legs
followed by `liftSR P` on the output. `liftSA` applies `liftSm` to the Gap-DH simulator inside
the sig state. The legs differ in the wrapped Gap-DH body (`initiateGdh2_refine` /
`acceptOpkGdh2_refine` / `acceptNoOpkGdh_refine`) and, for the initiator, in the forgery
extraction `extract1KeyActiveHC`, whose bundle `pow8` is hoisted out of `honestPeerC`
(`honestPeer_refine`). `embedGdhSigDdh` commutes with pure primitive elimination.
-/

public section

set_option autoImplicit false

open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (optNatMatchesE)
open ReductionDsl (Comp Env Expr Var)
open SignalPqxdh (Primitives Setup gapDhOracleSpec sigAndDdhSpec)
open SignalPqxdh.LegacyCosted (B pqPrimIface pqxdhOps)
open SignalPqxdh.Security.FgGapDh (GdhSimSpec)
open SignalPqxdh.Security.ReductionDsl.KeyInd (Ext PT accQTy bindV buPqspkB buPqspkSig buSpkB buSpkSig eAny eCaseOpt eLet eLet2 embedGdhSigDdh_bind embedGdhSigDdh_map eqB_eval initQTy keyIndRespTy letV liftGdhToSigDdh_eval natEq preKeyBundleTy qPow8 s1Base s1Prim_eval sbPqspkPk sbSpkPk sig1KeyStTy simTy smBase v)
open SignalPqxdh.Security.Sig1Key (SigDdhSimSpec embedGdhSigDdh)

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndSigKHSessLegRefine

open OracleSpec OracleComp
open _root_.SignalPqxdh (Primitives CryptoWellFormedPrimitivesδ PrimBaseSpec gapDhOracleSpec
  sigAndDdhSpec Setup)
open _root_.ReductionDsl (Ty Var Expr Comp Env)
open _root_.SignalPqxdh.LegacyCosted (B pqxdhOps pqPrimIface)
open _root_.SignalPqxdh.Security.FgGapDh (GdhSimSpec)
open _root_.SignalPqxdh.Security.Sig1Key (embedGdhSigDdh SigDdhSimSpec)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (PT Ext initQTy accQTy keyIndRespTy
  keyIndStateTy params2Ty letV bindV simTy v preKeyBundleTy liftGdhToSigDdh_eval s1Prim_eval
  embedGdhSigDdh_bind embedGdhSigDdh_map embedGdhSigDdh_pure stPrin sig1KeyStTy encEC encKEM qPow8
  buIkB lenB takeKB isSomeE s1Forgery s1Pk s1Fg s1Upd pa2Mk litB rNone)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (sig1KeyActiveStTy
  extract1KeyActiveC saInner saTP)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (
  KeyIndKFuels fgSessCtrTy)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (
  sigKindInitiateSessLeg sigKindAcceptOpkSessLeg sigKindAcceptNoOpkSessLeg)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (
  sigKindInitiateSessLegH sigKindAcceptOpkSessLegH sigKindAcceptNoOpkSessLegH
  extract1KeyActiveHC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (primElimL
  primElim0)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHRefine (liftSm
  simulateQ_primElimL_embedPrim stPrin_lift)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndHoistRefine (liftSt
  liftSe honestPeer_refine qPow8_eval_elim v_eval_cons' v_zero_eval')
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHLegRefine (
  CoinDropRel coinImplX BaseKeysInv initiateGdh2_refine ref_letG ref_letG_eq ref_bind ref_bind_eq
  ref_ret ref_ite qSigVerify_eval_congr)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHAcceptRefine (
  acceptOpkGdh2_refine acceptNoOpkGdh_refine)

variable (P : Primitives)

/-! ## `embedGdhSigDdh` commutes with pure primitive elimination -/

theorem simulateQ_primElimL_embedGdhSigDdh {α : Type} (mx : OracleComp GdhSimSpec α) :
    simulateQ (primElimL sigAndDdhSpec P) (embedGdhSigDdh mx) =
      embedGdhSigDdh (simulateQ (primElimL gapDhOracleSpec P) mx) := by
  induction mx using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    rcases q with (n | pq) | dq
    · change simulateQ (primElimL sigAndDdhSpec P)
          (liftM (OracleSpec.query (spec := SigDdhSimSpec) (Sum.inl (Sum.inl n))) >>=
            fun u => embedGdhSigDdh (k u)) =
        embedGdhSigDdh (simulateQ (primElimL gapDhOracleSpec P)
          (liftM (OracleSpec.query (spec := GdhSimSpec) (Sum.inl (Sum.inl n))) >>= k))
      rw [simulateQ_bind, simulateQ_bind, embedGdhSigDdh_bind]
      have hq : simulateQ (primElimL sigAndDdhSpec P)
          (liftM (OracleSpec.query (spec := SigDdhSimSpec) (Sum.inl (Sum.inl n)))) =
          embedGdhSigDdh (simulateQ (primElimL gapDhOracleSpec P)
            (liftM (OracleSpec.query (spec := GdhSimSpec) (Sum.inl (Sum.inl n))))) := by
        simp only [simulateQ_query, primElimL]
        exact (bind_pure _).symm
      rw [hq]
      congr 1; funext u; exact ih u
    · change simulateQ (primElimL sigAndDdhSpec P)
          (liftM (OracleSpec.query (spec := SigDdhSimSpec) (Sum.inl (Sum.inr pq))) >>=
            fun u => embedGdhSigDdh (k u)) =
        embedGdhSigDdh (simulateQ (primElimL gapDhOracleSpec P)
          (liftM (OracleSpec.query (spec := GdhSimSpec) (Sum.inl (Sum.inr pq))) >>= k))
      rw [simulateQ_bind, simulateQ_bind, embedGdhSigDdh_bind]
      have hq : simulateQ (primElimL sigAndDdhSpec P)
          (liftM (OracleSpec.query (spec := SigDdhSimSpec) (Sum.inl (Sum.inr pq)))) =
          embedGdhSigDdh (simulateQ (primElimL gapDhOracleSpec P)
            (liftM (OracleSpec.query (spec := GdhSimSpec) (Sum.inl (Sum.inr pq))))) := by
        simp [primElimL]
      rw [hq]
      congr 1; funext u; exact ih u
    · change simulateQ (primElimL sigAndDdhSpec P)
          (liftM (OracleSpec.query (spec := SigDdhSimSpec) (Sum.inr (Sum.inr dq))) >>=
            fun u => embedGdhSigDdh (k u)) =
        embedGdhSigDdh (simulateQ (primElimL gapDhOracleSpec P)
          (liftM (OracleSpec.query (spec := GdhSimSpec) (Sum.inr dq)) >>= k))
      rw [simulateQ_bind, simulateQ_bind, embedGdhSigDdh_bind]
      have hq : simulateQ (primElimL sigAndDdhSpec P)
          (liftM (OracleSpec.query (spec := SigDdhSimSpec) (Sum.inr (Sum.inr dq)))) =
          embedGdhSigDdh (simulateQ (primElimL gapDhOracleSpec P)
            (liftM (OracleSpec.query (spec := GdhSimSpec) (Sum.inr dq)))) := by
        simp only [simulateQ_query, primElimL]
        exact (bind_pure _).symm
      rw [hq]
      congr 1; funext u; exact ih u

/-! ## State lifts -/

/-- The sig inner-state lift: `liftSm` on the Gap-DH simulator. -/
@[expose] def liftS1 (s : sig1KeyStTy.denote) : sig1KeyStTy.denote := (liftSm P s.1, s.2)

/-- The sig active-state lift: `liftS1` on the inner state. -/
@[expose] def liftSA (s : sig1KeyActiveStTy.denote) : sig1KeyActiveStTy.denote :=
  (s.1, liftS1 P s.2)

/-- The sig session-leg output type. -/
abbrev sigSessOutTy : PT := .prod keyIndRespTy (.prod sig1KeyActiveStTy fgSessCtrTy)

/-- The sig session-leg output lift. -/
@[expose] def liftSR (r : sigSessOutTy.denote) : sigSessOutTy.denote :=
  (r.1, (liftSA P r.2.1, r.2.2))

/-! ## Forgery extraction -/

/-- A hoisted `pow8` query bound first is answered purely by `primElim0 P`. -/
theorem bind_qPow8_elim {Γ : List PT} {τ : PT} (e : Expr pqxdhOps Γ (B 32))
    (k : Comp pqxdhOps pqPrimIface (B 32 :: Γ) τ) (env : Env Γ) :
    simulateQ (primElim0 P) ((ReductionDsl.Comp.bind (qPow8 e) k).eval env) =
      simulateQ (primElim0 P) (k.eval (.cons (P.pow8 (e.eval env)) env)) := by
  rw [show (ReductionDsl.Comp.bind (qPow8 e) k).eval env =
      (qPow8 e).eval env >>= fun a => k.eval (.cons a env) from rfl,
    simulateQ_bind, qPow8_eval_elim, pure_bind]

/-- Byte-level evaluation of `encEC` (stated at `B 33` so that it fires under `Expr.eval`). -/
theorem encEC_eval' {Γ : List PT} (pk : Expr pqxdhOps Γ (B 32)) (env : Env Γ) :
    (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.encEC pk).eval env =
      _root_.SignalPqxdh.TAG_EC_DJB :: pk.eval env := rfl

/-- Byte-level evaluation of `encKEM` (stated at `B 1569`). -/
theorem encKEM_eval' {Γ : List PT} (pk : Expr pqxdhOps Γ (B 1568)) (env : Env Γ) :
    (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.encKEM pk).eval env =
      _root_.SignalPqxdh.TAG_KYBER_1024 :: pk.eval env := rfl

/-- `widenEC` is the identity on bytes. -/
theorem widenEC_eval' {Γ : List PT} (e : Expr pqxdhOps Γ (B 33)) (env : Env Γ) :
    (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.widenEC e).eval env = e.eval env := rfl

private theorem lenB_eval_loc {w : ℕ+} {Γ : List PT} (e : Expr pqxdhOps Γ (B w)) (env : Env Γ) :
    (lenB e).eval env = (e.eval env).length := rfl

private theorem takeKB_eval_loc {w k : ℕ+} {Γ : List PT} (e : Expr pqxdhOps Γ (B w)) (env : Env Γ) :
    (takeKB w k e).eval env = (e.eval env).take k := rfl

private theorem natEq_nat_eval_loc {Γ : List PT} (a : Expr pqxdhOps Γ .nat) (n : Nat) (env : Env Γ) :
    (natEq a (.nat n)).eval env = decide (a.eval env = n) := rfl

theorem extract1KeyActive_refine (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (st : Var Γ₁ sig1KeyActiveStTy) (bu : Var Γ₂ preKeyBundleTy) (env env' : Env Δ)
    (hst : (v st).eval env' = liftSA P ((v st).eval env))
    (hbu : (v bu).eval env' = (v bu).eval env) :
    simulateQ (primElimL sigAndDdhSpec P) ((extract1KeyActiveC S K st bu).eval env) =
      simulateQ (primElimL sigAndDdhSpec P) ((extract1KeyActiveHC S K st bu).eval env') := by
  refine (id_map _).symm.trans ?_
  simp only [extract1KeyActiveC, extract1KeyActiveHC, letV, bindV]
  refine ref_letG _ _ (liftS1 P) _ _ _ _ _ _
    (show ((v st).eval env').2 = _ by rw [hst]; rfl) fun s => ?_
  refine ref_ite _ _ _ _ _ _ _ _ _ _
    (by simp only [natEq_nat_eval_loc, lenB_eval_loc, buIkB, buSpkB, buPqspkB,
          buSpkSig, buPqspkSig, ReductionDsl.Expr.eval, v_eval_cons', hbu]; rfl)
    (fun hLen => ?_)
    (fun _ => ref_ret _ _ _ _ _ _ (by
      simp only [eCaseOpt, s1Forgery, ReductionDsl.Expr.eval, v_zero_eval', liftS1, id]))
  simp only [natEq_nat_eval_loc, lenB_eval_loc, buIkB, buSpkB, buPqspkB, buSpkSig,
    buPqspkSig, ReductionDsl.Expr.eval, v_eval_cons', Bool.and_eq_true] at hLen
  rcases hLen with ⟨⟨⟨⟨_, hSpkD⟩, hPqD⟩, hSig1D⟩, hSig2D⟩
  have hSpkLen := of_decide_eq_true hSpkD
  have hPqLen := of_decide_eq_true hPqD
  have hSig1Len := of_decide_eq_true hSig1D
  have hSig2Len := of_decide_eq_true hSig2D
  refine ref_bind_eq _ _ _ _ _ _ _ _ ?_ fun peer => ?_
  · rw [s1Prim_eval, s1Prim_eval, simulateQ_primElimL_embedPrim, simulateQ_primElimL_embedPrim]
    congr 1
    rw [bind_qPow8_elim]
    exact honestPeer_refine P S K _ _ _ _ _ _ (stPrin_lift P _ _ _ _ (by rfl))
      (show P.pow8 ((v bu).eval env').1 = P.pow8 ((v bu).eval env).1 by rw [hbu])
  refine ref_bind_eq _ _ _ _ _ _ _ _ (by
    rw [s1Prim_eval, s1Prim_eval]
    congr 2
    exact qSigVerify_eval_congr _ _ _ _ _ (by
      simp only [ReductionDsl.Expr.eval, encEC_eval', takeKB_eval_loc, buSpkB,
        v_eval_cons', v_zero_eval', hbu, liftS1, PNat.val_ofNat, List.take_of_length_le hSpkLen.le])) fun v1 => ?_
  refine ref_bind_eq _ _ _ _ _ _ _ _ (by
    rw [s1Prim_eval, s1Prim_eval]
    congr 2
    exact qSigVerify_eval_congr _ _ _ _ _ (by
      simp only [ReductionDsl.Expr.eval, encKEM_eval', takeKB_eval_loc, buPqspkB,
        v_eval_cons', v_zero_eval', hbu, liftS1, PNat.val_ofNat, List.take_of_length_le hPqLen.le])) fun v2 => ?_
  refine ref_ret _ _ _ _ _ _ ?_
  simp only [ReductionDsl.Expr.eval, eCaseOpt, eAny, optNatMatchesE, eLet2, eLet, natEq, eqB_eval,
    sbSpkPk, sbPqspkPk, widenEC_eval', takeKB_eval_loc, buSpkB, buPqspkB, encEC_eval', encKEM_eval',
    buSpkSig, buPqspkSig, smBase, s1Base, v_eval_cons', v_zero_eval', hbu, hst, liftSA, liftS1,
    liftSm, liftSt, id, PNat.val_ofNat, List.take_of_length_le hSpkLen.le,
    List.take_of_length_le hPqLen.le, List.take_of_length_le hSig1Len.le,
    List.take_of_length_le hSig2Len.le]
  rfl

theorem embedGdhSigDdh_coinImpl {β : Type} (u : ProbComp β) :
    embedGdhSigDdh (simulateQ (coinImplX gapDhOracleSpec) u) =
      simulateQ (coinImplX sigAndDdhSpec) u := by
  induction u using OracleComp.inductionOn with
  | pure b => rfl
  | query_bind n k ih =>
    simp only [simulateQ_bind, simulateQ_query, coinImplX, OracleQuery.input_query,
      OracleQuery.cont_query, id_map]
    change embedGdhSigDdh
        (liftM (OracleSpec.query (spec := GdhSimSpec) (Sum.inl (Sum.inl n))) >>=
          fun x => simulateQ (coinImplX gapDhOracleSpec) (k x)) = _
    rw [embedGdhSigDdh_bind]
    have hq : embedGdhSigDdh
        (liftM (OracleSpec.query (spec := GdhSimSpec) (Sum.inl (Sum.inl n)))) =
        liftM (OracleSpec.query (spec := SigDdhSimSpec) (Sum.inl (Sum.inl n))) :=
      bind_pure _
    rw [hq]
    exact congrArg _ (funext ih)

theorem embedGdhSigDdh_support_mem {α : Type} {m : OracleComp GdhSimSpec α} {x : α}
    (hx : x ∈ support (embedGdhSigDdh m)) : x ∈ support m := by
  induction m using OracleComp.inductionOn with
  | pure a =>
    rw [embedGdhSigDdh_pure, support_pure] at hx
    simpa [support_pure] using hx
  | query_bind q k ih =>
    rcases q with (n | pq) | dq
    · change x ∈ support
          (liftM (OracleSpec.query (spec := SigDdhSimSpec) (Sum.inl (Sum.inl n))) >>=
            fun u => embedGdhSigDdh (k u)) at hx
      rw [mem_support_bind_iff] at hx ⊢
      obtain ⟨u, _, hx'⟩ := hx
      exact ⟨u, by simp, ih u hx'⟩
    · change x ∈ support
          (liftM (OracleSpec.query (spec := SigDdhSimSpec) (Sum.inl (Sum.inr pq))) >>=
            fun u => embedGdhSigDdh (k u)) at hx
      rw [mem_support_bind_iff] at hx ⊢
      obtain ⟨u, _, hx'⟩ := hx
      exact ⟨u, by simp, ih u hx'⟩
    · change x ∈ support
          (liftM (OracleSpec.query (spec := SigDdhSimSpec) (Sum.inr (Sum.inr dq))) >>=
            fun u => embedGdhSigDdh (k u)) at hx
      rw [mem_support_bind_iff] at hx ⊢
      obtain ⟨u, _, hx'⟩ := hx
      exact ⟨u, by simp, ih u hx'⟩

theorem embedGdhSigDdh_coinDropRel {α : Type} {m₁ m₂ : OracleComp GdhSimSpec α}
    (h : CoinDropRel m₁ m₂) : CoinDropRel (embedGdhSigDdh m₁) (embedGdhSigDdh m₂) := by
  induction h with
  | refl m => exact .refl (embedGdhSigDdh m)
  | dropUnif u m₁ m₂ _ ih =>
    rw [embedGdhSigDdh_bind, embedGdhSigDdh_coinImpl]
    exact .dropUnif u (embedGdhSigDdh m₁) (embedGdhSigDdh m₂) ih
  | bind c k₁ k₂ _ ih =>
    rw [embedGdhSigDdh_bind, embedGdhSigDdh_bind]
    exact .bind (embedGdhSigDdh c) (fun x => embedGdhSigDdh (k₁ x))
      (fun x => embedGdhSigDdh (k₂ x)) fun x hx => ih x (embedGdhSigDdh_support_mem hx)
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

/-! ## Session legs -/

/-- Shared definitional normaliser for the leg goals. -/
local macro "evs" : tactic => `(tactic| (try simp only [ReductionDsl.Expr.eval, v_eval_cons', v_zero_eval',
  liftSA, liftS1, liftSm, liftSR]) <;> try rfl)

theorem sigKindInitiateSessLeg_ref (hP : CryptoWellFormedPrimitivesδ P)
    (S : Setup) (f : KeyIndKFuels) (hasOpk : Bool)
    (st : sig1KeyActiveStTy.denote) (fg : fgSessCtrTy.denote) (x : initQTy.denote)
    (hInv : BaseKeysInv P st.2.1.1 st.2.1.2.2.2.2) :
    CoinDropRel
      (simulateQ (primElimL sigAndDdhSpec P)
        ((sigKindInitiateSessLegH S f hasOpk).eval (.cons (liftSA P st, fg) (.cons x .nil))))
      (liftSR P <$> simulateQ (primElimL sigAndDdhSpec P)
        ((sigKindInitiateSessLeg S f hasOpk).eval (.cons (st, fg) (.cons x .nil)))) := by
  simp only [sigKindInitiateSessLeg, sigKindInitiateSessLegH, letV, bindV, Comp.eval, pure_bind]
  cases hHasFg : st.2.2.2.2.2 with
  | some fv =>
    simp only [isSomeE, s1Forgery, saInner, ReductionDsl.Expr.eval,
      v_eval_cons', v_zero_eval', liftSA, liftS1, hHasFg, ↓reduceIte, simulateQ_pure, map_pure]
    exact .refl _
  | none =>
    simp only [isSomeE, s1Forgery, saInner, ReductionDsl.Expr.eval,
      v_eval_cons', v_zero_eval', liftSA, liftS1, hHasFg, Bool.false_eq_true, ↓reduceIte,
      simulateQ_bind, map_bind]
    have hxEval : ∀ (s0 : (Ty.prod sig1KeyActiveStTy fgSessCtrTy).denote),
        (v (.succ .zero : Var [.prod sig1KeyActiveStTy fgSessCtrTy, initQTy] initQTy)).eval
          (.cons s0 (.cons x .nil)) = x := fun _ => rfl
    simp only [hxEval]
    let Δe : List PT :=
      [preKeyBundleTy, fgSessCtrTy, sig1KeyActiveStTy, .prod sig1KeyActiveStTy fgSessCtrTy, initQTy]
    let enve : Env Δe := .cons x.2.2 (.cons fg (.cons st (.cons (st, fg) (.cons x .nil))))
    let enve' : Env Δe :=
      .cons x.2.2 (.cons fg (.cons (liftSA P st) (.cons (liftSA P st, fg) (.cons x .nil))))
    have hExt := extract1KeyActive_refine P S f.kOn
      (Γ₁ := [sig1KeyActiveStTy, .prod sig1KeyActiveStTy fgSessCtrTy, initQTy])
      (Γ₂ := Δe) .zero .zero enve enve' rfl rfl
    dsimp only [enve, enve', liftSA, liftS1] at hExt
    rw [← hExt]
    refine CoinDropRel.bind _ _ _ fun fgOut _ => ?_
    cases fgOut with
    | some fv =>
      simp only [↓reduceIte, simulateQ_pure, map_pure]
      exact .refl _
    | none =>
      simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind, map_bind, simulateQ_pure, map_pure]
      rw [liftGdhToSigDdh_eval, liftGdhToSigDdh_eval, simulateQ_primElimL_embedGdhSigDdh,
        simulateQ_primElimL_embedGdhSigDdh]
      let pa0 : params2Ty.denote :=
        ((pa2Mk (litB 32 []) (s1Pk (v (.zero : Var [sig1KeyStTy] sig1KeyStTy))) (litB 32 [])
          .none (.bool false) .none .none (.bool false) .none (.nat 1)).eval (.cons st.2 .nil))
      let Δi : List PT := [keyIndStateTy, simTy, params2Ty, sig1KeyStTy,
        .opt (.prod (B 1569) (B 64)), preKeyBundleTy, fgSessCtrTy, sig1KeyActiveStTy,
        .prod sig1KeyActiveStTy fgSessCtrTy, initQTy]
      let envi : Env Δi :=
        .cons st.2.1.1 (.cons st.2.1 (.cons pa0 (.cons st.2
          (.cons none (.cons x.2.2 (.cons fg (.cons st (.cons (st, fg) (.cons x .nil)))))))))
      let envi' : Env Δi :=
        .cons (liftSt P st.2.1.1) (.cons (liftSm P st.2.1) (.cons pa0 (.cons (liftS1 P st.2)
          (.cons none (.cons x.2.2 (.cons fg (.cons (liftSA P st) (.cons (liftSA P st, fg) (.cons x .nil)))))))))
      have hInner := embedGdhSigDdh_coinDropRel
        (initiateGdh2_refine P S f hP
          (Γ₁ := [params2Ty, sig1KeyStTy, .opt (.prod (B 1569) (B 64)), preKeyBundleTy, fgSessCtrTy, sig1KeyActiveStTy, .prod sig1KeyActiveStTy fgSessCtrTy, initQTy])
          (Γ₂ := [simTy, params2Ty, sig1KeyStTy, .opt (.prod (B 1569) (B 64)), preKeyBundleTy, fgSessCtrTy, sig1KeyActiveStTy, .prod sig1KeyActiveStTy fgSessCtrTy, initQTy])
          (Γ₃ := Δi)
          (Γ₄ := [.prod sig1KeyActiveStTy fgSessCtrTy, initQTy])
          (Γ₅ := [fgSessCtrTy, sig1KeyActiveStTy, .prod sig1KeyActiveStTy fgSessCtrTy, initQTy])
          .zero .zero .zero .zero hasOpk (.succ .zero)
          envi envi' rfl rfl rfl rfl rfl hInv)
      rw [embedGdhSigDdh_map] at hInner
      simpa only [pa0, envi, envi', pa2Mk, litB, smBase, v_eval_cons', v_zero_eval', rNone, s1Upd,
        s1Pk, s1Fg, saTP, saInner, map_eq_bind_pure_comp, bind_assoc, pure_bind,
        Function.comp_def, liftSR, liftSA, liftS1, liftSm, ReductionDsl.Expr.eval, Env.get] using
        hInner.map (fun r =>
          (r.1, ((st.1, (r.2.1, (st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, none))), r.2.2)))

theorem sigKindAcceptOpkSessLeg_ref (S : Setup) (f : KeyIndKFuels)
    (st : sig1KeyActiveStTy.denote) (fg : fgSessCtrTy.denote) (x : accQTy.denote) :
    liftSR P <$> simulateQ (primElimL sigAndDdhSpec P)
        ((sigKindAcceptOpkSessLeg S f).eval (.cons (st, fg) (.cons x .nil))) =
      simulateQ (primElimL sigAndDdhSpec P)
        ((sigKindAcceptOpkSessLegH S f).eval (.cons (liftSA P st, fg) (.cons x .nil))) := by
  simp only [sigKindAcceptOpkSessLeg, sigKindAcceptOpkSessLegH, letV, bindV]
  refine ref_letG _ _ (liftSA P) _ _ _ _ _ _ rfl fun _ => ?_
  refine ref_letG_eq _ _ _ _ _ _ _ _ rfl fun _ => ?_
  refine ref_ite _ _ _ _ _ _ _ _ _ _ (by evs) (fun _ => ref_ret _ _ _ _ _ _ (by evs)) fun _ => ?_
  refine ref_letG _ _ (liftS1 P) _ _ _ _ _ _ rfl fun _ => ?_
  refine ref_letG_eq _ _ _ _ _ _ _ _ rfl fun _ => ?_
  refine ref_letG _ _ (liftSm P) _ _ _ _ _ _ rfl fun _ => ?_
  refine ref_letG _ _ (liftSt P) _ _ _ _ _ _ rfl fun _ => ?_
  refine ref_bind _ _ (fun r : ((.prod keyIndRespTy (.prod simTy fgSessCtrTy) : PT)).denote =>
    (r.1, (liftSm P r.2.1, r.2.2))) _ _ _ _ _ _ ?_
    fun _ => ref_ret _ _ _ _ _ _ rfl
  rw [liftGdhToSigDdh_eval, liftGdhToSigDdh_eval, simulateQ_primElimL_embedGdhSigDdh,
    simulateQ_primElimL_embedGdhSigDdh, ← embedGdhSigDdh_map]
  exact congrArg embedGdhSigDdh
    (acceptOpkGdh2_refine P S f _ _ _ _ _ _ _ rfl rfl rfl rfl rfl)

theorem sigKindAcceptNoOpkSessLeg_ref (S : Setup) (f : KeyIndKFuels)
    (st : sig1KeyActiveStTy.denote) (fg : fgSessCtrTy.denote) (x : accQTy.denote) :
    liftSR P <$> simulateQ (primElimL sigAndDdhSpec P)
        ((sigKindAcceptNoOpkSessLeg S f).eval (.cons (st, fg) (.cons x .nil))) =
      simulateQ (primElimL sigAndDdhSpec P)
        ((sigKindAcceptNoOpkSessLegH S f).eval (.cons (liftSA P st, fg) (.cons x .nil))) := by
  simp only [sigKindAcceptNoOpkSessLeg, sigKindAcceptNoOpkSessLegH, letV, bindV]
  refine ref_letG _ _ (liftSA P) _ _ _ _ _ _ rfl fun _ => ?_
  refine ref_letG_eq _ _ _ _ _ _ _ _ rfl fun _ => ?_
  refine ref_ite _ _ _ _ _ _ _ _ _ _ (by evs) (fun _ => ref_ret _ _ _ _ _ _ (by evs)) fun _ => ?_
  refine ref_letG _ _ (liftS1 P) _ _ _ _ _ _ rfl fun _ => ?_
  refine ref_letG _ _ (liftSm P) _ _ _ _ _ _ rfl fun _ => ?_
  refine ref_letG _ _ (liftSt P) _ _ _ _ _ _ rfl fun _ => ?_
  refine ref_bind _ _ (fun r : ((.prod keyIndRespTy (.prod simTy fgSessCtrTy) : PT)).denote =>
    (r.1, (liftSm P r.2.1, r.2.2))) _ _ _ _ _ _ ?_
    fun _ => ref_ret _ _ _ _ _ _ rfl
  rw [liftGdhToSigDdh_eval, liftGdhToSigDdh_eval, simulateQ_primElimL_embedGdhSigDdh,
    simulateQ_primElimL_embedGdhSigDdh, ← embedGdhSigDdh_map]
  exact congrArg embedGdhSigDdh
    (acceptNoOpkGdh_refine P S f _ _ _ _ _ _ rfl rfl rfl rfl)

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndSigKHSessLegRefine
