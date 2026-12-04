/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHHandlerRefine -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.StepSimUnder -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhEvalEq -- proof-setup: allow-public-import

/-!
# Program-Level Refinement of the Hoisted One-Key Gap-DH Kind Reduction (E8 lane A1)

Under `primElimL sigAndDdhSpec P`, `fgKeyInd1KeyGapDhKindAtomicProgH` and
`fgKeyInd1KeyGapDhKindAtomicProg` have equal evaluations for every adversary. This is the
advantage-side hypothesis of `gapDhWithSign_congr_primElim`.

The proof is a `ForgetSimUnder` instance with `R'` the unhoisted program, `R` the hoisted one and
`forget := liftKG P`:
* the shared init produces empty session lists, so it is `liftKG`-fixed;
* the handler step is `gdh1KeyKindHandleCH_ref`;
* the finish step is `gdhFinishK_refine`. The two extractors differ only in mode 0, where the
  session fold reads the hoisted `pow8 spk` through `initDh1Cand_refine`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHProgRefine

open OracleSpec OracleComp
open _root_.SignalPqxdh (Bytes Primitives CryptoWellFormedPrimitivesδ PrimBaseSpec Setup
  QueryBudget KeyIndQuery sigAndDdhSpec gapDhOracleSpec)
open _root_.ReductionDsl (Sig Ty Var Expr Comp Env Ops Iface GameCodec CostedReduction handlerImpl
  pqAtomicSig pqAtomicOps pqKeyIndCodec PB)
open _root_.SignalPqxdh.LegacyCosted (pqxdhOps pqGapDhIface B)
open Computational.Proofs.SignalPqxdh.AtomicLift (
  embedTy embedVal projVal embedEnv embedVal_projVal projVal_embedVal tlGapDhKeyInd
  keyIndUnsupportedPrimW mapComp_eval tlSigDdhKeyInd)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  PT Ext v letV bindV caseOptV findMV mapMV foldMV keyIndStateTy simTy paramsTy gPrim qPow8
  qX25519 eMap eCaseOpt litB spkPowsC logFindC findMapStepC initDh1CandC initDh1CandHC
  respDh1CandC smLog smPows smBase stSpks stSess stResps paU paV slice32 ddhQ liftBase takeKB dropB
  sbSpkPk sbSpkSk spkBundleEntryTy keyIndRespEntryTy eFind nat2Eq respBundleKeyE reSid natEq eCaseSum paMode gdhStateTy
  emptySimE emptyStE smMk paMk chooseArm2C)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh (liftBase_eval gPrim_eval)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (
  gdh1KeyActiveKindStateTy gdh1KeyKindInitC gdh1KeyKindFinishC gdh1KeyKindHandleC
  fgKeyInd1KeyGapDhKindAtomicProg gdh1KeyKindBaseInit initParams1KeyKindC
  gdh1KeyKindBaseInit_unsupported)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (gdh1KeyActiveStateTy)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp liftGdhComp_eval)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (
  avlEmptyE dfltB192E dfltDrKeyE)
open Computational.Proofs.ReductionDsl.StepSim (bind_congr_support mem_support_simulateQ)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (
  gdh1KeyKindHandleCH gdh1KeyKindFinishCH fgKeyInd1KeyGapDhKindAtomicProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (
  KeyIndKFuels keyIndKFuelsOfBudget gdhLift1Key extractMode0KC gdhFinishK emptyFgShadowE
  fgShadowAtomicTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKH (
  extractMode0KCH gdhFinishKH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKSimBase (
  runAt2_eval)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKSimBase (
  gdhLift1Key_valid)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (primElimL)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndHoistRefine (
  liftSe liftSt v_eval_cons' v_zero_eval')
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHRefine (
  liftSm initDh1Cand_refine qX25519_eval_congr)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHLegRefine (
  CoinDropRel)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHSessLegRefine (
  simulateQ_primElimL_liftGdhToSign liftGdhToSign_support_mem liftAS)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHRoFrame (
  liftSmA)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHHandlerRefine (
  liftKG liftKGR liftSmA_embed liftKG_embed exists_embed GdhActiveBaseInv GdhKindBaseInv
  gdhKindBaseInv_embed supp_ret supp_bind supp_ite gdh1KeyKindHandleCH_ref)

/-! ## One-stage forgetful simulation up to `CoinDropRel` -/

section CoinDropSim

variable {Sg : Sig} {O : Ops Sg} {ι κ : Type} {T : OracleSpec ι} {I : Iface Sg T}
  {G : OracleSpec κ} {C : GameCodec Sg G} {rIn aIn aOut out : Ty Sg}
  {ιX : Type} {X : OracleSpec.{0, 0} ιX} (φ : QueryImpl T (OracleComp (PrimBaseSpec + X)))

theorem simulateQ_handlerImpl_coinDrop_under {σ' σ : Ty Sg}
    (h' : Comp O I [σ', C.Q] (.prod C.R σ'))
    (h : Comp O I [σ, C.Q] (.prod C.R σ))
    (forget : σ'.denote → σ.denote) (Inv : σ'.denote → Prop)
    (hStep : ∀ (s' : σ'.denote) (t : κ), Inv s' →
      CoinDropRel
        (simulateQ φ (h.eval (.cons (forget s') (.cons (C.qenc t) .nil))))
        (Prod.map id forget <$> simulateQ φ (h'.eval (.cons s' (.cons (C.qenc t) .nil)))) ∧
      ∀ p ∈ support (simulateQ φ (h'.eval (.cons s' (.cons (C.qenc t) .nil)))), Inv p.2)
    {α : Type} (oa : OracleComp (unifSpec + G) α) :
    ∀ (s' : σ'.denote), Inv s' →
      CoinDropRel
        (simulateQ φ ((simulateQ (handlerImpl (C := C) h) oa).run (forget s')))
        (Prod.map id forget <$> simulateQ φ ((simulateQ (handlerImpl (C := C) h') oa).run s')) ∧
      ∀ bs' ∈ support (simulateQ φ ((simulateQ (handlerImpl (C := C) h') oa).run s')),
        Inv bs'.2 := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s' hInv
    refine ⟨by simp [simulateQ_pure]; exact .refl _, ?_⟩
    intro bs' hbs'
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hbs'
    exact hbs' ▸ hInv
  | query_bind q mx ih =>
    intro s' hInv
    cases q with
    | inl num =>
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        monadLift_self, handlerImpl, StateT.run_bind, StateT.run_lift,
        bind_assoc, pure_bind, id_eq]
      rw [simulateQ_bind, simulateQ_bind, map_bind]
      refine ⟨CoinDropRel.bind _ _ _ fun u _ => (ih u s' hInv).1, ?_⟩
      intro bs' hbs'
      rw [mem_support_bind_iff] at hbs'
      obtain ⟨u, _, hbs'⟩ := hbs'
      exact (ih u s' hInv).2 bs' hbs'
    | inr t =>
      obtain ⟨hRel, hPres⟩ := hStep s' t hInv
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        monadLift_self, handlerImpl, StateT.run_bind, StateT.run_mk, bind_assoc,
        pure_bind, id_eq]
      rw [simulateQ_bind, simulateQ_bind, map_bind]
      refine ⟨?_, ?_⟩
      · refine CoinDropRel.trans _
          ((Prod.map id forget <$> simulateQ φ (h'.eval (.cons s' (.cons (C.qenc t) .nil)))) >>=
            fun p => simulateQ φ ((simulateQ (handlerImpl (C := C) h) (mx (C.rdec t p.1))).run p.2))
          _ (hRel.bind_left _) ?_
        rw [bind_map_left]
        refine CoinDropRel.bind _ _ _ fun p' hp' => ?_
        dsimp only [Prod.map, id_eq]
        exact (ih (C.rdec t p'.1) p'.2 (hPres p' hp')).1
      · intro bs' hbs'
        rw [mem_support_bind_iff] at hbs'
        obtain ⟨p', hp', hbs'⟩ := hbs'
        exact (ih (C.rdec t p'.1) p'.2 (hPres p' hp')).2 bs' hbs'

structure CoinDropSimUnder
    (R' R : CostedReduction O I G C rIn aIn aOut out)
    (forget : R'.σ.denote → R.σ.denote) (x : rIn.denote) (Inv : R'.σ.denote → Prop) : Prop where
  hInit :
    CoinDropRel
      (simulateQ φ (R.init.eval (.cons x .nil)))
      (Prod.map id forget <$> simulateQ φ (R'.init.eval (.cons x .nil))) ∧
    ∀ as' ∈ support (simulateQ φ (R'.init.eval (.cons x .nil))), Inv as'.2
  hHandle : ∀ (s' : R'.σ.denote) (t : κ), Inv s' →
    CoinDropRel
      (simulateQ φ (R.handle.eval (.cons (forget s') (.cons (C.qenc t) .nil))))
      (Prod.map id forget <$> simulateQ φ (R'.handle.eval (.cons s' (.cons (C.qenc t) .nil)))) ∧
    ∀ p ∈ support (simulateQ φ (R'.handle.eval (.cons s' (.cons (C.qenc t) .nil)))), Inv p.2
  hFinish : ∀ (s' : R'.σ.denote) (b : aOut.denote), Inv s' →
    CoinDropRel
      (simulateQ φ (R.finish.eval (.cons (forget s') (.cons b .nil))))
      (simulateQ φ (R'.finish.eval (.cons s' (.cons b .nil))))

theorem CoinDropSimUnder.eval_rel
    {R' R : CostedReduction O I G C rIn aIn aOut out}
    {forget : R'.σ.denote → R.σ.denote} {x : rIn.denote} {Inv : R'.σ.denote → Prop}
    (hSim : CoinDropSimUnder φ R' R forget x Inv)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote) :
    CoinDropRel (simulateQ φ (R.eval A x)) (simulateQ φ (R'.eval A x)) := by
  unfold CostedReduction.eval CostedReduction.impl
  rw [simulateQ_bind, simulateQ_bind]
  refine CoinDropRel.trans _
    ((Prod.map id forget <$> simulateQ φ (R'.init.eval (.cons x .nil))) >>= fun as =>
      simulateQ φ ((simulateQ (handlerImpl R.handle) (A as.1)).run as.2 >>= fun bs =>
        R.finish.eval (.cons bs.2 (.cons bs.1 .nil))))
    _ (hSim.hInit.1.bind_left _) ?_
  rw [bind_map_left]
  refine CoinDropRel.bind _ _ _ fun as' has' => ?_
  dsimp only [Prod.map, id_eq]
  rw [simulateQ_bind, simulateQ_bind]
  obtain ⟨hRunRel, hRunInv⟩ := simulateQ_handlerImpl_coinDrop_under φ R'.handle R.handle forget
    Inv hSim.hHandle (A as'.1) as'.2 (hSim.hInit.2 as' has')
  refine CoinDropRel.trans _
    ((Prod.map id forget <$> simulateQ φ ((simulateQ (handlerImpl R'.handle) (A as'.1)).run as'.2)) >>=
      fun bs => simulateQ φ (R.finish.eval (.cons bs.2 (.cons bs.1 .nil))))
    _ (hRunRel.bind_left _) ?_
  rw [bind_map_left]
  exact CoinDropRel.bind _ _ _ fun bs' hbs' => hSim.hFinish bs'.2 bs'.1 (hRunInv bs' hbs')

end CoinDropSim

/-! ## `foldML` helpers -/

section Fold

theorem simulateQ_foldML {ι₁ ι₂ : Type} {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    (qi : QueryImpl S₁ (OracleComp S₂)) {α β : Type} (f : α → β → OracleComp S₁ β) :
    ∀ (z : β) (l : List α),
      simulateQ qi (_root_.ReductionDsl.foldML f z l) =
        _root_.ReductionDsl.foldML (fun x b => simulateQ qi (f x b)) z l
  | z, [] => by simp [_root_.ReductionDsl.foldML]
  | z, x :: xs => by
    simp only [_root_.ReductionDsl.foldML, simulateQ_bind]
    exact congrArg _ (funext fun b => simulateQ_foldML qi f b xs)

theorem foldML_map {m : Type → Type} [Monad m] {α γ β : Type} (h : α → γ) (g : γ → β → m β) :
    ∀ (z : β) (l : List α),
      _root_.ReductionDsl.foldML g z (l.map h) =
        _root_.ReductionDsl.foldML (fun x b => g (h x) b) z l
  | z, [] => rfl
  | z, x :: xs => by
    simp only [List.map_cons, _root_.ReductionDsl.foldML]
    exact congrArg _ (funext fun b => foldML_map h g b xs)

theorem foldML_congr {m : Type → Type} [Monad m] {α β : Type} {f g : α → β → m β}
    (h : ∀ x b, f x b = g x b) (z : β) (l : List α) :
    _root_.ReductionDsl.foldML f z l = _root_.ReductionDsl.foldML g z l := by
  rw [show f = g from funext fun x => funext (h x)]

end Fold

/-! ## Finish refinement -/

section Finish

variable (P : Primitives) (S : Setup)

theorem findMapStep_refine {Γ₁ Γ₂ Γ₁' Γ₂' Δ Δ' : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₁' Δ'] [Ext Γ₂' Δ']
    (pa : Var Γ₁ paramsTy) (acc : Var Γ₂ (.opt (B 32)))
    (pa' : Var Γ₁' paramsTy) (acc' : Var Γ₂' (.opt (B 32)))
    (cand : Comp pqxdhOps pqGapDhIface Δ (B 32)) (cand' : Comp pqxdhOps pqGapDhIface Δ' (B 32))
    (env : Env Δ) (env' : Env Δ')
    (hpa : (v pa').eval env' = (v pa).eval env) (hacc : (v acc').eval env' = (v acc).eval env)
    (hc : simulateQ (primElimL gapDhOracleSpec P) (cand.eval env) =
      simulateQ (primElimL gapDhOracleSpec P) (cand'.eval env')) :
    simulateQ (primElimL gapDhOracleSpec P) ((findMapStepC pa acc cand).eval env) =
      simulateQ (primElimL gapDhOracleSpec P) ((findMapStepC pa' acc' cand').eval env') := by
  simp only [findMapStepC, caseOptV, bindV, Comp.eval, hacc]
  cases hx : (v acc).eval env with
  | some y => simp only [v_eval_cons', hacc, hx]
  | none =>
    simp only [simulateQ_bind, hc]
    refine congrArg _ (funext fun z => ?_)
    simp only [ddhQ, paU, paV, Comp.eval, Expr.eval, v_eval_cons', v_zero_eval']
    rw [hpa]
    rfl

/-- Mode 0 of the extractor: the hoisted session fold reads `pow8 spk` from the lifted entries. -/
theorem extractMode0_refine (f : KeyIndKFuels) {Γ₁ Γ₂ Γ₁' Γ₂' Δ Δ' : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₁' Δ'] [Ext Γ₂' Δ']
    (pa : Var Γ₁ paramsTy) (sm : Var Γ₂ simTy) (pa' : Var Γ₁' paramsTy) (sm' : Var Γ₂' simTy)
    (env : Env Δ) (env' : Env Δ')
    (hpa : (v pa').eval env' = (v pa).eval env)
    (hsm : (v sm').eval env' = liftSm P ((v sm).eval env)) :
    simulateQ (primElimL gapDhOracleSpec P) ((extractMode0KC S f pa sm).eval env) =
      simulateQ (primElimL gapDhOracleSpec P) ((extractMode0KCH S f pa' sm').eval env') := by
  simp only [extractMode0KC, extractMode0KCH, bindV, caseOptV, letV, Comp.eval, simulateQ_bind]
  refine congr (congrArg (· >>= ·) ?_) (funext fun o => ?_)
  · simp only [findMV, eMap, Comp.eval, Expr.eval, smLog, ddhQ, paU, paV, slice32, takeKB, dropB,
      v_eval_cons', v_zero_eval', hsm, liftSm]
    rw [hpa]
  · cases o with
    | some z => simp only [v_zero_eval']
    | none =>
      simp only [v_zero_eval', simulateQ_bind]
      refine congr (congrArg (· >>= ·) ?_) (funext fun sp => ?_)
      · simp only [spkPowsC, mapMV, bindV, Comp.eval, Expr.eval, stSpks, smBase, v_eval_cons', hsm,
          liftSm, liftSt]
        refine congrArg (fun F => simulateQ _ (_root_.ReductionDsl.mapML F _))
          (funext fun x => ?_)
        rw [gPrim_eval, gPrim_eval]
        rfl
      · simp only [simulateQ_pure, pure_bind]
        refine congr (congrArg (· >>= ·) ?_) (funext fun o2 => ?_)
        · simp only [foldMV, Comp.eval, simulateQ_foldML, smBase, Expr.eval, v_eval_cons', hsm,
            liftSm, liftSt]
          rw [← List.map_take, foldML_map]
          refine foldML_congr (fun x b => ?_) _ _
          refine findMapStep_refine P _ _ _ _ _ _ _ _ ?_ rfl
            (initDh1Cand_refine P S _ _ _ _ _ _ _ _ _ rfl
              (by simp only [v_eval_cons', v_zero_eval', smPows, Expr.eval, hsm, liftSm]) rfl)
          simp only [v_eval_cons']
          exact hpa
        · cases o2 with
          | some z => rfl
          | none =>
            simp only [foldMV, Comp.eval, simulateQ_bind, simulateQ_foldML, smBase, Expr.eval,
              v_eval_cons', hsm, liftSm, liftSt]
            refine congr (congrArg (· >>= ·) (congrArg (fun F => _root_.ReductionDsl.foldML F _ _)
              (funext fun r => funext fun b => ?_))) (funext fun o3 => rfl)
            refine findMapStep_refine P _ _ _ _ _ _ _ _ ?_ rfl ?_
            · simp only [v_eval_cons']
              exact hpa
            · simp only [respDh1CandC]
              rw [gPrim_eval, gPrim_eval]
              refine congrArg _ (congrArg _ (qX25519_eval_congr _ _ _ _ ?_))
              simp only [eCaseOpt, eFind, nat2Eq, natEq, eCaseSum, respBundleKeyE, reSid, sbSpkSk,
                litB, Expr.eval, v_eval_cons', v_zero_eval']
              rfl

theorem logFindC_refine (K off : Nat) {Γ₁ Γ₂ Γ₁' Γ₂' Δ Δ' : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₁' Δ'] [Ext Γ₂' Δ']
    (pa : Var Γ₁ paramsTy) (sm : Var Γ₂ simTy) (pa' : Var Γ₁' paramsTy) (sm' : Var Γ₂' simTy)
    (env : Env Δ) (env' : Env Δ')
    (hpa : (v pa').eval env' = (v pa).eval env)
    (hsm : (v sm').eval env' = liftSm P ((v sm).eval env)) :
    simulateQ (primElimL gapDhOracleSpec P) ((logFindC K off pa sm).eval env) =
      simulateQ (primElimL gapDhOracleSpec P) ((logFindC K off pa' sm').eval env') := by
  simp only [logFindC, bindV, Comp.eval, simulateQ_bind]
  refine congr (congrArg (· >>= ·) ?_) (funext fun o => rfl)
  simp only [findMV, eMap, Comp.eval, Expr.eval, smLog, ddhQ, paU, paV, slice32, takeKB, dropB,
    v_eval_cons', v_zero_eval', hsm, liftSm]
  rw [hpa]

/-- The clamped Gap-DH finish and its hoisted variant agree on lifted states. -/
theorem gdhFinishK_refine (f : KeyIndKFuels) (pa : paramsTy.denote) (sm : simTy.denote)
    (b : Bool) :
    simulateQ (primElimL gapDhOracleSpec P)
        ((gdhFinishK S f).eval (.cons (pa, sm) (.cons b .nil))) =
      simulateQ (primElimL gapDhOracleSpec P)
        ((gdhFinishKH S f).eval (.cons (pa, liftSm P sm) (.cons b .nil))) := by
  simp only [gdhFinishK, gdhFinishKH, letV, Comp.eval, natEq, paMode, Expr.eval, v_eval_cons',
    v_zero_eval', pure_bind]
  by_cases h0 : pa.2.2.2.2.2.2.2.2.2.2 = 0
  · simp only [h0, decide_true, ↓reduceIte]
    exact extractMode0_refine P S f .zero .zero .zero .zero _ _ rfl rfl
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
  by_cases h1 : pa.2.2.2.2.2.2.2.2.2.2 = 1
  · simp only [h1, decide_true, ↓reduceIte]
    exact logFindC_refine P _ _ .zero .zero .zero .zero _ _ rfl rfl
  simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : pa.2.2.2.2.2.2.2.2.2.2 = 2
  · simp only [h2, decide_true, ↓reduceIte]
    exact logFindC_refine P _ _ .zero .zero .zero .zero _ _ rfl rfl
  simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
  exact logFindC_refine P _ _ .zero .zero .zero .zero _ _ rfl rfl

end Finish

/-! ## Atomic-level finish and init -/

section Atomic

set_option allowUnsafeReducibility true
attribute [local implicit_reducible]
  _root_.SignalPqxdh.LegacyCosted.pqChalIface
  _root_.SignalPqxdh.LegacyCosted.pqPrimIface
  _root_.SignalPqxdh.LegacyCosted.pqGapDhIface
  _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface

variable (P : Primitives) (S : Setup)

theorem gdhFinishK_unsupported (f : KeyIndKFuels) :
    (gdhFinishK S f).queries tlGapDhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  simp [-sup_of_le_left, -sup_of_le_right, gdhFinishK, extractMode0KC, logFindC, spkPowsC,
    findMapStepC, initDh1CandC, respDh1CandC, letV, bindV, caseOptV, findMV, mapMV, foldMV, ddhQ,
    gPrim, liftBase, qPow8, qX25519, Comp.queries, tlGapDhKeyInd, keyIndUnsupportedPrimW]

theorem gdhFinishKH_unsupported (f : KeyIndKFuels) :
    (gdhFinishKH S f).queries tlGapDhKeyInd.unsupportedW (fun _ => 0) = 0 := by
  simp [-sup_of_le_left, -sup_of_le_right, gdhFinishKH, extractMode0KCH, logFindC, spkPowsC,
    findMapStepC, initDh1CandHC, respDh1CandC, letV, bindV, caseOptV, findMV, mapMV, foldMV, ddhQ,
    gPrim, liftBase, qPow8, qX25519, Comp.queries, tlGapDhKeyInd, keyIndUnsupportedPrimW]

/-- `hFinish`: the atomic finishes agree on `liftKG`-related states. -/
theorem gdh1KeyKindFinish_ref (b : QueryBudget) (sK : gdh1KeyActiveKindStateTy.denote)
    (aOut : Bool) :
    simulateQ (primElimL sigAndDdhSpec P)
        ((gdh1KeyKindFinishC S b).eval (.cons sK (.cons aOut .nil))) =
      simulateQ (primElimL sigAndDdhSpec P)
        ((gdh1KeyKindFinishCH S b).eval (.cons (liftKG P sK) (.cons aOut .nil))) := by
  obtain ⟨stL, sh, rfl⟩ := exists_embed sK
  rw [liftKG_embed]
  rcases stL with ⟨⟨⟨pa, sm⟩, sigB⟩, rest⟩
  simp only [gdh1KeyKindFinishC, gdh1KeyKindFinishCH, runAt2_eval, Expr.eval, Expr.v0, Expr.v1,
    Env.get]
  have hE1 : (Env.cons (embedVal gdh1KeyActiveStateTy (((pa, sm), sigB), rest)).1.1
      (.cons aOut .nil) : Env [embedTy gdhStateTy, .bool]) =
      embedEnv (.cons (pa, sm) (.cons aOut .nil) : Env [gdhStateTy, .bool]) := rfl
  have hE2 : (Env.cons (embedVal gdh1KeyActiveStateTy (liftAS P (((pa, sm), sigB), rest))).1.1
      (.cons aOut .nil) : Env [embedTy gdhStateTy, .bool]) =
      embedEnv (.cons (pa, liftSm P sm) (.cons aOut .nil) : Env [gdhStateTy, .bool]) := rfl
  rw [hE1, hE2, gdhLift1Key_valid.liftGdhAtomic_eval _ (gdhFinishK_unsupported S _) _,
    gdhLift1Key_valid.liftGdhAtomic_eval _ (gdhFinishKH_unsupported S _) _, simulateQ_map,
    simulateQ_map, simulateQ_primElimL_liftGdhToSign, simulateQ_primElimL_liftGdhToSign,
    gdhFinishK_refine]

private theorem embedVal_unit_prod {τ : PT} (r : (Ty.prod .unit τ).denote) :
    embedVal (.prod .unit τ) r = (r.1, embedVal τ r.2) := rfl

/-- The shared init produces `liftKG`-fixed states. -/
theorem gdh1KeyKindInit_fixed (b : QueryBudget) (uv : (Ty.prod (PB 32) (PB 32)).denote) :
    Prod.map id (liftKG P) <$> (gdh1KeyKindInitC S b).eval (.cons uv .nil) =
      (gdh1KeyKindInitC S b).eval (.cons uv .nil) := by
  have hEnv :
      (Env.cons uv .nil : Env [.prod (PB 32) (PB 32)]) =
        embedEnv (.cons (projVal (.prod (B 32) (B 32)) uv) .nil : Env [.prod (B 32) (B 32)]) := by
    simp [embedEnv, embedVal_projVal]
  have hEvalK :
      (gdh1KeyKindInitC S b).eval (.cons uv .nil) =
        (fun r => (r.1, (embedVal gdh1KeyActiveStateTy r.2, (emptyFgShadowE (Γ := [])).eval .nil))) <$>
          (gdh1KeyKindBaseInit S b).eval (.cons (projVal (.prod (B 32) (B 32)) uv) .nil) := by
    simp only [gdh1KeyKindInitC, Comp.eval, hEnv]
    rw [mapComp_eval tlSigDdhKeyInd (gdh1KeyKindBaseInit S b) (gdh1KeyKindBaseInit_unsupported S b)]
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind,
      embedVal_unit_prod, emptyFgShadowE, avlEmptyE, dfltB192E, dfltDrKeyE,
      KeyIndGapDhK.dfltFgRoValE, Expr.eval, Env.get]
  rw [hEvalK, Functor.map_map, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  refine bind_congr_support _ _ _ fun r hr => ?_
  simp only [gdh1KeyKindBaseInit, letV, bindV, Comp.eval, liftGdhComp_eval, mem_support_bind_iff,
    mem_support_pure_iff] at hr
  obtain ⟨_, rfl, pa, _, secb, _, rfl⟩ := hr
  simp only [Function.comp_apply, Prod.map_apply, id_eq]
  rfl

private theorem chooseArm2C_pres {Γ₁ Δ : List PT} {α : PT} [Ext Γ₁ Δ]
    (uv : Var Γ₁ (.prod (B 32) (B 32))) (w1 w2 : ℕ)
    (c1 c2 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'], Comp pqxdhOps pqGapDhIface Δ' α)
    (Q : α.denote → Prop) (uvVal : (Ty.prod (B 32) (B 32) : PT).denote)
    (hc1 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'] (ρ : Env Δ'), (v uv).eval ρ = uvVal →
      ∀ r ∈ support (c1.eval ρ), Q r)
    (hc2 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'] (ρ : Env Δ'), (v uv).eval ρ = uvVal →
      ∀ r ∈ support (c2.eval ρ), Q r)
    (env : Env Δ) (huv : (v uv).eval env = uvVal) :
    ∀ r ∈ support ((chooseArm2C (Γ₁ := Γ₁) w1 w2 c1 c2).eval env), Q r := by
  unfold chooseArm2C
  split_ifs
  · exact hc2 env huv
  · exact hc1 env huv
  · simp only [bindV]
    refine supp_bind _ _ _ fun _ => supp_ite _ _ _ _
      (hc1 _ (by simpa [v_eval_cons'] using huv))
      (hc2 _ (by simpa [v_eval_cons'] using huv))

private theorem initParams1KeyKindC_inv (b : QueryBudget) {Γ₁ Δ : List PT} [Ext Γ₁ Δ]
    (uv : Var Γ₁ (.prod (B 32) (B 32))) (env : Env Δ)
    (pa : paramsTy.denote) (hpa : pa ∈ support ((initParams1KeyKindC S b uv).eval env))
    (hUV : (∃ u, ((v uv).eval env).1 = P.x25519Base u) ∧
      (∃ v0, ((v uv).eval env).2 = P.x25519Base v0)) :
    (∃ u0, pa.1 = P.x25519Base u0) ∧
    (∃ v0, pa.2.1 = P.x25519Base v0) ∧
    (∃ up0, pa.2.2.1 = P.x25519Base up0) := by
  revert pa hpa
  unfold initParams1KeyKindC
  split_ifs
  · exact supp_ret _ _ ⟨hUV.1, hUV.2, hUV.1⟩
  · refine chooseArm2C_pres uv _ _ _ _ _ ((v uv).eval env)
      (fun ρ hρ => chooseArm2C_pres uv _ _ _ _ _ ((v uv).eval env)
        (fun ρ1 hρ1 => by
          split_ifs
          · exact supp_ret _ _ (by simp only [paMk, Expr.eval]; rw [hρ1]; exact ⟨hUV.1, hUV.2, hUV.1⟩)
          · simp only [bindV]
            refine supp_bind _ _ _ fun _ => supp_bind _ _ _ fun _ => supp_ret _ _ ?_
            simp only [paMk, Expr.eval, v_eval_cons']; rw [hρ1]; exact ⟨hUV.1, hUV.2, hUV.1⟩)
        (fun ρ2 hρ2 => by
          split_ifs
          · exact supp_ret _ _ (by simp only [paMk, Expr.eval]; rw [hρ2]; exact ⟨hUV.1, hUV.2, hUV.1⟩)
          · simp only [bindV]
            refine supp_bind _ _ _ fun _ => supp_bind _ _ _ fun _ => supp_ret _ _ ?_
            simp only [paMk, Expr.eval, v_eval_cons']; rw [hρ2]; exact ⟨hUV.1, hUV.2, hUV.1⟩)
        ρ hρ)
      (fun ρ hρ => chooseArm2C_pres uv _ _ _ _ _ ((v uv).eval env)
        (fun ρ3 hρ3 => by
          split_ifs
          · exact supp_ret _ _ (by simp only [paMk, Expr.eval]; rw [hρ3]; exact ⟨hUV.2, hUV.1, hUV.1⟩)
          · simp only [bindV]
            refine supp_bind _ _ _ fun _ => supp_bind _ _ _ fun _ => supp_ret _ _ ?_
            simp only [paMk, Expr.eval, v_eval_cons']; rw [hρ3]; exact ⟨hUV.2, hUV.1, hUV.1⟩)
        (fun ρ4 hρ4 => by
          split_ifs
          · exact supp_ret _ _ (by simp only [paMk, Expr.eval]; rw [hρ4]; exact ⟨hUV.1, hUV.2, hUV.1⟩)
          · simp only [bindV]
            refine supp_bind _ _ _ fun _ => supp_bind _ _ _ fun _ => supp_ret _ _ ?_
            simp only [paMk, Expr.eval, v_eval_cons']; rw [hρ4]; exact ⟨hUV.1, hUV.2, hUV.1⟩)
        ρ hρ)
      env rfl

theorem gdh1KeyKindInit_inv (b : QueryBudget) (uv : (Ty.prod (PB 32) (PB 32)).denote)
    (hUV : (∃ u, uv.1 = P.x25519Base u) ∧ (∃ v0, uv.2 = P.x25519Base v0)) :
    ∀ as' ∈ support (simulateQ (primElimL sigAndDdhSpec P)
        ((gdh1KeyKindInitC S b).eval (.cons uv .nil))),
      GdhKindBaseInv P as'.2 := by
  intro as' has'
  have hr0 := mem_support_simulateQ _ _ has'
  have hEnv :
      (Env.cons uv .nil : Env [.prod (PB 32) (PB 32)]) =
        embedEnv (.cons (projVal (.prod (B 32) (B 32)) uv) .nil : Env [.prod (B 32) (B 32)]) := by
    simp [embedEnv, embedVal_projVal]
  simp only [gdh1KeyKindInitC, Comp.eval, hEnv] at hr0
  rw [mapComp_eval tlSigDdhKeyInd (gdh1KeyKindBaseInit S b) (gdh1KeyKindBaseInit_unsupported S b)]
    at hr0
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind,
    embedVal_unit_prod, Expr.eval, Env.get, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hr0
  obtain ⟨r, hr, rfl⟩ := hr0
  rw [gdhKindBaseInv_embed]
  simp only [gdh1KeyKindBaseInit, letV, bindV, Comp.eval, pure_bind, liftGdhComp_eval,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
  obtain ⟨pa, hpa, secb, _, rfl⟩ := hr
  have hpaInv := initParams1KeyKindC_inv P S b _ _ pa (liftGdhToSign_support_mem hpa) hUV
  exact ⟨hpaInv.1, hpaInv.2.1, hpaInv.2.2,
    by simp [KeyIndGapDhKHHandlerRefine.SimBaseInv, KeyIndGapDhKHLegRefine.BaseKeysInv,
        emptySimE, emptyStE, smMk, Expr.eval]⟩

end Atomic

/-! ## Program-level refinement -/

section Program

variable (P : Primitives) (S : Setup) (b : QueryBudget)

/-- **Advantage side** (`gdh`): the hoisted and unhoisted Gap-DH programs are related by
`CoinDropRel` after pure primitive elimination on challenger base-point inputs. -/
theorem fgKeyInd1KeyGapDhKindAtomicProgH_elim (hP : CryptoWellFormedPrimitivesδ P)
    (A : (Ty.unit : Ty pqAtomicSig).denote →
      OracleComp (unifSpec + _root_.SignalPqxdh.keyIndSpec S) (Ty.bool : Ty pqAtomicSig).denote)
    (x : (Ty.prod (PB 32) (PB 32) : Ty pqAtomicSig).denote)
    (hUV : (∃ u, x.1 = P.x25519Base u) ∧ (∃ v0, x.2 = P.x25519Base v0)) :
    CoinDropRel
      (simulateQ (primElimL sigAndDdhSpec P) ((fgKeyInd1KeyGapDhKindAtomicProgH S b).eval A x))
      (simulateQ (primElimL sigAndDdhSpec P) ((fgKeyInd1KeyGapDhKindAtomicProg S b).eval A x)) := by
  have hSim : CoinDropSimUnder (primElimL sigAndDdhSpec P) (fgKeyInd1KeyGapDhKindAtomicProg S b)
      (fgKeyInd1KeyGapDhKindAtomicProgH S b) (liftKG P) x (GdhKindBaseInv P) := by
    refine ⟨⟨?_, gdh1KeyKindInit_inv P S b x hUV⟩,
      fun s' t hInv => ?_,
      fun s' aOut _ => CoinDropRel.of_eq (gdh1KeyKindFinish_ref P S b s' aOut).symm⟩
    · dsimp only [fgKeyInd1KeyGapDhKindAtomicProgH, fgKeyInd1KeyGapDhKindAtomicProg]
      rw [← simulateQ_map, gdh1KeyKindInit_fixed P S b x]
      exact .refl _
    · exact gdh1KeyKindHandleCH_ref P S hP b s' t hInv
  exact hSim.eval_rel _ A

end Program

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHProgRefine
