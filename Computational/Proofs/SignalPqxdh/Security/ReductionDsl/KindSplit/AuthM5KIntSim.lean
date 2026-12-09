/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntSimA
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntSimS
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntSimB
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfHmacMu
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfSharedEval

/-!
# Combined 3-Arm Simulation for `prfHmacM5_1KeyKindProg`

Combines `AuthM5KIntSimA` (Branch A), `AuthM5KIntSimS` (SendTag), and `AuthM5KIntSimB` (Branch B)
with the clamped single-index init (`prfHmacM5InitC`) to prove exact `OracleComp PrfHmacSimSpec Bool`
equality:

- `prfHmacM5_1KeyKindProg_eval_eq`:
  `(prfHmacM5_1KeyKindProg S b).eval (fun _ => A.1.run) () = prfHmacM5ClampedRun S b A`
- `prfHmacM5_1KeyKindDslAdv`: packages `prfHmacM5_1KeyKindProg S b` as a `PrfHmacAdv`
  with `q_prf = S.N_recv_tot + 1` and `q_prim = primQueryBudget S b`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntSim

open OracleSpec OracleComp
open _root_.SignalPqxdh (Setup QueryBudget AuthAdversary BoundedAdv PrfHmacAdv)
open _root_.SignalPqxdh.Costed (authCodec pqPrfHmacIface)
open _root_.SignalPqxdh.LegacyCosted (pqxdhOps hmacPrfOracle PTag PSamp B)
open _root_.SignalPqxdh.Security (PrfHmacSimSpec primQueryBudget
  prfHmacUnif prfAfterRun prfHmacOfMuRunAt prfHmacOfMuRunAt_eq prfMuRun prfMuRun_pure prfHmacFinish
  unifMu runWithMuStep)
open _root_.SignalPqxdh.Security.FgGapDh (sampleIndexRange)
open _root_.Proofs.SignalPqxdh.Security (
  AuthM5State AuthM5MuAState AuthM5MonBState AuthM5PrfBState
  aeadMuIntReductionAuthM5_A prfHmacSendTagArm prfHmacBArm stepAuthM5MuAPrim)
open _root_.ReductionDsl (Ty Var Expr Comp Env CostedReduction handlerImpl pqAtomicOps)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  embedTy embedVal tlPrfHmac mapComp mapComp_eval comp_queries_zero_of_zero)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (
  emptyRoBothAvlE)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext v bindV letV natLt sampleChal
  eval_letC Ext.step_wk Ext.refl_wk Env.get_zero Env.get_succ natLt_expr_eval
  pqChalIface_liftP_eq)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac (
  prfMuRun_bind prfMuRun_embedPrimMu)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  authM5StateTy authM5StateToVal emptyAuthM5StateE)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt (
  intArmMA intArmMS intArmMB intArmStateTy intShadowStTy
  armAStToVal armSStToVal armBStToVal
  armAMk armSMk armBMk
  m5IntInitLegC prfHmacM5InitC prfHmacM5HandleC prfHmacM5FinishC prfHmacM5_1KeyKindProg)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntSimA (
  tlPrfHmac_unsupportedW_zero prfHmacM5_branchA_eval)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntSimS (
  prfHmacM5_branchS_eval)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntSimB (
  prfHmacM5_branchB_eval)

/-! ## Section 1: Clamped Reference Program and `PrfHmacAdv` Wrapper -/

/-- Clamped 3-arm `PrfHmac` oracle computation matching `prfHmacM5_1KeyKindProg S b`. -/
@[expose] def prfHmacM5ClampedRun (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) : OracleComp PrfHmacSimSpec Bool :=
  let mA := intArmMA S b
  let mS := intArmMS S b
  let mB := intArmMB S b
  prfHmacUnif (sampleIndexRange (mA + mS + mB)) >>= fun idx =>
    if idx < mA then
      prfAfterRun idx (aeadMuIntReductionAuthM5_A S b A)
    else if idx < mA + mS then
      prfHmacSendTagArm S (idx - mA) A.1
    else
      prfHmacBArm S (idx - mA - mS) A.1

/-- Kind-split Audit M5 3-arm `PrfHmacAdv` induced by `prfHmacM5_1KeyKindProg S b`. -/
@[expose] def prfHmacM5_1KeyKindDslAdv (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) : PrfHmacAdv where
  run    := (prfHmacM5_1KeyKindProg S b).eval (fun _ => A.1.run) ()
  q_prf  := S.N_recv_tot + 1
  q_prim := primQueryBudget S b

/-! ## Section 2: Init Evaluation and Branch-A Unfolding -/

private theorem sampleChal_prfHmac_bool_eval {Γ : List PT} (env : Env Γ) :
    (sampleChal (C := hmacPrfOracle) .bool).eval env = prfHmacUnif ($ᵗ Bool) := by
  simp only [sampleChal, Comp.eval, prfHmacUnif]; rfl

private theorem sampleChal_prfHmac_index_eval {Γ : List PT} (N : ℕ) (env : Env Γ) :
    (sampleChal (C := hmacPrfOracle) (.index N)).eval env =
      prfHmacUnif (sampleIndexRange N) :=
  pqChalIface_liftP_eq (C := hmacPrfOracle) (sampleIndexRange N)

private theorem m5IntInitLegC_eval (S : Setup) (b : QueryBudget) :
    (m5IntInitLegC S b).eval (.cons () .nil) =
      (let mA := intArmMA S b
       let mS := intArmMS S b
       let mB := intArmMB S b
       prfHmacUnif (sampleIndexRange (mA + mS + mB)) >>= fun idx =>
       prfHmacUnif ($ᵗ Bool) >>= fun secb =>
       pure ((), (authM5StateToVal (AuthM5State.empty S secb),
         if idx < mA then
           .inl (armAStToVal idx (AuthM5MuAState.empty S secb) {})
         else if idx < mA + mS then
           .inr (.inl (armSStToVal (idx - mA) (AuthM5MonBState.empty S secb)))
         else
           .inr (.inr (armBStToVal (idx - mA - mS) (AuthM5PrfBState.empty S secb)))))) := by
  unfold m5IntInitLegC
  dsimp only
  simp only [bindV, letV, eval_letC, Comp.eval, sampleChal_prfHmac_index_eval,
    sampleChal_prfHmac_bool_eval]
  refine bind_congr fun idx => bind_congr fun secb => ?_
  have hLt1 : (natLt (v (.zero : Var [.nat, .unit] .nat)) (.nat (intArmMA S b))).eval
      (.cons secb (.cons idx (.cons () .nil)) : Env [.bool, .nat, .unit]) =
      decide (idx < intArmMA S b) := by
    rw [natLt_expr_eval]
    simp [v, Ext.step_wk, Ext.refl_wk, Expr.eval, Env.get_zero, Env.get_succ]
  have hLt2 : (natLt (v (.zero : Var [.nat, .unit] .nat)) (.nat (intArmMA S b + intArmMS S b))).eval
      (.cons secb (.cons idx (.cons () .nil)) : Env [.bool, .nat, .unit]) =
      decide (idx < intArmMA S b + intArmMS S b) := by
    rw [natLt_expr_eval]
    simp [v, Ext.step_wk, Ext.refl_wk, Expr.eval, Env.get_zero, Env.get_succ]
  simp only [Expr.eval, hLt1, hLt2]
  by_cases h1 : idx < intArmMA S b
  · simp only [h1, decide_true, ↓reduceIte]
    simp only [v, Ext.step_wk, Ext.refl_wk, Expr.eval, Env.get_zero, Env.get_succ]
    rfl
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : idx < intArmMA S b + intArmMS S b
    · simp only [h2, decide_true, ↓reduceIte]
      simp only [v, Ext.step_wk, Ext.refl_wk, Expr.eval, Env.get_zero, Env.get_succ]
      rfl
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
      simp only [v, Ext.step_wk, Ext.refl_wk, Expr.eval, Env.get_zero, Env.get_succ]
      rfl

private theorem prfHmacM5InitC_eval (S : Setup) (b : QueryBudget) :
    (prfHmacM5InitC S b).eval (.cons () .nil) =
      (let mA := intArmMA S b
       let mS := intArmMS S b
       let mB := intArmMB S b
       prfHmacUnif (sampleIndexRange (mA + mS + mB)) >>= fun idx =>
       prfHmacUnif ($ᵗ Bool) >>= fun secb =>
       pure ((),
         ((embedVal authM5StateTy (authM5StateToVal (AuthM5State.empty S secb)),
           emptyRoBothAvlE.eval (.nil : Env [])),
          embedVal intArmStateTy
            (if idx < mA then
              .inl (armAStToVal idx (AuthM5MuAState.empty S secb) {})
             else if idx < mA + mS then
              .inr (.inl (armSStToVal (idx - mA) (AuthM5MonBState.empty S secb)))
             else
              .inr (.inr (armBStToVal (idx - mA - mS) (AuthM5PrfBState.empty S secb))))))) := by
  unfold prfHmacM5InitC
  simp only [Comp.eval]
  have hMap : (mapComp tlPrfHmac (m5IntInitLegC S b)).eval (.cons () .nil) =
      embedVal (.prod .unit (.prod authM5StateTy intArmStateTy)) <$>
        (m5IntInitLegC S b).eval (.cons () .nil) :=
    mapComp_eval tlPrfHmac (m5IntInitLegC S b)
      (comp_queries_zero_of_zero tlPrfHmac_unsupportedW_zero _) (.cons () .nil)
  refine (congrArg (fun m => m >>= _) (hMap.trans (congrArg _ (m5IntInitLegC_eval S b)))).trans ?_
  dsimp only
  refine (bind_map_left _ _ _).trans ?_
  refine (bind_assoc _ _ _).trans ?_
  refine bind_congr fun idx => ?_
  refine (bind_assoc _ _ _).trans ?_
  refine bind_congr fun secb => ?_
  refine (pure_bind _ _).trans ?_
  rfl

private theorem prfAfterRun_muA_eq (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (jt : ℕ) :
    prfAfterRun jt (aeadMuIntReductionAuthM5_A S b A) =
      (prfHmacUnif ($ᵗ Bool) >>= fun secb =>
        prfMuRun jt (runWithMuStep (stepAuthM5MuAPrim S) A.1.run (AuthM5MuAState.empty S secb)) {} >>=
          fun (_, st) =>
            prfHmacFinish jt st.pending (st.pending.map (fun e => (e.1, e.2.1))).dedup >>=
              fun hit => pure (st.bad || hit)) := by
  unfold prfAfterRun
  rw [prfHmacOfMuRunAt_eq]
  unfold aeadMuIntReductionAuthM5_A
  dsimp only
  rw [prfMuRun_bind]
  have hUnif : prfMuRun jt (unifMu ($ᵗ Bool)) {} =
      (fun secb => (secb, ({} : _root_.SignalPqxdh.Security.PrfHmacMuState))) <$>
        prfHmacUnif ($ᵗ Bool) := by
    exact prfMuRun_embedPrimMu jt (_root_.SignalPqxdh.Security.embedUnif ($ᵗ Bool)) {}
  rw [hUnif, bind_map_left, bind_assoc]
  refine bind_congr fun secb => ?_
  rw [prfMuRun_bind, bind_assoc]
  refine bind_congr fun p => ?_
  simp only [prfMuRun_pure, pure_bind]

/-! ## Section 3: Main Combined Simulation Theorem -/

/-- Exact oracle-computation equality between `(prfHmacM5_1KeyKindProg S b).eval` and the
    clamped 3-arm `prfHmacM5ClampedRun S b A`. -/
theorem prfHmacM5_1KeyKindProg_eval_eq (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    (prfHmacM5_1KeyKindProg S b).eval (fun _ => A.1.run) () =
      prfHmacM5ClampedRun S b A := by
  unfold CostedReduction.eval CostedReduction.impl prfHmacM5_1KeyKindProg prfHmacM5ClampedRun
  dsimp only
  refine (congrArg (fun m => m >>= _) (prfHmacM5InitC_eval S b)).trans ?_
  dsimp only
  refine (bind_assoc _ _ _).trans ?_
  refine bind_congr fun idx => ?_
  split_ifs with h1 h2
  · rw [prfAfterRun_muA_eq]
    refine (bind_assoc _ _ _).trans ?_
    refine bind_congr fun secb => ?_
    refine (pure_bind _ _).trans ?_
    exact prfHmacM5_branchA_eval S b A idx secb
  · unfold prfHmacSendTagArm
    refine (bind_assoc _ _ _).trans ?_
    refine bind_congr fun secb => ?_
    refine (pure_bind _ _).trans ?_
    exact prfHmacM5_branchS_eval S b A (idx - intArmMA S b) secb
  · unfold prfHmacBArm
    refine (bind_assoc _ _ _).trans ?_
    refine bind_congr fun secb => ?_
    refine (pure_bind _ _).trans ?_
    exact prfHmacM5_branchB_eval S b A (idx - intArmMA S b - intArmMS S b) secb

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntSim
