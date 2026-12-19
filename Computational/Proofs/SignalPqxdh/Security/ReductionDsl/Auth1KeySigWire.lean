/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeySigStepBounds -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDhBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeySigEvalEq
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeySigSessionSplit
import Computational.Proofs.SignalPqxdh.Security.Auth1KeySigSigBound
import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeShCrProofs
import Computational.Proofs.ReductionDsl.Size
public import Computational.Proofs.SignalPqxdh.Security.ReductionsAuth1KeySig -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeySigBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeySigTotals
import Computational.Proofs.WordRAM.Compile.Auto.AstMetric
meta import Computational.Proofs.WordRAM.Compile.Auto.AstTactic

/-!
# One-Key `Auth` `GapSigEufCma` `ReductionDsl` Adversary Wiring

**Checked by Lean.** Defines `sigAuth1KeyDslAdv` from `sigAuth1KeyDslProg` and proves that it
equals the shallow reduction `sigReductionAuth1Key` with identical `GapSigEufCma` advantage and
`Bounded` compliance. Also establishes static step-cost, query-count, program-size, and output
block-size bounds for `sigAuth1KeyDslProg`.
-/

public section

set_option autoImplicit false

namespace SignalPqxdh.Security.ReductionDsl.AuthHs

open _root_.ReductionDsl hiding
  B PTag U32 bundleOfV bundleT bundleV dhSecretsT drKeyOfV drKeyT drKeyV hdrOfV hdrT hdrV
  keyIndCodec keyIndQT keyIndQenc keyIndRT keyIndRdec keyIndRenc pqPrimIface pqSigAndDdhIface
  sampleIndex sidT sidV
open SignalPqxdh SignalPqxdh.LegacyCosted SignalPqxdh.Security SignalPqxdh.Security.ReductionDsl
open Proofs.SignalPqxdh.Security
open OracleSpec OracleComp

/-- The context-generic `a1gStepC` bounds consumed by the sig program bounds. -/
structure A1gStepBounds (S : Setup) (K : Nat) : Prop where
  cost : A1gStepCostUB S K (365000 + 30000 * K + 10000 * S.N_dh)
  sig  : A1gStepQueries S K SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight 2
  ddh  : A1gStepQueries S K SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight (5 * K)
  prim : A1gStepQueries S K SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight (174 + S.N_dh * 30)

/-- The `ReductionDsl` one-key `Auth` `GapSigEufCma` adversary (definitionally `(R.eval).sig b A`
    whenever `R.sig b = sigAuth1KeyDslProg S b`). -/
@[expose] def sigAuth1KeyDslAdv (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) : GapSigEufCmaAdv where
  run pk := (sigAuth1KeyDslProg S b).eval (fun _ => A.1.run) pk
  q_sig := 2 * min S.N_spk_tot S.N_recv
  q_ddh := authGdhQueryBudget S b
  q_prim := gdhPrimQueryBudget S b

/-- The DSL adversary equals the shallow `sigReductionAuth1Key`. -/
theorem sigAuth1KeyDslAdv_eq (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    sigAuth1KeyDslAdv S b A = sigReductionAuth1Key S b A := by
  unfold sigAuth1KeyDslAdv sigReductionAuth1Key
  congr 1
  funext pk
  exact sigAuth1KeyProg_eval_eq S b A pk

theorem GapSigEufCma_sigAuth1KeyDslAdv (P : Primitives)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (S : Setup) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    GapSigEufCma P isValidDhTriple (sigAuth1KeyDslAdv S b A) =
      GapSigEufCma P isValidDhTriple (sigReductionAuth1Key S b A) := by
  rw [sigAuth1KeyDslAdv_eq]

theorem sigAuth1Key_sig_le (P : Primitives)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (S : Setup) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    GapSigEufCma P isValidDhTriple (sigReductionAuth1Key S b A) ≤
      GapSigEufCma P isValidDhTriple (sigAuth1KeyDslAdv S b A) :=
  (GapSigEufCma_sigAuth1KeyDslAdv P isValidDhTriple S b A).ge

theorem sigAuth1KeyDslProg_totalDdhQueries_le_of (S : Setup) (b : QueryBudget)
    (hG : A1gStepBounds S b.q_total) :
    (sigAuth1KeyDslProg S b).totalQueries
      SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight
      SignalPqxdh.LegacyCosted.samplerZeroQueryWeight b.q_total ≤
        5 * b.q_total ^ 2 + b.q_total + S.N_dh + S.N_sess_tot :=
  sigAuth1KeyProg_totalDdhQueries_le_of S b hG.ddh

private theorem isQueryBoundP_sigReductionAuth1Key_ddh (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (hG : A1gStepBounds S b.q_total) (pk : Bytes) :
    ((sigAuth1KeyDslProg S b).eval (fun _ => A.1.run) pk).IsQueryBoundP
      (fun q => isDdhChalQuery q = true) (authGdhQueryBudget S b) := by
  let B_quad := (4 * min b.q_ro b.q_total + min b.q_roRoot b.q_total) *
      min (min b.q_on b.q_total) S.N_sess_tot +
    3 * min (min b.q_on b.q_total) S.N_sess_tot * (min (min b.q_on b.q_total) S.N_sess_tot - 1)
  by_cases hLe : 5 * b.q_total ^ 2 ≤ B_quad
  · refine (sigAuth1KeyProg_ddhBounded S b.q_total b.q_total (fun _ => A.1.run)
        (authAdv_gameBound S b A) pk).mono
      (le_trans (sigAuth1KeyDslProg_totalDdhQueries_le_of S b hG) ?_)
    unfold authGdhQueryBudget
    dsimp only [B_quad] at hLe ⊢
    rw [Nat.min_eq_left hLe]
  · rw [sigAuth1KeyProg_eval_eq S b A pk]
    refine (isQueryBoundP_sigReductionAuth1Key_ddh_shallow S b A pk).mono ?_
    unfold authGdhQueryBudget
    dsimp only [B_quad] at hLe ⊢
    rw [Nat.min_eq_right (Nat.le_of_not_le hLe)]
    omega

theorem sigAuth1KeyDslAdv_bounded_of (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (hG : A1gStepBounds S b.q_total) :
    (sigAuth1KeyDslAdv S b A).Bounded :=
  ⟨fun pk => by dsimp only [sigAuth1KeyDslAdv]; rw [sigAuth1KeyProg_eval_eq S b A pk]
                exact isQueryBoundP_sigReductionAuth1Key_sig S b A pk,
   isQueryBoundP_sigReductionAuth1Key_ddh S b A hG,
   sigAuth1KeyProg_primBounded_gdhPrimQueryBudget S b.q_total b A⟩

theorem a1gStepBounds (S : Setup) (K : Nat) : A1gStepBounds S K where
  cost := fun st q => a1gStepC_costUB_le S K st q
  sig  := fun st q => a1gStepC_queries_sig_le S K st q
  ddh  := fun st q => a1gStepC_queries_ddh_le S K st q
  prim := fun st q => a1gStepC_queries_prim_le S K st q

/-- `sigAuth1KeyDslAdv` satisfies its declared `GapSigEufCmaAdv` query budgets. -/
theorem sigAuth1KeyDslAdv_bounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) : (sigAuth1KeyDslAdv S b A).Bounded :=
  sigAuth1KeyDslAdv_bounded_of S b A (a1gStepBounds S b.q_total)

section Auth1KeySigSizeAndWhen

open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (AstCostSpec astCompM astExprM)

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible] sigAndDdhOracle gapDhDdhOracle

private def a1sSzSpec {ι : Type} {T : OracleSpec ι} (I : Iface pqSig T) :
    AstCostSpec pqSig pqxdhOps I where
  cVar := 1; cUnit := 1; cBool := 1; cNat := bits
  cNone := 1; cNil := 1
  cOp := fun o => pqxdhOps.opSize o + 1
  cNot := 1; cFst := 1; cSnd := 1; cInl := 1; cInr := 1; cSome := 1; cLen := 1; cTconst := 1
  cMulK := bits; cDivK := bits; cModK := bits
  cAdd := 1; cSub := 1; cLt := 1; cEqN := 1; cAnd := 1; cPair := 1; cCons := 1
  cTake := 1; cTget := 1; cLetE := 1
  cAppendL := fun k => bits k + 1; cFindB := fun k => bits k + 1
  cAnyB := fun k => bits k + 1; cMapB := fun k => bits k + 1
  cIte := 1; cCaseOpt := 1; cCaseSum := 1; cTset := 1; cFoldrB := fun k => bits k + 1
  cRet := 1; cBind := 1; cCIte := 1; cCCaseOpt := 1; cCCaseSum := 1
  cSample := fun _ => 1; cQuery := fun _ => 1
  cIter := fun k => bits k + 1; cFindM := fun k => bits k + 1
  cAnyM := fun k => bits k + 1; cMapM := fun k => bits k + 1
  cConsumeFirstM := fun k => bits k + 1; cFoldM := fun k => bits k + 1

private theorem expr_size_eq_ast {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List (Ty pqSig)} {t : Ty pqSig} (e : Expr pqxdhOps Γ t) :
    e.size = astExprM (a1sSzSpec I) e := by
  induction e <;> simp only [Expr.size, astExprM, *] <;> dsimp only [a1sSzSpec] at * <;> omega

private theorem comp_size_le_ast {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps I Γ t) :
    c.size ≤ astCompM (a1sSzSpec I) c := by
  induction c <;>
    simp only [Comp.size, astCompM, ← expr_size_eq_ast, *] <;>
    dsimp only [a1sSzSpec] at * <;> omega

private theorem ast_liftBase {C : ChallengerOracle} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    astCompM (a1sSzSpec (pqChalIface C)) (KeyInd.liftBase (C := C) c) =
      astCompM (a1sSzSpec pqPrimIface) c := by
  induction c with
  | sample s e =>
    dsimp only [KeyInd.liftBase, astCompM, a1sSzSpec]
    exact congrArg (1 + ·) ((expr_size_eq_ast (I := pqChalIface C) e).symm.trans (expr_size_eq_ast e))
  | query g e =>
    dsimp only [KeyInd.liftBase, astCompM, a1sSzSpec]
    exact congrArg (1 + ·) ((expr_size_eq_ast (I := pqChalIface C) e).symm.trans (expr_size_eq_ast e))
  | _ => simp_all only [KeyInd.liftBase, astCompM, ← expr_size_eq_ast]; rfl

private theorem ast_liftChal {C : ChallengerOracle} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    astCompM (a1sSzSpec (pqChalIface C)) (Comp.liftChal (C := C) c) =
      astCompM (a1sSzSpec pqPrimIface) c := by
  induction c with
  | sample s e =>
    dsimp only [Comp.liftChal, astCompM, a1sSzSpec]
    exact congrArg (1 + ·) ((expr_size_eq_ast (I := pqChalIface C) e).symm.trans (expr_size_eq_ast e))
  | query g e =>
    dsimp only [Comp.liftChal, astCompM, a1sSzSpec]
    exact congrArg (1 + ·) ((expr_size_eq_ast (I := pqChalIface C) e).symm.trans (expr_size_eq_ast e))
  | _ => simp_all only [Comp.liftChal, astCompM, ← expr_size_eq_ast]; rfl

private theorem ast_liftGdhComp {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Γ t) :
    astCompM (a1sSzSpec _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface)
        (KeyInd1KeyGapDh.liftGdhComp c) =
      astCompM (a1sSzSpec pqGapDhIface) c := by
  induction c with
  | query g e =>
    rcases g with _ | u
    · dsimp only [KeyInd1KeyGapDh.liftGdhComp, astCompM, a1sSzSpec]
      exact congrArg (1 + ·)
        ((expr_size_eq_ast (I := _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface) e).symm.trans
          (expr_size_eq_ast e))
    · cases u
      dsimp only [KeyInd1KeyGapDh.liftGdhComp, astCompM, a1sSzSpec]
      exact congrArg (1 + ·)
        ((expr_size_eq_ast (I := _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface) e).symm.trans
          (expr_size_eq_ast e))
  | sample _ e =>
    dsimp only [KeyInd1KeyGapDh.liftGdhComp, astCompM, a1sSzSpec]
    exact congrArg (1 + ·)
      ((expr_size_eq_ast (I := _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface) e).symm.trans
        (expr_size_eq_ast e))
  | _ => simp_all only [KeyInd1KeyGapDh.liftGdhComp, astCompM, ← expr_size_eq_ast]; rfl

private theorem sigAuth1KeyProg_size_le_clamped (S : Setup) (K : Nat) :
    (sigAuth1KeyProg S K).size ≤
      123 * bits K + 49 * bits (min K S.N_dh) + bits (min K (min S.N_spk_tot S.N_recv)) + 21400 := by
  have hH : (a1sHandle2Dsl S K).size ≤ 123 * bits K + 49 * bits (min K S.N_dh) + 21100 := by
    refine (comp_size_le_ast _).trans ?_
    have _hLB := @ast_liftBase
    have _hLC := @ast_liftChal
    have _hLG := @ast_liftGdhComp
    have _hMin : K.min S.N_dh = min K S.N_dh := rfl
    auto_ast
  have hI : (a1sInit2Dsl S K).size ≤ bits (min K (min S.N_spk_tot S.N_recv)) + 200 := by
    refine (comp_size_le_ast _).trans ?_
    have _hMin : K.min (S.N_spk_tot.min S.N_recv) = min K (min S.N_spk_tot S.N_recv) := rfl
    have _hBits : bits (min K (min S.N_spk_tot S.N_recv)) =
        Nat.log 2 (min K (min S.N_spk_tot S.N_recv)) + 1 := rfl
    auto_ast
  have hF : a1sFinishDsl.size ≤ 100 := by
    refine (comp_size_le_ast _).trans ?_
    auto_ast
  change (a1sInit2Dsl S K).size + (a1sHandle2Dsl S K).size + a1sFinishDsl.size ≤ _
  omega

/-- Program-size bound for `sigAuth1KeyProg` independent of `S`. -/
theorem sigAuth1KeyProg_size_le_v2 (S : Setup) (K : Nat) :
    (sigAuth1KeyProg S K).size ≤ 173 * bits K + 21400 := by
  have h := sigAuth1KeyProg_size_le_clamped S K
  have hd : bits (min K S.N_dh) ≤ bits K := bits_mono (Nat.min_le_left _ _)
  have hb : bits (min K (min S.N_spk_tot S.N_recv)) ≤ bits K := bits_mono (Nat.min_le_left _ _)
  omega

theorem sigAuth1KeyDslProg_size_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (sigAuth1KeyDslProg S b).size ≤
      21400 + 195 * bits (_root_.SignalPqxdh.Security.stepCostBudget S b) := by
  unfold sigAuth1KeyDslProg
  have hP := sigAuth1KeyProg_size_le_v2 S b.q_total
  have hq : bits b.q_total ≤ bits (_root_.SignalPqxdh.Security.stepCostBudget S b) :=
    bits_mono (le_trans (by
      have := Nat.le_mul_of_pos_right (2 ^ 16 * (b.q_total + 1)) (show 0 < b.q_total + 1 by omega)
      omega)
      (_root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le
        _root_.SignalPqxdh.Security.two_pow_16_le_stepCostLead _ _))
  omega

end Auth1KeySigSizeAndWhen

end SignalPqxdh.Security.ReductionDsl.AuthHs
