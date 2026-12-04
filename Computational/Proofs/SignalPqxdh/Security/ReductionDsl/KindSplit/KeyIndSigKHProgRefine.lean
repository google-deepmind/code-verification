/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndSigKHHandlerRefine -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHProgRefine -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.StepSimUnder -- proof-setup: allow-public-import

/-!
# Program-Level Refinement of the Hoisted One-Key Sig Kind Reduction (E8 lane A1)

Under `primElimL sigAndDdhSpec P`, `sigKeyInd1KeyKindAtomicProgH` and
`sigKeyInd1KeyKindAtomicProg` are related by `CoinDropRel` on challenger base-point inputs.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndSigKHProgRefine

open OracleSpec OracleComp
open _root_.SignalPqxdh (Primitives CryptoWellFormedPrimitivesδ Setup QueryBudget KeyIndQuery
  sigAndDdhSpec)
open _root_.ReductionDsl (Ty Var Expr Comp Env pqAtomicSig pqAtomicOps pqKeyIndCodec PB)
open _root_.SignalPqxdh.LegacyCosted (pqxdhOps B)
open Computational.Proofs.SignalPqxdh.AtomicLift (
  embedTy embedVal projVal embedEnv embedVal_projVal mapComp_eval tlSigDdhKeyInd)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (PT bindV emptySimE emptyStE smMk s1Mk)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (sig1KeyActiveStTy)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (
  sig1KeyActiveKindStTy sig1KeyKindInitC sig1KeyKindFinishC sig1KeyKindHandleC
  sigKeyInd1KeyKindAtomicProg sig1KeyKindBaseInit sig1KeyKindBaseInit_unsupported
  sig1KeyKindBaseFinish sig1KeyKindBaseFinish_unsupported)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (
  sig1KeyKindHandleCH sigKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (
  avlEmptyE dfltB192E dfltDrKeyE)
open Computational.Proofs.ReductionDsl.StepSim (bind_congr_support mem_support_simulateQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (
  emptyFgShadowE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKSimBase (
  runAt2_eval)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (primElimL)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHLegRefine (
  CoinDropRel)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHProgRefine (
  CoinDropSimUnder)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndSigKHHandlerRefine (
  liftKS liftKSR liftKS_embed exists_embed SigKindBaseInv sigKindBaseInv_embed
  sig1KeyKindHandleCH_ref)

section Atomic

variable (P : Primitives) (S : Setup)

/-- `hFinish`: the shared finish ignores the Gap-DH simulator, so it is `liftKS`-invariant. -/
theorem sig1KeyKindFinish_fixed (sK : sig1KeyActiveKindStTy.denote) (aOut : Bool) :
    sig1KeyKindFinishC.eval (.cons (liftKS P sK) (.cons aOut .nil)) =
      sig1KeyKindFinishC.eval (.cons sK (.cons aOut .nil)) := by
  obtain ⟨stL, sh, rfl⟩ := exists_embed sK
  rw [liftKS_embed]
  simp only [sig1KeyKindFinishC, runAt2_eval, Expr.eval, Env.get]
  have hE : ∀ s : sig1KeyActiveStTy.denote,
      (Env.cons (embedVal sig1KeyActiveStTy s) (.cons aOut .nil) :
          Env [embedTy sig1KeyActiveStTy, .bool]) =
        embedEnv (.cons s (.cons aOut .nil) : Env [sig1KeyActiveStTy, .bool]) := fun _ => rfl
  rw [hE, hE, mapComp_eval tlSigDdhKeyInd sig1KeyKindBaseFinish sig1KeyKindBaseFinish_unsupported,
    mapComp_eval tlSigDdhKeyInd sig1KeyKindBaseFinish sig1KeyKindBaseFinish_unsupported]
  rcases stL with ⟨tp, ⟨sm, rest⟩⟩
  rfl

private theorem embedVal_unit_prod {τ : PT} (r : (Ty.prod .unit τ).denote) :
    embedVal (.prod .unit τ) r = (r.1, embedVal τ r.2) := rfl

/-- The shared init produces `liftKS`-fixed states. -/
theorem sig1KeyKindInit_fixed (b : QueryBudget) (pk : (PB 32).denote) :
    Prod.map id (liftKS P) <$> (sig1KeyKindInitC S b).eval (.cons pk .nil) =
      (sig1KeyKindInitC S b).eval (.cons pk .nil) := by
  have hEnv :
      (Env.cons pk .nil : Env [PB 32]) =
        embedEnv (.cons (projVal (B 32) pk) .nil : Env [B 32]) := by
    simp [embedEnv, embedVal_projVal]
  have hEvalK :
      (sig1KeyKindInitC S b).eval (.cons pk .nil) =
        (fun r => (r.1, (embedVal sig1KeyActiveStTy r.2,
            (emptyFgShadowE (Γ := [])).eval .nil))) <$>
          (sig1KeyKindBaseInit S b).eval (.cons (projVal (B 32) pk) .nil) := by
    simp only [sig1KeyKindInitC, Comp.eval, hEnv]
    rw [mapComp_eval tlSigDdhKeyInd (sig1KeyKindBaseInit S b) (sig1KeyKindBaseInit_unsupported S b)]
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind,
      embedVal_unit_prod, emptyFgShadowE, avlEmptyE, dfltB192E, dfltDrKeyE,
      KeyIndGapDhK.dfltFgRoValE, Expr.eval, Env.get]
  rw [hEvalK, Functor.map_map, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  refine bind_congr_support _ _ _ fun r hr => ?_
  simp only [sig1KeyKindBaseInit, bindV, Comp.eval, mem_support_bind_iff,
    mem_support_pure_iff] at hr
  obtain ⟨_, _, _, _, rfl⟩ := hr
  simp only [Function.comp_apply, Prod.map_apply, id_eq]
  rw [liftKS_embed]
  rfl

theorem sig1KeyKindInit_inv (b : QueryBudget) (pk : (PB 32).denote)
    (hpk : ∃ sk, pk = P.x25519Base sk) :
    ∀ as' ∈ support (simulateQ (primElimL sigAndDdhSpec P)
        ((sig1KeyKindInitC S b).eval (.cons pk .nil))),
      SigKindBaseInv P as'.2 := by
  intro as' has'
  have hr0 := mem_support_simulateQ _ _ has'
  have hEnv :
      (Env.cons pk .nil : Env [PB 32]) =
        embedEnv (.cons (projVal (B 32) pk) .nil : Env [B 32]) := by
    simp [embedEnv, embedVal_projVal]
  simp only [sig1KeyKindInitC, Comp.eval, hEnv] at hr0
  rw [mapComp_eval tlSigDdhKeyInd (sig1KeyKindBaseInit S b) (sig1KeyKindBaseInit_unsupported S b)]
    at hr0
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind,
    embedVal_unit_prod, Expr.eval, Env.get, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hr0
  obtain ⟨r, hr, rfl⟩ := hr0
  rw [sigKindBaseInv_embed]
  simp only [sig1KeyKindBaseInit, bindV, Comp.eval, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at hr
  obtain ⟨_, _, _, _, rfl⟩ := hr
  refine ⟨hpk, ?_⟩
  simp [KeyIndGapDhKHHandlerRefine.SimBaseInv, KeyIndGapDhKHLegRefine.BaseKeysInv,
    emptySimE, emptyStE, smMk, Expr.eval]

end Atomic

/-! ## Program-level refinement -/

section Program

variable (P : Primitives) (S : Setup) (b : QueryBudget)

/-- **Advantage side** (`sig`): the hoisted and unhoisted sig programs are related by
`CoinDropRel` after pure primitive elimination on challenger base-point inputs. -/
theorem sigKeyInd1KeyKindAtomicProgH_elim (hP : CryptoWellFormedPrimitivesδ P)
    (A : (Ty.unit : Ty pqAtomicSig).denote →
      OracleComp (unifSpec + _root_.SignalPqxdh.keyIndSpec S) (Ty.bool : Ty pqAtomicSig).denote)
    (x : (PB 32 : Ty pqAtomicSig).denote) (hpk : ∃ sk, x = P.x25519Base sk) :
    CoinDropRel
      (simulateQ (primElimL sigAndDdhSpec P) ((sigKeyInd1KeyKindAtomicProgH S b).eval A x))
      (simulateQ (primElimL sigAndDdhSpec P) ((sigKeyInd1KeyKindAtomicProg S b).eval A x)) := by
  have hSim : CoinDropSimUnder (primElimL sigAndDdhSpec P) (sigKeyInd1KeyKindAtomicProg S b)
      (sigKeyInd1KeyKindAtomicProgH S b) (liftKS P) x (SigKindBaseInv P) := by
    refine ⟨⟨?_, sig1KeyKindInit_inv P S b x hpk⟩,
      fun s' t hInv => sig1KeyKindHandleCH_ref P S hP b s' t hInv,
      fun s' aOut _ =>
        CoinDropRel.of_eq (congrArg (simulateQ (primElimL sigAndDdhSpec P))
          (sig1KeyKindFinish_fixed P s' aOut))⟩
    dsimp only [sigKeyInd1KeyKindAtomicProgH, sigKeyInd1KeyKindAtomicProg]
    rw [← simulateQ_map, sig1KeyKindInit_fixed P S b x]
    exact .refl _
  exact hSim.eval_rel _ A

end Program

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndSigKHProgRefine
