/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKHArmsRefine -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKHLegsLift -- proof-setup: allow-public-import

/-!
# Arm- and Handler-Level Refinement of the Hoisted `KemShCr` Handlers (E8 lane A1)

Under `primElim0 P`, every arm of the hoisted handlers `shcrKindHandle{Post,Pre}CH` /
`shcrKindResumeCH` run on a `liftK`-lifted kind state equals the corresponding `KeyIndCoreK` arm
followed by `liftK` on the output state. The legs are shared verbatim (`KeyIndCoreKHLegsLift`); the
initiate/accept/resume arms compose the step refinements of `KeyIndCoreKHRefine`; the RO arm is
shared and reads only `stRo`/`roAvl`, which `liftK` leaves alone.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKHHandlerRefine

open OracleSpec OracleComp
open _root_.SignalPqxdh (Primitives Setup)
open _root_.ReductionDsl (Ty Var Expr Comp Env pqAtomicSig pqAtomicOps pqPrimIface pqKeyIndCodec PB)
open _root_.SignalPqxdh.LegacyCosted (pqxdhOps)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  embedTy embedVal projVal embedEnv mapComp embedVal_projVal projVal_embedVal mapComp_eval
  compRename compRename_eval
  tlPrimKeyInd keyIndUnsupportedPrimW finSidToNatExpr)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (aop)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (PT SCS shcrStTy initQTy accQTy pauseTy tryPauseC letV bindV)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (primElim0)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndHoistRefine (
  liftSt v_eval_cons' v_zero_eval')
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKHRefine (
  liftSc liftScs liftMid initFinishPreRo_congr shcrInitiatePreRo_refine shcrInitiatePostRo_refine tryPause_refine
  shcrResumePostRo_refine shcrAcceptPreRo_refine shcrAcceptPostRo_refine)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH (
  tryPauseHC shcrInitiatePreRoCH shcrInitiatePostRoCH shcrResumePostRoCH shcrAcceptPreRoCH
  shcrAcceptPostRoCH shcrInitArmPostKH shcrInitArmPreKH shcrAccArmPostKH shcrKindResumeCH
  shcrKindHandlePostCH shcrKindHandlePreCH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKHLegsLift (
  LegHyp sBytes32_eval shcrInitPrin1KeyLeg_lift shcrInitPrin2KeyLeg_lift shcrCorruptLeg_lift shcrGenOpkLeg_lift
  shcrTestLeg_lift shcrRevSessLeg_lift shcrRevDhLeg_lift shcrRegKeyLeg_lift shcrRevSpkLeg_lift
  shcrGenSpkLeg_lift shcrActiveGenSpkLeg_lift)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKHArmsRefine (
  liftK roShadowQueryC_eval_congr tryPauseHC_unsup shcrInitiatePreRoCH_unsup
  shcrInitiatePostRoCH_unsup shcrResumePostRoCH_unsup shcrAcceptPreRoCH_unsup
  shcrAcceptPostRoCH_unsup)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (
  finPairToNatE finTripleToNatE roShadowQueryC runAt2 runAt3 runAt4 runAt5 runAt6 shcrKindStTy shcrRoListAtomicE shcrLiftLegArmK
  shcrRoArmK shcrSetRoRespC roListLegacyTy roAvlTy shcrInitiatePreRoC shcrInitiatePostRoC
  shcrInitMidTy shcrAccMidTy shcrAcceptPreRoC shcrAcceptPostRoC shcrResumePreRoC shcrResumePostRoC
  shcrInitArmPostK shcrInitArmPreK shcrAccArmPostK wkTop3 shcrKindResumeC
  dispatchKeyIndQ shcrKindHandlePostC shcrKindHandlePreC shcrInitPrin1KeyLeg shcrInitPrin2KeyLeg
  shcrCorruptLeg shcrGenSpkLeg shcrActiveGenSpkLeg shcrGenOpkLeg shcrTestLeg shcrRevDhLeg
  shcrRevSessLeg shcrRegKeyLeg shcrRevSpkLeg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKSimBase (
  dispatchKeyIndQ_eval)
open _root_.SignalPqxdh (KeyIndQuery)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKSimBase (
  runAt2_eval runAt3_eval runAt4_eval runAt5_eval runAt6_eval stRoList)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKSimHelpers (
  shcrRoListAtomicE_eval shcrLiftLegArmK_eval_eq shcrSetRoRespC_unsup shcrInitiatePreRoC_unsup
  shcrInitiatePostRoC_unsup shcrResumePreRoC_unsup shcrResumePostRoC_unsup shcrAcceptPreRoC_unsup
  shcrAcceptPostRoC_unsup tryPauseC_unsup shcrInitPrin1KeyLeg_unsup shcrCorruptLeg_unsup
  shcrActiveGenSpkLeg_unsup shcrGenOpkLeg_unsup shcrTestLeg_unsup shcrRevDhLeg_unsup
  shcrRevSessLeg_unsup shcrRegKeyLeg_unsup shcrRevSpkLeg_unsup)

/-! ## `runAt*` over `mapComp` -/

section RunAt

variable {Γ : List (Ty pqAtomicSig)}

theorem runAt2_mapComp_eval {A B R : PT}
    (aE : Expr pqAtomicOps Γ (embedTy A)) (bE : Expr pqAtomicOps Γ (embedTy B))
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface [A, B] R)
    (hc : c.queries tlPrimKeyInd.unsupportedW (fun _ => 0) = 0) (ρ : Env Γ) :
    (runAt2 aE bE (mapComp tlPrimKeyInd c)).eval ρ =
      embedVal R <$> c.eval (.cons (projVal A (aE.eval ρ)) (.cons (projVal B (bE.eval ρ)) .nil)) := by
  rw [runAt2_eval, ← mapComp_eval tlPrimKeyInd c hc]; simp only [embedEnv, embedVal_projVal]

theorem runAt3_mapComp_eval {A B C R : PT}
    (aE : Expr pqAtomicOps Γ (embedTy A)) (bE : Expr pqAtomicOps Γ (embedTy B))
    (cE : Expr pqAtomicOps Γ (embedTy C))
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface [A, B, C] R)
    (hc : c.queries tlPrimKeyInd.unsupportedW (fun _ => 0) = 0) (ρ : Env Γ) :
    (runAt3 aE bE cE (mapComp tlPrimKeyInd c)).eval ρ =
      embedVal R <$> c.eval (.cons (projVal A (aE.eval ρ)) (.cons (projVal B (bE.eval ρ))
        (.cons (projVal C (cE.eval ρ)) .nil))) := by
  rw [runAt3_eval, ← mapComp_eval tlPrimKeyInd c hc]; simp only [embedEnv, embedVal_projVal]

theorem runAt4_mapComp_eval {A B C D R : PT}
    (aE : Expr pqAtomicOps Γ (embedTy A)) (bE : Expr pqAtomicOps Γ (embedTy B))
    (cE : Expr pqAtomicOps Γ (embedTy C)) (dE : Expr pqAtomicOps Γ (embedTy D))
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface [A, B, C, D] R)
    (hc : c.queries tlPrimKeyInd.unsupportedW (fun _ => 0) = 0) (ρ : Env Γ) :
    (runAt4 aE bE cE dE (mapComp tlPrimKeyInd c)).eval ρ =
      embedVal R <$> c.eval (.cons (projVal A (aE.eval ρ)) (.cons (projVal B (bE.eval ρ))
        (.cons (projVal C (cE.eval ρ)) (.cons (projVal D (dE.eval ρ)) .nil)))) := by
  rw [runAt4_eval, ← mapComp_eval tlPrimKeyInd c hc]; simp only [embedEnv, embedVal_projVal]

theorem runAt5_mapComp_eval {A B C D E R : PT}
    (aE : Expr pqAtomicOps Γ (embedTy A)) (bE : Expr pqAtomicOps Γ (embedTy B))
    (cE : Expr pqAtomicOps Γ (embedTy C)) (dE : Expr pqAtomicOps Γ (embedTy D))
    (eE : Expr pqAtomicOps Γ (embedTy E))
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface [A, B, C, D, E] R)
    (hc : c.queries tlPrimKeyInd.unsupportedW (fun _ => 0) = 0) (ρ : Env Γ) :
    (runAt5 aE bE cE dE eE (mapComp tlPrimKeyInd c)).eval ρ =
      embedVal R <$> c.eval (.cons (projVal A (aE.eval ρ)) (.cons (projVal B (bE.eval ρ))
        (.cons (projVal C (cE.eval ρ)) (.cons (projVal D (dE.eval ρ))
          (.cons (projVal E (eE.eval ρ)) .nil))))) := by
  rw [runAt5_eval, ← mapComp_eval tlPrimKeyInd c hc]; simp only [embedEnv, embedVal_projVal]

theorem runAt6_mapComp_eval {A B C D E F R : PT}
    (aE : Expr pqAtomicOps Γ (embedTy A)) (bE : Expr pqAtomicOps Γ (embedTy B))
    (cE : Expr pqAtomicOps Γ (embedTy C)) (dE : Expr pqAtomicOps Γ (embedTy D))
    (eE : Expr pqAtomicOps Γ (embedTy E)) (fE : Expr pqAtomicOps Γ (embedTy F))
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface [A, B, C, D, E, F] R)
    (hc : c.queries tlPrimKeyInd.unsupportedW (fun _ => 0) = 0) (ρ : Env Γ) :
    (runAt6 aE bE cE dE eE fE (mapComp tlPrimKeyInd c)).eval ρ =
      embedVal R <$> c.eval (.cons (projVal A (aE.eval ρ)) (.cons (projVal B (bE.eval ρ))
        (.cons (projVal C (cE.eval ρ)) (.cons (projVal D (dE.eval ρ))
          (.cons (projVal E (eE.eval ρ)) (.cons (projVal F (fE.eval ρ)) .nil)))))) := by
  rw [runAt6_eval, ← mapComp_eval tlPrimKeyInd c hc]; simp only [embedEnv, embedVal_projVal]

end RunAt

/-! ## Arm refinement predicate -/

section Arms

variable (P : Primitives) (S : Setup)

/-- Bind rule for refinements of the form `simulateQ m' = g <$> simulateQ m`. -/
theorem simQ_bind_ref {α α' β β' : Type}
    (m : OracleComp _root_.SignalPqxdh.PrimBaseSpec α)
    (m' : OracleComp _root_.SignalPqxdh.PrimBaseSpec α')
    (k : α → OracleComp _root_.SignalPqxdh.PrimBaseSpec β)
    (k' : α' → OracleComp _root_.SignalPqxdh.PrimBaseSpec β')
    (g : α → α') (F : β → β')
    (hm : simulateQ (primElim0 P) m' = g <$> simulateQ (primElim0 P) m)
    (hk : ∀ x, simulateQ (primElim0 P) (k' (g x)) = F <$> simulateQ (primElim0 P) (k x)) :
    simulateQ (primElim0 P) (m' >>= k') = F <$> simulateQ (primElim0 P) (m >>= k) := by
  simp only [simulateQ_bind, hm, bind_map_left, map_bind, hk]

/-- An arm of the hoisted handler refines the unhoisted one up to the output map `f`. -/
@[expose] def ArmRef {A R : Ty pqAtomicSig} (f : R.denote → R.denote)
    (c c' : Comp pqAtomicOps pqPrimIface [A, shcrKindStTy, (pqKeyIndCodec S).Q] R) : Prop :=
  ∀ a sK q, simulateQ (primElim0 P) (c'.eval (.cons a (.cons (liftK P sK) (.cons q .nil)))) =
    f <$> simulateQ (primElim0 P) (c.eval (.cons a (.cons sK (.cons q .nil))))

/-- The response-state output map. -/
@[expose] def liftKR : ((pqKeyIndCodec S).R).denote × shcrKindStTy.denote →
    ((pqKeyIndCodec S).R).denote × shcrKindStTy.denote :=
  Prod.map id (liftK P)

theorem projVal_liftK (sK : shcrKindStTy.denote) :
    projVal shcrStTy (liftK P sK).1 = liftSc P (projVal shcrStTy sK.1) := by
  simp only [liftK, projVal_embedVal]

theorem liftK_embed (rs : SCS.denote) (x : shcrKindStTy.denote) :
    liftK P (embedVal shcrStTy rs.2, x.2) = (embedVal shcrStTy (liftSc P rs.2), x.2) := by
  simp only [liftK, projVal_embedVal]

/-! ### Leg arms -/

theorem legArm_lift {A : Ty pqAtomicSig} {Pt : PT}
    (payE : Expr pqAtomicOps [A, shcrKindStTy, (pqKeyIndCodec S).Q] (embedTy Pt))
    (leg : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface [shcrStTy, Pt] SCS)
    (hUnsup : leg.queries tlPrimKeyInd.unsupportedW (fun _ => 0) = 0)
    (hLeg : ∀ env env' : Env [shcrStTy, Pt], LegHyp P env env' →
      leg.eval env' = liftScs P <$> leg.eval env)
    (hPay : ∀ a sK q, payE.eval (.cons a (.cons (liftK P sK) (.cons q .nil))) =
      payE.eval (.cons a (.cons sK (.cons q .nil))))
    (a : A.denote) (sK : shcrKindStTy.denote) (q : ((pqKeyIndCodec S).Q).denote) :
    (shcrLiftLegArmK S payE leg).eval (.cons a (.cons (liftK P sK) (.cons q .nil))) =
      liftKR P S <$> (shcrLiftLegArmK S payE leg).eval (.cons a (.cons sK (.cons q .nil))) := by
  have hp : payE.eval (.cons a (.cons sK (.cons q .nil))) =
      embedVal Pt (projVal Pt (payE.eval (.cons a (.cons sK (.cons q .nil))))) :=
    (embedVal_projVal _ _).symm
  rw [shcrLiftLegArmK_eval_eq S payE leg hUnsup a (liftK P sK) q _ ((hPay a sK q).trans hp),
    shcrLiftLegArmK_eval_eq S payE leg hUnsup a sK q _ hp, projVal_liftK,
    hLeg (.cons (projVal shcrStTy sK.1) (.cons (projVal Pt (payE.eval (.cons a (.cons sK (.cons q .nil))))) .nil))
      (.cons (liftSc P (projVal shcrStTy sK.1)) (.cons (projVal Pt (payE.eval (.cons a (.cons sK
          (.cons q .nil))))) .nil))
      ⟨rfl, rfl⟩, Functor.map_map, Functor.map_map]
  congr 1; funext rs
  simp only [liftKR, liftScs, Prod.map, id, liftK, projVal_embedVal]

theorem legArm_ref {A : Ty pqAtomicSig} {Pt : PT}
    (payE : Expr pqAtomicOps [A, shcrKindStTy, (pqKeyIndCodec S).Q] (embedTy Pt))
    (leg : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface [shcrStTy, Pt] SCS)
    (hUnsup : leg.queries tlPrimKeyInd.unsupportedW (fun _ => 0) = 0)
    (hLeg : ∀ env env' : Env [shcrStTy, Pt], LegHyp P env env' →
      leg.eval env' = liftScs P <$> leg.eval env)
    (hPay : ∀ a sK q, payE.eval (.cons a (.cons (liftK P sK) (.cons q .nil))) =
      payE.eval (.cons a (.cons sK (.cons q .nil)))) :
    ArmRef P S (liftKR P S) (shcrLiftLegArmK S payE leg) (shcrLiftLegArmK S payE leg) :=
  fun a sK q => by rw [legArm_lift P S payE leg hUnsup hLeg hPay, simulateQ_map]

/-! ### RO arm -/

theorem roListE_liftK {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ (embedTy shcrStTy)) (ρ ρ' : Env Γ)
    (h : projVal shcrStTy (sE.eval ρ') = liftSc P (projVal shcrStTy (sE.eval ρ))) :
    (shcrRoListAtomicE sE).eval ρ' = (shcrRoListAtomicE sE).eval ρ := by
  rw [shcrRoListAtomicE_eval, shcrRoListAtomicE_eval, h]; rfl

theorem roQ_liftK {Γ : List (Ty pqAtomicSig)} (cap : ℕ)
    (sE : Expr pqAtomicOps Γ (embedTy shcrStTy)) (tblE : Expr pqAtomicOps Γ roAvlTy)
    (secE : Expr pqAtomicOps Γ (PB 192)) (ρ ρ' : Env Γ)
    (hs : projVal shcrStTy (sE.eval ρ') = liftSc P (projVal shcrStTy (sE.eval ρ)))
    (ht : tblE.eval ρ' = tblE.eval ρ) (hsec : secE.eval ρ' = secE.eval ρ) :
    (roShadowQueryC tlPrimKeyInd cap (shcrRoListAtomicE sE) tblE secE).eval ρ' =
      (roShadowQueryC tlPrimKeyInd cap (shcrRoListAtomicE sE) tblE secE).eval ρ :=
  roShadowQueryC_eval_congr cap _ _ _ ρ' _ _ _ ρ (roListE_liftK P sE ρ ρ' hs) ht hsec

theorem shcrSetRoResp_lift (d : (_root_.SignalPqxdh.LegacyCosted.drKeyT).denote)
    (r : roListLegacyTy.denote) (s : shcrStTy.denote) :
    shcrSetRoRespC.eval (.cons d (.cons r (.cons (liftSc P s) .nil))) =
      liftScs P <$> shcrSetRoRespC.eval (.cons d (.cons r (.cons s .nil))) := by
  simp only [shcrSetRoRespC, Comp.eval, map_pure]; rfl

theorem roArm_ref (capRo : ℕ) :
    ArmRef P S (liftKR P S) (shcrRoArmK S capRo) (shcrRoArmK S capRo) := by
  intro a sK q
  simp only [shcrRoArmK, Comp.eval]
  rw [roQ_liftK P capRo (.fst .v1) (.snd .v1) .v0 (.cons a (.cons sK (.cons q .nil)))
    (.cons a (.cons (liftK P sK) (.cons q .nil))) (projVal_liftK P sK) rfl rfl]
  refine simQ_bind_ref P _ _ _ _ id _ (by rw [id_map]) (fun out => ?_)
  rw [runAt3_mapComp_eval _ _ _ _ shcrSetRoRespC_unsup, runAt3_mapComp_eval _ _ _ _ shcrSetRoRespC_unsup]
  simp only [id, Expr.eval, Env.get, Expr.v0, Expr.v2, projVal_liftK, shcrSetRoResp_lift,
    simulateQ_bind, simulateQ_pure, bind_map_left, map_bind, map_pure, Functor.map_map, Expr.v1]
  refine bind_congr fun ⟨r1, r2⟩ => ?_
  show _ = pure (_, (embedVal shcrStTy (liftSc P (projVal shcrStTy (embedVal shcrStTy r2))), _))
  rw [projVal_embedVal]; rfl

/-! ### Step refinements in explicit-environment form -/

theorem preRo_ref' (K : ℕ) (opk : Bool) (sL : shcrStTy.denote) (p : initQTy.denote) :
    simulateQ (primElim0 P)
        ((shcrInitiatePreRoCH S K opk).eval (.cons (liftSc P sL) (.cons p .nil))) =
      Sum.map (liftScs P) id <$>
        simulateQ (primElim0 P) ((shcrInitiatePreRoC S K opk).eval (.cons sL (.cons p .nil))) :=
  Eq.symm (shcrInitiatePreRo_refine P S K opk (.cons sL (.cons p .nil))
    (.cons (liftSc P sL) (.cons p .nil)) rfl rfl)

theorem postRo_ref' (K : ℕ) (d : (_root_.SignalPqxdh.LegacyCosted.drKeyT).denote)
    (r : roListLegacyTy.denote) (m : shcrInitMidTy.denote) (sL : shcrStTy.denote) :
    simulateQ (primElim0 P)
        ((shcrInitiatePostRoCH S K).eval (.cons d (.cons r (.cons m (.cons (liftSc P sL) .nil))))) =
      liftScs P <$> simulateQ (primElim0 P)
        ((shcrInitiatePostRoC S K).eval (.cons d (.cons r (.cons m (.cons sL .nil))))) :=
  Eq.symm (shcrInitiatePostRo_refine P S K (.cons d (.cons r (.cons m (.cons sL .nil))))
    (.cons d (.cons r (.cons m (.cons (liftSc P sL) .nil)))) rfl rfl rfl rfl)

/-! ### Initiate arms -/

private theorem comp_bind_eval {A B : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (m : Comp pqAtomicOps pqPrimIface Γ A)
    (k : Comp pqAtomicOps pqPrimIface (A :: Γ) B) (ρ : Env Γ) :
    (m.bind k).eval ρ = m.eval ρ >>= fun x => k.eval (.cons x ρ) := rfl

private theorem caseSum_v0_inl {A B R : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (l : Comp pqAtomicOps pqPrimIface (A :: Ty.sum A B :: Γ) R)
    (r : Comp pqAtomicOps pqPrimIface (B :: Ty.sum A B :: Γ) R)
    (x : (Ty.sum A B).denote) (a : A.denote) (hx : x = .inl a) (ρ : Env Γ) :
    (Comp.caseSum .v0 l r).eval (.cons x ρ) = l.eval (.cons a (.cons x ρ)) := by
  subst hx; rfl

private theorem caseSum_v0_inr {A B R : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (l : Comp pqAtomicOps pqPrimIface (A :: Ty.sum A B :: Γ) R)
    (r : Comp pqAtomicOps pqPrimIface (B :: Ty.sum A B :: Γ) R)
    (x : (Ty.sum A B).denote) (b : B.denote) (hx : x = .inr b) (ρ : Env Γ) :
    (Comp.caseSum .v0 l r).eval (.cons x ρ) = r.eval (.cons b (.cons x ρ)) := by
  subst hx; rfl

theorem liftKR_embedSCS (r : SCS.denote) (t : roAvlTy.denote) :
    ((embedVal SCS (liftScs P r)).1, ((embedVal SCS (liftScs P r)).2, t)) =
      liftKR P S ((embedVal SCS r).1, ((embedVal SCS r).2, t)) := by
  rcases r with ⟨r1, r2⟩
  show _ = (_, (embedVal shcrStTy (liftSc P (projVal shcrStTy (embedVal shcrStTy r2))), t))
  rw [projVal_embedVal]; rfl

private theorem liftKR_post_tail {m m' : OracleComp _root_.SignalPqxdh.PrimBaseSpec SCS.denote}
    (t : roAvlTy.denote) (h : simulateQ (primElim0 P) m' = liftScs P <$> simulateQ (primElim0 P) m) :
    simulateQ (primElim0 P) (embedVal SCS <$> m' >>= fun x => pure (x.1, (x.2, t))) =
      liftKR P S <$> simulateQ (primElim0 P) (embedVal SCS <$> m >>= fun x => pure (x.1, (x.2, t))) := by
  rw [simulateQ_bind, simulateQ_bind, simulateQ_map, simulateQ_map, h]
  simp only [Functor.map_map, bind_map_left, map_bind, simulateQ_pure, map_pure]
  exact bind_congr fun rs => congrArg pure (liftKR_embedSCS P S rs t)

theorem initArmPost_ref (K_on capRo N_s : ℕ) (opk : Bool) :
    ArmRef P S (liftKR P S) (shcrInitArmPostK S K_on capRo N_s opk)
      (shcrInitArmPostKH S K_on capRo N_s opk) := by
  intro a sK q
  dsimp only [shcrInitArmPostK, shcrInitArmPostKH]
  rw [comp_bind_eval, comp_bind_eval,
    runAt2_mapComp_eval _ _ _ (shcrInitiatePreRoCH_unsup S K_on opk),
    runAt2_mapComp_eval _ _ _ (shcrInitiatePreRoC_unsup S K_on opk)]
  simp only [Expr.eval, Env.get, Expr.v1, projVal_liftK]
  rw [simulateQ_bind, simulateQ_bind, simulateQ_map, simulateQ_map, preRo_ref']
  simp only [Functor.map_map, bind_map_left, map_bind]
  refine bind_congr fun x => ?_
  rcases x with rs | mid
  · rw [caseSum_v0_inl _ _ (embedVal (.sum SCS shcrInitMidTy) (Sum.map (liftScs P) id (.inl rs)))
        (embedVal SCS (liftScs P rs)) rfl,
      caseSum_v0_inl _ _ (embedVal (.sum SCS shcrInitMidTy) (.inl rs)) (embedVal SCS rs) rfl]
    simp only [Comp.eval, simulateQ_pure, map_pure, Expr.eval, Env.get, Expr.v0, Expr.v3]
    exact congrArg pure (liftKR_embedSCS P S rs sK.2)
  · rw [caseSum_v0_inr _ _ (embedVal (.sum SCS shcrInitMidTy) (Sum.map (liftScs P) id (.inr mid)))
        (embedVal shcrInitMidTy mid) rfl,
      caseSum_v0_inr _ _ (embedVal (.sum SCS shcrInitMidTy) (.inr mid)) (embedVal shcrInitMidTy mid) rfl,
      comp_bind_eval, comp_bind_eval,
      roQ_liftK P capRo (.fst .v3) (.snd .v3) (.fst .v0)
        (.cons (embedVal shcrInitMidTy mid) (.cons (embedVal (.sum SCS shcrInitMidTy) (.inr mid)) (.cons a (.cons sK
            (.cons q .nil)))))
        (.cons (embedVal shcrInitMidTy mid) (.cons (embedVal (.sum SCS shcrInitMidTy) (Sum.map (liftScs P) id
            (.inr mid))) (.cons a (.cons (liftK P sK) (.cons q .nil)))))
        (projVal_liftK P sK) rfl rfl]
    simp only [simulateQ_bind, map_bind]
    refine bind_congr fun out => ?_
    rw [comp_bind_eval, comp_bind_eval,
      runAt4_mapComp_eval _ _ _ _ _ (shcrInitiatePostRoCH_unsup S K_on),
      runAt4_mapComp_eval _ _ _ _ _ (shcrInitiatePostRoC_unsup S K_on)]
    simp only [Comp.eval, Expr.eval, Env.get, Expr.v0, Expr.v4, projVal_liftK]
    exact liftKR_post_tail P S out.2.2 (postRo_ref' P S K_on _ _ _ _)

/-- `tryPause` is invariant under `liftSc` (explicit-environment form). -/
theorem tryPause_ref' (K : ℕ) (opk : Bool) (sL : shcrStTy.denote) (p : initQTy.denote) :
    simulateQ (primElim0 P) ((tryPauseHC S K opk (Γ₁ := [shcrStTy, initQTy]) (Γ₂ := [initQTy])
      (Δ := [shcrStTy, initQTy]) .zero .zero).eval (.cons (liftSc P sL) (.cons p .nil))) =
    simulateQ (primElim0 P) ((tryPauseC S K opk (Γ₁ := [shcrStTy, initQTy]) (Γ₂ := [initQTy])
      (Δ := [shcrStTy, initQTy]) .zero .zero).eval (.cons sL (.cons p .nil))) :=
  Eq.symm (tryPause_refine P S K opk .zero .zero .zero .zero (.cons sL (.cons p .nil))
    (.cons (liftSc P sL) (.cons p .nil)) rfl rfl rfl rfl)

private theorem caseOpt_embed_none {A : PT} {R : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (n : Comp pqAtomicOps pqPrimIface (embedTy (.opt A) :: Γ) R)
    (s : Comp pqAtomicOps pqPrimIface (embedTy A :: embedTy (.opt A) :: Γ) R) (ρ : Env Γ) :
    (Comp.caseOpt .v0 n s).eval (.cons (embedVal (.opt A) none) ρ) =
      n.eval (.cons (embedVal (.opt A) none) ρ) := rfl

private theorem caseOpt_embed_some {A : PT} {R : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (n : Comp pqAtomicOps pqPrimIface (embedTy (.opt A) :: Γ) R)
    (s : Comp pqAtomicOps pqPrimIface (embedTy A :: embedTy (.opt A) :: Γ) R)
    (d : A.denote) (ρ : Env Γ) :
    (Comp.caseOpt .v0 n s).eval (.cons (embedVal (.opt A) (some d)) ρ) =
      s.eval (.cons (embedVal A d) (.cons (embedVal (.opt A) (some d)) ρ)) := rfl

/-- Output map of the pre-pause initiate arm. -/
@[expose] def liftKPre : ((Ty.sum (.prod ((pqKeyIndCodec S).R) shcrKindStTy)
      (.prod (PB 1568) (.prod (embedTy pauseTy) shcrKindStTy))).denote) →
    ((Ty.sum (.prod ((pqKeyIndCodec S).R) shcrKindStTy)
      (.prod (PB 1568) (.prod (embedTy pauseTy) shcrKindStTy))).denote) :=
  Sum.map (liftKR P S) (Prod.map id (Prod.map id (liftK P)))

theorem initArmPre_ref (K_on capRo N_s : ℕ) (opk : Bool) :
    ArmRef P S (liftKPre P S) (shcrInitArmPreK S K_on capRo N_s opk)
      (shcrInitArmPreKH S K_on capRo N_s opk) := by
  intro a sK q
  dsimp only [shcrInitArmPreK, shcrInitArmPreKH]
  rw [comp_bind_eval, comp_bind_eval,
    runAt2_mapComp_eval _ _ _ (tryPauseHC_unsup S K_on opk),
    runAt2_mapComp_eval _ _ _ (tryPauseC_unsup S K_on opk)]
  simp only [Expr.eval, Env.get, Expr.v1, projVal_liftK]
  rw [simulateQ_bind, simulateQ_bind, simulateQ_map, simulateQ_map, tryPause_ref']
  simp only [bind_map_left, map_bind]
  refine bind_congr fun x => ?_
  rcases x with _ | d
  · rw [caseOpt_embed_none, caseOpt_embed_none, comp_bind_eval, comp_bind_eval,
      compRename_eval _ _ (.cons a (.cons (liftK P sK) (.cons q .nil))) _
        (fun {_} v => by rcases v with _ | _ | _ | v <;> first | rfl | nomatch v),
      compRename_eval _ _ (.cons a (.cons sK (.cons q .nil))) _
        (fun {_} v => by rcases v with _ | _ | _ | v <;> first | rfl | nomatch v),
      simulateQ_bind, simulateQ_bind, initArmPost_ref P S K_on capRo N_s opk a sK q,
      bind_map_left, map_bind]
    exact bind_congr fun _ => by simp only [Comp.eval, simulateQ_pure, map_pure, Expr.eval]; rfl
  · rw [caseOpt_embed_some, caseOpt_embed_some]
    simp only [Comp.eval, simulateQ_pure, map_pure, Expr.eval]; rfl

/-! ### Accept arm -/

theorem accPre_ref' (K : ℕ) (opk : Bool) (sL : shcrStTy.denote) (p : accQTy.denote) :
    simulateQ (primElim0 P)
        ((shcrAcceptPreRoCH S K opk).eval (.cons (liftSc P sL) (.cons p .nil))) =
      Option.map (liftMid P) <$>
        simulateQ (primElim0 P) ((shcrAcceptPreRoC S K opk).eval (.cons sL (.cons p .nil))) :=
  Eq.symm (shcrAcceptPreRo_refine P S K opk (.cons sL (.cons p .nil))
    (.cons (liftSc P sL) (.cons p .nil)) rfl rfl)

theorem accPost_ref' (K : ℕ) (opk : Bool) (d : (_root_.SignalPqxdh.LegacyCosted.drKeyT).denote)
    (r : roListLegacyTy.denote) (m : shcrAccMidTy.denote) (sL : shcrStTy.denote)
    (x : accQTy.denote) :
    simulateQ (primElim0 P) ((shcrAcceptPostRoCH S K opk).eval
        (.cons d (.cons r (.cons (liftMid P m) (.cons (liftSc P sL) (.cons x .nil)))))) =
      liftScs P <$> simulateQ (primElim0 P) ((shcrAcceptPostRoC S K opk).eval
        (.cons d (.cons r (.cons m (.cons sL (.cons x .nil)))))) :=
  Eq.symm (shcrAcceptPostRo_refine P S K opk (.cons d (.cons r (.cons m (.cons sL (.cons x .nil)))))
    (.cons d (.cons r (.cons (liftMid P m) (.cons (liftSc P sL) (.cons x .nil))))) rfl rfl rfl rfl
    rfl)

private theorem embedVal_prod_fst {A B : PT} (x : (Ty.prod A B).denote) :
    (embedVal (.prod A B) x).1 = embedVal A x.1 := rfl

private theorem embedVal_liftMid_fst (mid : shcrAccMidTy.denote) :
    (embedVal shcrAccMidTy (liftMid P mid)).1 = (embedVal shcrAccMidTy mid).1 := by
  change (embedVal (.prod (_root_.SignalPqxdh.LegacyCosted.B 192) _) (liftMid P mid)).1 =
    (embedVal (.prod (_root_.SignalPqxdh.LegacyCosted.B 192) _) mid).1
  rw [embedVal_prod_fst, embedVal_prod_fst]
  rfl

private theorem accArmPost_ref_gen {A : Ty pqAtomicSig}
    (payE : Expr pqAtomicOps [A, shcrKindStTy, (pqKeyIndCodec S).Q] (embedTy accQTy))
    (payE5 : Expr pqAtomicOps
      [(_root_.ReductionDsl.drKeyT (ℓ := 0) (Pt := Empty)).prod
        (_root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.roListAtomicTy.prod roAvlTy),
       embedTy shcrAccMidTy,
       embedTy (.opt shcrAccMidTy), A, shcrKindStTy, (pqKeyIndCodec S).Q] (embedTy accQTy))
    (hPayEq : ∀ out m om a sK q,
      payE5.eval (.cons out (.cons m (.cons om (.cons a (.cons sK (.cons q .nil)))))) =
      payE.eval (.cons a (.cons sK (.cons q .nil))))
    (hPayLift : ∀ a sK q, payE.eval (.cons a (.cons (liftK P sK) (.cons q .nil))) =
      payE.eval (.cons a (.cons sK (.cons q .nil))))
    (capRo : ℕ)
    (pre pre' : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface [shcrStTy, accQTy]
      (.opt shcrAccMidTy))
    (post post' : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface
      [_root_.SignalPqxdh.LegacyCosted.drKeyT, roListLegacyTy, shcrAccMidTy, shcrStTy, accQTy] SCS)
    (hPreU : pre.queries tlPrimKeyInd.unsupportedW (fun _ => 0) = 0)
    (hPreU' : pre'.queries tlPrimKeyInd.unsupportedW (fun _ => 0) = 0)
    (hPostU : post.queries tlPrimKeyInd.unsupportedW (fun _ => 0) = 0)
    (hPostU' : post'.queries tlPrimKeyInd.unsupportedW (fun _ => 0) = 0)
    (hPreRef : ∀ sL p, simulateQ (primElim0 P) (pre'.eval (.cons (liftSc P sL) (.cons p .nil))) =
      Option.map (liftMid P) <$> simulateQ (primElim0 P) (pre.eval (.cons sL (.cons p .nil))))
    (hPostRef : ∀ d r m sL x,
      simulateQ (primElim0 P) (post'.eval
        (.cons d (.cons r (.cons (liftMid P m) (.cons (liftSc P sL) (.cons x .nil)))))) =
      liftScs P <$> simulateQ (primElim0 P) (post.eval
        (.cons d (.cons r (.cons m (.cons sL (.cons x .nil))))))) :
    ArmRef P S (liftKR P S)
      (.bind (runAt2 (.fst .v1) payE (mapComp tlPrimKeyInd pre))
        (.caseOpt .v0
          (.ret (.pair _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.atomicRNoneE .v2))
          (.bind (roShadowQueryC tlPrimKeyInd capRo
              (shcrRoListAtomicE (.fst .v3)) (.snd .v3) (.fst .v0))
            (.bind (runAt5 (.fst .v0) (.fst (.snd .v0)) .v1 (.fst .v4) payE5
              (mapComp tlPrimKeyInd post))
              (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd (.snd .v1)))))))))
      (.bind (runAt2 (.fst .v1) payE (mapComp tlPrimKeyInd pre'))
        (.caseOpt .v0
          (.ret (.pair _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.atomicRNoneE .v2))
          (.bind (roShadowQueryC tlPrimKeyInd capRo
              (shcrRoListAtomicE (.fst .v3)) (.snd .v3) (.fst .v0))
            (.bind (runAt5 (.fst .v0) (.fst (.snd .v0)) .v1 (.fst .v4) payE5
              (mapComp tlPrimKeyInd post'))
              (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd (.snd .v1))))))))) := by
  intro a sK q
  rw [comp_bind_eval, comp_bind_eval,
    runAt2_mapComp_eval _ _ _ hPreU',
    runAt2_mapComp_eval _ _ _ hPreU]
  simp only [Expr.eval, Env.get, Expr.v1, projVal_liftK, hPayLift]
  rw [simulateQ_bind, simulateQ_bind, simulateQ_map, simulateQ_map, hPreRef]
  simp only [Functor.map_map, bind_map_left, map_bind]
  refine bind_congr fun x => ?_
  rcases x with _ | mid
  · rw [Option.map_none, caseOpt_embed_none, caseOpt_embed_none]
    simp only [Comp.eval, simulateQ_pure, map_pure, Expr.eval]; rfl
  · rw [Option.map_some, caseOpt_embed_some, caseOpt_embed_some, comp_bind_eval, comp_bind_eval,
      roQ_liftK P capRo (.fst .v3) (.snd .v3) (.fst .v0)
        (.cons (embedVal shcrAccMidTy mid) (.cons (embedVal (.opt shcrAccMidTy) (some mid)) (.cons a (.cons sK
            (.cons q .nil)))))
        (.cons (embedVal shcrAccMidTy (liftMid P mid)) (.cons (embedVal (.opt shcrAccMidTy) (some (liftMid P mid)))
            (.cons a (.cons (liftK P sK) (.cons q .nil)))))
        (projVal_liftK P sK) rfl (embedVal_liftMid_fst P mid)]
    simp only [simulateQ_bind, map_bind]
    refine bind_congr fun out => ?_
    rw [comp_bind_eval, comp_bind_eval,
      runAt5_mapComp_eval _ _ _ _ _ _ hPostU',
      runAt5_mapComp_eval _ _ _ _ _ _ hPostU]
    simp only [Comp.eval, Expr.eval, Env.get, Expr.v0, Expr.v4, projVal_liftK,
      projVal_embedVal, hPayEq, hPayLift]
    exact liftKR_post_tail P S out.2.2 (hPostRef _ _ _ _ _)

theorem accArmPost_ref (K_on capRo N_o : ℕ) (opk : Bool) :
    ArmRef P S (liftKR P S) (shcrAccArmPostK S K_on capRo N_o opk)
      (shcrAccArmPostKH S K_on capRo N_o opk) :=
  accArmPost_ref_gen P S _ _ (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl) capRo
    (shcrAcceptPreRoC S K_on opk) (shcrAcceptPreRoCH S K_on opk)
    (shcrAcceptPostRoC S K_on opk) (shcrAcceptPostRoCH S K_on opk)
    (shcrAcceptPreRoC_unsup S K_on opk) (shcrAcceptPreRoCH_unsup S K_on opk)
    (shcrAcceptPostRoC_unsup S K_on opk) (shcrAcceptPostRoCH_unsup S K_on opk)
    (accPre_ref' P S K_on opk) (accPost_ref' P S K_on opk)

/-! ### Resume handler -/

private theorem v_succ_refl_eval {Γ : List PT} {σ τ : PT} (x : Var Γ τ) (a : σ.denote)
    (env : Env Γ) :
    (@SignalPqxdh.Security.ReductionDsl.KeyInd.v (σ :: Γ) (σ :: Γ) τ
        SignalPqxdh.Security.ReductionDsl.KeyInd.Ext.refl (.succ x)).eval (.cons a env) =
      (@SignalPqxdh.Security.ReductionDsl.KeyInd.v Γ Γ τ
        SignalPqxdh.Security.ReductionDsl.KeyInd.Ext.refl x).eval env := rfl

theorem resumePre_lift (sL : shcrStTy.denote) (d : pauseTy.denote)
    (sc : (Ty.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
      (_root_.SignalPqxdh.LegacyCosted.B 1568)).denote) :
    shcrResumePreRoC.eval (.cons (liftSc P sL) (.cons d (.cons sc .nil))) =
      shcrResumePreRoC.eval (.cons sL (.cons d (.cons sc .nil))) := by
  simp only [shcrResumePreRoC, letV, bindV, Comp.eval, Expr.eval, pure_bind, v_eval_cons',
    v_zero_eval', v_succ_refl_eval, sBytes32_eval]
  refine congrArg (_ >>= ·) (funext fun x => ?_)
  refine congr (congrArg (· >>= ·) (initFinishPreRo_congr _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_))
    (funext fun y => ?_)
  all_goals simp only [v_eval_cons', v_zero_eval', v_succ_refl_eval]

theorem resumePost_ref' (K : ℕ) (dk : (_root_.SignalPqxdh.LegacyCosted.drKeyT).denote)
    (r : roListLegacyTy.denote)
    (ep : (Ty.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
      (_root_.SignalPqxdh.LegacyCosted.B 32)).denote) (sL : shcrStTy.denote)
    (d : pauseTy.denote)
    (sc : (Ty.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
      (_root_.SignalPqxdh.LegacyCosted.B 1568)).denote) :
    simulateQ (primElim0 P) ((shcrResumePostRoCH S K).eval
        (.cons dk (.cons r (.cons ep (.cons (liftSc P sL) (.cons d (.cons sc .nil))))))) =
      liftScs P <$> simulateQ (primElim0 P) ((shcrResumePostRoC S K).eval
        (.cons dk (.cons r (.cons ep (.cons sL (.cons d (.cons sc .nil))))))) :=
  Eq.symm (shcrResumePostRo_refine P S K
    (.cons dk (.cons r (.cons ep (.cons sL (.cons d (.cons sc .nil))))))
    (.cons dk (.cons r (.cons ep (.cons (liftSc P sL) (.cons d (.cons sc .nil)))))) rfl rfl rfl rfl
    rfl rfl)

theorem resume_ref (K_on capRo : ℕ) (sK : shcrKindStTy.denote) (d : (embedTy pauseTy).denote)
    (sc : (Ty.prod (PB 32) (PB 1568)).denote) :
    simulateQ (primElim0 P)
        ((shcrKindResumeCH S K_on capRo).eval (.cons (liftK P sK) (.cons d (.cons sc .nil)))) =
      liftKR P S <$> simulateQ (primElim0 P)
        ((shcrKindResumeC S K_on capRo).eval (.cons sK (.cons d (.cons sc .nil)))) := by
  dsimp only [shcrKindResumeC, shcrKindResumeCH]
  rw [comp_bind_eval, comp_bind_eval,
    runAt3_mapComp_eval _ _ _ _ shcrResumePreRoC_unsup,
    runAt3_mapComp_eval _ _ _ _ shcrResumePreRoC_unsup]
  simp only [Expr.eval, Env.get, Expr.v0, projVal_liftK]
  rw [resumePre_lift, simulateQ_bind, simulateQ_bind, map_bind]
  refine bind_congr fun y => ?_
  rw [comp_bind_eval, comp_bind_eval,
    roQ_liftK P capRo (.fst .v1) (.snd .v1) (.fst (.var .zero))
      (.cons y (.cons sK (.cons d (.cons sc .nil))))
      (.cons y (.cons (liftK P sK) (.cons d (.cons sc .nil))))
      (projVal_liftK P sK) rfl rfl]
  simp only [simulateQ_bind, map_bind]
  refine bind_congr fun out => ?_
  rw [comp_bind_eval, comp_bind_eval,
    runAt6_mapComp_eval _ _ _ _ _ _ _ (shcrResumePostRoCH_unsup S K_on),
    runAt6_mapComp_eval _ _ _ _ _ _ _ (shcrResumePostRoC_unsup S K_on)]
  simp only [Comp.eval, Expr.eval, Env.get, Expr.v2, projVal_liftK]
  exact liftKR_post_tail P S out.2.2 (resumePost_ref' P S K_on _ _ _ _ _ _)

/-! ### Handler-level lift -/

theorem shcrInitPrin2KeyLeg_unsup (K : ℕ) :
    (shcrInitPrin2KeyLeg K).queries tlPrimKeyInd.unsupportedW (fun _ => 0) = 0 := rfl

theorem shcrGenSpkLeg_unsup (K : ℕ) :
    (shcrGenSpkLeg S K).queries tlPrimKeyInd.unsupportedW (fun _ => 0) = 0 := rfl

/-- Wrapping a refining arm in `inl` refines up to `liftKPre`. -/
theorem wrapInl_ref {A : Ty pqAtomicSig}
    {c c' : Comp pqAtomicOps pqPrimIface [A, shcrKindStTy, (pqKeyIndCodec S).Q]
      (.prod ((pqKeyIndCodec S).R) shcrKindStTy)}
    (h : ArmRef P S (liftKR P S) c c') :
    ArmRef P S (liftKPre P S)
      (.bind c (.ret (.inl .v0)) : Comp pqAtomicOps pqPrimIface
        [A, shcrKindStTy, (pqKeyIndCodec S).Q]
        (.sum (.prod ((pqKeyIndCodec S).R) shcrKindStTy)
          (.prod (PB 1568) (.prod (embedTy pauseTy) shcrKindStTy))))
      (.bind c' (.ret (.inl .v0))) := fun a sK q => by
  rw [comp_bind_eval, comp_bind_eval, simulateQ_bind, simulateQ_bind, h a sK q, bind_map_left, map_bind]
  exact bind_congr fun _ => by simp only [Comp.eval, simulateQ_pure, map_pure]; rfl

/-- 14-way dispatch preserves arm refinement. -/
theorem dispatch_ref {R : Ty pqAtomicSig} (f : R.denote → R.denote)
    {a1 a1' : Comp pqAtomicOps pqPrimIface [_, shcrKindStTy, (pqKeyIndCodec S).Q] R}
    {a2 a2' : Comp pqAtomicOps pqPrimIface [_, shcrKindStTy, (pqKeyIndCodec S).Q] R}
    {a3 a3' : Comp pqAtomicOps pqPrimIface [_, shcrKindStTy, (pqKeyIndCodec S).Q] R}
    {a4 a4' : Comp pqAtomicOps pqPrimIface [_, shcrKindStTy, (pqKeyIndCodec S).Q] R}
    {a5 a5' : Comp pqAtomicOps pqPrimIface [_, shcrKindStTy, (pqKeyIndCodec S).Q] R}
    {a6 a6' : Comp pqAtomicOps pqPrimIface [_, shcrKindStTy, (pqKeyIndCodec S).Q] R}
    {a7 a7' : Comp pqAtomicOps pqPrimIface [_, shcrKindStTy, (pqKeyIndCodec S).Q] R}
    {a8 a8' : Comp pqAtomicOps pqPrimIface [_, shcrKindStTy, (pqKeyIndCodec S).Q] R}
    {a9 a9' : Comp pqAtomicOps pqPrimIface [_, shcrKindStTy, (pqKeyIndCodec S).Q] R}
    {a10 a10' : Comp pqAtomicOps pqPrimIface [_, shcrKindStTy, (pqKeyIndCodec S).Q] R}
    {a11 a11' : Comp pqAtomicOps pqPrimIface [_, shcrKindStTy, (pqKeyIndCodec S).Q] R}
    {a12 a12' : Comp pqAtomicOps pqPrimIface [_, shcrKindStTy, (pqKeyIndCodec S).Q] R}
    {a13 a13' : Comp pqAtomicOps pqPrimIface [_, shcrKindStTy, (pqKeyIndCodec S).Q] R}
    {a14 a14' : Comp pqAtomicOps pqPrimIface [_, shcrKindStTy, (pqKeyIndCodec S).Q] R}
    (h1 : ArmRef P S f a1 a1')
    (h2 : ArmRef P S f a2 a2')
    (h3 : ArmRef P S f a3 a3')
    (h4 : ArmRef P S f a4 a4')
    (h5 : ArmRef P S f a5 a5')
    (h6 : ArmRef P S f a6 a6')
    (h7 : ArmRef P S f a7 a7')
    (h8 : ArmRef P S f a8 a8')
    (h9 : ArmRef P S f a9 a9')
    (h10 : ArmRef P S f a10 a10')
    (h11 : ArmRef P S f a11 a11')
    (h12 : ArmRef P S f a12 a12')
    (h13 : ArmRef P S f a13 a13')
    (h14 : ArmRef P S f a14 a14')
    (sK : shcrKindStTy.denote) (t : KeyIndQuery S) :
    simulateQ (primElim0 P) ((dispatchKeyIndQ S .v1 a1' a2' a3' a4' a5' a6' a7' a8' a9' a10' a11' a12' a13' a14').eval
        (.cons (liftK P sK) (.cons ((pqKeyIndCodec S).qenc t) .nil))) =
      f <$> simulateQ (primElim0 P) ((dispatchKeyIndQ S .v1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14).eval
        (.cons sK (.cons ((pqKeyIndCodec S).qenc t) .nil))) := by
  rw [dispatchKeyIndQ_eval, dispatchKeyIndQ_eval]
  cases t <;> first | exact h1 _ _ _ | exact h2 _ _ _ | exact h3 _ _ _ | exact h4 _ _ _ | exact h5 _ _ _ | exact h6 _ _ _ | exact h7 _ _ _ | exact h8 _ _ _ | exact h9 _ _ _ | exact h10 _ _ _ | exact h11 _ _ _ | exact h12 _ _ _ | exact h13 _ _ _ | exact h14 _ _ _

theorem corruptArm_ref (K_on : ℕ) :
    ArmRef P S (liftKR P S) (shcrLiftLegArmK S (P := .nat) (aop (.finVal S.N_id) .v0) (shcrCorruptLeg K_on))
      (shcrLiftLegArmK S (P := .nat) (aop (.finVal S.N_id) .v0) (shcrCorruptLeg K_on)) :=
  legArm_ref P S _ _ (shcrCorruptLeg_unsup K_on) (shcrCorruptLeg_lift P K_on) (fun _ _ _ => rfl)

theorem genOpkArm_ref (K_on : ℕ) :
    ArmRef P S (liftKR P S) (shcrLiftLegArmK S (P := .prod .nat (.prod .nat .nat)) (finTripleToNatE S.N_id S.N_recv S.N_opk .v0) (shcrGenOpkLeg K_on))
      (shcrLiftLegArmK S (P := .prod .nat (.prod .nat .nat)) (finTripleToNatE S.N_id S.N_recv S.N_opk .v0) (shcrGenOpkLeg K_on)) :=
  legArm_ref P S _ _ (shcrGenOpkLeg_unsup K_on) (shcrGenOpkLeg_lift P K_on) (fun _ _ _ => rfl)

private theorem finSidToNatExpr_eval_v0 {B C : Ty pqAtomicSig}
    (a : (_root_.ReductionDsl.sidT S).denote) (b₁ b₂ : B.denote) (c : C.denote) :
    (finSidToNatExpr S (.v0 : Expr pqAtomicOps [_root_.ReductionDsl.sidT S, B, C] _)).eval
        (.cons a (.cons b₁ (.cons c .nil))) =
      (finSidToNatExpr S (.v0 : Expr pqAtomicOps [_root_.ReductionDsl.sidT S, B, C] _)).eval
        (.cons a (.cons b₂ (.cons c .nil))) := by
  rcases a with a | a | a | a <;> rfl

theorem testArm_ref (K_on : ℕ) :
    ArmRef P S (liftKR P S) (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.sidT) (finSidToNatExpr S .v0) (shcrTestLeg K_on))
      (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.sidT) (finSidToNatExpr S .v0) (shcrTestLeg K_on)) :=
  legArm_ref P S _ _ (shcrTestLeg_unsup K_on) (shcrTestLeg_lift P K_on)
    (fun a sK q => finSidToNatExpr_eval_v0 S a (liftK P sK) sK q)

theorem revDhArm_ref (K_on : ℕ) :
    ArmRef P S (A := .unit) (liftKR P S) (shcrLiftLegArmK S (P := .unit) .unit (shcrRevDhLeg K_on))
      (shcrLiftLegArmK S (P := .unit) .unit (shcrRevDhLeg K_on)) :=
  legArm_ref P S _ _ (shcrRevDhLeg_unsup K_on) (shcrRevDhLeg_lift P K_on) (fun _ _ _ => rfl)

theorem revSessArm_ref (K_on : ℕ) :
    ArmRef P S (liftKR P S) (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.sidT) (finSidToNatExpr S .v0) (shcrRevSessLeg K_on))
      (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.sidT) (finSidToNatExpr S .v0) (shcrRevSessLeg K_on)) :=
  legArm_ref P S _ _ (shcrRevSessLeg_unsup K_on) (shcrRevSessLeg_lift P K_on)
    (fun a sK q => finSidToNatExpr_eval_v0 S a (liftK P sK) sK q)

theorem regKeyArm_ref :
    ArmRef P S (liftKR P S) (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.B 32) .v0 shcrRegKeyLeg)
      (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.B 32) .v0 shcrRegKeyLeg) :=
  legArm_ref P S _ _ shcrRegKeyLeg_unsup (shcrRegKeyLeg_lift P) (fun _ _ _ => rfl)

theorem revSpkArm_ref (K_on : ℕ) :
    ArmRef P S (liftKR P S) (shcrLiftLegArmK S (P := .prod .nat .nat) (finPairToNatE S.N_id S.N_recv .v0) (shcrRevSpkLeg K_on))
      (shcrLiftLegArmK S (P := .prod .nat .nat) (finPairToNatE S.N_id S.N_recv .v0) (shcrRevSpkLeg K_on)) :=
  legArm_ref P S _ _ (shcrRevSpkLeg_unsup K_on) (shcrRevSpkLeg_lift P K_on) (fun _ _ _ => rfl)

theorem initLegArm_ref (oneKey : Bool) (K_on : ℕ) :
    ArmRef P S (liftKR P S) (shcrLiftLegArmK S (P := .nat) (aop (.finVal S.N_id) .v0) (if oneKey then shcrInitPrin1KeyLeg K_on else shcrInitPrin2KeyLeg K_on))
      (shcrLiftLegArmK S (P := .nat) (aop (.finVal S.N_id) .v0) (if oneKey then shcrInitPrin1KeyLeg K_on else shcrInitPrin2KeyLeg K_on)) := by
  cases oneKey <;> [exact legArm_ref P S _ _ (shcrInitPrin2KeyLeg_unsup K_on) (shcrInitPrin2KeyLeg_lift P K_on) (fun _ _ _ => rfl);
    exact legArm_ref P S _ _ (shcrInitPrin1KeyLeg_unsup K_on) (shcrInitPrin1KeyLeg_lift P K_on) (fun _ _ _ => rfl)]

theorem genSpkLegArm_ref (oneKey : Bool) (K_on : ℕ) :
    ArmRef P S (liftKR P S) (shcrLiftLegArmK S (P := .prod .nat .nat) (finPairToNatE S.N_id S.N_recv .v0) (if oneKey then shcrActiveGenSpkLeg S K_on else shcrGenSpkLeg S K_on))
      (shcrLiftLegArmK S (P := .prod .nat .nat) (finPairToNatE S.N_id S.N_recv .v0) (if oneKey then shcrActiveGenSpkLeg S K_on else shcrGenSpkLeg S K_on)) := by
  cases oneKey <;> [exact legArm_ref P S _ _ (shcrGenSpkLeg_unsup S K_on) (shcrGenSpkLeg_lift P K_on S) (fun _ _ _ => rfl);
    exact legArm_ref P S _ _ (shcrActiveGenSpkLeg_unsup S K_on) (shcrActiveGenSpkLeg_lift P K_on S) (fun _ _ _ => rfl)]

/-- Handler-level refinement of the hoisted post-pause handler. -/
theorem handlePost_ref (oneKey : Bool) (K_on capRo : ℕ) (sK : shcrKindStTy.denote)
    (t : KeyIndQuery S) :
    simulateQ (primElim0 P) ((shcrKindHandlePostCH oneKey S K_on capRo).eval
        (.cons (liftK P sK) (.cons ((pqKeyIndCodec S).qenc t) .nil))) =
      liftKR P S <$> simulateQ (primElim0 P) ((shcrKindHandlePostC oneKey S K_on capRo).eval
        (.cons sK (.cons ((pqKeyIndCodec S).qenc t) .nil))) := by
  dsimp only [shcrKindHandlePostCH, shcrKindHandlePostC]
  exact dispatch_ref P S _ (initLegArm_ref P S oneKey K_on) (corruptArm_ref P S K_on)
    (genSpkLegArm_ref P S oneKey K_on) (genOpkArm_ref P S K_on)
    (initArmPost_ref P S K_on capRo _ true) (initArmPost_ref P S K_on capRo _ false)
    (accArmPost_ref P S K_on capRo _ true) (accArmPost_ref P S K_on capRo _ false)
    (testArm_ref P S K_on) (roArm_ref P S capRo) (revDhArm_ref P S K_on) (revSessArm_ref P S K_on)
    (regKeyArm_ref P S) (revSpkArm_ref P S K_on) sK t

/-- Handler-level refinement of the hoisted pre-pause handler. -/
theorem handlePre_ref (oneKey : Bool) (K_on capRo : ℕ) (sK : shcrKindStTy.denote)
    (t : KeyIndQuery S) :
    simulateQ (primElim0 P) ((shcrKindHandlePreCH oneKey S K_on capRo).eval
        (.cons (liftK P sK) (.cons ((pqKeyIndCodec S).qenc t) .nil))) =
      liftKPre P S <$> simulateQ (primElim0 P) ((shcrKindHandlePreC oneKey S K_on capRo).eval
        (.cons sK (.cons ((pqKeyIndCodec S).qenc t) .nil))) := by
  dsimp only [shcrKindHandlePreCH, shcrKindHandlePreC]
  exact dispatch_ref P S _ (wrapInl_ref P S (initLegArm_ref P S oneKey K_on)) (wrapInl_ref P S (corruptArm_ref P S K_on))
    (wrapInl_ref P S (genSpkLegArm_ref P S oneKey K_on)) (wrapInl_ref P S (genOpkArm_ref P S K_on))
    (initArmPre_ref P S K_on capRo _ true) (initArmPre_ref P S K_on capRo _ false)
    (wrapInl_ref P S (accArmPost_ref P S K_on capRo _ true)) (wrapInl_ref P S (accArmPost_ref P S K_on capRo _ false))
    (wrapInl_ref P S (testArm_ref P S K_on)) (wrapInl_ref P S (roArm_ref P S capRo)) (wrapInl_ref P S (revDhArm_ref P S K_on))
    (wrapInl_ref P S (revSessArm_ref P S K_on)) (wrapInl_ref P S (regKeyArm_ref P S)) (wrapInl_ref P S (revSpkArm_ref P S K_on)) sK t

end Arms

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKHHandlerRefine
