/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHRefine -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeShCrHoist -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.StepSimUnder -- proof-setup: allow-public-import

/-!
# Refinement `shcrAuth1KeyKindProgH ≈ shcrAuth1KeyKindProg` (E8 Auth refine)

The hoisted two-stage one-key `Auth` ShCR program (lane A2, `AuthCoreKArmsH`) differs from the
original (`AuthCoreKArms`) only in the send branch `shcrSendKC`, which uses `preCheckHC` /
`checkSigsHC` (hence `findHonestHC`, `koskBundleOkHC`, `isGameSpkHC`, `isGameOpkHC`,
`resolveSigPkHC`) in place of the originals. Everything else is a syntactic copy, so both
refinement relations are proved structurally (`QueryEmul.CRel` / `QueryEmul.CElim`) with the
helper-level facts of `AuthHandshakeHoistRefine` as atoms, lifted through `liftAuthPrim1`
(`mapComp tlAuthPrim`, `compRename`) and `dispatchAuthQ`.

* **Query-bound side** (`shcrAuth1KeyKindProgH_eval1_emul`, `_eval2_emul`, `_isQueryBoundP*`):
  both stages of the hoisted program are trace-emulated by the original up to `pow8` primitive
  queries (`pow8Q`), so every query bound of the original on a predicate disjoint from `pow8`
  transfers.
* **Advantage side** (`shcrAuth1KeyKindProgH_eval1_elim`, `_eval2_elim`, `_simulateQ_eval_bind_eq`):
  equal evaluations after pure primitive elimination `primElim0 P`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShcrKHRefine

open OracleSpec OracleComp
open _root_.SignalPqxdh (Primitives PrimBaseSpec PrimQuery Setup QueryBudget authSpec)
open _root_.ReductionDsl (Ty Var Expr Comp Env TwoStageCostedReduction Mid pqAtomicSig pqAtomicOps PB)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface)
open _root_.SignalPqxdh.Costed (pqAuthPrimIface)
open _root_.SignalPqxdh.Security.ReductionDsl (authStateTy preKeyBundleTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (Ext sendQTy shcrStTy
  pauseTy koskBundleOkC koskBundleOkHC preCheckC preCheckHC checkSigsC checkSigsHC)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift
  (embedTy embedVal projVal embedVal_projVal embedEnv compRename compRename_eval
   mapComp mapComp_eval comp_queries_zero_of_zero tlAuthPrim)
open Computational.Proofs.ReductionDsl.QueryEmul (Emul CRel CElim MidRel PreRel)
open Computational.Proofs.ReductionDsl.StepSimUnder (TwoStageForgetSimUnder)
open Computational.Proofs.ReductionDsl.StepSimTwoStage (forgetPreOut forgetMid MidSimInv)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (primElim0)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeHoistRefine
  (pow8Q findHonest_emul findHonest_elim isGameSpk_emul isGameSpk_elim isGameOpk_emul
   isGameOpk_elim resolveSigPk_emul resolveSigPk_elim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHRefine
  (dispatchAuthQ_crel dispatchAuthQ_celim)

/-- Unfold the `AuthHs` binder-style wrappers (`bindV`, `letV`, `caseOptV`, `caseSumV`, `letC`)
to raw `Comp` constructors, so the structural `CRel`/`CElim` constructors apply. -/
local macro "unfold_vhelpers" : tactic => `(tactic| (
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseSumV
  try unfold _root_.ReductionDsl.Comp.letC))

/-! ### ShCR helpers (`pqPrimIface`) -/

section Helpers

variable (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)}

theorem koskBundleOk_crel (st : Var Γ₁ authStateTy) (bu : Var Γ₂ preKeyBundleTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    CRel (Γ := Δ) pow8Q (koskBundleOkHC S K st bu) (koskBundleOkC S K st bu) := by
  unfold koskBundleOkHC koskBundleOkC
  unfold_vhelpers
  repeat' (first
    | with_reducible exact CRel.refl _
    | exact CRel.atom fun ρ => findHonest_emul S K _ _ ρ
    | exact CRel.atom fun ρ => isGameSpk_emul S K _ _ ρ
    | exact CRel.atom fun ρ => isGameOpk_emul S K _ _ ρ
    | apply CRel.bind
    | apply CRel.ite
    | apply CRel.caseOpt)

theorem koskBundleOk_celim (P : Primitives) (st : Var Γ₁ authStateTy)
    (bu : Var Γ₂ preKeyBundleTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    CElim (Γ := Δ) (primElim0 P) (koskBundleOkHC S K st bu) (koskBundleOkC S K st bu) := by
  unfold koskBundleOkHC koskBundleOkC
  unfold_vhelpers
  repeat' (first
    | with_reducible exact CElim.refl _
    | exact CElim.atom fun ρ => findHonest_elim S K P _ _ ρ
    | exact CElim.atom fun ρ => isGameSpk_elim S K P _ _ ρ
    | exact CElim.atom fun ρ => isGameOpk_elim S K P _ _ ρ
    | apply CElim.bind
    | apply CElim.ite
    | apply CElim.caseOpt)

theorem preCheck_crel (opk : Bool) (st : Var Γ₁ authStateTy) (x : Var Γ₂ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    CRel (Γ := Δ) pow8Q (preCheckHC S K opk st x) (preCheckC S K opk st x) := by
  unfold preCheckHC preCheckC
  unfold_vhelpers
  repeat' (first
    | with_reducible exact CRel.refl _
    | exact CRel.atom fun ρ => findHonest_emul S K _ _ ρ
    | exact koskBundleOk_crel S K _ _
    | apply CRel.bind
    | apply CRel.ite
    | apply CRel.caseOpt)

theorem preCheck_celim (P : Primitives) (opk : Bool) (st : Var Γ₁ authStateTy)
    (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    CElim (Γ := Δ) (primElim0 P) (preCheckHC S K opk st x) (preCheckC S K opk st x) := by
  unfold preCheckHC preCheckC
  unfold_vhelpers
  repeat' (first
    | with_reducible exact CElim.refl _
    | exact CElim.atom fun ρ => findHonest_elim S K P _ _ ρ
    | exact koskBundleOk_celim S K P _ _
    | apply CElim.bind
    | apply CElim.ite
    | apply CElim.caseOpt)

theorem checkSigs_crel (st : Var Γ₁ authStateTy) (bu : Var Γ₂ preKeyBundleTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    CRel (Γ := Δ) pow8Q (checkSigsHC S K st bu) (checkSigsC S K st bu) := by
  unfold checkSigsHC checkSigsC
  unfold_vhelpers
  exact .bind (.atom fun ρ => resolveSigPk_emul S K _ _ ρ) (.refl _)

theorem checkSigs_celim (P : Primitives) (st : Var Γ₁ authStateTy)
    (bu : Var Γ₂ preKeyBundleTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    CElim (Γ := Δ) (primElim0 P) (checkSigsHC S K st bu) (checkSigsC S K st bu) := by
  unfold checkSigsHC checkSigsC
  unfold_vhelpers
  exact .bind (.atom fun ρ => resolveSigPk_elim S K P _ _ ρ) (.refl _)

end Helpers

section Send

variable (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}

theorem shcrSendKC_crel (s : Var Γ₁ shcrStTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    CRel (Γ := Δ) pow8Q (AuthCoreKArmsH.shcrSendKC S K_on K_ro opk s x)
      (AuthCoreKArms.shcrSendKC S K_on K_ro opk s x) := by
  unfold AuthCoreKArmsH.shcrSendKC AuthCoreKArms.shcrSendKC AuthCoreKArmsHsH.shcrSendKC
    AuthCoreKArmsHs.shcrSendKC
  unfold_vhelpers
  repeat' (first
    | with_reducible exact CRel.refl _
    | exact preCheck_crel S K_on opk _ _
    | exact checkSigs_crel S K_on _ _
    | apply CRel.bind
    | apply CRel.ite
    | apply CRel.caseOpt)

theorem shcrSendKC_celim (P : Primitives) (s : Var Γ₁ shcrStTy) (x : Var Γ₂ sendQTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    CElim (Γ := Δ) (primElim0 P) (AuthCoreKArmsH.shcrSendKC S K_on K_ro opk s x)
      (AuthCoreKArms.shcrSendKC S K_on K_ro opk s x) := by
  unfold AuthCoreKArmsH.shcrSendKC AuthCoreKArms.shcrSendKC AuthCoreKArmsHsH.shcrSendKC
    AuthCoreKArmsHs.shcrSendKC
  unfold_vhelpers
  repeat' (first
    | with_reducible exact CElim.refl _
    | exact preCheck_celim S K_on P opk _ _
    | exact checkSigs_celim S K_on P _ _
    | apply CElim.bind
    | apply CElim.ite
    | apply CElim.caseOpt)

/-- The `letV`-wrapped send body used by both `shcr` handles. -/
theorem shcrSendLet_crel :
    CRel pow8Q
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV
          (Γ := [.prod shcrStTy sendQTy]) (.fst (.var .zero)) fun s =>
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
        AuthCoreKArmsH.shcrSendKC S K_on K_ro opk s x)
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s =>
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
        AuthCoreKArms.shcrSendKC S K_on K_ro opk s x) :=
  .bind (.refl _) (.bind (.refl _) (shcrSendKC_crel S K_on K_ro opk _ _))

theorem shcrSendLet_celim (P : Primitives) :
    CElim (primElim0 P)
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV
          (Γ := [.prod shcrStTy sendQTy]) (.fst (.var .zero)) fun s =>
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
        AuthCoreKArmsH.shcrSendKC S K_on K_ro opk s x)
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s =>
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
        AuthCoreKArms.shcrSendKC S K_on K_ro opk s x) :=
  .bind (.refl _) (.bind (.refl _) (shcrSendKC_celim S K_on K_ro opk P _ _))

end Send

/-! ### `liftAuthPrim1` -/

section Lift

variable {a r : Ty pqSig} {Γ : List (Ty pqAtomicSig)}

theorem liftAuthPrim1_eval (c : Comp pqxdhOps pqPrimIface [a] r)
    (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (AuthCoreKArms.liftAuthPrim1 c e).eval ρ =
      embedVal r <$> c.eval (.cons (projVal a (e.eval ρ)) .nil) := by
  simp only [AuthCoreKArms.liftAuthPrim1, Comp.eval, pure_bind]
  refine (compRename_eval (mapComp tlAuthPrim c) AuthCoreKArms.dropShadow0
    (embedEnv (.cons (projVal a (e.eval ρ)) .nil)) (.cons (e.eval ρ) ρ) ?_).trans ?_
  · intro _ vr
    cases vr with
    | zero => exact (embedVal_projVal a (e.eval ρ)).symm
    | succ v' => nomatch v'
  · exact mapComp_eval tlAuthPrim c (comp_queries_zero_of_zero (fun _ => rfl) c) _

theorem liftAuthPrim1H_eval (c : Comp pqxdhOps pqPrimIface [a] r)
    (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (AuthCoreKArmsH.liftAuthPrim1 c e).eval ρ =
      embedVal r <$> c.eval (.cons (projVal a (e.eval ρ)) .nil) := by
  simp only [AuthCoreKArmsH.liftAuthPrim1, Comp.eval, pure_bind]
  refine (compRename_eval (mapComp tlAuthPrim c) AuthCoreKArmsH.dropShadow0
    (embedEnv (.cons (projVal a (e.eval ρ)) .nil)) (.cons (e.eval ρ) ρ) ?_).trans ?_
  · intro _ vr
    cases vr with
    | zero => exact (embedVal_projVal a (e.eval ρ)).symm
    | succ v' => nomatch v'
  · exact mapComp_eval tlAuthPrim c (comp_queries_zero_of_zero (fun _ => rfl) c) _

theorem liftAuthPrim1_crel {c' c : Comp pqxdhOps pqPrimIface [a] r} (h : CRel pow8Q c' c)
    (e : Expr pqAtomicOps Γ (embedTy a)) :
    CRel pow8Q (AuthCoreKArmsH.liftAuthPrim1 c' e) (AuthCoreKArms.liftAuthPrim1 c e) :=
  .atom fun ρ => by
    rw [liftAuthPrim1H_eval, liftAuthPrim1_eval]
    exact Emul.map (h.eval _) fun _ _ h => h ▸ rfl

theorem liftAuthPrim1_celim (P : Primitives) {c' c : Comp pqxdhOps pqPrimIface [a] r}
    (h : CElim (primElim0 P) c' c) (e : Expr pqAtomicOps Γ (embedTy a)) :
    CElim (primElim0 P) (AuthCoreKArmsH.liftAuthPrim1 c' e) (AuthCoreKArms.liftAuthPrim1 c e) :=
  .atom fun ρ => by
    rw [liftAuthPrim1H_eval, liftAuthPrim1_eval, simulateQ_map, simulateQ_map, h.eval]

end Lift

/-! ### Handles -/

section Handles

variable (S : Setup) (F : AuthCoreK.AuthKindFuels)

theorem shcrKindHandlePost_crel :
    CRel pow8Q (AuthCoreKArmsH.shcrKindHandlePostC S F) (AuthCoreKArms.shcrKindHandlePostC S F) := by
  dsimp only [AuthCoreKArmsH.shcrKindHandlePostC, AuthCoreKArms.shcrKindHandlePostC]
  exact dispatchAuthQ_crel _ (.refl _) (.refl _) (.refl _) (.refl _)
    (.bind (liftAuthPrim1_crel (shcrSendLet_crel S _ _ true) _) (.refl _))
    (.bind (liftAuthPrim1_crel (shcrSendLet_crel S _ _ false) _) (.refl _))
    (.refl _) (.refl _) (.refl _) (.refl _) (.refl _) (.refl _)

theorem shcrKindHandlePost_celim (P : Primitives) :
    CElim (primElim0 P) (AuthCoreKArmsH.shcrKindHandlePostC S F)
      (AuthCoreKArms.shcrKindHandlePostC S F) := by
  dsimp only [AuthCoreKArmsH.shcrKindHandlePostC, AuthCoreKArms.shcrKindHandlePostC]
  exact dispatchAuthQ_celim _ (.refl _) (.refl _) (.refl _) (.refl _)
    (.bind (liftAuthPrim1_celim P (shcrSendLet_celim S _ _ true P) _) (.refl _))
    (.bind (liftAuthPrim1_celim P (shcrSendLet_celim S _ _ false P) _) (.refl _))
    (.refl _) (.refl _) (.refl _) (.refl _) (.refl _) (.refl _)

theorem shcrKindHandlePre_crel :
    CRel pow8Q (AuthCoreKArmsH.shcrKindHandlePreC S F) (AuthCoreKArms.shcrKindHandlePreC S F) := by
  dsimp only [AuthCoreKArmsH.shcrKindHandlePreC, AuthCoreKArms.shcrKindHandlePreC]
  exact dispatchAuthQ_crel _ (.refl _) (.refl _) (.refl _) (.refl _)
    (.bind (.refl _) (.caseOpt _
      (.bind (.bind (liftAuthPrim1_crel (shcrSendLet_crel S _ _ true) _) (.refl _)) (.refl _))
      (.refl _)))
    (.bind (.refl _) (.caseOpt _
      (.bind (.bind (liftAuthPrim1_crel (shcrSendLet_crel S _ _ false) _) (.refl _)) (.refl _))
      (.refl _)))
    (.refl _) (.refl _) (.refl _) (.refl _) (.refl _) (.refl _)

theorem shcrKindHandlePre_celim (P : Primitives) :
    CElim (primElim0 P) (AuthCoreKArmsH.shcrKindHandlePreC S F)
      (AuthCoreKArms.shcrKindHandlePreC S F) := by
  dsimp only [AuthCoreKArmsH.shcrKindHandlePreC, AuthCoreKArms.shcrKindHandlePreC]
  exact dispatchAuthQ_celim _ (.refl _) (.refl _) (.refl _) (.refl _)
    (.bind (.refl _) (.caseOpt _
      (.bind (.bind (liftAuthPrim1_celim P (shcrSendLet_celim S _ _ true P) _) (.refl _))
        (.refl _))
      (.refl _)))
    (.bind (.refl _) (.caseOpt _
      (.bind (.bind (liftAuthPrim1_celim P (shcrSendLet_celim S _ _ false P) _) (.refl _))
        (.refl _))
      (.refl _)))
    (.refl _) (.refl _) (.refl _) (.refl _) (.refl _) (.refl _)

end Handles

/-! ### Program-level refinement -/

section Programs

variable (S : Setup) (b : QueryBudget)

set_option quotPrecheck false in
local notation "ShcrH" => AuthCoreKArmsH.shcrAuth1KeyKindProgH S b
set_option quotPrecheck false in
local notation "Shcr" => AuthCoreKArms.shcrAuth1KeyKindProg S b

-- Stage-1 outcomes of `shcr` (shared by both programs).
set_option quotPrecheck false in
local notation "ShcrMid" =>
  Mid (authSpec S) (Ty.bool : Ty pqAtomicSig).denote (embedTy pauseTy).denote
    (Ty.prod (embedTy shcrStTy) AuthCoreK.roBothAvlTy).denote (PB 1568 : Ty pqAtomicSig).denote

private theorem prodMap_id_id {ι : Type} {T : OracleSpec.{0, 0} ι} {β σ : Type}
    (x : OracleComp T (β × σ)) : Prod.map id id <$> x = x := by
  simp

private theorem forgetPreOut_id_id {ι : Type} {T : OracleSpec.{0, 0} ι} {β χ π σ : Type}
    (x : OracleComp T ((β × σ) ⊕ (χ × (π × σ)))) :
    forgetPreOut (R_den := β) (ch_den := χ) (id : π → π) (id : σ → σ) <$> x = x := by
  simp [forgetPreOut]

private theorem hPre_emul : ∀ s' s q, s' = s →
    Emul pow8Q (PreRel (· = ·) (· = ·)) ((ShcrH).handlePre.eval (.cons s' (.cons q .nil)))
      ((Shcr).handlePre.eval (.cons s (.cons q .nil))) := by
  intro s' s q hs
  subst hs
  exact Emul.toPreRel_eq
    ((shcrKindHandlePre_crel S (AuthCoreK.AuthKindFuels.ofBudget S b)).eval _)

private theorem hPost_emul : ∀ s' s q, s' = s →
    Emul pow8Q (Emul.StRel (· = ·)) ((ShcrH).handlePost.eval (.cons s' (.cons q .nil)))
      ((Shcr).handlePost.eval (.cons s (.cons q .nil))) := by
  intro s' s q hs
  subst hs
  exact Emul.toStRel_eq
    ((shcrKindHandlePost_crel S (AuthCoreK.AuthKindFuels.ofBudget S b)).eval _)

/-- **Query-bound side**, stage 1: the hoisted `shcr` program's `eval1` is emulated by the
original's up to `pow8` primitive queries, with equal outcomes. -/
theorem shcrAuth1KeyKindProgH_eval1_emul
    (A : (Ty.unit : Ty pqAtomicSig).denote →
      OracleComp (unifSpec + authSpec S) (Ty.bool : Ty pqAtomicSig).denote)
    (x : (Ty.prod (PB 1568) (PB 3168) : Ty pqAtomicSig).denote) (fuel : ℕ)
    (dflt : (Ty.bool : Ty pqAtomicSig).denote) :
    Emul pow8Q (· = ·) ((ShcrH).eval1 A x fuel dflt) ((Shcr).eval1 A x fuel dflt) := by
  refine (Emul.twoStageEval1 (ShcrH) (Shcr) (· = ·) (· = ·) (fun _ => Emul.rfl' _) x
    (Emul.toStRel_eq (Emul.rfl' _)) (hPre_emul S b) (fun s' s _ hs => hs ▸ Emul.rfl' _)
    A fuel dflt).mono ?_
  rintro ⟨c', m'⟩ ⟨c, m⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  subst h1
  rw [MidRel.eq_of_eq h2]
  rfl

/-- **Query-bound side**, stage 2, from any (common) stage-1 outcome. -/
theorem shcrAuth1KeyKindProgH_eval2_emul (m : ShcrMid)
    (y : (Ty.prod (PB 32) (PB 1568) : Ty pqAtomicSig).denote) (fuel : ℕ)
    (dflt : (Ty.bool : Ty pqAtomicSig).denote) :
    Emul pow8Q (· = ·) ((ShcrH).eval2 m y fuel dflt) ((Shcr).eval2 m y fuel dflt) :=
  Emul.twoStageEval2 (ShcrH) (Shcr) (· = ·) (· = ·) (fun _ => Emul.rfl' _)
    (fun s' s p' p _ hs hp => by subst hs; subst hp; exact Emul.toStRel_eq (Emul.rfl' _))
    (hPost_emul S b) (fun s' s _ _ hs => hs ▸ Emul.rfl' _) (MidRel.refl_eq m) y fuel dflt

/-- Index type of the `Auth` primitive challenger interface. -/
local notation "PrimIdx" => ℕ ⊕ PrimQuery

theorem shcrAuth1KeyKindProgH_isQueryBoundP1
    (A : (Ty.unit : Ty pqAtomicSig).denote →
      OracleComp (unifSpec + authSpec S) (Ty.bool : Ty pqAtomicSig).denote)
    (x : (Ty.prod (PB 1568) (PB 3168) : Ty pqAtomicSig).denote) (fuel : ℕ)
    (dflt : (Ty.bool : Ty pqAtomicSig).denote)
    (p : PrimIdx → Prop) [DecidablePred p] (hdisj : ∀ t, pow8Q t → ¬ p t) {n : ℕ}
    (hb : IsQueryBoundP ((Shcr).eval1 A x fuel dflt) p n) :
    IsQueryBoundP ((ShcrH).eval1 A x fuel dflt) p n :=
  (shcrAuth1KeyKindProgH_eval1_emul S b A x fuel dflt).isQueryBoundP p hdisj hb

theorem shcrAuth1KeyKindProgH_isQueryBoundP2 (m : ShcrMid)
    (y : (Ty.prod (PB 32) (PB 1568) : Ty pqAtomicSig).denote) (fuel : ℕ)
    (dflt : (Ty.bool : Ty pqAtomicSig).denote)
    (p : PrimIdx → Prop) [DecidablePred p] (hdisj : ∀ t, pow8Q t → ¬ p t) {n : ℕ}
    (hb : IsQueryBoundP ((Shcr).eval2 m y fuel dflt) p n) :
    IsQueryBoundP ((ShcrH).eval2 m y fuel dflt) p n :=
  (shcrAuth1KeyKindProgH_eval2_emul S b m y fuel dflt).isQueryBoundP p hdisj hb

/-- Step simulation modulo `primElim0 P` with identity forgets and no budget predicates. -/
theorem shcrAuth1KeyKindProgH_forgetSim (P : Primitives)
    (x : (Ty.prod (PB 1568) (PB 3168) : Ty pqAtomicSig).denote) :
    TwoStageForgetSimUnder (primElim0 P) (ShcrH) (Shcr) id id (m := 0) (fun _ _ => False)
      (fun _ => 0) x (fun _ _ => True) (fun _ _ _ => True) where
  hInit := ⟨(congrArg (simulateQ (primElim0 P)) (prodMap_id_id _)).trans rfl,
    fun _ _ => trivial⟩
  hPre _ _ _ _ _ _ :=
    ⟨(congrArg (simulateQ (primElim0 P)) (forgetPreOut_id_id _)).trans
      ((shcrKindHandlePre_celim S (AuthCoreK.AuthKindFuels.ofBudget S b) P).eval _),
     fun _ _ _ => trivial, fun _ _ _ _ => trivial⟩
  hChDone _ _ _ _ _ := rfl
  hResume _ _ _ _ _ _ :=
    ⟨(congrArg (simulateQ (primElim0 P)) (prodMap_id_id _)).trans rfl, fun _ _ => trivial⟩
  hPost _ _ _ _ _ _ :=
    ⟨(congrArg (simulateQ (primElim0 P)) (prodMap_id_id _)).trans
      ((shcrKindHandlePost_celim S (AuthCoreK.AuthKindFuels.ofBudget S b) P).eval _),
     fun _ _ => trivial⟩
  hFinish _ _ _ _ _ _ := rfl

/-- **Advantage side**, stage 1: equal `eval1` after pure primitive elimination. -/
theorem shcrAuth1KeyKindProgH_eval1_elim (P : Primitives)
    (A : (Ty.unit : Ty pqAtomicSig).denote →
      OracleComp (unifSpec + authSpec S) (Ty.bool : Ty pqAtomicSig).denote)
    (x : (Ty.prod (PB 1568) (PB 3168) : Ty pqAtomicSig).denote) (fuel : ℕ)
    (dflt : (Ty.bool : Ty pqAtomicSig).denote) :
    simulateQ (primElim0 P) ((ShcrH).eval1 A x fuel dflt) =
      simulateQ (primElim0 P) ((Shcr).eval1 A x fuel dflt) := by
  have h := ((shcrAuth1KeyKindProgH_forgetSim S b P x).eval1_eq A (fun _ j => j.elim0) fuel
    dflt).1
  rw [← h]
  congr 1
  conv_lhs => rw [← id_map ((ShcrH).eval1 A x fuel dflt)]
  congr 1
  funext cm
  rcases cm with ⟨c, m⟩
  cases m <;> rfl

/-- **Advantage side**, stage 2: equal `eval2` after pure primitive elimination, from any
(common) stage-1 outcome. -/
theorem shcrAuth1KeyKindProgH_eval2_elim (P : Primitives)
    (x : (Ty.prod (PB 1568) (PB 3168) : Ty pqAtomicSig).denote) (m : ShcrMid)
    (y : (Ty.prod (PB 32) (PB 1568) : Ty pqAtomicSig).denote) (fuel : ℕ)
    (dflt : (Ty.bool : Ty pqAtomicSig).denote) :
    simulateQ (primElim0 P) ((ShcrH).eval2 m y fuel dflt) =
      simulateQ (primElim0 P) ((Shcr).eval2 m y fuel dflt) := by
  have hm : MidSimInv (G := authSpec S) (m := 0) (fun _ _ => False) (fun _ => 0)
      (fun _ _ => True) (fun _ _ _ => True) m := by
    cases m with
    | done _ _ => exact ⟨fun j => j.elim0, fun j => j.elim0, trivial⟩
    | paused _ _ _ _ _ =>
      exact ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, trivial,
        fun _ j => j.elim0⟩
  have h := (shcrAuth1KeyKindProgH_forgetSim S b P x).eval2_eq m hm y fuel dflt
  rw [h]
  cases m <;> rfl

/-- **Advantage side**, experiment form: for every challenger implementation absorbing
`primElim0 P`, the two-stage experiments of the hoisted and original programs coincide. -/
theorem shcrAuth1KeyKindProgH_simulateQ_eval_bind_eq (P : Primitives)
    {ι'' : Type} {T'' : OracleSpec ι''} {β : Type}
    (impl : QueryImpl PrimBaseSpec (OracleComp T''))
    (hAbs : ∀ q, simulateQ impl (primElim0 P q) = impl q)
    (A : (Ty.unit : Ty pqAtomicSig).denote →
      OracleComp (unifSpec + authSpec S) (Ty.bool : Ty pqAtomicSig).denote)
    (x : (Ty.prod (PB 1568) (PB 3168) : Ty pqAtomicSig).denote) (fuel1 fuel2 : ℕ)
    (dflt : (Ty.bool : Ty pqAtomicSig).denote)
    (chall : (PB 1568 : Ty pqAtomicSig).denote →
      ((Ty.prod (PB 32) (PB 1568) : Ty pqAtomicSig).denote →
        OracleComp T'' (PB 1568 : Ty pqAtomicSig).denote) → OracleComp T'' β) :
    (simulateQ impl ((ShcrH).eval1 A x fuel1 dflt) >>= fun cm =>
      chall cm.1 (fun y => simulateQ impl ((ShcrH).eval2 cm.2 y fuel2 dflt))) =
    (simulateQ impl ((Shcr).eval1 A x fuel1 dflt) >>= fun cm =>
      chall cm.1 (fun y => simulateQ impl ((Shcr).eval2 cm.2 y fuel2 dflt))) :=
  (shcrAuth1KeyKindProgH_forgetSim S b P x).simulateQ_eval_bind_eq impl hAbs A
    (fun _ j => j.elim0) fuel1 fuel2 dflt chall

end Programs

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShcrKHRefine
