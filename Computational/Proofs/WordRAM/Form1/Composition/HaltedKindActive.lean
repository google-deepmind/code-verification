/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KindOK`, `lowerKindC` exported)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
-- proof-setup: allow-public-import (`activeAnsPred` exported)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
-- proof-setup: allow-public-import (`compKindIface` in exported `kLive`)
public import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps

/-!
# Active-tag transfer for `KindOK` (GENERIC-KOK H3)

Untrusted, proofs only. `compKindAnsPred` is `True` on the rest (`.inr`) tags of `compKindIface`,
and those tags have unbounded codomains, so no `IfHooks` is `AnsSound` against it. Every lowered
computation `lowerKindC c` queries only `.inl` tags (`queriesIn_kLive_lowerKindC`, proved
structurally, without evaluating `lowerKindC`). Under `QueriesIn U cm`, `compFitsW`, `compQFit`,
guarded support and `dynX` all agree for `A` and `activeAnsPred U A`, so a `KindOK` against the
restricted predicate transfers back (`KindOK.of_active`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindActive

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Comp Env Iface Sig Ty atomicE2EOps atomicSig e2eKeyIndTargetIface foldML
  iterM)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueriesIn.mono queriesIn_true)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireCoins wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (queriesIn_inlR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (AllWireQueriesIn
  activeAnsPred dynX_eq_activeAnsPred gsupp_eq_activeAnsPred wireEval_allWireQueriesIn)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (KindOK lowerKindC
  pureifyComp)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (queriesIn_compUnInl)

/-! ## `AllWireQueriesIn` through `iterM` / `foldML` -/

section Wire

variable {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}

private theorem allWireQueriesIn_bind' {U : I.Tag → Prop} {α β : Type}
    {oa : OracleComp (unifSpec + wireSpec I) α}
    {ob : α → OracleComp (unifSpec + wireSpec I) β}
    (ha : AllWireQueriesIn U oa) (hb : ∀ a, AllWireQueriesIn U (ob a)) :
    AllWireQueriesIn U (oa >>= ob) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa only [pure_bind] using hb a
  | query_bind t mx ih =>
    simp only [AllWireQueriesIn, construct_query_bind] at ha
    rw [bind_assoc]
    simp only [AllWireQueriesIn, construct_query_bind]
    rcases t with u | gx
    · exact fun v => ih v (ha v)
    · exact ⟨ha.1, fun y => ih y (ha.2 y)⟩

private theorem allWireQueriesIn_iterM' {U : I.Tag → Prop} {α : Type}
    {f : α → OracleComp (unifSpec + wireSpec I) α}
    (hf : ∀ a, AllWireQueriesIn U (f a)) :
    ∀ (n : ℕ) (a : α), AllWireQueriesIn U (iterM f n a)
  | 0, _ => by simp [iterM, AllWireQueriesIn]
  | n + 1, a => allWireQueriesIn_bind' (hf a) (allWireQueriesIn_iterM' hf n)

private theorem allWireQueriesIn_foldML' {U : I.Tag → Prop} {α β : Type}
    {f : α → β → OracleComp (unifSpec + wireSpec I) β}
    (hf : ∀ x acc, AllWireQueriesIn U (f x acc)) :
    ∀ (xs : List α) (acc : β), AllWireQueriesIn U (foldML f acc xs)
  | [], _ => by simp [foldML, AllWireQueriesIn]
  | x :: xs, acc => allWireQueriesIn_bind' (hf x acc) (allWireQueriesIn_foldML' hf xs)

end Wire

/-! ## `compFitsW` / `compQFit` congruence under `QueriesIn` -/

section Congr

variable {S₀ : Sig} {O : _root_.ReductionDsl.Ops S₀} {ι : Type} {T : OracleSpec ι}
  {I : Iface S₀ T}

theorem compFitsW_iff_activeAnsPred {U : I.Tag → Prop} (w : ℕ)
    (enc : (b : S₀.Base) → S₀.den b → List Bool) (A : AnsPred I) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ),
      QueriesIn U cm → (compFitsW w enc A cm ρ ↔ compFitsW w enc (activeAnsPred U A) cm ρ)
  | _, _, .ret _, _, _ => Iff.rfl
  | _, _, .bind c k, ρ, h => by
      simp only [compFitsW,
        gsupp_eq_activeAnsPred A (wireEval c ρ) (wireEval_allWireQueriesIn c ρ h.1)]
      exact and_congr (compFitsW_iff_activeAnsPred w enc A c ρ h.1)
        (forall_congr' fun x => imp_congr_right fun _ => and_congr_right fun _ =>
          compFitsW_iff_activeAnsPred w enc A k (.cons x ρ) h.2)
  | _, _, .ite b c d, ρ, h => by
      simp only [compFitsW]
      refine and_congr_right fun _ => ?_
      split_ifs
      · exact compFitsW_iff_activeAnsPred w enc A c ρ h.1
      · exact compFitsW_iff_activeAnsPred w enc A d ρ h.2
  | _, _, .caseOpt e n s, ρ, h => by
      simp only [compFitsW]
      refine and_congr_right fun _ => ?_
      cases e.eval ρ with
      | none => exact compFitsW_iff_activeAnsPred w enc A n ρ h.1
      | some v => exact compFitsW_iff_activeAnsPred w enc A s (.cons v ρ) h.2
  | _, _, .caseSum e l r, ρ, h => by
      simp only [compFitsW]
      refine and_congr_right fun _ => ?_
      cases e.eval ρ with
      | inl a => exact compFitsW_iff_activeAnsPred w enc A l (.cons a ρ) h.1
      | inr b => exact compFitsW_iff_activeAnsPred w enc A r (.cons b ρ) h.2
  | _, _, .sample _ _, _, _ => Iff.rfl
  | _, _, .query g e, ρ, hg => by
      simp only [compFitsW, activeAnsPred]
      exact and_congr_right fun _ => forall_congr' fun y =>
        imp_congr_left ⟨fun hy => ⟨hg, hy⟩, fun hy => hy.2⟩
  | _, _, .iter n e body, ρ, hb => by
      simp only [compFitsW]
      refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun k =>
        imp_congr_right fun _ => forall_congr' fun a => ?_
      have hiter : AllWireQueriesIn U (iterM (fun a' => wireEval body (.cons a' ρ)) k (e.eval ρ)) :=
        allWireQueriesIn_iterM' (fun a' => wireEval_allWireQueriesIn body (.cons a' ρ) hb) k
          (e.eval ρ)
      rw [gsupp_eq_activeAnsPred A _ hiter]
      exact imp_congr_right fun _ => and_congr_right fun _ =>
        compFitsW_iff_activeAnsPred w enc A body (.cons a ρ) hb
  | _, _, .findM K l p, ρ, hp => by
      simp only [compFitsW]
      exact and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun x =>
        imp_congr_right fun _ => compFitsW_iff_activeAnsPred w enc A p (.cons x ρ) hp
  | _, _, .anyM K l p, ρ, hp => by
      simp only [compFitsW]
      exact and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun x =>
        imp_congr_right fun _ => compFitsW_iff_activeAnsPred w enc A p (.cons x ρ) hp
  | _, _, .mapM K l f, ρ, hf => by
      simp only [compFitsW]
      exact and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun x =>
        imp_congr_right fun _ => compFitsW_iff_activeAnsPred w enc A f (.cons x ρ) hf
  | _, _, .consumeFirstM K l p mk, ρ, hp => by
      simp only [compFitsW]
      exact and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun x =>
        imp_congr_right fun _ => and_congr_left fun _ =>
          compFitsW_iff_activeAnsPred w enc A p (.cons x ρ) hp
  | _, _, .foldM K l z f, ρ, hf => by
      simp only [compFitsW]
      refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        forall_congr' fun k => imp_congr_right fun _ => forall_congr' fun x =>
          imp_congr_right fun _ => forall_congr' fun acc => ?_
      have hfold : AllWireQueriesIn U (foldML (fun x' acc' => wireEval f (.cons x' (.cons acc' ρ)))
          (z.eval ρ) ((l.eval ρ).take k)) :=
        allWireQueriesIn_foldML'
          (fun x' acc' => wireEval_allWireQueriesIn f (.cons x' (.cons acc' ρ)) hf)
          ((l.eval ρ).take k) (z.eval ρ)
      rw [gsupp_eq_activeAnsPred A _ hfold]
      exact imp_congr_right fun _ => and_congr_right fun _ =>
        compFitsW_iff_activeAnsPred w enc A f (.cons x (.cons acc ρ)) hf

theorem compQFit_iff_activeAnsPred {U : I.Tag → Prop} (A : AnsPred I)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ),
      QueriesIn U cm → (compQFit A Q cm ρ ↔ compQFit (activeAnsPred U A) Q cm ρ)
  | _, _, .ret _, _, _ => Iff.rfl
  | _, _, .bind c k, ρ, h => by
      simp only [compQFit,
        gsupp_eq_activeAnsPred A (wireEval c ρ) (wireEval_allWireQueriesIn c ρ h.1)]
      exact and_congr (compQFit_iff_activeAnsPred A Q c ρ h.1)
        (forall_congr' fun x => imp_congr_right fun _ =>
          compQFit_iff_activeAnsPred A Q k (.cons x ρ) h.2)
  | _, _, .ite b c d, ρ, h => by
      simp only [compQFit]
      split_ifs
      · exact compQFit_iff_activeAnsPred A Q c ρ h.1
      · exact compQFit_iff_activeAnsPred A Q d ρ h.2
  | _, _, .caseOpt e n s, ρ, h => by
      simp only [compQFit]
      cases e.eval ρ with
      | none => exact compQFit_iff_activeAnsPred A Q n ρ h.1
      | some v => exact compQFit_iff_activeAnsPred A Q s (.cons v ρ) h.2
  | _, _, .caseSum e l r, ρ, h => by
      simp only [compQFit]
      cases e.eval ρ with
      | inl a => exact compQFit_iff_activeAnsPred A Q l (.cons a ρ) h.1
      | inr b => exact compQFit_iff_activeAnsPred A Q r (.cons b ρ) h.2
  | _, _, .sample _ _, _, _ => Iff.rfl
  | _, _, .query _ _, _, _ => Iff.rfl
  | _, _, .iter n e body, ρ, hb => by
      simp only [compQFit]
      refine forall_congr' fun k => imp_congr_right fun _ => forall_congr' fun a => ?_
      have hiter : AllWireQueriesIn U (iterM (fun a' => wireEval body (.cons a' ρ)) k (e.eval ρ)) :=
        allWireQueriesIn_iterM' (fun a' => wireEval_allWireQueriesIn body (.cons a' ρ) hb) k
          (e.eval ρ)
      rw [gsupp_eq_activeAnsPred A _ hiter]
      exact imp_congr_right fun _ => compQFit_iff_activeAnsPred A Q body (.cons a ρ) hb
  | _, _, .findM K l p, ρ, hp => by
      simp only [compQFit]
      exact forall_congr' fun x => imp_congr_right fun _ =>
        compQFit_iff_activeAnsPred A Q p (.cons x ρ) hp
  | _, _, .anyM K l p, ρ, hp => by
      simp only [compQFit]
      exact forall_congr' fun x => imp_congr_right fun _ =>
        compQFit_iff_activeAnsPred A Q p (.cons x ρ) hp
  | _, _, .mapM K l f, ρ, hf => by
      simp only [compQFit]
      exact forall_congr' fun x => imp_congr_right fun _ =>
        compQFit_iff_activeAnsPred A Q f (.cons x ρ) hf
  | _, _, .consumeFirstM K l p mk, ρ, hp => by
      simp only [compQFit]
      exact forall_congr' fun x => imp_congr_right fun _ =>
        compQFit_iff_activeAnsPred A Q p (.cons x ρ) hp
  | _, _, .foldM K l z f, ρ, hf => by
      simp only [compQFit]
      refine forall_congr' fun k => imp_congr_right fun _ => forall_congr' fun x =>
        imp_congr_right fun _ => forall_congr' fun acc => ?_
      have hfold : AllWireQueriesIn U (foldML (fun x' acc' => wireEval f (.cons x' (.cons acc' ρ)))
          (z.eval ρ) ((l.eval ρ).take k)) :=
        allWireQueriesIn_foldML'
          (fun x' acc' => wireEval_allWireQueriesIn f (.cons x' (.cons acc' ρ)) hf)
          ((l.eval ρ).take k) (z.eval ρ)
      rw [gsupp_eq_activeAnsPred A _ hfold]
      exact imp_congr_right fun _ => compQFit_iff_activeAnsPred A Q f (.cons x (.cons acc ρ)) hf

/-- **`KindOK.of_active`**: a `KindOK` against `activeAnsPred U A` transfers to `A` when every
query of `cm` is in `U`. -/
theorem KindOK.of_active {U : I.Tag → Prop} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {A : AnsPred I} {Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD O I}
    {Γ : List (Ty S₀)} {t : Ty S₀} {P : Env Γ → Prop} {cm : Comp O I Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : KindOK w enc (activeAnsPred U A) Q_dom W P cm Q B) (hU : QueriesIn U cm) :
    KindOK w enc A Q_dom W P cm Q B where
  sok :=
    { fits := fun ρ hp hρ => (compFitsW_iff_activeAnsPred w enc A cm ρ hU).2 (h.sok.fits ρ hp hρ)
      post := fun ρ hp hρ y hy => h.sok.post ρ hp hρ y (by
        rwa [← gsupp_eq_activeAnsPred A (wireEval cm ρ) (wireEval_allWireQueriesIn cm ρ hU)])
      dyn := fun ρ hp hρ =>
        (dynX_eq_activeAnsPred A W cm ρ hU).trans_le (h.sok.dyn ρ hp hρ) }
  qfit ρ hp hρ := (compQFit_iff_activeAnsPred A Q_dom cm ρ hU).2 (h.qfit ρ hp hρ)

end Congr

/-! ## `kLive` and `lowerKindC` -/

/-- Live tags of `compKindIface`: everything except the rest (`.inr`) tags. -/
@[expose] def kLive {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
    {w : ℕ} {hw : 0 < w} (g : (compKindIface S ℓ Pt MP w hw).Tag) : Prop :=
  ∃ g', g = Sum.inl g'

/-- Every query of `lowerKindC c` is live (structural, through `compUnInl`/`Comp.inlR`). -/
theorem queriesIn_kLive_lowerKindC (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t) :
    QueriesIn (kLive (S := S) (MP := MP) (hw := hw)) (lowerKindC S ℓ MP w hw c) := by
  unfold lowerKindC pureifyComp
  rw [queriesIn_compUnInl, queriesIn_compUnInl, queriesIn_inlR]
  exact QueriesIn.mono (fun g _ => ⟨g, rfl⟩) _ (queriesIn_true _)

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindActive
