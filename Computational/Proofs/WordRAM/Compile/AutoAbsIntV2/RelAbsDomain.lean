/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.OpQuery -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Auto.AbsDomain -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Auto.AbsShape -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Auto.Analyzer -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.AutoAbsInt.RefinedAnalyzer -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NatRange -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ReSamp -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits

/-!
# Relational-Refinement Abstract Domain (`Compile/AutoAbsIntV2/RelAbsDomain`)

Untrusted, proof-only, `std3`-pure unification of `RefinedAnalyzer`, `AbsShape`/`ShapeOK`,
`NatRange.Shp`, and `CheckPostGen`/`ValLev` into a single relational abstract domain:

1. **`AutoExprOKRel`, `AutoOKRel`, `AutoOKRelAcc` (§1)**:
   Threads an arbitrary per-family relational invariant `RelInv : Env Γ → Prop` and output
   postcondition `Post : Env Γ → t.denote → Prop` alongside `AbsEnv.Sat` and `AbsVal.Sat` (so
   domain invariants like `VpCap`/`vrCostSum`, `FsBookStrongOK`, `ChainWF`, `AvlShape`,
   `PrefixKeyKiAndShortInv`, and `Fig8RMatch` stay directly inside the walker!).
2. **Unified Base-Sort Domains & Relational Hooks (§2)**:
   - `shpBaseAbs` + `absValOfShp` / `absEnvOfAEnv` (`NatRange.Shp` ↔ `AbsVal` isomorphism and
     `shapeOK_of_autoOKRel_shp`),
   - `levBaseAbs` (level-indexed base domain subsuming `ValLev` / `CheckPostGen`),
   - `RelOpHooks` & `RelIfHooks` (relational operator/query/sampler hooks with trivial lifts from
     `OpAbsHooks` & `IfAbsHooks`).
3. **Context-Renaming Invariance (`renameM`, §3)** and **O(1) `noOpB` / `noGrowNatB` Fast Paths
   (§4)**.
4. **Complete 32-`Expr` Work-Normalized, Tag-Pruning, Join-Free Rules (§5)** and **Complete
   13-`Comp` Work-Normalized, Path-Refining, Relational Rules (§6)** — including general `bind`
   without `AbsVal.Caps` (via `compFitsW_val`) and constant + step-indexed `iter` / `foldM`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain

open OracleComp OracleSpec
open _root_.MainSecurity (Fits)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var anyML consumeFirstML findML foldML
  iterM liftRen mapML)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX loopX)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl qFree)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsEnv AbsVal BaseAbs BoolAbs NatAbs
  OptTag SumTag envFitsW_of_sat valFitsW_of_sat)
open Computational.Proofs.WordRAM.Compile.Auto.AbsShape (ExprShapeOK ShapeOK ShapeOKAcc envTl)
open Computational.Proofs.WordRAM.Compile.Auto.Analyzer (AutoExprOK AutoOK AutoOKAcc IfAbsHooks
  OpAbsHooks)
open Computational.Proofs.WordRAM.Compile.AutoAbsInt.RefinedAnalyzer (PathProj extractPathVar
  extractPathVar_eval)
open Computational.Proofs.WordRAM.Compile.CanonQueries (WireQDom wireQDom_of_compQFit)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.CompXBExact (SitesOK compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX exactX_le_dynX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_coins_subset gsupp_consumeFirstML_mem
  gsupp_findML_mem gsupp_mapML_mem gsupp_query_inr_subset mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  opFitsK wireEval)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Caps EnvSat Sat Shp)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)

/-! ## §1. Relational Refinement Certificates (`AutoExprOKRel`, `AutoOKRel`, `AutoOKRelAcc`) -/

section CoreCerts

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (B : BaseAbs S enc)

/-- **Relational Expression Certificate**: threads an arbitrary relational environment invariant
`RelInv : Env Γ → Prop` and output relational postcondition `Post : Env Γ → t.denote → Prop`
alongside `AbsEnv.Sat` / `AbsVal.Sat`, `exprFitsW`, and `exprWork ≤ workCap`. -/
@[expose] def AutoExprOKRel (opW : (o : O.Op) → (O.dom o).denote → Nat)
    {Γ : List (Ty S)} {t : Ty S} (ε : AbsEnv B Γ) (RelInv : Env Γ → Prop)
    (e : Expr O Γ t) (U : AbsVal B t) (Post : Env Γ → t.denote → Prop) (workCap : Nat) : Prop :=
  ∀ ρ : Env Γ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → RelInv ρ →
    exprFitsW w enc e ρ ∧
    AbsVal.Sat B w t U (e.eval ρ) ∧
    Post ρ (e.eval ρ) ∧
    exprWork opW e ρ ≤ workCap

/-- **Relational 4-in-1 Computation Certificate**: simultaneously discharges `compFitsW`,
output `AbsVal.Sat ∧ Post` over `gsupp`, `compQFit` (hence `WireQDom`), and `dynX ≤ workCap`
under `EnvFitsW ∧ AbsEnv.Sat ∧ RelInv`. -/
@[expose] def AutoOKRel (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (W : SiteD O I)
    {Γ : List (Ty S)} {t : Ty S} (ε : AbsEnv B Γ) (RelInv : Env Γ → Prop)
    (c : Comp O I Γ t) (U : AbsVal B t) (Post : Env Γ → t.denote → Prop) (workCap : Nat) : Prop :=
  ∀ ρ : Env Γ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → RelInv ρ →
    compFitsW w enc A c ρ ∧
    (∀ y ∈ gsupp I A (wireEval c ρ), AbsVal.Sat B w t U y ∧ Post ρ y) ∧
    compQFit A Q c ρ ∧
    dynX A W c ρ ≤ workCap

/-- **Work-Accumulated Relational 4-in-1 Certificate**: tracks `used + dynX ≤ cap` to prevent
exponential `Nat.max` trees and `0 + bigLit` kernel blowups. -/
@[expose] def AutoOKRelAcc (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (W : SiteD O I) {Γ : List (Ty S)} {t : Ty S} (ε : AbsEnv B Γ) (RelInv : Env Γ → Prop)
    (c : Comp O I Γ t) (U : AbsVal B t) (Post : Env Γ → t.denote → Prop) (used cap : Nat) : Prop :=
  ∀ ρ : Env Γ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → RelInv ρ →
    compFitsW w enc A c ρ ∧
    (∀ y ∈ gsupp I A (wireEval c ρ), AbsVal.Sat B w t U y ∧ Post ρ y) ∧
    compQFit A Q c ρ ∧
    used + dynX A W c ρ ≤ cap

variable {w enc B}

/-- Trivial relational invariant (`True`). -/
abbrev RelTrue {Γ : List (Ty S)} : Env Γ → Prop := fun _ => True

/-- Trivial relational postcondition (`True`). -/
abbrev PostTrue {Γ : List (Ty S)} {t : Ty S} : Env Γ → t.denote → Prop := fun _ _ => True

/-! ### Bridges with `AutoExprOK`, `AutoOK`, `AutoOKAcc`, `ExprShapeOK`, `ShapeOK` -/

theorem autoExprOKRel_of_autoExprOK {opW : (o : O.Op) → (O.dom o).denote → Nat}
    {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {e : Expr O Γ t} {U : AbsVal B t} {wk : Nat}
    (h : AutoExprOK w enc B opW ε e U wk) :
    AutoExprOKRel w enc B opW ε RelTrue e U PostTrue wk := fun ρ hF hρ _ =>
  let ⟨fe, se, we⟩ := h ρ hF hρ
  ⟨fe, se, trivial, we⟩

theorem autoExprOK_of_rel {opW : (o : O.Op) → (O.dom o).denote → Nat}
    {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {e : Expr O Γ t} {U : AbsVal B t}
    {Post : Env Γ → t.denote → Prop} {wk : Nat}
    (h : AutoExprOKRel w enc B opW ε RelTrue e U Post wk) :
    AutoExprOK w enc B opW ε e U wk := fun ρ hF hρ =>
  let ⟨fe, se, _, we⟩ := h ρ hF hρ trivial
  ⟨fe, se, we⟩

theorem autoOKRel_of_autoOK {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {c : Comp O I Γ t}
    {U : AbsVal B t} {wk : Nat}
    (h : AutoOK w enc B A Q W ε c U wk) :
    AutoOKRel w enc B A Q W ε RelTrue c U PostTrue wk := fun ρ hF hρ _ =>
  let ⟨fc, sc, qc, wc⟩ := h ρ hF hρ
  ⟨fc, fun y hy => ⟨sc y hy, trivial⟩, qc, wc⟩

theorem autoOK_of_rel {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {c : Comp O I Γ t}
    {U : AbsVal B t} {Post : Env Γ → t.denote → Prop} {wk : Nat}
    (h : AutoOKRel w enc B A Q W ε RelTrue c U Post wk) :
    AutoOK w enc B A Q W ε c U wk := fun ρ hF hρ =>
  let ⟨fc, sc, qc, wc⟩ := h ρ hF hρ trivial
  ⟨fc, fun y hy => (sc y hy).1, qc, wc⟩

theorem autoOKRelAcc_of_autoOKAcc {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {c : Comp O I Γ t}
    {U : AbsVal B t} {used cap : Nat}
    (h : AutoOKAcc w enc B A Q W ε c U used cap) :
    AutoOKRelAcc w enc B A Q W ε RelTrue c U PostTrue used cap := fun ρ hF hρ _ =>
  let ⟨fc, sc, qc, wc⟩ := h ρ hF hρ
  ⟨fc, fun y hy => ⟨sc y hy, trivial⟩, qc, wc⟩

theorem autoOKAcc_of_rel {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {c : Comp O I Γ t}
    {U : AbsVal B t} {Post : Env Γ → t.denote → Prop} {used cap : Nat}
    (h : AutoOKRelAcc w enc B A Q W ε RelTrue c U Post used cap) :
    AutoOKAcc w enc B A Q W ε c U used cap := fun ρ hF hρ =>
  let ⟨fc, sc, qc, wc⟩ := h ρ hF hρ trivial
  ⟨fc, fun y hy => (sc y hy).1, qc, wc⟩

theorem autoOKRel_of_acc {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {c : Comp O I Γ t} {U : AbsVal B t} {P : Env Γ → t.denote → Prop} {cap : Nat}
    (h : AutoOKRelAcc w enc B A Q W ε R c U P 0 cap) :
    AutoOKRel w enc B A Q W ε R c U P cap := fun ρ hF hρ hR => by
  obtain ⟨fc, sc, qc, hwc⟩ := h ρ hF hρ hR
  rw [Nat.zero_add] at hwc
  exact ⟨fc, sc, qc, hwc⟩

theorem autoOKRelAcc_of_autoOKRel {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {c : Comp O I Γ t} {U₁ U₂ : AbsVal B t} {P₁ P₂ : Env Γ → t.denote → Prop}
    {wc used cap : Nat}
    (h : AutoOKRel w enc B A Q W ε R c U₁ P₁ wc)
    (hle : AbsVal.Le B t U₁ U₂)
    (hP : ∀ ρ y, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      AbsVal.Sat B w t U₁ y → P₁ ρ y → P₂ ρ y)
    (hw : used + wc ≤ cap) :
    AutoOKRelAcc w enc B A Q W ε R c U₂ P₂ used cap := fun ρ hF hρ hR => by
  obtain ⟨fc, sc, qc, hwc⟩ := h ρ hF hρ hR
  exact ⟨fc, fun y hy => ⟨AbsVal.sat_mono B w t U₁ U₂ y hle (sc y hy).1,
      hP ρ y hF hρ hR (sc y hy).1 (sc y hy).2⟩,
    qc, Nat.le_trans (Nat.add_le_add_left hwc used) hw⟩

theorem autoOKRelAcc_used_le {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {c : Comp O I Γ t} {U : AbsVal B t} {P : Env Γ → t.denote → Prop} {u₁ u₂ cap : Nat}
    (h : AutoOKRelAcc w enc B A Q W ε R c U P u₂ cap) (hle : u₁ ≤ u₂) :
    AutoOKRelAcc w enc B A Q W ε R c U P u₁ cap := fun ρ hF hρ hR => by
  obtain ⟨fc, sc, qc, hwc⟩ := h ρ hF hρ hR
  exact ⟨fc, sc, qc, Nat.le_trans (Nat.add_le_add_right hle _) hwc⟩

theorem AutoExprOKRel.weaken {opW : (o : O.Op) → (O.dom o).denote → Nat}
    {Γ : List (Ty S)} {t : Ty S} {ε₁ ε₂ : AbsEnv B Γ} {R₁ R₂ : Env Γ → Prop}
    {e : Expr O Γ t} {U₁ U₂ : AbsVal B t} {P₁ P₂ : Env Γ → t.denote → Prop} {w₁ w₂ : Nat}
    (h : AutoExprOKRel w enc B opW ε₂ R₂ e U₁ P₁ w₁)
    (hEnv : AbsEnv.Le B ε₁ ε₂)
    (hR : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε₁ ρ → R₁ ρ → R₂ ρ)
    (hOut : AbsVal.Le B t U₁ U₂)
    (hP : ∀ ρ v, EnvFitsW w enc ρ → AbsEnv.Sat B w ε₁ ρ → R₁ ρ →
      AbsVal.Sat B w t U₁ v → P₁ ρ v → P₂ ρ v)
    (hw : w₁ ≤ w₂) :
    AutoExprOKRel w enc B opW ε₁ R₁ e U₂ P₂ w₂ := fun ρ hF hρ hR1 => by
  obtain ⟨fe, se, pe, we⟩ := h ρ hF (AbsEnv.sat_mono B w hEnv hρ) (hR ρ hF hρ hR1)
  exact ⟨fe, AbsVal.sat_mono B w t _ _ _ hOut se, hP ρ _ hF hρ hR1 se pe, Nat.le_trans we hw⟩

theorem AutoExprOKRel.work_le {opW : (o : O.Op) → (O.dom o).denote → Nat}
    {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop} {e : Expr O Γ t}
    {U : AbsVal B t} {P : Env Γ → t.denote → Prop} {w₁ w₂ : Nat}
    (h : AutoExprOKRel w enc B opW ε R e U P w₁) (hw : w₁ ≤ w₂) :
    AutoExprOKRel w enc B opW ε R e U P w₂ := fun ρ hF hρ hR => by
  obtain ⟨fe, se, pe, we⟩ := h ρ hF hρ hR
  exact ⟨fe, se, pe, Nat.le_trans we hw⟩

theorem AutoOKRel.weaken {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S} {ε₁ ε₂ : AbsEnv B Γ} {R₁ R₂ : Env Γ → Prop}
    {c : Comp O I Γ t} {U₁ U₂ : AbsVal B t} {P₁ P₂ : Env Γ → t.denote → Prop} {w₁ w₂ : Nat}
    (h : AutoOKRel w enc B A Q W ε₂ R₂ c U₁ P₁ w₁)
    (hEnv : AbsEnv.Le B ε₁ ε₂)
    (hR : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε₁ ρ → R₁ ρ → R₂ ρ)
    (hOut : AbsVal.Le B t U₁ U₂)
    (hP : ∀ ρ y, EnvFitsW w enc ρ → AbsEnv.Sat B w ε₁ ρ → R₁ ρ →
      AbsVal.Sat B w t U₁ y → P₁ ρ y → P₂ ρ y)
    (hw : w₁ ≤ w₂) :
    AutoOKRel w enc B A Q W ε₁ R₁ c U₂ P₂ w₂ := fun ρ hF hρ hR1 => by
  obtain ⟨fc, sc, qc, wc⟩ := h ρ hF (AbsEnv.sat_mono B w hEnv hρ) (hR ρ hF hρ hR1)
  exact ⟨fc, fun y hy => ⟨AbsVal.sat_mono B w t _ _ _ hOut (sc y hy).1,
      hP ρ y hF hρ hR1 (sc y hy).1 (sc y hy).2⟩, qc, Nat.le_trans wc hw⟩

theorem AutoOKRelAcc.weaken {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S} {ε₁ ε₂ : AbsEnv B Γ} {R₁ R₂ : Env Γ → Prop}
    {c : Comp O I Γ t} {U₁ U₂ : AbsVal B t} {P₁ P₂ : Env Γ → t.denote → Prop}
    {u₁ u₂ cap₁ cap₂ : Nat}
    (h : AutoOKRelAcc w enc B A Q W ε₂ R₂ c U₁ P₁ u₂ cap₁)
    (hEnv : AbsEnv.Le B ε₁ ε₂)
    (hR : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε₁ ρ → R₁ ρ → R₂ ρ)
    (hOut : AbsVal.Le B t U₁ U₂)
    (hP : ∀ ρ y, EnvFitsW w enc ρ → AbsEnv.Sat B w ε₁ ρ → R₁ ρ →
      AbsVal.Sat B w t U₁ y → P₁ ρ y → P₂ ρ y)
    (hu : u₁ ≤ u₂) (hcap : cap₁ ≤ cap₂) :
    AutoOKRelAcc w enc B A Q W ε₁ R₁ c U₂ P₂ u₁ cap₂ := fun ρ hF hρ hR1 => by
  obtain ⟨fc, sc, qc, wc⟩ := h ρ hF (AbsEnv.sat_mono B w hEnv hρ) (hR ρ hF hρ hR1)
  exact ⟨fc, fun y hy => ⟨AbsVal.sat_mono B w t _ _ _ hOut (sc y hy).1,
      hP ρ y hF hρ hR1 (sc y hy).1 (sc y hy).2⟩, qc,
    Nat.le_trans (Nat.add_le_add_right hu _) (Nat.le_trans wc hcap)⟩

theorem AutoOKRel.toExprShapeOK {opW : (o : O.Op) → (O.dom o).denote → Nat}
    {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {e : Expr O Γ t} {U : AbsVal B t} {P : Env Γ → t.denote → Prop} {wk : Nat}
    (h : AutoExprOKRel w enc B opW ε R e U P wk) :
    ExprShapeOK w enc opW (fun ρ => AbsEnv.Sat B w ε ρ ∧ R ρ) e
      (fun ρ y => AbsVal.Sat B w t U y ∧ P ρ y) wk where
  fits ρ hP hF := (h ρ hF hP.1 hP.2).1
  post ρ hP hF := ⟨(h ρ hF hP.1 hP.2).2.1, (h ρ hF hP.1 hP.2).2.2.1⟩
  work ρ hP hF := (h ρ hF hP.1 hP.2).2.2.2

theorem AutoOKRel.toShapeOK {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {c : Comp O I Γ t} {U : AbsVal B t} {P : Env Γ → t.denote → Prop} {wk : Nat}
    (h : AutoOKRel w enc B A Q W ε R c U P wk) :
    ShapeOK w enc A W (fun ρ => AbsEnv.Sat B w ε ρ ∧ R ρ) c
      (fun ρ y => AbsVal.Sat B w t U y ∧ P ρ y) wk where
  fits ρ hP hF := (h ρ hF hP.1 hP.2).1
  post ρ hP hF y hy := (h ρ hF hP.1 hP.2).2.1 y hy
  dyn ρ hP hF := (h ρ hF hP.1 hP.2).2.2.2

theorem AutoOKRelAcc.toShapeOKAcc {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {c : Comp O I Γ t} {U : AbsVal B t} {P : Env Γ → t.denote → Prop} {used cap : Nat}
    (h : AutoOKRelAcc w enc B A Q W ε R c U P used cap) :
    ShapeOKAcc w enc A W (fun ρ => AbsEnv.Sat B w ε ρ ∧ R ρ) c
      (fun ρ y => AbsVal.Sat B w t U y ∧ P ρ y) used cap where
  fits ρ hP hF := (h ρ hF hP.1 hP.2).1
  post ρ hP hF y hy := (h ρ hF hP.1 hP.2).2.1 y hy
  dyn ρ hP hF := (h ρ hF hP.1 hP.2).2.2.2

/-! ### Direct Semantic Projections from `AutoOKRel` -/

theorem AutoOKRel.of_envCaps {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {c : Comp O I Γ t} {U : AbsVal B t} {P : Env Γ → t.denote → Prop} {wk : Nat}
    (h : AutoOKRel w enc B A Q W ε R c U P wk) (hCap : AbsEnv.Caps B w ε)
    (ρ : Env Γ) (hρ : AbsEnv.Sat B w ε ρ) (hR : R ρ) :
    compFitsW w enc A c ρ ∧
    (∀ y ∈ gsupp I A (wireEval c ρ), AbsVal.Sat B w t U y ∧ P ρ y) ∧
    compQFit A Q c ρ ∧
    dynX A W c ρ ≤ wk :=
  h ρ (envFitsW_of_sat B w ε ρ hCap hρ) hρ hR

theorem AutoOKRel.toCompFitsW {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {c : Comp O I Γ t} {U : AbsVal B t} {P : Env Γ → t.denote → Prop} {wk : Nat}
    (h : AutoOKRel w enc B A Q W ε R c U P wk) {ρ : Env Γ}
    (hF : EnvFitsW w enc ρ) (hρ : AbsEnv.Sat B w ε ρ) (hR : R ρ) :
    compFitsW w enc A c ρ :=
  (h ρ hF hρ hR).1

theorem AutoOKRel.toGsuppSat {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {c : Comp O I Γ t} {U : AbsVal B t} {P : Env Γ → t.denote → Prop} {wk : Nat}
    (h : AutoOKRel w enc B A Q W ε R c U P wk) {ρ : Env Γ}
    (hF : EnvFitsW w enc ρ) (hρ : AbsEnv.Sat B w ε ρ) (hR : R ρ) :
    ∀ y ∈ gsupp I A (wireEval c ρ), AbsVal.Sat B w t U y :=
  fun y hy => ((h ρ hF hρ hR).2.1 y hy).1

theorem AutoOKRel.toGsuppPost {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {c : Comp O I Γ t} {U : AbsVal B t} {P : Env Γ → t.denote → Prop} {wk : Nat}
    (h : AutoOKRel w enc B A Q W ε R c U P wk) {ρ : Env Γ}
    (hF : EnvFitsW w enc ρ) (hρ : AbsEnv.Sat B w ε ρ) (hR : R ρ) :
    ∀ y ∈ gsupp I A (wireEval c ρ), P ρ y :=
  fun y hy => ((h ρ hF hρ hR).2.1 y hy).2

theorem AutoOKRel.toGsuppValFitsW {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {c : Comp O I Γ t} {U : AbsVal B t} {P : Env Γ → t.denote → Prop} {wk : Nat}
    (h : AutoOKRel w enc B A Q W ε R c U P wk) {ρ : Env Γ}
    (hF : EnvFitsW w enc ρ) (hρ : AbsEnv.Sat B w ε ρ) (hR : R ρ) :
    ∀ y ∈ gsupp I A (wireEval c ρ), ValFitsW w enc t y :=
  compFitsW_val w enc A c ρ hF (h ρ hF hρ hR).1

theorem AutoOKRel.toCompQFit {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {c : Comp O I Γ t} {U : AbsVal B t} {P : Env Γ → t.denote → Prop} {wk : Nat}
    (h : AutoOKRel w enc B A Q W ε R c U P wk) {ρ : Env Γ}
    (hF : EnvFitsW w enc ρ) (hρ : AbsEnv.Sat B w ε ρ) (hR : R ρ) :
    compQFit A Q c ρ :=
  (h ρ hF hρ hR).2.2.1

theorem AutoOKRel.toWireQDom {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {c : Comp O I Γ t} {U : AbsVal B t} {P : Env Γ → t.denote → Prop} {wk : Nat}
    (h : AutoOKRel w enc B A Q W ε R c U P wk) {ρ : Env Γ}
    (hF : EnvFitsW w enc ρ) (hρ : AbsEnv.Sat B w ε ρ) (hR : R ρ) :
    WireQDom I A Q (wireEval c ρ) :=
  wireQDom_of_compQFit I c ρ (h ρ hF hρ hR).2.2.1

theorem AutoOKRel.toDynXLe {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {c : Comp O I Γ t} {U : AbsVal B t} {P : Env Γ → t.denote → Prop} {wk : Nat}
    (h : AutoOKRel w enc B A Q W ε R c U P wk) {ρ : Env Γ}
    (hF : EnvFitsW w enc ρ) (hρ : AbsEnv.Sat B w ε ρ) (hR : R ρ) :
    dynX A W c ρ ≤ wk :=
  (h ρ hF hρ hR).2.2.2

theorem AutoOKRel.toExactXLe {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD O I} {E : ExtCode O} {EC : ExtCodeC O I} (hfin : GsuppFiniteAll I A)
    {Rsite : ∀ {Γ : List (Ty S)} {t : Ty S}, Expr O Γ t → Env Γ → Prop}
    (hec : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ), Rsite e ρ →
      Computational.Proofs.ReductionDsl.CostAlg.IoWork.ExprCalls (fun o x => E.opX o x ≤ W.f o x) e ρ)
    (hsc : ∀ s {Γ : List (Ty S)} (e : Expr O Γ (I.smp.sDom s)) (ρ : Env Γ), Rsite e ρ →
      EC.sampX s (e.eval ρ) ≤ W.s s (e.eval ρ))
    (hqc : ∀ g {Γ : List (Ty S)} (e : Expr O Γ (I.dom g)) (ρ : Env Γ), Rsite e ρ →
      EC.queryX g (e.eval ρ) ≤ W.q g (e.eval ρ))
    {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {c : Comp O I Γ t} {U : AbsVal B t} {P : Env Γ → t.denote → Prop} {wk : Nat}
    (h : AutoOKRel w enc B A Q W ε R c U P wk) {ρ : Env Γ}
    (hF : EnvFitsW w enc ρ) (hρ : AbsEnv.Sat B w ε ρ) (hR : R ρ) (hS : SitesOK A Rsite c ρ) :
    exactX A E EC c ρ ≤ wk :=
  (exactX_le_dynX A E EC W hfin Rsite hec hsc hqc c ρ hS).trans (h ρ hF hρ hR).2.2.2

theorem AutoOKRel.compXB_exactX {A : AnsPred I} (E : ExtCode O) (EC : ExtCodeC O I)
    (hfin : GsuppFiniteAll I A) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    CompXB A E EC c (exactX A E EC c) :=
  Computational.Proofs.WordRAM.Compile.CompXBExact.compXB_exactX A E EC hfin c

end CoreCerts

/-! ## §2. Unified Base-Sort Domains (`shpBaseAbs`, `levBaseAbs`) & Relational Hooks -/

section UnifiedBaseDomains

variable {S : Sig} {enc : (b : S.Base) → S.den b → List Bool}

/-- Base-sort abstract domain mirroring `NatRange.Shp` (`Dom _ := Nat × Nat`: `(szCap, encCap)`). -/
@[expose] def shpBaseAbs (S : Sig) (enc : (b : S.Base) → S.den b → List Bool) : BaseAbs S enc where
  Dom := fun _ => Nat × Nat
  bot := fun _ => (0, 0)
  join := fun _ a b => (max a.1 b.1, max a.2 b.2)
  sub := fun _ a b => (a.1 - b.1, a.2 - b.2)
  addMul := fun _ a n d => (a.1 + n * d.1, a.2 + n * d.2)
  Le := fun _ a b => a.1 ≤ b.1 ∧ a.2 ≤ b.2
  encCap := fun _ a => a.2
  Sat := fun b a v => S.sz b v ≤ a.1 ∧ (enc b v).length ≤ a.2
  le_refl := fun _ _ => ⟨Nat.le_refl _, Nat.le_refl _⟩
  le_trans := fun _ _ _ _ h1 h2 => ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h1.2 h2.2⟩
  le_join_left := fun _ _ _ => ⟨Nat.le_max_left _ _, Nat.le_max_left _ _⟩
  le_join_right := fun _ _ _ => ⟨Nat.le_max_right _ _, Nat.le_max_right _ _⟩
  addMul_mono := fun _ _ d _ _ h =>
    ⟨Nat.add_le_add_left (Nat.mul_le_mul_right d.1 h) _,
     Nat.add_le_add_left (Nat.mul_le_mul_right d.2 h) _⟩
  le_addMul := fun _ a _ _ => ⟨Nat.le_add_right a.1 _, Nat.le_add_right a.2 _⟩
  sat_mono := fun _ _ _ _ h hv => ⟨Nat.le_trans hv.1 h.1, Nat.le_trans hv.2 h.2⟩
  enc_le := fun _ _ _ hv => hv.2

/-- Embed any `NatRange.Shp t` into `AbsVal (shpBaseAbs S enc) t`. -/
@[expose] def absValOfShp : (t : Ty S) → Shp t → AbsVal (shpBaseAbs S enc) t
  | .base _, s => s
  | .unit, _ => ()
  | .bool, _ => .top
  | .nat, n => ⟨n, false⟩
  | .opt t, s => (.any, absValOfShp t s)
  | .prod t u, s => (absValOfShp t s.1, absValOfShp u s.2)
  | .sum t u, s => (.any, absValOfShp t s.1, absValOfShp u s.2)
  | .list t, s => (s.1, absValOfShp t s.2)
  | .tbl t, s => absValOfShp t s

/-- Embed any `NatRange.AEnv Γ` into `AbsEnv (shpBaseAbs S enc) Γ`. -/
@[expose] def absEnvOfAEnv : {Γ : List (Ty S)} → AEnv Γ → AbsEnv (shpBaseAbs S enc) Γ
  | [], .nil => .nil
  | t :: _, .cons s ε => .cons (absValOfShp t s) (absEnvOfAEnv ε)

theorem sat_absValOfShp_of_natRange (w : Nat) :
    ∀ (t : Ty S) (s : Shp t) (v : t.denote),
      Sat enc t s v → AbsVal.Sat (shpBaseAbs S enc) w t (absValOfShp (enc := enc) t s) v
  | .base _, _, _, h => h
  | .unit, _, _, _ => trivial
  | .bool, _, _, _ => trivial
  | .nat, _, _, h => h
  | .opt _, _, none, _ => trivial
  | .opt t, s, some x, h => sat_absValOfShp_of_natRange w t s x h
  | .prod t u, s, v, h =>
      ⟨sat_absValOfShp_of_natRange w t s.1 v.1 h.1, sat_absValOfShp_of_natRange w u s.2 v.2 h.2⟩
  | .sum t _, s, .inl x, h => sat_absValOfShp_of_natRange w t s.1 x h
  | .sum _ u, s, .inr y, h => sat_absValOfShp_of_natRange w u s.2 y h
  | .list t, s, _, h => ⟨h.1, fun x hx => sat_absValOfShp_of_natRange w t s.2 x (h.2 x hx)⟩
  | .tbl t, s, m, h => fun i _ => sat_absValOfShp_of_natRange w t s (m i) (h i)

theorem natRange_of_sat_absValOfShp (w : Nat) :
    ∀ (t : Ty S) (s : Shp t) (v : t.denote),
      t.NoTbl → AbsVal.Sat (shpBaseAbs S enc) w t (absValOfShp (enc := enc) t s) v → Sat enc t s v
  | .base _, _, _, _, h => h
  | .unit, _, _, _, _ => trivial
  | .bool, _, _, _, _ => trivial
  | .nat, _, _, _, h => h
  | .opt _, _, none, _, _ => trivial
  | .opt t, s, some x, ht, h => natRange_of_sat_absValOfShp w t s x ht h
  | .prod t u, s, v, ht, h =>
      ⟨natRange_of_sat_absValOfShp w t s.1 v.1 ht.1 h.1,
       natRange_of_sat_absValOfShp w u s.2 v.2 ht.2 h.2⟩
  | .sum t _, s, .inl x, ht, h => natRange_of_sat_absValOfShp w t s.1 x ht.1 h
  | .sum _ u, s, .inr y, ht, h => natRange_of_sat_absValOfShp w u s.2 y ht.2 h
  | .list t, s, _, ht, h =>
      ⟨h.1, fun x hx => natRange_of_sat_absValOfShp w t s.2 x ht (h.2 x hx)⟩
  | .tbl _, _, _, ht, _ => nomatch ht

theorem caps_absValOfShp_iff (w : Nat) :
    ∀ (t : Ty S) (s : Shp t),
      AbsVal.Caps (shpBaseAbs S enc) w t (absValOfShp (enc := enc) t s) ↔ Caps w t s
  | .base _, _ => Iff.rfl
  | .unit, _ => Iff.rfl
  | .bool, _ => Iff.rfl
  | .nat, _ => Iff.rfl
  | .opt t, s => by
      dsimp only [absValOfShp, AbsVal.Caps, Caps]; simp [caps_absValOfShp_iff w t s]
  | .prod t u, s => and_congr (caps_absValOfShp_iff w t s.1) (caps_absValOfShp_iff w u s.2)
  | .sum t u, s => by
      dsimp only [absValOfShp, AbsVal.Caps, Caps]
      simp [caps_absValOfShp_iff w t s.1, caps_absValOfShp_iff w u s.2]
  | .list t, s => and_congr Iff.rfl (caps_absValOfShp_iff w t s.2)
  | .tbl t, s => caps_absValOfShp_iff w t s

theorem le_absValOfShp_iff :
    ∀ (t : Ty S) (a b : Shp t),
      AbsVal.Le (shpBaseAbs S enc) t (absValOfShp (enc := enc) t a)
        (absValOfShp (enc := enc) t b) ↔ Shp.Le t a b
  | .base _, _, _ => Iff.rfl
  | .unit, _, _ => Iff.rfl
  | .bool, _, _ => Iff.rfl
  | .nat, _, _ => by dsimp only [absValOfShp, AbsVal.Le, NatAbs.Le, Shp.Le]; simp
  | .opt t, a, b => by
      dsimp only [absValOfShp, AbsVal.Le, OptTag.Le, Shp.Le]; simp [le_absValOfShp_iff t a b]
  | .prod t u, a, b => and_congr (le_absValOfShp_iff t a.1 b.1) (le_absValOfShp_iff u a.2 b.2)
  | .sum t u, a, b => by
      dsimp only [absValOfShp, AbsVal.Le, SumTag.Le, Shp.Le]
      simp [le_absValOfShp_iff t a.1 b.1, le_absValOfShp_iff u a.2 b.2]
  | .list t, a, b => and_congr Iff.rfl (le_absValOfShp_iff t a.2 b.2)
  | .tbl t, a, b => le_absValOfShp_iff t a b

theorem sat_absEnvOfAEnv_of_envSat (w : Nat) :
    ∀ {Γ : List (Ty S)} (ε : AEnv Γ) (ρ : Env Γ),
      EnvSat enc ε ρ → AbsEnv.Sat (shpBaseAbs S enc) w (absEnvOfAEnv (enc := enc) ε) ρ
  | [], .nil, .nil, _ => trivial
  | t :: _, .cons s ε, .cons v ρ, h =>
      ⟨sat_absValOfShp_of_natRange w t s v h.1, sat_absEnvOfAEnv_of_envSat w ε ρ h.2⟩

/-- Extract a relational `ShapeOK` (matching `Session`'s `SessOK` with arbitrary relational
precondition `R` and postcondition `P`) directly from `AutoOKRel` over `shpBaseAbs`. -/
theorem shapeOK_of_autoOKRel_shp {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : Nat} {A : AnsPred I} {Qdom : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD O I}
    {Γ : List (Ty S)} {t : Ty S} {ε : AEnv Γ} {R : Env Γ → Prop} {c : Comp O I Γ t}
    {s : Shp t} {P : Env Γ → t.denote → Prop} {B : Nat} (ht : t.NoTbl)
    (h : AutoOKRel w enc (shpBaseAbs S enc) A Qdom W (absEnvOfAEnv ε) R c (absValOfShp t s) P B) :
    ShapeOK w enc A W (fun ρ => EnvSat enc ε ρ ∧ R ρ) c (fun ρ y => Sat enc t s y ∧ P ρ y) B where
  fits ρ hP hF := (h ρ hF (sat_absEnvOfAEnv_of_envSat w ε ρ hP.1) hP.2).1
  post ρ hP hF y hy :=
    let hpair := (h ρ hF (sat_absEnvOfAEnv_of_envSat w ε ρ hP.1) hP.2).2.1 y hy
    ⟨natRange_of_sat_absValOfShp w t s y ht hpair.1, hpair.2⟩
  dyn ρ hP hF := (h ρ hF (sat_absEnvOfAEnv_of_envSat w ε ρ hP.1) hP.2).2.2.2

/-- Level-indexed base-sort abstract value (subsuming PQXDH `ValLev` / `CheckPostGen`, where each
base sort carries a natural level `lev`, byte/size cap `szCap`, and encoding-bit cap `encCap`). -/
structure LevBaseDom where
  lev : Nat
  szCap : Nat
  encCap : Nat
  deriving DecidableEq, Repr

/-- Generic level-indexed base-sort abstract domain (`levBaseAbs`): given a monotone level
predicate `levPred b k v` (`k₁ ≤ k₂ → levPred b k₁ v → levPred b k₂ v`), embeds `ValLev` /
`CheckPostGen` cleanly into `BaseAbs S enc`! -/
@[expose] def levBaseAbs (S : Sig) (enc : (b : S.Base) → S.den b → List Bool)
    (levPred : (b : S.Base) → Nat → S.den b → Prop)
    (hMono : ∀ b k₁ k₂ v, k₁ ≤ k₂ → levPred b k₁ v → levPred b k₂ v) : BaseAbs S enc where
  Dom := fun _ => LevBaseDom
  bot := fun _ => ⟨0, 0, 0⟩
  join := fun _ a b => ⟨max a.lev b.lev, max a.szCap b.szCap, max a.encCap b.encCap⟩
  sub := fun _ a b => ⟨a.lev - b.lev, a.szCap - b.szCap, a.encCap - b.encCap⟩
  addMul := fun _ a n d =>
    ⟨a.lev + n * d.lev, a.szCap + n * d.szCap, a.encCap + n * d.encCap⟩
  Le := fun _ a b => a.lev ≤ b.lev ∧ a.szCap ≤ b.szCap ∧ a.encCap ≤ b.encCap
  encCap := fun _ a => a.encCap
  Sat := fun b a v => levPred b a.lev v ∧ S.sz b v ≤ a.szCap ∧ (enc b v).length ≤ a.encCap
  le_refl := fun _ _ => ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  le_trans := fun _ _ _ _ h1 h2 =>
    ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h1.2.1 h2.2.1, Nat.le_trans h1.2.2 h2.2.2⟩
  le_join_left := fun _ _ _ => ⟨Nat.le_max_left _ _, Nat.le_max_left _ _, Nat.le_max_left _ _⟩
  le_join_right := fun _ _ _ => ⟨Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _⟩
  addMul_mono := fun _ _ d _ _ h =>
    ⟨Nat.add_le_add_left (Nat.mul_le_mul_right d.lev h) _,
     Nat.add_le_add_left (Nat.mul_le_mul_right d.szCap h) _,
     Nat.add_le_add_left (Nat.mul_le_mul_right d.encCap h) _⟩
  le_addMul := fun _ a _ _ =>
    ⟨Nat.le_add_right a.lev _, Nat.le_add_right a.szCap _, Nat.le_add_right a.encCap _⟩
  sat_mono := fun b _ _ v h hv =>
    ⟨hMono b _ _ v h.1 hv.1, Nat.le_trans hv.2.1 h.2.1, Nat.le_trans hv.2.2 h.2.2⟩
  enc_le := fun _ _ _ hv => hv.2.2

/-- Relational operator hooks extending `OpAbsHooks` with concrete input/output relational
predicates (`opRelPre`, `opRelPost`). -/
structure RelOpHooks (O : Ops S) (B : BaseAbs S enc) extends OpAbsHooks O B where
  opRelPre : (o : O.Op) → (O.dom o).denote → Prop := fun _ _ => True
  opRelPost : (o : O.Op) → (O.dom o).denote → (O.cod o).denote → Prop := fun _ _ _ => True

@[expose] def RelOpHooks.Sound {O : Ops S} {B : BaseAbs S enc}
    (w : Nat) (opW : (o : O.Op) → (O.dom o).denote → Nat) (H : RelOpHooks O B) : Prop :=
  ∀ (o : O.Op) (a : AbsVal B (O.dom o)) (x : (O.dom o).denote),
    ValFitsW w enc (O.dom o) x →
    AbsVal.Sat B w (O.dom o) a x →
    H.opCond o a →
    H.opRelPre o x →
    AbsVal.Sat B w (O.cod o) (H.opVal o a) (O.eval o x) ∧
    H.opRelPost o x (O.eval o x) ∧
    O.ioW o x ≤ H.opIo o a ∧
    opW o x ≤ H.opWork o a

@[expose] def RelOpHooks.ofOpAbsHooks {O : Ops S} {B : BaseAbs S enc}
    (H : OpAbsHooks O B) : RelOpHooks O B :=
  { toOpAbsHooks := H }

theorem RelOpHooks.sound_of_opAbsHooks {O : Ops S} {B : BaseAbs S enc}
    {w : Nat} {opW : (o : O.Op) → (O.dom o).denote → Nat} {H : OpAbsHooks O B}
    (hH : H.Sound w opW) : (RelOpHooks.ofOpAbsHooks H).Sound w opW := by
  intro o a x hfx hs hc _
  obtain ⟨h1, h2, h3⟩ := hH o a x hfx hs hc
  exact ⟨h1, trivial, h2, h3⟩

/-- Relational interface hooks extending `IfAbsHooks` with concrete query/sample relational
predicates (`qRelPre`, `qRelPost`, `smpRelPre`, `smpRelPost`). -/
structure RelIfHooks {ι : Type} {T : OracleSpec ι} (I : Iface S T) (B : BaseAbs S enc)
    extends IfAbsHooks I B where
  qRelPre : (g : I.Tag) → (I.dom g).denote → Prop := fun _ _ => True
  qRelPost : (g : I.Tag) → (I.dom g).denote → (I.cod g).denote → Prop := fun _ _ _ => True
  smpRelPre : (s : I.smp.Samp) → (I.smp.sDom s).denote → Prop := fun _ _ => True
  smpRelPost : (s : I.smp.Samp) → (I.smp.sDom s).denote → (I.smp.sTy s).denote → Prop :=
    fun _ _ _ => True

@[expose] def RelIfHooks.QuerySound {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {B : BaseAbs S enc} (w : Nat) (A : AnsPred I)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (qW : (g : I.Tag) → (I.dom g).denote → Nat) (G : RelIfHooks I B) : Prop :=
  ∀ (g : I.Tag) (a : AbsVal B (I.dom g)) (x : (I.dom g).denote),
    ValFitsW w enc (I.dom g) x →
    AbsVal.Sat B w (I.dom g) a x →
    G.qDomCond g a →
    G.qRelPre g x →
    Q g x ∧ qW g x ≤ G.qWork g a ∧
      ∀ y, A g x y → AbsVal.Sat B w (I.cod g) (G.ansVal g a) y ∧ G.qRelPost g x y

@[expose] def RelIfHooks.SmpSound {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {B : BaseAbs S enc} (w : Nat) (sW : (s : I.smp.Samp) → (I.smp.sDom s).denote → Nat)
    (G : RelIfHooks I B) : Prop :=
  ∀ (s : I.smp.Samp) (a : AbsVal B (I.smp.sDom s)) (x : (I.smp.sDom s).denote),
    ValFitsW w enc (I.smp.sDom s) x →
    AbsVal.Sat B w (I.smp.sDom s) a x →
    G.smpCond s a →
    G.smpRelPre s x →
    (∀ y ∈ support (I.smp.samp s x),
      AbsVal.Sat B w (I.smp.sTy s) (G.smpVal s a) y ∧ G.smpRelPost s x y) ∧
    sW s x ≤ G.smpWork s a

@[expose] def RelIfHooks.ofIfAbsHooks {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {B : BaseAbs S enc} (G : IfAbsHooks I B) : RelIfHooks I B :=
  { toIfAbsHooks := G }

theorem RelIfHooks.querySound_of_ifAbsHooks {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {B : BaseAbs S enc} {w : Nat} {A : AnsPred I}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {qW : (g : I.Tag) → (I.dom g).denote → Nat}
    {G : IfAbsHooks I B} (hQ : G.QuerySound w A Q qW) :
    (RelIfHooks.ofIfAbsHooks G).QuerySound w A Q qW := by
  intro g a x hfx hs hc _
  obtain ⟨hq, hw, ha⟩ := hQ g a x hfx hs hc
  exact ⟨hq, hw, fun y hy => ⟨ha y hy, trivial⟩⟩

theorem RelIfHooks.smpSound_of_ifAbsHooks {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {B : BaseAbs S enc} {w : Nat} {sW : (s : I.smp.Samp) → (I.smp.sDom s).denote → Nat}
    {G : IfAbsHooks I B} (hS : G.SmpSound w sW) :
    (RelIfHooks.ofIfAbsHooks G).SmpSound w sW := by
  intro s a x hfx hs hc _
  obtain ⟨ha, hw⟩ := hS s a x hfx hs hc
  exact ⟨fun y hy => ⟨ha y hy, trivial⟩, hw⟩

end UnifiedBaseDomains

/-! ## §3. Context-Renaming (`renameM`) & `reSampC` Invariance -/

section RenameInvariance

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

private theorem env_liftRen {Γ Δ : List (Ty S)} {a : Ty S}
    {ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u} {ρ : Env Γ} {ρ' : Env Δ}
    (hξ : ∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) (x : a.denote) :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u), (Env.cons x ρ').get (liftRen ξ v) = (Env.cons x ρ).get v
  | _, .zero => rfl
  | _, .succ v => hξ v

theorem exprFitsW_renameM (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) {Δ : List (Ty S)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ρ : Env Γ) (ρ' : Env Δ),
      (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) →
      (exprFitsW w enc (e.renameM ξ) ρ' ↔ exprFitsW w enc e ρ)
  | _, _, .var _, _, _, _, _, _ | _, _, .unit, _, _, _, _, _
  | _, _, .bool _, _, _, _, _, _ | _, _, .nat _, _, _, _, _, _
  | _, _, .none, _, _, _, _, _ | _, _, .nil, _, _, _, _, _ => Iff.rfl
  | _, _, .add a b, _, ξ, ρ, ρ', hξ => by
      simp only [Expr.renameM, exprFitsW, Expr.renameM_eval a hξ, Expr.renameM_eval b hξ,
        exprFitsW_renameM w enc a ξ ρ ρ' hξ, exprFitsW_renameM w enc b ξ ρ ρ' hξ]
  | _, _, .sub a b, _, ξ, ρ, ρ', hξ | _, _, .lt a b, _, ξ, ρ, ρ', hξ
  | _, _, .eqN a b, _, ξ, ρ, ρ', hξ | _, _, .and a b, _, ξ, ρ, ρ', hξ
  | _, _, .pair a b, _, ξ, ρ, ρ', hξ | _, _, .take a b, _, ξ, ρ, ρ', hξ
  | _, _, .tget a b, _, ξ, ρ, ρ', hξ => by
      simp only [Expr.renameM, exprFitsW,
        exprFitsW_renameM w enc a ξ ρ ρ' hξ, exprFitsW_renameM w enc b ξ ρ ρ' hξ]
  | _, _, .cons a b, _, ξ, ρ, ρ', hξ => by
      simp only [Expr.renameM, exprFitsW, Expr.renameM_eval b hξ,
        exprFitsW_renameM w enc a ξ ρ ρ' hξ, exprFitsW_renameM w enc b ξ ρ ρ' hξ]
  | _, _, .appendL _ a b, _, ξ, ρ, ρ', hξ => by
      simp only [Expr.renameM, exprFitsW,
        exprFitsW_renameM w enc a ξ ρ ρ' hξ, exprFitsW_renameM w enc b ξ ρ ρ' hξ]
  | _, _, .mulK _ a, _, ξ, ρ, ρ', hξ => by
      simp only [Expr.renameM, exprFitsW, Expr.renameM_eval a hξ,
        exprFitsW_renameM w enc a ξ ρ ρ' hξ]
  | _, _, .divK _ a, _, ξ, ρ, ρ', hξ | _, _, .modK _ a, _, ξ, ρ, ρ', hξ
  | _, _, .not a, _, ξ, ρ, ρ', hξ | _, _, .fst a, _, ξ, ρ, ρ', hξ
  | _, _, .snd a, _, ξ, ρ, ρ', hξ | _, _, .inl a, _, ξ, ρ, ρ', hξ
  | _, _, .inr a, _, ξ, ρ, ρ', hξ | _, _, .some a, _, ξ, ρ, ρ', hξ
  | _, _, .len a, _, ξ, ρ, ρ', hξ | _, _, .tconst a, _, ξ, ρ, ρ', hξ => by
      simp only [Expr.renameM, exprFitsW, exprFitsW_renameM w enc a ξ ρ ρ' hξ]
  | _, _, .op _ a, _, ξ, ρ, ρ', hξ => by
      simp only [Expr.renameM, exprFitsW, Expr.renameM_eval a hξ,
        exprFitsW_renameM w enc a ξ ρ ρ' hξ]
  | _, _, .ite c a b, _, ξ, ρ, ρ', hξ => by
      simp only [Expr.renameM, exprFitsW, Expr.renameM_eval c hξ,
        exprFitsW_renameM w enc c ξ ρ ρ' hξ]
      cases c.eval ρ <;>
        simp [exprFitsW_renameM w enc a ξ ρ ρ' hξ, exprFitsW_renameM w enc b ξ ρ ρ' hξ]
  | _, _, .tset c a b, _, ξ, ρ, ρ', hξ => by
      simp only [Expr.renameM, exprFitsW,
        exprFitsW_renameM w enc c ξ ρ ρ' hξ, exprFitsW_renameM w enc a ξ ρ ρ' hξ,
        exprFitsW_renameM w enc b ξ ρ ρ' hξ]
  | _, _, .caseOpt e n s, _, ξ, ρ, ρ', hξ => by
      simp only [Expr.renameM, exprFitsW, Expr.renameM_eval e hξ,
        exprFitsW_renameM w enc e ξ ρ ρ' hξ]
      cases e.eval ρ with
      | none => simp [exprFitsW_renameM w enc n ξ ρ ρ' hξ]
      | some x =>
          simp [exprFitsW_renameM w enc s (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)]
  | _, _, .caseSum e l r, _, ξ, ρ, ρ', hξ => by
      simp only [Expr.renameM, exprFitsW, Expr.renameM_eval e hξ,
        exprFitsW_renameM w enc e ξ ρ ρ' hξ]
      cases e.eval ρ with
      | inl x =>
          simp [exprFitsW_renameM w enc l (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)]
      | inr y =>
          simp [exprFitsW_renameM w enc r (liftRen ξ) (.cons y ρ) (.cons y ρ') (env_liftRen hξ y)]
  | _, _, .letE e b, _, ξ, ρ, ρ', hξ => by
      simp only [Expr.renameM, exprFitsW, Expr.renameM_eval e hξ,
        exprFitsW_renameM w enc e ξ ρ ρ' hξ,
        exprFitsW_renameM w enc b (liftRen ξ) (.cons (e.eval ρ) ρ) (.cons (e.eval ρ) ρ')
          (env_liftRen hξ _)]
  | _, _, .findB _ l p, _, ξ, ρ, ρ', hξ | _, _, .anyB _ l p, _, ξ, ρ, ρ', hξ
  | _, _, .mapB _ l p, _, ξ, ρ, ρ', hξ => by
      simp only [Expr.renameM, exprFitsW, Expr.renameM_eval l hξ,
        exprFitsW_renameM w enc l ξ ρ ρ' hξ]
      exact and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun x _ =>
        exprFitsW_renameM w enc p (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
  | _, _, .foldrB _ l z f, _, ξ, ρ, ρ', hξ => by
      have hf : (fun y acc => (f.renameM (liftRen (liftRen ξ))).eval (.cons y (.cons acc ρ'))) =
          (fun y acc => f.eval (.cons y (.cons acc ρ))) :=
        funext fun y => funext fun acc =>
          Expr.renameM_eval f (env_liftRen (env_liftRen hξ acc) y)
      simp only [Expr.renameM, exprFitsW, Expr.renameM_eval l hξ, Expr.renameM_eval z hξ, hf,
        exprFitsW_renameM w enc l ξ ρ ρ' hξ, exprFitsW_renameM w enc z ξ ρ ρ' hξ]
      exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        forall_congr' fun _ => forall_congr' fun x => imp_congr_right fun _ =>
          exprFitsW_renameM w enc f (liftRen (liftRen ξ)) _ _
            (env_liftRen (env_liftRen hξ _) x)

theorem exprWork_renameM (wf : (o : O.Op) → (O.dom o).denote → Nat) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) {Δ : List (Ty S)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ρ : Env Γ) (ρ' : Env Δ),
      (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) →
      exprWork wf (e.renameM ξ) ρ' = exprWork wf e ρ
  | _, _, .var _, _, _, _, _, _ | _, _, .unit, _, _, _, _, _
  | _, _, .bool _, _, _, _, _, _ | _, _, .nat _, _, _, _, _, _
  | _, _, .none, _, _, _, _, _ | _, _, .nil, _, _, _, _, _ => rfl
  | _, _, .add a b, _, ξ, ρ, ρ', hξ | _, _, .sub a b, _, ξ, ρ, ρ', hξ
  | _, _, .lt a b, _, ξ, ρ, ρ', hξ | _, _, .eqN a b, _, ξ, ρ, ρ', hξ
  | _, _, .and a b, _, ξ, ρ, ρ', hξ | _, _, .pair a b, _, ξ, ρ, ρ', hξ
  | _, _, .cons a b, _, ξ, ρ, ρ', hξ | _, _, .take a b, _, ξ, ρ, ρ', hξ
  | _, _, .appendL _ a b, _, ξ, ρ, ρ', hξ | _, _, .tget a b, _, ξ, ρ, ρ', hξ => by
      simp only [Expr.renameM, exprWork,
        exprWork_renameM wf a ξ ρ ρ' hξ, exprWork_renameM wf b ξ ρ ρ' hξ]
  | _, _, .mulK _ a, _, ξ, ρ, ρ', hξ | _, _, .divK _ a, _, ξ, ρ, ρ', hξ
  | _, _, .modK _ a, _, ξ, ρ, ρ', hξ | _, _, .not a, _, ξ, ρ, ρ', hξ
  | _, _, .fst a, _, ξ, ρ, ρ', hξ | _, _, .snd a, _, ξ, ρ, ρ', hξ
  | _, _, .inl a, _, ξ, ρ, ρ', hξ | _, _, .inr a, _, ξ, ρ, ρ', hξ
  | _, _, .some a, _, ξ, ρ, ρ', hξ | _, _, .len a, _, ξ, ρ, ρ', hξ
  | _, _, .tconst a, _, ξ, ρ, ρ', hξ => by
      simp only [Expr.renameM, exprWork, exprWork_renameM wf a ξ ρ ρ' hξ]
  | _, _, .op _ a, _, ξ, ρ, ρ', hξ => by
      simp only [Expr.renameM, exprWork, Expr.renameM_eval a hξ, exprWork_renameM wf a ξ ρ ρ' hξ]
  | _, _, .ite c a b, _, ξ, ρ, ρ', hξ | _, _, .tset c a b, _, ξ, ρ, ρ', hξ => by
      simp only [Expr.renameM, exprWork,
        exprWork_renameM wf c ξ ρ ρ' hξ, exprWork_renameM wf a ξ ρ ρ' hξ,
        exprWork_renameM wf b ξ ρ ρ' hξ]
  | _, _, .caseOpt e n s, _, ξ, ρ, ρ', hξ => by
      simp only [Expr.renameM, exprWork, Expr.renameM_eval e hξ, exprWork_renameM wf e ξ ρ ρ' hξ]
      cases e.eval ρ with
      | none => simp [exprWork_renameM wf n ξ ρ ρ' hξ]
      | some x => simp [exprWork_renameM wf s (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)]
  | _, _, .caseSum e l r, _, ξ, ρ, ρ', hξ => by
      simp only [Expr.renameM, exprWork, Expr.renameM_eval e hξ, exprWork_renameM wf e ξ ρ ρ' hξ]
      cases e.eval ρ with
      | inl x => simp [exprWork_renameM wf l (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)]
      | inr y => simp [exprWork_renameM wf r (liftRen ξ) (.cons y ρ) (.cons y ρ') (env_liftRen hξ y)]
  | _, _, .letE e b, _, ξ, ρ, ρ', hξ => by
      simp only [Expr.renameM, exprWork, Expr.renameM_eval e hξ, exprWork_renameM wf e ξ ρ ρ' hξ,
        exprWork_renameM wf b (liftRen ξ) (.cons (e.eval ρ) ρ) (.cons (e.eval ρ) ρ') (env_liftRen hξ _)]
  | _, _, .findB _ l p, _, ξ, ρ, ρ', hξ | _, _, .anyB _ l p, _, ξ, ρ, ρ', hξ
  | _, _, .mapB _ l p, _, ξ, ρ, ρ', hξ => by
      have hp : (fun x => exprWork wf (p.renameM (liftRen ξ)) (.cons x ρ')) =
          (fun x => exprWork wf p (.cons x ρ)) :=
        funext fun x => exprWork_renameM wf p (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
      simp only [Expr.renameM, exprWork, Expr.renameM_eval l hξ, exprWork_renameM wf l ξ ρ ρ' hξ, hp]
  | _, _, .foldrB _ l z f, _, ξ, ρ, ρ', hξ => by
      have hfEval : (fun y acc => (f.renameM (liftRen (liftRen ξ))).eval (.cons y (.cons acc ρ'))) =
          (fun y acc => f.eval (.cons y (.cons acc ρ))) :=
        funext fun y => funext fun acc => Expr.renameM_eval f (env_liftRen (env_liftRen hξ acc) y)
      have hfWork : (fun y acc => exprWork wf (f.renameM (liftRen (liftRen ξ)))
            (.cons y (.cons acc ρ'))) =
          (fun y acc => exprWork wf f (.cons y (.cons acc ρ))) :=
        funext fun y => funext fun acc =>
          exprWork_renameM wf f (liftRen (liftRen ξ)) (.cons y (.cons acc ρ))
            (.cons y (.cons acc ρ')) (env_liftRen (env_liftRen hξ acc) y)
      simp only [Expr.renameM, exprWork, Expr.renameM_eval l hξ, Expr.renameM_eval z hξ,
        exprWork_renameM wf l ξ ρ ρ' hξ, exprWork_renameM wf z ξ ρ ρ' hξ, hfEval, hfWork]

theorem wireEval_renameM :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) {Δ : List (Ty S)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ρ : Env Γ) (ρ' : Env Δ),
      (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) →
      wireEval (c.renameM ξ) ρ' = wireEval c ρ
  | _, _, .ret e, _, _, _, _, hξ => by simp only [Comp.renameM, wireEval, Expr.renameM_eval e hξ]
  | _, _, .sample _ e, _, _, _, _, hξ => by simp only [Comp.renameM, wireEval, Expr.renameM_eval e hξ]
  | _, _, .query _ e, _, _, _, _, hξ => by dsimp only [Comp.renameM, wireEval]; rw [Expr.renameM_eval e hξ]
  | _, _, .bind c k, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, wireEval, wireEval_renameM c ξ ρ ρ' hξ]
      exact bind_congr fun x => wireEval_renameM k (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
  | _, _, .ite b c d, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, wireEval, Expr.renameM_eval b hξ,
        wireEval_renameM c ξ ρ ρ' hξ, wireEval_renameM d ξ ρ ρ' hξ]
  | _, _, .caseOpt e n s, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, wireEval, Expr.renameM_eval e hξ]
      cases e.eval ρ with
      | none => exact wireEval_renameM n ξ ρ ρ' hξ
      | some x => exact wireEval_renameM s (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
  | _, _, .caseSum e l r, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, wireEval, Expr.renameM_eval e hξ]
      cases e.eval ρ with
      | inl x => exact wireEval_renameM l (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
      | inr y => exact wireEval_renameM r (liftRen ξ) (.cons y ρ) (.cons y ρ') (env_liftRen hξ y)
  | _, _, .iter _ e body, _, ξ, ρ, ρ', hξ => by
      have hb : (fun a => wireEval (body.renameM (liftRen ξ)) (.cons a ρ')) =
          (fun a => wireEval body (.cons a ρ)) :=
        funext fun a => wireEval_renameM body (liftRen ξ) (.cons a ρ) (.cons a ρ') (env_liftRen hξ a)
      simp only [Comp.renameM, wireEval, Expr.renameM_eval e hξ, hb]
  | _, _, .findM _ l p, _, ξ, ρ, ρ', hξ | _, _, .anyM _ l p, _, ξ, ρ, ρ', hξ
  | _, _, .mapM _ l p, _, ξ, ρ, ρ', hξ => by
      have hp : (fun x => wireEval (p.renameM (liftRen ξ)) (.cons x ρ')) =
          (fun x => wireEval p (.cons x ρ)) :=
        funext fun x => wireEval_renameM p (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
      simp only [Comp.renameM, wireEval, Expr.renameM_eval l hξ, hp]
  | _, _, .consumeFirstM _ l p mk, _, ξ, ρ, ρ', hξ => by
      have hp : (fun x => wireEval (p.renameM (liftRen ξ)) (.cons x ρ')) =
          (fun x => wireEval p (.cons x ρ)) :=
        funext fun x => wireEval_renameM p (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
      have hmk : (fun x => (mk.renameM (liftRen ξ)).eval (.cons x ρ')) =
          (fun x => mk.eval (.cons x ρ)) :=
        funext fun x => Expr.renameM_eval mk (env_liftRen hξ x)
      simp only [Comp.renameM, wireEval, Expr.renameM_eval l hξ, hp, hmk]
  | _, _, .foldM _ l z f, _, ξ, ρ, ρ', hξ => by
      have hf : (fun x acc => wireEval (f.renameM (liftRen (liftRen ξ))) (.cons x (.cons acc ρ'))) =
          (fun x acc => wireEval f (.cons x (.cons acc ρ))) :=
        funext fun x => funext fun acc =>
          wireEval_renameM f (liftRen (liftRen ξ)) (.cons x (.cons acc ρ))
            (.cons x (.cons acc ρ')) (env_liftRen (env_liftRen hξ acc) x)
      simp only [Comp.renameM, wireEval, Expr.renameM_eval l hξ, Expr.renameM_eval z hξ, hf]

theorem compFitsW_renameM (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) {Δ : List (Ty S)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ρ : Env Γ) (ρ' : Env Δ),
      (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) →
      (compFitsW w enc A (c.renameM ξ) ρ' ↔ compFitsW w enc A c ρ)
  | _, _, .ret e, _, ξ, ρ, ρ', hξ => exprFitsW_renameM w enc e ξ ρ ρ' hξ
  | _, _, .sample _ e, _, ξ, ρ, ρ', hξ | _, _, .query _ e, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, compFitsW, Expr.renameM_eval e hξ, exprFitsW_renameM w enc e ξ ρ ρ' hξ]
  | _, _, .bind c k, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, compFitsW, wireEval_renameM c ξ ρ ρ' hξ,
        compFitsW_renameM w enc A c ξ ρ ρ' hξ]
      exact and_congr_right fun _ => forall₂_congr fun x _ => and_congr_right fun _ =>
        compFitsW_renameM w enc A k (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
  | _, _, .ite b c d, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, compFitsW, Expr.renameM_eval b hξ, exprFitsW_renameM w enc b ξ ρ ρ' hξ]
      cases b.eval ρ <;>
        simp [compFitsW_renameM w enc A c ξ ρ ρ' hξ, compFitsW_renameM w enc A d ξ ρ ρ' hξ]
  | _, _, .caseOpt e n s, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, compFitsW, Expr.renameM_eval e hξ, exprFitsW_renameM w enc e ξ ρ ρ' hξ]
      cases e.eval ρ with
      | none => simp [compFitsW_renameM w enc A n ξ ρ ρ' hξ]
      | some x =>
          simp [compFitsW_renameM w enc A s (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)]
  | _, _, .caseSum e l r, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, compFitsW, Expr.renameM_eval e hξ, exprFitsW_renameM w enc e ξ ρ ρ' hξ]
      cases e.eval ρ with
      | inl x =>
          simp [compFitsW_renameM w enc A l (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)]
      | inr y =>
          simp [compFitsW_renameM w enc A r (liftRen ξ) (.cons y ρ) (.cons y ρ') (env_liftRen hξ y)]
  | _, _, .iter _ e body, _, ξ, ρ, ρ', hξ => by
      have hb : (fun a => wireEval (body.renameM (liftRen ξ)) (.cons a ρ')) =
          (fun a => wireEval body (.cons a ρ)) :=
        funext fun a => wireEval_renameM body (liftRen ξ) (.cons a ρ) (.cons a ρ') (env_liftRen hξ a)
      simp only [Comp.renameM, compFitsW, Expr.renameM_eval e hξ, hb,
        exprFitsW_renameM w enc e ξ ρ ρ' hξ]
      exact and_congr_right fun _ => and_congr_right fun _ =>
        forall₂_congr fun _ _ => forall₂_congr fun a _ => and_congr_right fun _ =>
          compFitsW_renameM w enc A body (liftRen ξ) (.cons a ρ) (.cons a ρ') (env_liftRen hξ a)
  | _, _, .findM _ l p, _, ξ, ρ, ρ', hξ | _, _, .anyM _ l p, _, ξ, ρ, ρ', hξ
  | _, _, .mapM _ l p, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, compFitsW, Expr.renameM_eval l hξ, exprFitsW_renameM w enc l ξ ρ ρ' hξ]
      exact and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun x _ =>
        compFitsW_renameM w enc A p (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
  | _, _, .consumeFirstM _ l p mk, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, compFitsW, Expr.renameM_eval l hξ, exprFitsW_renameM w enc l ξ ρ ρ' hξ]
      exact and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun x _ =>
        and_congr (compFitsW_renameM w enc A p (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x))
          (exprFitsW_renameM w enc mk (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x))
  | _, _, .foldM _ l z f, _, ξ, ρ, ρ', hξ => by
      have hf : (fun x acc => wireEval (f.renameM (liftRen (liftRen ξ))) (.cons x (.cons acc ρ'))) =
          (fun x acc => wireEval f (.cons x (.cons acc ρ))) :=
        funext fun x => funext fun acc =>
          wireEval_renameM f (liftRen (liftRen ξ)) (.cons x (.cons acc ρ))
            (.cons x (.cons acc ρ')) (env_liftRen (env_liftRen hξ acc) x)
      simp only [Comp.renameM, compFitsW, Expr.renameM_eval l hξ, Expr.renameM_eval z hξ, hf,
        exprFitsW_renameM w enc l ξ ρ ρ' hξ, exprFitsW_renameM w enc z ξ ρ ρ' hξ]
      exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        forall₂_congr fun _ _ => forall_congr' fun x => imp_congr_right fun _ =>
          forall₂_congr fun acc _ => and_congr_right fun _ =>
            compFitsW_renameM w enc A f (liftRen (liftRen ξ)) (.cons x (.cons acc ρ))
              (.cons x (.cons acc ρ')) (env_liftRen (env_liftRen hξ acc) x)

theorem dynX_renameM (A : AnsPred I) (W : SiteD O I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) {Δ : List (Ty S)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ρ : Env Γ) (ρ' : Env Δ),
      (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) →
      dynX A W (c.renameM ξ) ρ' = dynX A W c ρ
  | _, _, .ret e, _, ξ, ρ, ρ', hξ => exprWork_renameM W.f e ξ ρ ρ' hξ
  | _, _, .sample _ e, _, ξ, ρ, ρ', hξ | _, _, .query _ e, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, dynX, Expr.renameM_eval e hξ, exprWork_renameM W.f e ξ ρ ρ' hξ]
  | _, _, .bind c k, _, ξ, ρ, ρ', hξ => by
      have hk : (fun x => dynX A W (k.renameM (liftRen ξ)) (.cons x ρ')) =
          (fun x => dynX A W k (.cons x ρ)) :=
        funext fun x => dynX_renameM A W k (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
      simp only [Comp.renameM, dynX, wireEval_renameM c ξ ρ ρ' hξ,
        dynX_renameM A W c ξ ρ ρ' hξ, hk]
  | _, _, .ite b c d, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, dynX, Expr.renameM_eval b hξ, exprWork_renameM W.f b ξ ρ ρ' hξ,
        dynX_renameM A W c ξ ρ ρ' hξ, dynX_renameM A W d ξ ρ ρ' hξ]
  | _, _, .caseOpt e n s, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, dynX, Expr.renameM_eval e hξ, exprWork_renameM W.f e ξ ρ ρ' hξ]
      cases e.eval ρ with
      | none => simp [dynX_renameM A W n ξ ρ ρ' hξ]
      | some x => simp [dynX_renameM A W s (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)]
  | _, _, .caseSum e l r, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, dynX, Expr.renameM_eval e hξ, exprWork_renameM W.f e ξ ρ ρ' hξ]
      cases e.eval ρ with
      | inl x => simp [dynX_renameM A W l (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)]
      | inr y => simp [dynX_renameM A W r (liftRen ξ) (.cons y ρ) (.cons y ρ') (env_liftRen hξ y)]
  | _, _, .iter _ e body, _, ξ, ρ, ρ', hξ => by
      have hbw : (fun a => wireEval (body.renameM (liftRen ξ)) (.cons a ρ')) =
          (fun a => wireEval body (.cons a ρ)) :=
        funext fun a => wireEval_renameM body (liftRen ξ) (.cons a ρ) (.cons a ρ') (env_liftRen hξ a)
      have hbd : ∀ a, dynX A W (body.renameM (liftRen ξ)) (.cons a ρ') = dynX A W body (.cons a ρ) :=
        fun a => dynX_renameM A W body (liftRen ξ) (.cons a ρ) (.cons a ρ') (env_liftRen hξ a)
      simp only [Comp.renameM, dynX, Expr.renameM_eval e hξ, exprWork_renameM W.f e ξ ρ ρ' hξ,
        hbw, hbd]
  | _, _, .findM _ l p, _, ξ, ρ, ρ', hξ | _, _, .anyM _ l p, _, ξ, ρ, ρ', hξ
  | _, _, .mapM _ l p, _, ξ, ρ, ρ', hξ => by
      have hp : (fun x => dynX A W (p.renameM (liftRen ξ)) (.cons x ρ')) =
          (fun x => dynX A W p (.cons x ρ)) :=
        funext fun x => dynX_renameM A W p (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
      simp only [Comp.renameM, dynX, Expr.renameM_eval l hξ, exprWork_renameM W.f l ξ ρ ρ' hξ, hp]
  | _, _, .consumeFirstM _ l p mk, _, ξ, ρ, ρ', hξ => by
      have hp : ∀ x, dynX A W (p.renameM (liftRen ξ)) (.cons x ρ') = dynX A W p (.cons x ρ) :=
        fun x => dynX_renameM A W p (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
      have hmk : ∀ x, exprWork W.f (mk.renameM (liftRen ξ)) (.cons x ρ') = exprWork W.f mk (.cons x ρ) :=
        fun x => exprWork_renameM W.f mk (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
      simp only [Comp.renameM, dynX, Expr.renameM_eval l hξ, exprWork_renameM W.f l ξ ρ ρ' hξ,
        hp, hmk]
  | _, _, .foldM _ l z f, _, ξ, ρ, ρ', hξ => by
      have hfw : (fun x acc => wireEval (f.renameM (liftRen (liftRen ξ))) (.cons x (.cons acc ρ'))) =
          (fun x acc => wireEval f (.cons x (.cons acc ρ))) :=
        funext fun x => funext fun acc =>
          wireEval_renameM f (liftRen (liftRen ξ)) (.cons x (.cons acc ρ))
            (.cons x (.cons acc ρ')) (env_liftRen (env_liftRen hξ acc) x)
      have hfd : ∀ x acc, dynX A W (f.renameM (liftRen (liftRen ξ))) (.cons x (.cons acc ρ')) =
          dynX A W f (.cons x (.cons acc ρ)) :=
        fun x acc =>
          dynX_renameM A W f (liftRen (liftRen ξ)) (.cons x (.cons acc ρ))
            (.cons x (.cons acc ρ')) (env_liftRen (env_liftRen hξ acc) x)
      simp only [Comp.renameM, dynX, Expr.renameM_eval l hξ, Expr.renameM_eval z hξ,
        exprWork_renameM W.f l ξ ρ ρ' hξ, exprWork_renameM W.f z ξ ρ ρ' hξ, hfw, hfd]

theorem compQFit_renameM (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) {Δ : List (Ty S)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ρ : Env Γ) (ρ' : Env Δ),
      (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) →
      (compQFit A Q (c.renameM ξ) ρ' ↔ compQFit A Q c ρ)
  | _, _, .ret _, _, _, _, _, _ | _, _, .sample _ _, _, _, _, _, _ => Iff.rfl
  | _, _, .query _ e, _, _, _, _, hξ => by simp only [Comp.renameM, compQFit, Expr.renameM_eval e hξ]
  | _, _, .bind c k, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, compQFit, wireEval_renameM c ξ ρ ρ' hξ,
        compQFit_renameM A Q c ξ ρ ρ' hξ]
      exact and_congr_right fun _ => forall₂_congr fun x _ =>
        compQFit_renameM A Q k (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
  | _, _, .ite b c d, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, compQFit, Expr.renameM_eval b hξ]
      cases b.eval ρ <;>
        simp [compQFit_renameM A Q c ξ ρ ρ' hξ, compQFit_renameM A Q d ξ ρ ρ' hξ]
  | _, _, .caseOpt e n s, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, compQFit, Expr.renameM_eval e hξ]
      cases e.eval ρ with
      | none => exact compQFit_renameM A Q n ξ ρ ρ' hξ
      | some x => exact compQFit_renameM A Q s (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
  | _, _, .caseSum e l r, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, compQFit, Expr.renameM_eval e hξ]
      cases e.eval ρ with
      | inl x => exact compQFit_renameM A Q l (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
      | inr y => exact compQFit_renameM A Q r (liftRen ξ) (.cons y ρ) (.cons y ρ') (env_liftRen hξ y)
  | _, _, .iter _ e body, _, ξ, ρ, ρ', hξ => by
      have hb : (fun a => wireEval (body.renameM (liftRen ξ)) (.cons a ρ')) =
          (fun a => wireEval body (.cons a ρ)) :=
        funext fun a => wireEval_renameM body (liftRen ξ) (.cons a ρ) (.cons a ρ') (env_liftRen hξ a)
      simp only [Comp.renameM, compQFit, Expr.renameM_eval e hξ, hb]
      exact forall₂_congr fun _ _ => forall₂_congr fun a _ =>
        compQFit_renameM A Q body (liftRen ξ) (.cons a ρ) (.cons a ρ') (env_liftRen hξ a)
  | _, _, .findM _ l p, _, ξ, ρ, ρ', hξ | _, _, .anyM _ l p, _, ξ, ρ, ρ', hξ
  | _, _, .mapM _ l p, _, ξ, ρ, ρ', hξ | _, _, .consumeFirstM _ l p _, _, ξ, ρ, ρ', hξ => by
      simp only [Comp.renameM, compQFit, Expr.renameM_eval l hξ]
      exact forall₂_congr fun x _ =>
        compQFit_renameM A Q p (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
  | _, _, .foldM _ l z f, _, ξ, ρ, ρ', hξ => by
      have hf : (fun x acc => wireEval (f.renameM (liftRen (liftRen ξ))) (.cons x (.cons acc ρ'))) =
          (fun x acc => wireEval f (.cons x (.cons acc ρ))) :=
        funext fun x => funext fun acc =>
          wireEval_renameM f (liftRen (liftRen ξ)) (.cons x (.cons acc ρ))
            (.cons x (.cons acc ρ')) (env_liftRen (env_liftRen hξ acc) x)
      simp only [Comp.renameM, compQFit, Expr.renameM_eval l hξ, Expr.renameM_eval z hξ, hf]
      exact forall₂_congr fun _ _ => forall_congr' fun x => imp_congr_right fun _ =>
        forall₂_congr fun acc _ =>
          compQFit_renameM A Q f (liftRen (liftRen ξ)) (.cons x (.cons acc ρ))
            (.cons x (.cons acc ρ')) (env_liftRen (env_liftRen hξ acc) x)

theorem reSampC_renameM (f : SampFn I) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      reSampC f (c.renameM ξ) = (reSampC f c).renameM ξ
  | _, _, _, _, .ret _ | _, _, _, _, .query _ _ | _, _, _, _, .sample _ _ => rfl
  | _, _, _, ξ, .bind c k =>
      congrArg₂ Comp.bind (reSampC_renameM f ξ c) (reSampC_renameM f (liftRen ξ) k)
  | _, _, _, ξ, .ite b c d =>
      congrArg₂ (Comp.ite (b.renameM ξ)) (reSampC_renameM f ξ c) (reSampC_renameM f ξ d)
  | _, _, _, ξ, .caseOpt e n s =>
      congrArg₂ (Comp.caseOpt (e.renameM ξ)) (reSampC_renameM f ξ n) (reSampC_renameM f (liftRen ξ) s)
  | _, _, _, ξ, .caseSum e l r =>
      congrArg₂ (Comp.caseSum (e.renameM ξ)) (reSampC_renameM f (liftRen ξ) l)
        (reSampC_renameM f (liftRen ξ) r)
  | _, _, _, ξ, .iter n e body =>
      congrArg (Comp.iter n (e.renameM ξ)) (reSampC_renameM f (liftRen ξ) body)
  | _, _, _, ξ, .findM K l p =>
      congrArg (Comp.findM K (l.renameM ξ)) (reSampC_renameM f (liftRen ξ) p)
  | _, _, _, ξ, .anyM K l p =>
      congrArg (Comp.anyM K (l.renameM ξ)) (reSampC_renameM f (liftRen ξ) p)
  | _, _, _, ξ, .mapM K l g =>
      congrArg (Comp.mapM K (l.renameM ξ)) (reSampC_renameM f (liftRen ξ) g)
  | _, _, _, ξ, .consumeFirstM K l p mk =>
      congrArg (fun p' => Comp.consumeFirstM K (l.renameM ξ) p' (mk.renameM (liftRen ξ)))
        (reSampC_renameM f (liftRen ξ) p)
  | _, _, _, ξ, .foldM K l z g =>
      congrArg (Comp.foldM K (l.renameM ξ) (z.renameM ξ))
        (reSampC_renameM f (liftRen (liftRen ξ)) g)

/-- Pull back a concrete environment `ρ' : Env Δ` along a variable renaming `ξ : Var Γ → Var Δ`. -/
@[expose] def pullEnv {Δ : List (Ty S)} (ρ' : Env Δ) :
    ∀ {Γ₀ : List (Ty S)}, (∀ ⦃u⦄, Var Γ₀ u → Var Δ u) → Env Γ₀
  | [], _ => .nil
  | _ :: _, ξ₀ => .cons (ρ'.get (ξ₀ .zero)) (pullEnv ρ' fun _ v => ξ₀ (.succ v))

theorem pullEnv_get {Δ : List (Ty S)} (ρ' : Env Δ) :
    ∀ {Γ₀ : List (Ty S)} (ξ₀ : ∀ ⦃u⦄, Var Γ₀ u → Var Δ u) ⦃u⦄ (v : Var Γ₀ u),
      (pullEnv ρ' ξ₀).get v = ρ'.get (ξ₀ v)
  | _ :: _, _, _, .zero => rfl
  | _ :: _, ξ₀, _, .succ v => pullEnv_get ρ' (fun _ v' => ξ₀ (.succ v')) v

private theorem valFitsW_env_get {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} :
    ∀ {Δ : List (Ty S)} (ρ : Env Δ), EnvFitsW w enc ρ →
      ∀ ⦃u⦄ (v : Var Δ u), ValFitsW w enc u (ρ.get v)
  | _ :: _, .cons _ _, hF, _, .zero => hF.1
  | _ :: _, .cons _ ρ, hF, _, .succ v => valFitsW_env_get ρ hF.2 v

theorem pullEnv_fitsW {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {Δ : List (Ty S)}
    (ρ' : Env Δ) (hF' : EnvFitsW w enc ρ') :
    ∀ {Γ₀ : List (Ty S)} (ξ₀ : ∀ ⦃u⦄, Var Γ₀ u → Var Δ u), EnvFitsW w enc (pullEnv ρ' ξ₀)
  | [], _ => trivial
  | _ :: _, ξ₀ =>
      ⟨valFitsW_env_get ρ' hF' (ξ₀ .zero), pullEnv_fitsW ρ' hF' (fun _ v => ξ₀ (.succ v))⟩

theorem pullEnv_sat {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {B : BaseAbs S enc}
    {Δ : List (Ty S)} {ε' : AbsEnv B Δ} (ρ' : Env Δ) (hρ' : AbsEnv.Sat B w ε' ρ') :
    ∀ {Γ₀ : List (Ty S)} (ε₀ : AbsEnv B Γ₀) (ξ₀ : ∀ ⦃u⦄, Var Γ₀ u → Var Δ u),
      (∀ ⦃u⦄ (v : Var Γ₀ u), AbsVal.Le B u (AbsEnv.get B ε' (ξ₀ v)) (AbsEnv.get B ε₀ v)) →
      AbsEnv.Sat B w ε₀ (pullEnv ρ' ξ₀)
  | [], .nil, _, _ => trivial
  | _ :: _, .cons _ ε₀, ξ₀, hle =>
      ⟨AbsVal.sat_mono B w _ _ _ _ (hle .zero) (AbsEnv.sat_get B w ε' ρ' (ξ₀ .zero) hρ'),
       pullEnv_sat ρ' hρ' ε₀ (fun _ v => ξ₀ (.succ v)) (fun _ v => hle (.succ v))⟩

end RenameInvariance

/-! ## §4. O(1) Syntactic Fast Paths (`noOpB`, `noGrowNatB`) -/

section FastPaths

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- Syntactic check that `e` contains ZERO `.op` nodes (`rfl`-decidable). -/
@[expose] def noOpB : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _
  | _, _, .none | _, _, .nil => true
  | _, _, .op _ _ => false
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => noOpB a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => noOpB a && noOpB b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => noOpB c && noOpB a && noOpB b

/-- Syntactic check that `e` has no `.op`, `.add`, `.mulK`, `.cons`, and every `.nat` / loop
constant is `≤ K` (`rfl`-decidable; implies `exprFitsW`, `exprWork = 0`, and `qFree = true`). -/
@[expose] def noGrowNatB (K : Nat) : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => true
  | _, _, .nat n => decide (n ≤ K)
  | _, _, .op _ _ | _, _, .add _ _ | _, _, .mulK _ _ | _, _, .cons _ _ => false
  | _, _, .divK k a | _, _, .modK k a => decide (k ≤ K) && noGrowNatB K a
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a => noGrowNatB K a
  | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b =>
      noGrowNatB K a && noGrowNatB K b
  | _, _, .appendL M a b | _, _, .findB M a b | _, _, .anyB M a b | _, _, .mapB M a b =>
      decide (M ≤ K) && noGrowNatB K a && noGrowNatB K b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
      noGrowNatB K c && noGrowNatB K a && noGrowNatB K b
  | _, _, .foldrB M c a b =>
      decide (M ≤ K) && noGrowNatB K c && noGrowNatB K a && noGrowNatB K b

theorem noOpB_of_noGrowNatB (K : Nat) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), noGrowNatB K e = true → noOpB e = true
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .op _ _, h | _, _, .add _ _, h | _, _, .mulK _ _, h | _, _, .cons _ _, h => nomatch h
  | _, _, .divK _ a, h | _, _, .modK _ a, h => by
      simp only [noGrowNatB, Bool.and_eq_true] at h; exact noOpB_of_noGrowNatB K a h.2
  | _, _, .not a, h | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h
  | _, _, .inr a, h | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h =>
      noOpB_of_noGrowNatB K a h
  | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h | _, _, .and a b, h
  | _, _, .pair a b, h | _, _, .take a b, h | _, _, .tget a b, h | _, _, .letE a b, h => by
      simp only [noGrowNatB, noOpB, Bool.and_eq_true] at h ⊢
      exact ⟨noOpB_of_noGrowNatB K a h.1, noOpB_of_noGrowNatB K b h.2⟩
  | _, _, .appendL _ a b, h | _, _, .findB _ a b, h | _, _, .anyB _ a b, h
  | _, _, .mapB _ a b, h => by
      simp only [noGrowNatB, noOpB, Bool.and_eq_true] at h ⊢
      exact ⟨noOpB_of_noGrowNatB K a h.1.2, noOpB_of_noGrowNatB K b h.2⟩
  | _, _, .ite c a b, h | _, _, .caseOpt c a b, h | _, _, .caseSum c a b, h
  | _, _, .tset c a b, h => by
      simp only [noGrowNatB, noOpB, Bool.and_eq_true] at h ⊢
      exact ⟨⟨noOpB_of_noGrowNatB K c h.1.1, noOpB_of_noGrowNatB K a h.1.2⟩,
        noOpB_of_noGrowNatB K b h.2⟩
  | _, _, .foldrB _ c a b, h => by
      simp only [noGrowNatB, noOpB, Bool.and_eq_true] at h ⊢
      exact ⟨⟨noOpB_of_noGrowNatB K c h.1.1.2, noOpB_of_noGrowNatB K a h.1.2⟩,
        noOpB_of_noGrowNatB K b h.2⟩

theorem qFree_of_noOpB {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T') :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), noOpB e = true → qFree tbl e = true
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .op _ _, h => nomatch h
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h
  | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h => qFree_of_noOpB tbl a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .cons a b, h | _, _, .take a b, h
  | _, _, .appendL _ a b, h | _, _, .findB _ a b, h | _, _, .anyB _ a b, h
  | _, _, .mapB _ a b, h | _, _, .tget a b, h | _, _, .letE a b, h => by
      simp only [noOpB, qFree, Bool.and_eq_true] at h ⊢
      exact ⟨qFree_of_noOpB tbl a h.1, qFree_of_noOpB tbl b h.2⟩
  | _, _, .ite c a b, h | _, _, .caseOpt c a b, h | _, _, .caseSum c a b, h
  | _, _, .tset c a b, h | _, _, .foldrB _ c a b, h => by
      simp only [noOpB, qFree, Bool.and_eq_true] at h ⊢
      exact ⟨⟨qFree_of_noOpB tbl c h.1.1, qFree_of_noOpB tbl a h.1.2⟩, qFree_of_noOpB tbl b h.2⟩

private theorem loopX_le_min_mul {α : Type} (K M : Nat) (xs : List α) {f : α → Nat}
    (hf : ∀ x ∈ xs.take K, f x ≤ M) :
    loopX K xs f ≤ min K xs.length * M := by
  unfold loopX
  have hsum : ∀ (ys : List α), (∀ x ∈ ys, f x ≤ M) → (ys.map f).sum ≤ ys.length * M := by
    intro ys hys
    induction ys with
    | nil => simp
    | cons y ys ih =>
        have h1 := hys y List.mem_cons_self
        have h2 := ih fun x hx => hys x (List.mem_cons_of_mem y hx)
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        omega
  have h1 := hsum (xs.take K) hf
  rw [List.length_take] at h1
  exact h1

private theorem loopX_zero {α : Type} (K : Nat) (xs : List α) {f : α → Nat}
    (hf : ∀ x, f x = 0) : loopX K xs f = 0 := by
  have h := loopX_le_min_mul K 0 xs (fun x _ => Nat.le_of_eq (hf x))
  simp only [Nat.mul_zero] at h
  exact Nat.eq_zero_of_le_zero h

private theorem foldrX_zero {α β : Type} (f : α → β → β) (g : α → β → Nat)
    (hg : ∀ x acc, g x acc = 0) : ∀ (xs : List α) (z : β), foldrX f g xs z = 0
  | [], _ => rfl
  | x :: xs, z => by simp [foldrX, hg, foldrX_zero f g hg xs z]

theorem exprWork_of_noOpB (wf : (o : O.Op) → (O.dom o).denote → Nat) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), noOpB e = true → ∀ ρ : Env Γ, exprWork wf e ρ = 0
  | _, _, .var _, _, _ | _, _, .unit, _, _ | _, _, .bool _, _, _ | _, _, .nat _, _, _
  | _, _, .none, _, _ | _, _, .nil, _, _ => rfl
  | _, _, .op _ _, h, _ => nomatch h
  | _, _, .mulK _ a, h, ρ | _, _, .divK _ a, h, ρ | _, _, .modK _ a, h, ρ | _, _, .not a, h, ρ
  | _, _, .fst a, h, ρ | _, _, .snd a, h, ρ | _, _, .inl a, h, ρ | _, _, .inr a, h, ρ
  | _, _, .some a, h, ρ | _, _, .len a, h, ρ | _, _, .tconst a, h, ρ =>
      exprWork_of_noOpB wf a h ρ
  | _, _, .add a b, h, ρ | _, _, .sub a b, h, ρ | _, _, .lt a b, h, ρ | _, _, .eqN a b, h, ρ
  | _, _, .and a b, h, ρ | _, _, .pair a b, h, ρ | _, _, .cons a b, h, ρ | _, _, .take a b, h, ρ
  | _, _, .appendL _ a b, h, ρ | _, _, .tget a b, h, ρ => by
      simp only [noOpB, Bool.and_eq_true] at h
      simp only [exprWork, exprWork_of_noOpB wf a h.1 ρ, exprWork_of_noOpB wf b h.2 ρ]
  | _, _, .letE a b, h, ρ => by
      simp only [noOpB, Bool.and_eq_true] at h
      simp only [exprWork, exprWork_of_noOpB wf a h.1 ρ,
        exprWork_of_noOpB wf b h.2 (.cons (a.eval ρ) ρ)]
  | _, _, .ite c a b, h, ρ => by
      simp only [noOpB, Bool.and_eq_true] at h
      simp only [exprWork, exprWork_of_noOpB wf c h.1.1 ρ, exprWork_of_noOpB wf a h.1.2 ρ,
        exprWork_of_noOpB wf b h.2 ρ, Nat.max_self]
  | _, _, .tset c a b, h, ρ => by
      simp only [noOpB, Bool.and_eq_true] at h
      simp only [exprWork, exprWork_of_noOpB wf c h.1.1 ρ, exprWork_of_noOpB wf a h.1.2 ρ,
        exprWork_of_noOpB wf b h.2 ρ]
  | _, _, .caseOpt e n s, h, ρ => by
      simp only [noOpB, Bool.and_eq_true] at h
      dsimp only [exprWork]; rw [exprWork_of_noOpB wf e h.1.1 ρ, Nat.zero_add]
      cases e.eval ρ with
      | none => exact exprWork_of_noOpB wf n h.1.2 ρ
      | some x => exact exprWork_of_noOpB wf s h.2 (.cons x ρ)
  | _, _, .caseSum e l r, h, ρ => by
      simp only [noOpB, Bool.and_eq_true] at h
      dsimp only [exprWork]; rw [exprWork_of_noOpB wf e h.1.1 ρ, Nat.zero_add]
      cases e.eval ρ with
      | inl x => exact exprWork_of_noOpB wf l h.1.2 (.cons x ρ)
      | inr y => exact exprWork_of_noOpB wf r h.2 (.cons y ρ)
  | _, _, .findB K l p, h, ρ | _, _, .anyB K l p, h, ρ | _, _, .mapB K l p, h, ρ => by
      simp only [noOpB, Bool.and_eq_true] at h
      simp only [exprWork, exprWork_of_noOpB wf l h.1 ρ,
        loopX_zero K (l.eval ρ) (fun x => exprWork_of_noOpB wf p h.2 (.cons x ρ))]
  | _, _, .foldrB K l z f, h, ρ => by
      simp only [noOpB, Bool.and_eq_true] at h
      simp only [exprWork, exprWork_of_noOpB wf l h.1.1 ρ, exprWork_of_noOpB wf z h.1.2 ρ,
        foldrX_zero _ _ (fun x acc => exprWork_of_noOpB wf f h.2 (.cons x (.cons acc ρ)))]

theorem exprFitsW_of_noGrowNatB (w K : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (hK : Fits w K) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      noGrowNatB K e = true → ∀ ρ : Env Γ, exprFitsW w enc e ρ
  | _, _, .var _, _, _ | _, _, .unit, _, _ | _, _, .bool _, _, _
  | _, _, .none, _, _ | _, _, .nil, _, _ => trivial
  | _, _, .nat n, h, _ => Nat.lt_of_le_of_lt (of_decide_eq_true h) hK
  | _, _, .op _ _, h, _ | _, _, .add _ _, h, _
  | _, _, .mulK _ _, h, _ | _, _, .cons _ _, h, _ => nomatch h
  | _, _, .divK k a, h, ρ | _, _, .modK k a, h, ρ => by
      simp only [noGrowNatB, Bool.and_eq_true] at h
      exact ⟨Nat.lt_of_le_of_lt (of_decide_eq_true h.1) hK,
        exprFitsW_of_noGrowNatB w K enc hK a h.2 ρ⟩
  | _, _, .not a, h, ρ | _, _, .fst a, h, ρ | _, _, .snd a, h, ρ | _, _, .inl a, h, ρ
  | _, _, .inr a, h, ρ | _, _, .some a, h, ρ | _, _, .len a, h, ρ | _, _, .tconst a, h, ρ =>
      exprFitsW_of_noGrowNatB w K enc hK a h ρ
  | _, _, .sub a b, h, ρ | _, _, .lt a b, h, ρ | _, _, .eqN a b, h, ρ | _, _, .and a b, h, ρ
  | _, _, .pair a b, h, ρ | _, _, .take a b, h, ρ | _, _, .tget a b, h, ρ => by
      simp only [noGrowNatB, Bool.and_eq_true] at h
      exact ⟨exprFitsW_of_noGrowNatB w K enc hK a h.1 ρ,
        exprFitsW_of_noGrowNatB w K enc hK b h.2 ρ⟩
  | _, _, .letE a b, h, ρ => by
      simp only [noGrowNatB, Bool.and_eq_true] at h
      exact ⟨exprFitsW_of_noGrowNatB w K enc hK a h.1 ρ,
        exprFitsW_of_noGrowNatB w K enc hK b h.2 (.cons (a.eval ρ) ρ)⟩
  | _, _, .appendL M a b, h, ρ => by
      simp only [noGrowNatB, Bool.and_eq_true] at h
      exact ⟨Nat.lt_of_le_of_lt (of_decide_eq_true h.1.1) hK,
        exprFitsW_of_noGrowNatB w K enc hK a h.1.2 ρ,
        exprFitsW_of_noGrowNatB w K enc hK b h.2 ρ⟩
  | _, _, .findB M l p, h, ρ | _, _, .anyB M l p, h, ρ | _, _, .mapB M l p, h, ρ => by
      simp only [noGrowNatB, Bool.and_eq_true] at h
      exact ⟨Nat.lt_of_le_of_lt (of_decide_eq_true h.1.1) hK,
        exprFitsW_of_noGrowNatB w K enc hK l h.1.2 ρ,
        fun x _ => exprFitsW_of_noGrowNatB w K enc hK p h.2 (.cons x ρ)⟩
  | _, _, .ite c a b, h, ρ => by
      simp only [noGrowNatB, Bool.and_eq_true] at h
      refine ⟨exprFitsW_of_noGrowNatB w K enc hK c h.1.1 ρ, ?_⟩
      cases c.eval ρ
      · exact exprFitsW_of_noGrowNatB w K enc hK b h.2 ρ
      · exact exprFitsW_of_noGrowNatB w K enc hK a h.1.2 ρ
  | _, _, .caseOpt e n s, h, ρ => by
      simp only [noGrowNatB, Bool.and_eq_true] at h
      refine ⟨exprFitsW_of_noGrowNatB w K enc hK e h.1.1 ρ, ?_⟩
      cases e.eval ρ with
      | none => exact exprFitsW_of_noGrowNatB w K enc hK n h.1.2 ρ
      | some x => exact exprFitsW_of_noGrowNatB w K enc hK s h.2 (.cons x ρ)
  | _, _, .caseSum e l r, h, ρ => by
      simp only [noGrowNatB, Bool.and_eq_true] at h
      refine ⟨exprFitsW_of_noGrowNatB w K enc hK e h.1.1 ρ, ?_⟩
      cases e.eval ρ with
      | inl x => exact exprFitsW_of_noGrowNatB w K enc hK l h.1.2 (.cons x ρ)
      | inr y => exact exprFitsW_of_noGrowNatB w K enc hK r h.2 (.cons y ρ)
  | _, _, .tset c a b, h, ρ => by
      simp only [noGrowNatB, Bool.and_eq_true] at h
      exact ⟨exprFitsW_of_noGrowNatB w K enc hK c h.1.1 ρ,
        exprFitsW_of_noGrowNatB w K enc hK a h.1.2 ρ,
        exprFitsW_of_noGrowNatB w K enc hK b h.2 ρ⟩
  | _, _, .foldrB M l z f, h, ρ => by
      simp only [noGrowNatB, Bool.and_eq_true] at h
      exact ⟨Nat.lt_of_le_of_lt (of_decide_eq_true h.1.1.1) hK,
        exprFitsW_of_noGrowNatB w K enc hK l h.1.1.2 ρ,
        exprFitsW_of_noGrowNatB w K enc hK z h.1.2 ρ,
        fun _ x _ => exprFitsW_of_noGrowNatB w K enc hK f h.2 (.cons x (.cons _ ρ))⟩

theorem autoExprRel_of_noGrowNatB {w K : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {B : BaseAbs S enc} {opW : (o : O.Op) → (O.dom o).denote → Nat}
    {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {e : Expr O Γ t} {U : AbsVal B t} {P : Env Γ → t.denote → Prop} {wOut : Nat}
    (hK : Fits w K) (hng : noGrowNatB K e = true)
    (hsat : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      AbsVal.Sat B w t U (e.eval ρ) ∧ P ρ (e.eval ρ)) :
    AutoExprOKRel w enc B opW ε R e U P wOut := fun ρ hF hρ hR =>
  ⟨exprFitsW_of_noGrowNatB w K enc hK e hng ρ,
   (hsat ρ hF hρ hR).1, (hsat ρ hF hρ hR).2,
   by rw [exprWork_of_noOpB opW e (noOpB_of_noGrowNatB K e hng) ρ]; exact Nat.zero_le _⟩

theorem autoOKRelAcc_ret_noGrowNatB {w K : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {B : BaseAbs S enc} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD O I}
    {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {e : Expr O Γ t} {U : AbsVal B t} {P : Env Γ → t.denote → Prop} {used cap : Nat}
    (hK : Fits w K) (hng : noGrowNatB K e = true)
    (hsat : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      AbsVal.Sat B w t U (e.eval ρ) ∧ P ρ (e.eval ρ))
    (hw : used ≤ cap) :
    AutoOKRelAcc w enc B A Q W ε R (.ret e) U P used cap := fun ρ hF hρ hR => by
  refine ⟨exprFitsW_of_noGrowNatB w K enc hK e hng ρ, fun y hy => ?_, trivial, ?_⟩
  · dsimp only [wireEval] at hy; cases mem_gsupp_pure hy; exact hsat ρ hF hρ hR
  · dsimp only [dynX]
    rw [exprWork_of_noOpB W.f e (noOpB_of_noGrowNatB K e hng) ρ, Nat.add_zero]
    exact hw

end FastPaths

/-! ## §5. Complete 32-`Expr` Work-Normalized, Tag-Pruning, Relational Rules (`autoExprRel_*`) -/

section ExprRelRules

variable {S : Sig} {O : Ops S} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
  {B : BaseAbs S enc} {opW : (o : O.Op) → (O.dom o).denote → Nat}

theorem le_zero_add_right {a : Nat} : 0 + a ≤ a := Nat.le_of_eq (Nat.zero_add a)
theorem le_add_zero_left {a : Nat} : a + 0 ≤ a := Nat.le_of_eq (Nat.add_zero a)
theorem le_of_zero_add_le {a c : Nat} (h : a ≤ c) : 0 + a ≤ c := by rw [Nat.zero_add]; exact h
theorem le_of_add_zero_le {a c : Nat} (h : a ≤ c) : a + 0 ≤ c := by rw [Nat.add_zero]; exact h
theorem le_of_zero_add_zero_le {c : Nat} : 0 + 0 ≤ c := Nat.zero_le c

theorem autoExprRel_var {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    (v : Var Γ t) :
    AutoExprOKRel w enc B opW ε R (.var v) (AbsEnv.get B ε v) PostTrue 0 := fun ρ _ hρ _ =>
  ⟨trivial, AbsEnv.sat_get B w ε ρ v hρ, trivial, Nat.le_refl 0⟩

theorem autoExprRel_unit {Γ : List (Ty S)} {ε : AbsEnv B Γ} {R : Env Γ → Prop} :
    AutoExprOKRel w enc B opW ε R (.unit : Expr O Γ .unit) () PostTrue 0 := fun _ _ _ _ =>
  ⟨trivial, trivial, trivial, Nat.le_refl 0⟩

theorem autoExprRel_bool {Γ : List (Ty S)} {ε : AbsEnv B Γ} {R : Env Γ → Prop} (b : Bool) :
    AutoExprOKRel w enc B opW ε R (.bool b : Expr O Γ .bool) (BoolAbs.ofBool b) PostTrue 0 :=
  fun _ _ _ _ => ⟨trivial, BoolAbs.sat_ofBool b, trivial, Nat.le_refl 0⟩

theorem autoExprRel_nat {Γ : List (Ty S)} {ε : AbsEnv B Γ} {R : Env Γ → Prop} (n : Nat)
    (hn : Fits w n) :
    AutoExprOKRel w enc B opW ε R (.nat n : Expr O Γ .nat) ⟨n, false⟩ PostTrue 0 :=
  fun _ _ _ _ => ⟨hn, Nat.le_refl n, trivial, Nat.le_refl 0⟩

theorem autoExprRel_add {Γ : List (Ty S)} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {a b : Expr O Γ .nat} {aa ab : NatAbs} {Pa Pb : Env Γ → Nat → Prop} {wa wb wOut : Nat}
    (ha : AutoExprOKRel w enc B opW ε R a aa Pa wa)
    (hb : AutoExprOKRel w enc B opW ε R b ab Pb wb)
    (hf : Fits w (aa.cap + ab.cap)) (hw : wa + wb ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.add a b) ⟨aa.cap + ab.cap, false⟩ PostTrue wOut :=
  fun ρ hF hρ hR => by
    obtain ⟨fa, sa, _, hwa⟩ := ha ρ hF hρ hR
    obtain ⟨fb, sb, _, hwb⟩ := hb ρ hF hρ hR
    exact ⟨⟨fa, fb, Nat.lt_of_le_of_lt (Nat.add_le_add sa sb) hf⟩,
      Nat.add_le_add sa sb, trivial, Nat.le_trans (Nat.add_le_add hwa hwb) hw⟩

theorem autoExprRel_sub {Γ : List (Ty S)} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {a b : Expr O Γ .nat} {aa ab : NatAbs} {Pa Pb : Env Γ → Nat → Prop} {wa wb wOut : Nat}
    (ha : AutoExprOKRel w enc B opW ε R a aa Pa wa)
    (hb : AutoExprOKRel w enc B opW ε R b ab Pb wb)
    (hw : wa + wb ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.sub a b) ⟨aa.cap, aa.short⟩ PostTrue wOut :=
  fun ρ hF hρ hR => by
    obtain ⟨fa, sa, _, hwa⟩ := ha ρ hF hρ hR
    obtain ⟨fb, _, _, hwb⟩ := hb ρ hF hρ hR
    exact ⟨⟨fa, fb⟩, Nat.le_trans (Nat.sub_le _ _) sa, trivial,
      Nat.le_trans (Nat.add_le_add hwa hwb) hw⟩

theorem autoExprRel_mulK {Γ : List (Ty S)} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {k : Nat} {a : Expr O Γ .nat} {aa : NatAbs} {Pa : Env Γ → Nat → Prop} {wa wOut : Nat}
    (hk : Fits w k) (ha : AutoExprOKRel w enc B opW ε R a aa Pa wa)
    (hf : Fits w (k * aa.cap)) (hw : wa ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.mulK k a) ⟨k * aa.cap, false⟩ PostTrue wOut :=
  fun ρ hF hρ hR => by
    obtain ⟨fa, sa, _, hwa⟩ := ha ρ hF hρ hR
    exact ⟨⟨hk, fa, Nat.lt_of_le_of_lt (Nat.mul_le_mul_left k sa) hf⟩,
      Nat.mul_le_mul_left k sa, trivial, Nat.le_trans hwa hw⟩

theorem autoExprRel_divK {Γ : List (Ty S)} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {k : Nat} {a : Expr O Γ .nat} {aa : NatAbs} {Pa : Env Γ → Nat → Prop} {wa wOut : Nat}
    (hk : Fits w k) (ha : AutoExprOKRel w enc B opW ε R a aa Pa wa) (hw : wa ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.divK k a) aa PostTrue wOut :=
  fun ρ hF hρ hR => by
    obtain ⟨fa, sa, _, hwa⟩ := ha ρ hF hρ hR
    exact ⟨⟨hk, fa⟩, Nat.le_trans (Nat.div_le_self _ k) sa, trivial, Nat.le_trans hwa hw⟩

theorem autoExprRel_modK {Γ : List (Ty S)} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {k : Nat} {a : Expr O Γ .nat} {aa : NatAbs} {Pa : Env Γ → Nat → Prop} {wa wOut : Nat}
    (hk : Fits w k) (ha : AutoExprOKRel w enc B opW ε R a aa Pa wa) (hw : wa ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.modK k a) aa PostTrue wOut :=
  fun ρ hF hρ hR => by
    obtain ⟨fa, sa, _, hwa⟩ := ha ρ hF hρ hR
    exact ⟨⟨hk, fa⟩, Nat.le_trans (Nat.mod_le _ k) sa, trivial, Nat.le_trans hwa hw⟩

theorem autoExprRel_lt {Γ : List (Ty S)} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {a b : Expr O Γ .nat} {aa ab : NatAbs} {Pa Pb : Env Γ → Nat → Prop} {wa wb wOut : Nat}
    (ha : AutoExprOKRel w enc B opW ε R a aa Pa wa)
    (hb : AutoExprOKRel w enc B opW ε R b ab Pb wb)
    (hw : wa + wb ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.lt a b) .top PostTrue wOut := fun ρ hF hρ hR => by
  obtain ⟨fa, _, _, hwa⟩ := ha ρ hF hρ hR
  obtain ⟨fb, _, _, hwb⟩ := hb ρ hF hρ hR
  exact ⟨⟨fa, fb⟩, trivial, trivial, Nat.le_trans (Nat.add_le_add hwa hwb) hw⟩

theorem autoExprRel_eqN {Γ : List (Ty S)} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {a b : Expr O Γ .nat} {aa ab : NatAbs} {Pa Pb : Env Γ → Nat → Prop} {wa wb wOut : Nat}
    (ha : AutoExprOKRel w enc B opW ε R a aa Pa wa)
    (hb : AutoExprOKRel w enc B opW ε R b ab Pb wb)
    (hw : wa + wb ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.eqN a b) .top PostTrue wOut := fun ρ hF hρ hR => by
  obtain ⟨fa, _, _, hwa⟩ := ha ρ hF hρ hR
  obtain ⟨fb, _, _, hwb⟩ := hb ρ hF hρ hR
  exact ⟨⟨fa, fb⟩, trivial, trivial, Nat.le_trans (Nat.add_le_add hwa hwb) hw⟩

theorem autoExprRel_not {Γ : List (Ty S)} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {a : Expr O Γ .bool} {aa : BoolAbs} {Pa : Env Γ → Bool → Prop} {wa : Nat}
    (ha : AutoExprOKRel w enc B opW ε R a aa Pa wa) :
    AutoExprOKRel w enc B opW ε R (.not a) aa.not PostTrue wa := fun ρ hF hρ hR => by
  obtain ⟨fa, sa, _, hwa⟩ := ha ρ hF hρ hR
  exact ⟨fa, BoolAbs.sat_not sa, trivial, hwa⟩

theorem autoExprRel_and {Γ : List (Ty S)} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {a b : Expr O Γ .bool} {aa ab : BoolAbs} {Pa Pb : Env Γ → Bool → Prop} {wa wb wOut : Nat}
    (ha : AutoExprOKRel w enc B opW ε R a aa Pa wa)
    (hb : AutoExprOKRel w enc B opW ε R b ab Pb wb)
    (hw : wa + wb ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.and a b) (BoolAbs.and aa ab) PostTrue wOut :=
  fun ρ hF hρ hR => by
    obtain ⟨fa, sa, _, hwa⟩ := ha ρ hF hρ hR
    obtain ⟨fb, sb, _, hwb⟩ := hb ρ hF hρ hR
    exact ⟨⟨fa, fb⟩, BoolAbs.sat_and sa sb, trivial, Nat.le_trans (Nat.add_le_add hwa hwb) hw⟩

theorem autoExprRel_ite_bot {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {c : Expr O Γ .bool} {a b : Expr O Γ t} {Pc : Env Γ → Bool → Prop}
    {U : AbsVal B t} {P : Env Γ → t.denote → Prop} {wc wOut : Nat}
    (hc : AutoExprOKRel w enc B opW ε R c BoolAbs.bot Pc wc) :
    AutoExprOKRel w enc B opW ε R (.ite c a b) U P wOut := fun ρ hF hρ hR =>
  False.elim (hc ρ hF hρ hR).2.1

/-- Path-sensitive relational `Expr.ite` checking rule: exposes `c.eval ρ = true` / `false` in `R`!
Note that `exprWork` charges `max` of both arms even when `c` is constant, so both arm work bounds
are checked (for pruned `tt`/`ff` arms, work still uses `max`). -/
theorem autoExprRel_ite_check {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {c : Expr O Γ .bool} {a b : Expr O Γ t} {bc : BoolAbs} {Pc : Env Γ → Bool → Prop}
    {U : AbsVal B t} {P : Env Γ → t.denote → Prop} {wc wa wb wOut : Nat}
    (hc : AutoExprOKRel w enc B opW ε R c bc Pc wc)
    (ha : AutoExprOKRel w enc B opW ε (fun ρ => R ρ ∧ c.eval ρ = true) a U P wa)
    (hb : AutoExprOKRel w enc B opW ε (fun ρ => R ρ ∧ c.eval ρ = false) b U P wb)
    (hwa : wc + wa ≤ wOut) (hwb : wc + wb ≤ wOut)
    (hwa_all : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ → exprWork opW a ρ ≤ wa)
    (hwb_all : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ → exprWork opW b ρ ≤ wb) :
    AutoExprOKRel w enc B opW ε R (.ite c a b) U P wOut := fun ρ hF hρ hR => by
  obtain ⟨fc, _, _, hwc⟩ := hc ρ hF hρ hR
  have hwa' := hwa_all ρ hF hρ hR
  have hwb' := hwb_all ρ hF hρ hR
  have hwork : exprWork opW (.ite c a b) ρ ≤ wOut := by
    dsimp only [exprWork]
    have hm : max (exprWork opW a ρ) (exprWork opW b ρ) ≤ max wa wb := Nat.max_le.2
      ⟨Nat.le_trans hwa' (Nat.le_max_left _ _), Nat.le_trans hwb' (Nat.le_max_right _ _)⟩
    have hle : wc + max wa wb ≤ wOut := by omega
    exact Nat.le_trans (Nat.add_le_add hwc hm) hle
  cases hcv : c.eval ρ with
  | true =>
      obtain ⟨fa, sa, pa, _⟩ := ha ρ hF hρ ⟨hR, hcv⟩
      exact ⟨⟨fc, by rw [hcv]; exact fa⟩, by dsimp only [Expr.eval]; rw [hcv]; exact sa,
        by dsimp only [Expr.eval]; rw [hcv]; exact pa, hwork⟩
  | false =>
      obtain ⟨fb, sb, pb, _⟩ := hb ρ hF hρ ⟨hR, hcv⟩
      exact ⟨⟨fc, by rw [hcv]; exact fb⟩, by dsimp only [Expr.eval]; rw [hcv]; exact sb,
        by dsimp only [Expr.eval]; rw [hcv]; exact pb, hwork⟩

/-- Standard unconditional `Expr.ite` checking rule (no extra `hwa_all`/`hwb_all` needed when `ha`
and `hb` do not depend on `c.eval ρ`). -/
theorem autoExprRel_ite_simple {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {c : Expr O Γ .bool} {a b : Expr O Γ t} {bc : BoolAbs} {Pc : Env Γ → Bool → Prop}
    {U : AbsVal B t} {P : Env Γ → t.denote → Prop} {wc wa wb wOut : Nat}
    (hc : AutoExprOKRel w enc B opW ε R c bc Pc wc)
    (ha : AutoExprOKRel w enc B opW ε R a U P wa)
    (hb : AutoExprOKRel w enc B opW ε R b U P wb)
    (hwa : wc + wa ≤ wOut) (hwb : wc + wb ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.ite c a b) U P wOut :=
  autoExprRel_ite_check hc
    (fun ρ hF hρ h => ha ρ hF hρ h.1) (fun ρ hF hρ h => hb ρ hF hρ h.1)
    hwa hwb (fun ρ hF hρ hR => (ha ρ hF hρ hR).2.2.2) (fun ρ hF hρ hR => (hb ρ hF hρ hR).2.2.2)

theorem autoExprRel_ite_join {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {c : Expr O Γ .bool} {a b : Expr O Γ t} {bc : BoolAbs} {Pc : Env Γ → Bool → Prop}
    {Ua Ub U : AbsVal B t} {Pa Pb : Env Γ → t.denote → Prop} {wc wa wb wOut : Nat}
    (hc : AutoExprOKRel w enc B opW ε R c bc Pc wc)
    (ha : AutoExprOKRel w enc B opW ε R a Ua Pa wa)
    (hb : AutoExprOKRel w enc B opW ε R b Ub Pb wb)
    (hEq : AbsVal.join B t Ua Ub = U)
    (hwa : wc + wa ≤ wOut) (hwb : wc + wb ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.ite c a b) U PostTrue wOut :=
  autoExprRel_ite_simple hc
    (ha.weaken (AbsEnv.le_refl B ε) (fun _ _ _ h => h) (hEq ▸ AbsVal.le_join_left B t Ua Ub)
      (fun _ _ _ _ _ _ _ => trivial) (Nat.le_refl _))
    (hb.weaken (AbsEnv.le_refl B ε) (fun _ _ _ h => h) (hEq ▸ AbsVal.le_join_right B t Ua Ub)
      (fun _ _ _ _ _ _ _ => trivial) (Nat.le_refl _))
    hwa hwb

theorem autoExprRel_pair {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {a : Expr O Γ t} {b : Expr O Γ u} {aa : AbsVal B t} {ab : AbsVal B u}
    {Pa : Env Γ → t.denote → Prop} {Pb : Env Γ → u.denote → Prop} {wa wb wOut : Nat}
    (ha : AutoExprOKRel w enc B opW ε R a aa Pa wa)
    (hb : AutoExprOKRel w enc B opW ε R b ab Pb wb)
    (hw : wa + wb ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.pair a b) (aa, ab) PostTrue wOut := fun ρ hF hρ hR => by
  obtain ⟨fa, sa, _, hwa⟩ := ha ρ hF hρ hR
  obtain ⟨fb, sb, _, hwb⟩ := hb ρ hF hρ hR
  exact ⟨⟨fa, fb⟩, ⟨sa, sb⟩, trivial, Nat.le_trans (Nat.add_le_add hwa hwb) hw⟩

theorem autoExprRel_pair_rel {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {a : Expr O Γ t} {b : Expr O Γ u} {aa : AbsVal B t} {ab : AbsVal B u}
    {Pa : Env Γ → t.denote → Prop} {Pb : Env Γ → u.denote → Prop}
    {P : Env Γ → (t.denote × u.denote) → Prop} {wa wb wOut : Nat}
    (ha : AutoExprOKRel w enc B opW ε R a aa Pa wa)
    (hb : AutoExprOKRel w enc B opW ε R b ab Pb wb)
    (hP : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      AbsVal.Sat B w t aa (a.eval ρ) → Pa ρ (a.eval ρ) →
      AbsVal.Sat B w u ab (b.eval ρ) → Pb ρ (b.eval ρ) →
      P ρ (a.eval ρ, b.eval ρ))
    (hw : wa + wb ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.pair a b) (aa, ab) P wOut := fun ρ hF hρ hR => by
  obtain ⟨fa, sa, pa, hwa⟩ := ha ρ hF hρ hR
  obtain ⟨fb, sb, pb, hwb⟩ := hb ρ hF hρ hR
  exact ⟨⟨fa, fb⟩, ⟨sa, sb⟩, hP ρ hF hρ hR sa pa sb pb, Nat.le_trans (Nat.add_le_add hwa hwb) hw⟩

theorem autoExprRel_fst {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {a : Expr O Γ (.prod t u)} {aa : AbsVal B t} {ab : AbsVal B u}
    {Pa : Env Γ → (t.denote × u.denote) → Prop} {wa : Nat}
    (ha : AutoExprOKRel w enc B opW ε R a (aa, ab) Pa wa) :
    AutoExprOKRel w enc B opW ε R (.fst a) aa PostTrue wa := fun ρ hF hρ hR => by
  obtain ⟨fa, sa, _, hwa⟩ := ha ρ hF hρ hR
  exact ⟨fa, sa.1, trivial, hwa⟩

theorem autoExprRel_snd {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {a : Expr O Γ (.prod t u)} {aa : AbsVal B t} {ab : AbsVal B u}
    {Pa : Env Γ → (t.denote × u.denote) → Prop} {wa : Nat}
    (ha : AutoExprOKRel w enc B opW ε R a (aa, ab) Pa wa) :
    AutoExprOKRel w enc B opW ε R (.snd a) ab PostTrue wa := fun ρ hF hρ hR => by
  obtain ⟨fa, sa, _, hwa⟩ := ha ρ hF hρ hR
  exact ⟨fa, sa.2, trivial, hwa⟩

theorem autoExprRel_none {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop} :
    AutoExprOKRel w enc B opW ε R (.none : Expr O Γ (.opt t)) (.none, AbsVal.bot B t) PostTrue 0 :=
  fun _ _ _ _ => ⟨trivial, trivial, trivial, Nat.le_refl 0⟩

theorem autoExprRel_none_check {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {tg : OptTag} {ae : AbsVal B t} {wOut : Nat} (htg : OptTag.Le .none tg) :
    AutoExprOKRel w enc B opW ε R (.none : Expr O Γ (.opt t)) (tg, ae) PostTrue wOut :=
  fun _ _ _ _ =>
    ⟨trivial, by cases tg <;> simp [OptTag.Le, AbsVal.Sat, Expr.eval] at htg ⊢, trivial, Nat.zero_le _⟩

theorem autoExprRel_some {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {a : Expr O Γ t} {aa : AbsVal B t} {Pa : Env Γ → t.denote → Prop} {wa : Nat}
    (ha : AutoExprOKRel w enc B opW ε R a aa Pa wa) :
    AutoExprOKRel w enc B opW ε R (.some a) (.some, aa) PostTrue wa := fun ρ hF hρ hR => by
  obtain ⟨fa, sa, _, hwa⟩ := ha ρ hF hρ hR
  exact ⟨fa, sa, trivial, hwa⟩

theorem autoExprRel_some_check {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {a : Expr O Γ t} {tg : OptTag} {ae : AbsVal B t} {Pa : Env Γ → t.denote → Prop} {wOut : Nat}
    (ha : AutoExprOKRel w enc B opW ε R a ae Pa wOut) (htg : OptTag.Le .some tg) :
    AutoExprOKRel w enc B opW ε R (.some a) (tg, ae) PostTrue wOut := fun ρ hF hρ hR => by
  obtain ⟨fa, sa, _, hwa⟩ := ha ρ hF hρ hR
  exact ⟨fa, by cases tg <;> simp [OptTag.Le] at htg ⊢ <;> exact sa, trivial, hwa⟩

theorem autoExprRel_inl {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {a : Expr O Γ t} {aa : AbsVal B t} {Pa : Env Γ → t.denote → Prop} {wa : Nat}
    (ha : AutoExprOKRel w enc B opW ε R a aa Pa wa) :
    AutoExprOKRel w enc B opW ε R (.inl a : Expr O Γ (.sum t u))
      (.inl, aa, AbsVal.bot B u) PostTrue wa := fun ρ hF hρ hR => by
  obtain ⟨fa, sa, _, hwa⟩ := ha ρ hF hρ hR
  exact ⟨fa, sa, trivial, hwa⟩

theorem autoExprRel_inl_check {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {a : Expr O Γ t} {tg : SumTag} {al : AbsVal B t} {ar : AbsVal B u}
    {Pa : Env Γ → t.denote → Prop} {wOut : Nat}
    (ha : AutoExprOKRel w enc B opW ε R a al Pa wOut) (htg : SumTag.Le .inl tg) :
    AutoExprOKRel w enc B opW ε R (.inl a : Expr O Γ (.sum t u)) (tg, al, ar) PostTrue wOut :=
  fun ρ hF hρ hR => by
    obtain ⟨fa, sa, _, hwa⟩ := ha ρ hF hρ hR
    exact ⟨fa, by cases tg <;> simp [SumTag.Le] at htg ⊢ <;> exact sa, trivial, hwa⟩

theorem autoExprRel_inr {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {a : Expr O Γ u} {aa : AbsVal B u} {Pa : Env Γ → u.denote → Prop} {wa : Nat}
    (ha : AutoExprOKRel w enc B opW ε R a aa Pa wa) :
    AutoExprOKRel w enc B opW ε R (.inr a : Expr O Γ (.sum t u))
      (.inr, AbsVal.bot B t, aa) PostTrue wa := fun ρ hF hρ hR => by
  obtain ⟨fa, sa, _, hwa⟩ := ha ρ hF hρ hR
  exact ⟨fa, sa, trivial, hwa⟩

theorem autoExprRel_inr_check {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {a : Expr O Γ u} {tg : SumTag} {al : AbsVal B t} {ar : AbsVal B u}
    {Pa : Env Γ → u.denote → Prop} {wOut : Nat}
    (ha : AutoExprOKRel w enc B opW ε R a ar Pa wOut) (htg : SumTag.Le .inr tg) :
    AutoExprOKRel w enc B opW ε R (.inr a : Expr O Γ (.sum t u)) (tg, al, ar) PostTrue wOut :=
  fun ρ hF hρ hR => by
    obtain ⟨fa, sa, _, hwa⟩ := ha ρ hF hρ hR
    exact ⟨fa, by cases tg <;> simp [SumTag.Le] at htg ⊢ <;> exact sa, trivial, hwa⟩

theorem autoExprRel_caseOpt_bot {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {e : Expr O Γ (.opt t)} {n : Expr O Γ u} {s : Expr O (t :: Γ) u}
    {ae : AbsVal B t} {Pe : Env Γ → Option t.denote → Prop}
    {U : AbsVal B u} {P : Env Γ → u.denote → Prop} {we : Nat}
    (he : AutoExprOKRel w enc B opW ε R e (.bot, ae) Pe we) :
    AutoExprOKRel w enc B opW ε R (.caseOpt e n s) U P we := fun ρ hF hρ hR => by
  obtain ⟨_, se, _, _⟩ := he ρ hF hρ hR
  cases hv : e.eval ρ <;> rw [hv] at se <;> simp [AbsVal.Sat] at se

theorem autoExprRel_caseOpt_none {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {e : Expr O Γ (.opt t)} {n : Expr O Γ u} {s : Expr O (t :: Γ) u}
    {ae : AbsVal B t} {Pe : Env Γ → Option t.denote → Prop}
    {U : AbsVal B u} {P : Env Γ → u.denote → Prop} {we wn wOut : Nat}
    (he : AutoExprOKRel w enc B opW ε R e (.none, ae) Pe we)
    (hn : AutoExprOKRel w enc B opW ε R n U P wn) (hw : we + wn ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.caseOpt e n s) U P wOut := fun ρ hF hρ hR => by
  obtain ⟨fe, se, _, hwe⟩ := he ρ hF hρ hR
  cases hv : e.eval ρ with
  | some _ => rw [hv] at se; simp [AbsVal.Sat] at se
  | none =>
      obtain ⟨fn, sn, pn, hwn⟩ := hn ρ hF hρ hR
      refine ⟨⟨fe, by rw [hv]; exact fn⟩, by dsimp only [Expr.eval]; rw [hv]; exact sn,
        by dsimp only [Expr.eval]; rw [hv]; exact pn, ?_⟩
      dsimp only [exprWork]; rw [hv]; dsimp only [Option.elim]
      exact Nat.le_trans (Nat.add_le_add hwe hwn) hw

theorem autoExprRel_caseOpt_some {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {e : Expr O Γ (.opt t)} {n : Expr O Γ u} {s : Expr O (t :: Γ) u}
    {ae : AbsVal B t} {Pe : Env Γ → Option t.denote → Prop}
    {Rs : Env (t :: Γ) → Prop} {U : AbsVal B u} {P : Env Γ → u.denote → Prop} {we ws wOut : Nat}
    (he : AutoExprOKRel w enc B opW ε R e (.some, ae) Pe we)
    (hRs : ∀ ρ x, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      e.eval ρ = some x → AbsVal.Sat B w t ae x → Pe ρ (some x) → Rs (.cons x ρ))
    (hs : AutoExprOKRel w enc B opW (.cons ae ε) Rs s U (fun ρ' y => P (envTl ρ') y) ws)
    (hw : we + ws ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.caseOpt e n s) U P wOut := fun ρ hF hρ hR => by
  obtain ⟨fe, se, pe, hwe⟩ := he ρ hF hρ hR
  have hve := exprFitsW_val w enc e ρ hF fe
  cases hv : e.eval ρ with
  | none => rw [hv] at se; simp [AbsVal.Sat] at se
  | some v =>
      rw [hv] at se hve pe
      obtain ⟨fs, ss, ps, hws⟩ :=
        hs (.cons v ρ) ⟨hve, hF⟩ ⟨se, hρ⟩ (hRs ρ v hF hρ hR hv se pe)
      refine ⟨⟨fe, by rw [hv]; exact fs⟩, by dsimp only [Expr.eval]; rw [hv]; exact ss,
        by dsimp only [Expr.eval]; rw [hv]; exact ps, ?_⟩
      dsimp only [exprWork]; rw [hv]; dsimp only [Option.elim]
      exact Nat.le_trans (Nat.add_le_add hwe hws) hw

theorem autoExprRel_caseOpt_check {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {e : Expr O Γ (.opt t)} {n : Expr O Γ u} {s : Expr O (t :: Γ) u}
    {tg : OptTag} {ae : AbsVal B t} {Pe : Env Γ → Option t.denote → Prop}
    {Rn : Env Γ → Prop} {Rs : Env (t :: Γ) → Prop}
    {U : AbsVal B u} {P : Env Γ → u.denote → Prop} {we wn ws wOut : Nat}
    (he : AutoExprOKRel w enc B opW ε R e (tg, ae) Pe we)
    (hRn : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      e.eval ρ = none → Pe ρ none → Rn ρ)
    (hRs : ∀ ρ x, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      e.eval ρ = some x → AbsVal.Sat B w t ae x → Pe ρ (some x) → Rs (.cons x ρ))
    (hn : AutoExprOKRel w enc B opW ε Rn n U P wn)
    (hs : AutoExprOKRel w enc B opW (.cons ae ε) Rs s U (fun ρ' y => P (envTl ρ') y) ws)
    (hwn : we + wn ≤ wOut) (hws : we + ws ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.caseOpt e n s) U P wOut := fun ρ hF hρ hR => by
  obtain ⟨fe, se, pe, hwe⟩ := he ρ hF hρ hR
  have hve := exprFitsW_val w enc e ρ hF fe
  cases hv : e.eval ρ with
  | none =>
      rw [hv] at pe
      obtain ⟨fn, sn, pn, hwn'⟩ := hn ρ hF hρ (hRn ρ hF hρ hR hv pe)
      refine ⟨⟨fe, by rw [hv]; exact fn⟩, by dsimp only [Expr.eval]; rw [hv]; exact sn,
        by dsimp only [Expr.eval]; rw [hv]; exact pn, ?_⟩
      dsimp only [exprWork]; rw [hv]; dsimp only [Option.elim]
      exact Nat.le_trans (Nat.add_le_add hwe hwn') hwn
  | some v =>
      rw [hv] at se hve pe
      have hsae : AbsVal.Sat B w t ae v := by cases tg <;> simp [AbsVal.Sat] at se <;> exact se
      obtain ⟨fs, ss, ps, hws'⟩ :=
        hs (.cons v ρ) ⟨hve, hF⟩ ⟨hsae, hρ⟩ (hRs ρ v hF hρ hR hv hsae pe)
      refine ⟨⟨fe, by rw [hv]; exact fs⟩, by dsimp only [Expr.eval]; rw [hv]; exact ss,
        by dsimp only [Expr.eval]; rw [hv]; exact ps, ?_⟩
      dsimp only [exprWork]; rw [hv]; dsimp only [Option.elim]
      exact Nat.le_trans (Nat.add_le_add hwe hws') hws

theorem autoExprRel_caseOpt_join {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {e : Expr O Γ (.opt t)} {n : Expr O Γ u} {s : Expr O (t :: Γ) u}
    {tg : OptTag} {ae : AbsVal B t} {Pe : Env Γ → Option t.denote → Prop}
    {Un Us U : AbsVal B u} {Pn : Env Γ → u.denote → Prop} {Ps : Env (t :: Γ) → u.denote → Prop}
    {we wn ws wOut : Nat}
    (he : AutoExprOKRel w enc B opW ε R e (tg, ae) Pe we)
    (hn : AutoExprOKRel w enc B opW ε R n Un Pn wn)
    (hs : AutoExprOKRel w enc B opW (.cons ae ε) (fun ρ' => R (envTl ρ')) s Us Ps ws)
    (hEq : AbsVal.join B u Un Us = U)
    (hwn : we + wn ≤ wOut) (hws : we + ws ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.caseOpt e n s) U PostTrue wOut :=
  autoExprRel_caseOpt_check he (fun _ _ _ hR _ _ => hR) (fun _ _ _ _ hR _ _ _ => hR)
    (hn.weaken (AbsEnv.le_refl B ε) (fun _ _ _ h => h) (hEq ▸ AbsVal.le_join_left B u Un Us)
      (fun _ _ _ _ _ _ _ => trivial) (Nat.le_refl _))
    (hs.weaken (AbsEnv.le_refl B _) (fun _ _ _ h => h) (hEq ▸ AbsVal.le_join_right B u Un Us)
      (fun _ _ _ _ _ _ _ => trivial) (Nat.le_refl _))
    hwn hws

theorem autoExprRel_caseSum_bot {Γ : List (Ty S)} {t u v : Ty S} {ε : AbsEnv B Γ}
    {R : Env Γ → Prop} {e : Expr O Γ (.sum t u)} {l : Expr O (t :: Γ) v} {r : Expr O (u :: Γ) v}
    {al : AbsVal B t} {ar : AbsVal B u} {Pe : Env Γ → (t.denote ⊕ u.denote) → Prop}
    {U : AbsVal B v} {P : Env Γ → v.denote → Prop} {we : Nat}
    (he : AutoExprOKRel w enc B opW ε R e (.bot, al, ar) Pe we) :
    AutoExprOKRel w enc B opW ε R (.caseSum e l r) U P we := fun ρ hF hρ hR => by
  obtain ⟨_, se, _, _⟩ := he ρ hF hρ hR
  cases hv : e.eval ρ <;> rw [hv] at se <;> simp [AbsVal.Sat] at se

theorem autoExprRel_caseSum_inl {Γ : List (Ty S)} {t u v : Ty S} {ε : AbsEnv B Γ}
    {R : Env Γ → Prop} {e : Expr O Γ (.sum t u)} {l : Expr O (t :: Γ) v} {r : Expr O (u :: Γ) v}
    {al : AbsVal B t} {ar : AbsVal B u} {Pe : Env Γ → (t.denote ⊕ u.denote) → Prop}
    {Rl : Env (t :: Γ) → Prop} {U : AbsVal B v} {P : Env Γ → v.denote → Prop} {we wl wOut : Nat}
    (he : AutoExprOKRel w enc B opW ε R e (.inl, al, ar) Pe we)
    (hRl : ∀ ρ x, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      e.eval ρ = .inl x → AbsVal.Sat B w t al x → Pe ρ (.inl x) → Rl (.cons x ρ))
    (hl : AutoExprOKRel w enc B opW (.cons al ε) Rl l U (fun ρ' y => P (envTl ρ') y) wl)
    (hw : we + wl ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.caseSum e l r) U P wOut := fun ρ hF hρ hR => by
  obtain ⟨fe, se, pe, hwe⟩ := he ρ hF hρ hR
  have hve := exprFitsW_val w enc e ρ hF fe
  cases hv : e.eval ρ with
  | inr _ => rw [hv] at se; simp [AbsVal.Sat] at se
  | inl x =>
      rw [hv] at se hve pe
      obtain ⟨fl, sl, pl, hwl⟩ := hl (.cons x ρ) ⟨hve, hF⟩ ⟨se, hρ⟩ (hRl ρ x hF hρ hR hv se pe)
      refine ⟨⟨fe, by rw [hv]; exact fl⟩, by dsimp only [Expr.eval]; rw [hv]; exact sl,
        by dsimp only [Expr.eval]; rw [hv]; exact pl, ?_⟩
      dsimp only [exprWork]; rw [hv]; dsimp only [Sum.elim]
      exact Nat.le_trans (Nat.add_le_add hwe hwl) hw

theorem autoExprRel_caseSum_inr {Γ : List (Ty S)} {t u v : Ty S} {ε : AbsEnv B Γ}
    {R : Env Γ → Prop} {e : Expr O Γ (.sum t u)} {l : Expr O (t :: Γ) v} {r : Expr O (u :: Γ) v}
    {al : AbsVal B t} {ar : AbsVal B u} {Pe : Env Γ → (t.denote ⊕ u.denote) → Prop}
    {Rr : Env (u :: Γ) → Prop} {U : AbsVal B v} {P : Env Γ → v.denote → Prop} {we wr wOut : Nat}
    (he : AutoExprOKRel w enc B opW ε R e (.inr, al, ar) Pe we)
    (hRr : ∀ ρ y, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      e.eval ρ = .inr y → AbsVal.Sat B w u ar y → Pe ρ (.inr y) → Rr (.cons y ρ))
    (hr : AutoExprOKRel w enc B opW (.cons ar ε) Rr r U (fun ρ' y => P (envTl ρ') y) wr)
    (hw : we + wr ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.caseSum e l r) U P wOut := fun ρ hF hρ hR => by
  obtain ⟨fe, se, pe, hwe⟩ := he ρ hF hρ hR
  have hve := exprFitsW_val w enc e ρ hF fe
  cases hv : e.eval ρ with
  | inl _ => rw [hv] at se; simp [AbsVal.Sat] at se
  | inr y =>
      rw [hv] at se hve pe
      obtain ⟨fr, sr, pr, hwr⟩ := hr (.cons y ρ) ⟨hve, hF⟩ ⟨se, hρ⟩ (hRr ρ y hF hρ hR hv se pe)
      refine ⟨⟨fe, by rw [hv]; exact fr⟩, by dsimp only [Expr.eval]; rw [hv]; exact sr,
        by dsimp only [Expr.eval]; rw [hv]; exact pr, ?_⟩
      dsimp only [exprWork]; rw [hv]; dsimp only [Sum.elim]
      exact Nat.le_trans (Nat.add_le_add hwe hwr) hw

theorem autoExprRel_caseSum_check {Γ : List (Ty S)} {t u v : Ty S} {ε : AbsEnv B Γ}
    {R : Env Γ → Prop} {e : Expr O Γ (.sum t u)} {l : Expr O (t :: Γ) v} {r : Expr O (u :: Γ) v}
    {tg : SumTag} {al : AbsVal B t} {ar : AbsVal B u} {Pe : Env Γ → (t.denote ⊕ u.denote) → Prop}
    {Rl : Env (t :: Γ) → Prop} {Rr : Env (u :: Γ) → Prop}
    {U : AbsVal B v} {P : Env Γ → v.denote → Prop} {we wl wr wOut : Nat}
    (he : AutoExprOKRel w enc B opW ε R e (tg, al, ar) Pe we)
    (hRl : ∀ ρ x, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      e.eval ρ = .inl x → AbsVal.Sat B w t al x → Pe ρ (.inl x) → Rl (.cons x ρ))
    (hRr : ∀ ρ y, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      e.eval ρ = .inr y → AbsVal.Sat B w u ar y → Pe ρ (.inr y) → Rr (.cons y ρ))
    (hl : AutoExprOKRel w enc B opW (.cons al ε) Rl l U (fun ρ' y => P (envTl ρ') y) wl)
    (hr : AutoExprOKRel w enc B opW (.cons ar ε) Rr r U (fun ρ' y => P (envTl ρ') y) wr)
    (hwl : we + wl ≤ wOut) (hwr : we + wr ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.caseSum e l r) U P wOut := fun ρ hF hρ hR => by
  obtain ⟨fe, se, pe, hwe⟩ := he ρ hF hρ hR
  have hve := exprFitsW_val w enc e ρ hF fe
  cases hv : e.eval ρ with
  | inl x =>
      rw [hv] at se hve pe
      have hsal : AbsVal.Sat B w t al x := by cases tg <;> simp [AbsVal.Sat] at se <;> exact se
      obtain ⟨fl, sl, pl, hwl'⟩ :=
        hl (.cons x ρ) ⟨hve, hF⟩ ⟨hsal, hρ⟩ (hRl ρ x hF hρ hR hv hsal pe)
      refine ⟨⟨fe, by rw [hv]; exact fl⟩, by dsimp only [Expr.eval]; rw [hv]; exact sl,
        by dsimp only [Expr.eval]; rw [hv]; exact pl, ?_⟩
      dsimp only [exprWork]; rw [hv]; dsimp only [Sum.elim]
      exact Nat.le_trans (Nat.add_le_add hwe hwl') hwl
  | inr y =>
      rw [hv] at se hve pe
      have hsar : AbsVal.Sat B w u ar y := by cases tg <;> simp [AbsVal.Sat] at se <;> exact se
      obtain ⟨fr, sr, pr, hwr'⟩ :=
        hr (.cons y ρ) ⟨hve, hF⟩ ⟨hsar, hρ⟩ (hRr ρ y hF hρ hR hv hsar pe)
      refine ⟨⟨fe, by rw [hv]; exact fr⟩, by dsimp only [Expr.eval]; rw [hv]; exact sr,
        by dsimp only [Expr.eval]; rw [hv]; exact pr, ?_⟩
      dsimp only [exprWork]; rw [hv]; dsimp only [Sum.elim]
      exact Nat.le_trans (Nat.add_le_add hwe hwr') hwr

theorem autoExprRel_caseSum_join {Γ : List (Ty S)} {t u v : Ty S} {ε : AbsEnv B Γ}
    {R : Env Γ → Prop} {e : Expr O Γ (.sum t u)} {l : Expr O (t :: Γ) v} {r : Expr O (u :: Γ) v}
    {tg : SumTag} {al : AbsVal B t} {ar : AbsVal B u} {Pe : Env Γ → (t.denote ⊕ u.denote) → Prop}
    {Ul Ur U : AbsVal B v} {Pl : Env (t :: Γ) → v.denote → Prop}
    {Pr : Env (u :: Γ) → v.denote → Prop} {we wl wr wOut : Nat}
    (he : AutoExprOKRel w enc B opW ε R e (tg, al, ar) Pe we)
    (hl : AutoExprOKRel w enc B opW (.cons al ε) (fun ρ' => R (envTl ρ')) l Ul Pl wl)
    (hr : AutoExprOKRel w enc B opW (.cons ar ε) (fun ρ' => R (envTl ρ')) r Ur Pr wr)
    (hEq : AbsVal.join B v Ul Ur = U)
    (hwl : we + wl ≤ wOut) (hwr : we + wr ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.caseSum e l r) U PostTrue wOut :=
  autoExprRel_caseSum_check he (fun _ _ _ _ hR _ _ _ => hR) (fun _ _ _ _ hR _ _ _ => hR)
    (hl.weaken (AbsEnv.le_refl B _) (fun _ _ _ h => h) (hEq ▸ AbsVal.le_join_left B v Ul Ur)
      (fun _ _ _ _ _ _ _ => trivial) (Nat.le_refl _))
    (hr.weaken (AbsEnv.le_refl B _) (fun _ _ _ h => h) (hEq ▸ AbsVal.le_join_right B v Ul Ur)
      (fun _ _ _ _ _ _ _ => trivial) (Nat.le_refl _))
    hwl hwr

theorem autoExprRel_letE {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {x : Expr O Γ t} {body : Expr O (t :: Γ) u} {ax : AbsVal B t} {ab : AbsVal B u}
    {Px : Env Γ → t.denote → Prop} {Rb : Env (t :: Γ) → Prop} {P : Env Γ → u.denote → Prop}
    {wx wb wOut : Nat}
    (hx : AutoExprOKRel w enc B opW ε R x ax Px wx)
    (hRb : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      AbsVal.Sat B w t ax (x.eval ρ) → Px ρ (x.eval ρ) → Rb (.cons (x.eval ρ) ρ))
    (hb : AutoExprOKRel w enc B opW (.cons ax ε) Rb body ab (fun ρ' y => P (envTl ρ') y) wb)
    (hw : wx + wb ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.letE x body) ab P wOut := fun ρ hF hρ hR => by
  obtain ⟨fx, sx, px, hwx⟩ := hx ρ hF hρ hR
  have hvx := exprFitsW_val w enc x ρ hF fx
  obtain ⟨fb, sb, pb, hwb⟩ :=
    hb (.cons (x.eval ρ) ρ) ⟨hvx, hF⟩ ⟨sx, hρ⟩ (hRb ρ hF hρ hR sx px)
  exact ⟨⟨fx, fb⟩, sb, pb, Nat.le_trans (Nat.add_le_add hwx hwb) hw⟩

theorem autoExprRel_op_hook (H : OpAbsHooks O B) (hH : H.Sound w opW) (o : O.Op)
    {Γ : List (Ty S)} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {e : Expr O Γ (O.dom o)} {a : AbsVal B (O.dom o)} {Pe : Env Γ → (O.dom o).denote → Prop}
    {we wOut : Nat}
    (he : AutoExprOKRel w enc B opW ε R e a Pe we)
    (out : AbsVal B (O.cod o)) (io ow : Nat)
    (hcond : H.opCond o a)
    (hout : H.opVal o a = out) (hio : H.opIo o a = io) (hwork : H.opWork o a = ow)
    (hcap : AbsVal.Caps B w (O.cod o) out)
    (hfit : Fits w (opFitsK * w * (io + 1)))
    (hw : we + ow ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.op o e) out PostTrue wOut := fun ρ hF hρ hR => by
  obtain ⟨fe, se, _, hwe⟩ := he ρ hF hρ hR
  have hve := exprFitsW_val w enc e ρ hF fe
  obtain ⟨hsat, hio', hwo⟩ := hH o a (e.eval ρ) hve se hcond
  rw [hout] at hsat; rw [hio] at hio'; rw [hwork] at hwo
  have hfit' : Fits w (opFitsK * w * (O.ioW o (e.eval ρ) + 1)) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (opFitsK * w) (Nat.add_le_add_right hio' 1)) hfit
  exact ⟨⟨fe, valFitsW_of_sat B w (O.cod o) out _ hcap hsat, hfit'⟩,
    hsat, trivial, Nat.le_trans (Nat.add_le_add hwe hwo) hw⟩

theorem autoExprRel_op_relHook (H : RelOpHooks O B) (hH : H.Sound w opW) (o : O.Op)
    {Γ : List (Ty S)} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {e : Expr O Γ (O.dom o)} {a : AbsVal B (O.dom o)} {Pe : Env Γ → (O.dom o).denote → Prop}
    {we wOut : Nat}
    (he : AutoExprOKRel w enc B opW ε R e a Pe we)
    (out : AbsVal B (O.cod o)) (io ow : Nat)
    (hcond : H.opCond o a)
    (hpre : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      AbsVal.Sat B w (O.dom o) a (e.eval ρ) → Pe ρ (e.eval ρ) → H.opRelPre o (e.eval ρ))
    (hout : H.opVal o a = out) (hio : H.opIo o a = io) (hwork : H.opWork o a = ow)
    (hcap : AbsVal.Caps B w (O.cod o) out)
    (hfit : Fits w (opFitsK * w * (io + 1)))
    (hw : we + ow ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.op o e) out (fun ρ y => H.opRelPost o (e.eval ρ) y) wOut :=
  fun ρ hF hρ hR => by
    obtain ⟨fe, se, pe, hwe⟩ := he ρ hF hρ hR
    have hve := exprFitsW_val w enc e ρ hF fe
    obtain ⟨hsat, hpost, hio', hwo⟩ := hH o a (e.eval ρ) hve se hcond (hpre ρ hF hρ hR se pe)
    rw [hout] at hsat; rw [hio] at hio'; rw [hwork] at hwo
    have hfit' : Fits w (opFitsK * w * (O.ioW o (e.eval ρ) + 1)) :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (opFitsK * w) (Nat.add_le_add_right hio' 1)) hfit
    exact ⟨⟨fe, valFitsW_of_sat B w (O.cod o) out _ hcap hsat, hfit'⟩,
      hsat, hpost, Nat.le_trans (Nat.add_le_add hwe hwo) hw⟩

theorem autoExprRel_nil {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop} :
    AutoExprOKRel w enc B opW ε R (.nil : Expr O Γ (.list t)) (0, AbsVal.bot B t) PostTrue 0 :=
  fun _ _ _ _ => ⟨trivial, ⟨Nat.le_refl 0, fun _ h => nomatch h⟩, trivial, Nat.le_refl 0⟩

theorem autoExprRel_cons_le {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {x : Expr O Γ t} {l : Expr O Γ (.list t)} {ax al : AbsVal B t}
    {Px : Env Γ → t.denote → Prop} {Pl : Env Γ → List t.denote → Prop} {L wx wl wOut : Nat}
    (hx : AutoExprOKRel w enc B opW ε R x ax Px wx)
    (hl : AutoExprOKRel w enc B opW ε R l (L, al) Pl wl)
    (hle : AbsVal.Le B t ax al) (hL : Fits w (L + 1)) (hw : wx + wl ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.cons x l) (L + 1, al) PostTrue wOut := fun ρ hF hρ hR => by
  obtain ⟨fx, sx, _, hwx⟩ := hx ρ hF hρ hR
  obtain ⟨fl, sl, _, hwl⟩ := hl ρ hF hρ hR
  refine ⟨⟨fx, fl, Nat.lt_of_le_of_lt (Nat.add_le_add_right sl.1 1) hL⟩,
    ⟨Nat.add_le_add_right sl.1 1, fun y hy => ?_⟩, trivial, Nat.le_trans (Nat.add_le_add hwx hwl) hw⟩
  rcases List.mem_cons.1 hy with rfl | hmem
  · exact AbsVal.sat_mono B w t ax al _ hle sx
  · exact sl.2 y hmem

theorem autoExprRel_len {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {l : Expr O Γ (.list t)} {L wl : Nat} {al : AbsVal B t} {Pl : Env Γ → List t.denote → Prop}
    (hl : AutoExprOKRel w enc B opW ε R l (L, al) Pl wl) :
    AutoExprOKRel w enc B opW ε R (.len l) ⟨L, false⟩ PostTrue wl := fun ρ hF hρ hR => by
  obtain ⟨fl, sl, _, hwl⟩ := hl ρ hF hρ hR
  exact ⟨fl, sl.1, trivial, hwl⟩

theorem autoExprRel_take {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {n : Expr O Γ .nat} {l : Expr O Γ (.list t)} {an : NatAbs} {L wn wl wOut : Nat}
    {al : AbsVal B t} {Pn : Env Γ → Nat → Prop} {Pl : Env Γ → List t.denote → Prop}
    (hn : AutoExprOKRel w enc B opW ε R n an Pn wn)
    (hl : AutoExprOKRel w enc B opW ε R l (L, al) Pl wl)
    (hw : wn + wl ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.take n l) (min an.cap L, al) PostTrue wOut :=
  fun ρ hF hρ hR => by
    obtain ⟨fn, sn, _, hwn⟩ := hn ρ hF hρ hR
    obtain ⟨fl, sl, _, hwl⟩ := hl ρ hF hρ hR
    refine ⟨⟨fn, fl⟩, ⟨?_, fun y hy => sl.2 y (List.mem_of_mem_take hy)⟩, trivial,
      Nat.le_trans (Nat.add_le_add hwn hwl) hw⟩
    dsimp only [Expr.eval]; rw [List.length_take]; exact min_le_min sn sl.1

theorem autoExprRel_appendL_le {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {K : Nat} {a b : Expr O Γ (.list t)} {La Lb wa wb wOut : Nat} {aa ab U : AbsVal B t}
    {Pa Pb : Env Γ → List t.denote → Prop}
    (hK : Fits w K)
    (ha : AutoExprOKRel w enc B opW ε R a (La, aa) Pa wa)
    (hb : AutoExprOKRel w enc B opW ε R b (Lb, ab) Pb wb)
    (hla : AbsVal.Le B t aa U) (hlb : AbsVal.Le B t ab U) (hw : wa + wb ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.appendL K a b) (min K (La + Lb), U) PostTrue wOut :=
  fun ρ hF hρ hR => by
    obtain ⟨fa, sa, _, hwa⟩ := ha ρ hF hρ hR
    obtain ⟨fb, sb, _, hwb⟩ := hb ρ hF hρ hR
    refine ⟨⟨hK, fa, fb⟩, ⟨?_, fun x hx => ?_⟩, trivial, Nat.le_trans (Nat.add_le_add hwa hwb) hw⟩
    · dsimp only [Expr.eval]; rw [List.length_take, List.length_append]
      exact min_le_min (Nat.le_refl K) (Nat.add_le_add sa.1 sb.1)
    · dsimp only [Expr.eval] at hx
      rcases List.mem_append.1 (List.mem_of_mem_take hx) with hxa | hxb
      · exact AbsVal.sat_mono B w t aa U x hla (sa.2 x hxa)
      · exact AbsVal.sat_mono B w t ab U x hlb (sb.2 x hxb)

theorem autoExprRel_findB {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {K : Nat} {l : Expr O Γ (.list t)} {p : Expr O (t :: Γ) .bool}
    {L wl wp wOut : Nat} {ae : AbsVal B t} {bp : BoolAbs}
    {Pl : Env Γ → List t.denote → Prop} {Pp : Env (t :: Γ) → Bool → Prop}
    (hK : Fits w K)
    (hl : AutoExprOKRel w enc B opW ε R l (L, ae) Pl wl)
    (hp : AutoExprOKRel w enc B opW (.cons ae ε) (fun ρ' => R (envTl ρ')) p bp Pp wp)
    (hw : wl + min K L * wp ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.findB K l p) (.any, ae) PostTrue wOut := fun ρ hF hρ hR => by
  obtain ⟨fl, sl, _, hwl⟩ := hl ρ hF hρ hR
  have hvl := exprFitsW_val w enc l ρ hF fl
  refine ⟨⟨hK, fl, fun x hx => (hp (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩
      ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩ hR).1⟩, ?_, trivial, ?_⟩
  · dsimp only [Expr.eval]
    cases hf : ((l.eval ρ).take K).find? (fun x => p.eval (.cons x ρ)) with
    | none => trivial
    | some v => exact sl.2 v (List.mem_of_mem_take (List.mem_of_find?_eq_some hf))
  · dsimp only [exprWork]
    have hloop := loopX_le_min_mul K wp (l.eval ρ) fun x hx =>
      (hp (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩
        ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩ hR).2.2.2
    have hmin : min K (l.eval ρ).length ≤ min K L := min_le_min (Nat.le_refl K) sl.1
    exact Nat.le_trans (Nat.add_le_add hwl (hloop.trans (Nat.mul_le_mul_right wp hmin))) hw

theorem autoExprRel_anyB {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {K : Nat} {l : Expr O Γ (.list t)} {p : Expr O (t :: Γ) .bool}
    {L wl wp wOut : Nat} {ae : AbsVal B t} {bp : BoolAbs}
    {Pl : Env Γ → List t.denote → Prop} {Pp : Env (t :: Γ) → Bool → Prop}
    (hK : Fits w K)
    (hl : AutoExprOKRel w enc B opW ε R l (L, ae) Pl wl)
    (hp : AutoExprOKRel w enc B opW (.cons ae ε) (fun ρ' => R (envTl ρ')) p bp Pp wp)
    (hw : wl + min K L * wp ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.anyB K l p) .top PostTrue wOut := fun ρ hF hρ hR => by
  obtain ⟨fl, sl, _, hwl⟩ := hl ρ hF hρ hR
  have hvl := exprFitsW_val w enc l ρ hF fl
  refine ⟨⟨hK, fl, fun x hx => (hp (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩
      ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩ hR).1⟩, trivial, trivial, ?_⟩
  dsimp only [exprWork]
  have hloop := loopX_le_min_mul K wp (l.eval ρ) fun x hx =>
    (hp (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩
      ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩ hR).2.2.2
  have hmin : min K (l.eval ρ).length ≤ min K L := min_le_min (Nat.le_refl K) sl.1
  exact Nat.le_trans (Nat.add_le_add hwl (hloop.trans (Nat.mul_le_mul_right wp hmin))) hw

theorem autoExprRel_mapB {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {K : Nat} {l : Expr O Γ (.list t)} {f : Expr O (t :: Γ) u}
    {L wl wf wOut : Nat} {ae : AbsVal B t} {au : AbsVal B u}
    {Pl : Env Γ → List t.denote → Prop} {Pf : Env (t :: Γ) → u.denote → Prop}
    (hK : Fits w K)
    (hl : AutoExprOKRel w enc B opW ε R l (L, ae) Pl wl)
    (hf : AutoExprOKRel w enc B opW (.cons ae ε) (fun ρ' => R (envTl ρ')) f au Pf wf)
    (hw : wl + min K L * wf ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.mapB K l f) (min K L, au) PostTrue wOut := fun ρ hF hρ hR => by
  obtain ⟨fl, sl, _, hwl⟩ := hl ρ hF hρ hR
  have hvl := exprFitsW_val w enc l ρ hF fl
  refine ⟨⟨hK, fl, fun x hx => (hf (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩
      ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩ hR).1⟩, ⟨?_, fun y hy => ?_⟩, trivial, ?_⟩
  · dsimp only [Expr.eval]; rw [List.length_map, List.length_take]
    exact min_le_min (Nat.le_refl K) sl.1
  · dsimp only [Expr.eval] at hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact (hf (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩
      ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩ hR).2.1
  · dsimp only [exprWork]
    have hloop := loopX_le_min_mul K wf (l.eval ρ) fun x hx =>
      (hf (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩
        ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩ hR).2.2.2
    have hmin : min K (l.eval ρ).length ≤ min K L := min_le_min (Nat.le_refl K) sl.1
    exact Nat.le_trans (Nat.add_le_add hwl (hloop.trans (Nat.mul_le_mul_right wf hmin))) hw

/-- Relational `Expr.foldrB` rule with constant abstract invariant `U` and relational loop invariant
`RInv : Env Γ → u.denote → Prop`! -/
theorem autoExprRel_foldrB_inv {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {K : Nat} {l : Expr O Γ (.list t)} {z : Expr O Γ u} {f : Expr O (t :: u :: Γ) u}
    {L wl wz wf wOut : Nat} {ae : AbsVal B t} {az U : AbsVal B u}
    {Pl : Env Γ → List t.denote → Prop} {Pz : Env Γ → u.denote → Prop}
    {RInv : Env Γ → u.denote → Prop}
    (hK : Fits w K)
    (hl : AutoExprOKRel w enc B opW ε R l (L, ae) Pl wl)
    (hz : AutoExprOKRel w enc B opW ε R z az Pz wz)
    (hzLe : AbsVal.Le B u az U)
    (hzInv : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      AbsVal.Sat B w u az (z.eval ρ) → Pz ρ (z.eval ρ) → RInv ρ (z.eval ρ))
    (hf : AutoExprOKRel w enc B opW (.cons ae (.cons U ε))
      (fun ρ' => R (envTl (envTl ρ')) ∧ RInv (envTl (envTl ρ')) (ρ'.get (.succ .zero)))
      f U (fun ρ' y => RInv (envTl (envTl ρ')) y) wf)
    (hw : wl + wz + min K L * wf ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.foldrB K l z f) U RInv wOut := fun ρ hF hρ hR => by
  obtain ⟨fl, sl, _, hwl⟩ := hl ρ hF hρ hR
  obtain ⟨fz, sz, pz, hwz⟩ := hz ρ hF hρ hR
  have hvl := exprFitsW_val w enc l ρ hF fl
  have hvz := exprFitsW_val w enc z ρ hF fz
  have hInv0 : RInv ρ (z.eval ρ) := hzInv ρ hF hρ hR sz pz
  have hStep : ∀ (ys : List t.denote),
      (∀ x ∈ ys, ValFitsW w enc t x ∧ AbsVal.Sat B w t ae x) →
      (ValFitsW w enc u (ys.foldr (fun y acc => f.eval (.cons y (.cons acc ρ))) (z.eval ρ)) ∧
       AbsVal.Sat B w u U (ys.foldr (fun y acc => f.eval (.cons y (.cons acc ρ))) (z.eval ρ)) ∧
       RInv ρ (ys.foldr (fun y acc => f.eval (.cons y (.cons acc ρ))) (z.eval ρ)) ∧
       foldrX (fun y acc => f.eval (.cons y (.cons acc ρ)))
         (fun y acc => exprWork opW f (.cons y (.cons acc ρ))) ys (z.eval ρ) ≤ ys.length * wf) := by
    intro ys hys
    induction ys with
    | nil => exact ⟨hvz, AbsVal.sat_mono B w u az U _ hzLe sz, hInv0, Nat.zero_le _⟩
    | cons x xs ih =>
        obtain ⟨hvacc, hsacc, hracc, hwx⟩ := ih fun y hy => hys y (List.mem_cons_of_mem x hy)
        obtain ⟨hvx, hsx⟩ := hys x List.mem_cons_self
        let acc := xs.foldr (fun y a => f.eval (.cons y (.cons a ρ))) (z.eval ρ)
        obtain ⟨ff, sf, pf, hwf⟩ :=
          hf (.cons x (.cons acc ρ)) ⟨hvx, hvacc, hF⟩ ⟨hsx, hsacc, hρ⟩ ⟨hR, hracc⟩
        refine ⟨exprFitsW_val w enc f (.cons x (.cons acc ρ)) ⟨hvx, hvacc, hF⟩ ff, sf, pf, ?_⟩
        dsimp only [acc] at hwf
        simp only [foldrX, List.length_cons, Nat.succ_mul]
        omega
  have hTakeAll : ∀ x ∈ (l.eval ρ).take K, ValFitsW w enc t x ∧ AbsVal.Sat B w t ae x :=
    fun x hx => ⟨hvl.2 x (List.mem_of_mem_take hx), sl.2 x (List.mem_of_mem_take hx)⟩
  have hFull := hStep ((l.eval ρ).take K) hTakeAll
  refine ⟨⟨hK, fl, fz, fun j x hx => ?_⟩, hFull.2.1, hFull.2.2.1, ?_⟩
  · have hmem : x ∈ (l.eval ρ).take K := List.mem_of_getElem? hx
    have hdrop : ∀ y ∈ ((l.eval ρ).take K).drop (j + 1),
        ValFitsW w enc t y ∧ AbsVal.Sat B w t ae y :=
      fun y hy => hTakeAll y (List.mem_of_mem_drop hy)
    obtain ⟨hvacc, hsacc, hracc, _⟩ := hStep (((l.eval ρ).take K).drop (j + 1)) hdrop
    obtain ⟨hvx, hsx⟩ := hTakeAll x hmem
    let acc := (((l.eval ρ).take K).drop (j + 1)).foldr
      (fun y a => f.eval (.cons y (.cons a ρ))) (z.eval ρ)
    exact (hf (.cons x (.cons acc ρ)) ⟨hvx, hvacc, hF⟩ ⟨hsx, hsacc, hρ⟩ ⟨hR, hracc⟩).1
  · dsimp only [exprWork]
    have hlen : ((l.eval ρ).take K).length ≤ min K L := by
      rw [List.length_take]; exact min_le_min (Nat.le_refl K) sl.1
    have hfx := hFull.2.2.2.trans (Nat.mul_le_mul_right wf hlen)
    omega

theorem autoExprRel_tconst {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {a : Expr O Γ t} {aa : AbsVal B t} {Pa : Env Γ → t.denote → Prop} {wa : Nat}
    (ha : AutoExprOKRel w enc B opW ε R a aa Pa wa) :
    AutoExprOKRel w enc B opW ε R (.tconst a) aa PostTrue wa := fun ρ hF hρ hR => by
  obtain ⟨fa, sa, _, hwa⟩ := ha ρ hF hρ hR
  exact ⟨fa, fun _ _ => sa, trivial, hwa⟩

theorem autoExprRel_tget {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {m : Expr O Γ (.tbl t)} {i : Expr O Γ .nat} {am : AbsVal B t} {ai : NatAbs}
    {Pm : Env Γ → (Nat → t.denote) → Prop} {Pi : Env Γ → Nat → Prop} {wm wi wOut : Nat}
    (hm : AutoExprOKRel w enc B opW ε R m am Pm wm)
    (hi : AutoExprOKRel w enc B opW ε R i ai Pi wi)
    (hw : wm + wi ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.tget m i) am PostTrue wOut := fun ρ hF hρ hR => by
  obtain ⟨fm, sm, _, hwm⟩ := hm ρ hF hρ hR
  obtain ⟨fi, _, _, hwi⟩ := hi ρ hF hρ hR
  have hvi := exprFitsW_val w enc i ρ hF fi
  exact ⟨⟨fm, fi⟩, sm (i.eval ρ) hvi, trivial, Nat.le_trans (Nat.add_le_add hwm hwi) hw⟩

theorem autoExprRel_tset_le {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {m : Expr O Γ (.tbl t)} {i : Expr O Γ .nat} {v : Expr O Γ t}
    {am av : AbsVal B t} {ai : NatAbs}
    {Pm : Env Γ → (Nat → t.denote) → Prop} {Pi : Env Γ → Nat → Prop} {Pv : Env Γ → t.denote → Prop}
    {wm wi wv wOut : Nat}
    (hm : AutoExprOKRel w enc B opW ε R m am Pm wm)
    (hi : AutoExprOKRel w enc B opW ε R i ai Pi wi)
    (hv : AutoExprOKRel w enc B opW ε R v av Pv wv)
    (hle : AbsVal.Le B t av am) (hw : wm + wi + wv ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.tset m i v) am PostTrue wOut := fun ρ hF hρ hR => by
  obtain ⟨fm, sm, _, hwm⟩ := hm ρ hF hρ hR
  obtain ⟨fi, _, _, hwi⟩ := hi ρ hF hρ hR
  obtain ⟨fv, sv, _, hwv⟩ := hv ρ hF hρ hR
  refine ⟨⟨fm, fi, fv⟩, fun j hj => ?_, trivial,
    Nat.le_trans (Nat.add_le_add (Nat.add_le_add hwm hwi) hwv) hw⟩
  dsimp only [Expr.eval]; split
  · exact AbsVal.sat_mono B w t av am _ hle sv
  · exact sm j hj

theorem autoExprRel_renameM {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {ε : AbsEnv B Γ} {ε' : AbsEnv B Δ}
    {R : Env Γ → Prop} {R' : Env Δ → Prop} {e : Expr O Γ t}
    {U : AbsVal B t} {P : Env Γ → t.denote → Prop} {P' : Env Δ → t.denote → Prop} {we : Nat}
    (hξ : ∀ ⦃u⦄ (v : Var Γ u), AbsVal.Le B u (AbsEnv.get B ε' (ξ v)) (AbsEnv.get B ε v))
    (hR : ∀ ρ', EnvFitsW w enc ρ' → AbsEnv.Sat B w ε' ρ' → R' ρ' → R (pullEnv ρ' ξ))
    (hP : ∀ ρ' y, EnvFitsW w enc ρ' → AbsEnv.Sat B w ε' ρ' → R' ρ' →
      AbsVal.Sat B w t U y → P (pullEnv ρ' ξ) y → P' ρ' y)
    (he : AutoExprOKRel w enc B opW ε R e U P we) :
    AutoExprOKRel w enc B opW ε' R' (e.renameM ξ) U P' we := fun ρ' hF' hρ' hR' => by
  obtain ⟨fe, se, pe, hwe⟩ :=
    he (pullEnv ρ' ξ) (pullEnv_fitsW ρ' hF' ξ) (pullEnv_sat ρ' hρ' ε ξ hξ) (hR ρ' hF' hρ' hR')
  have hmatch : ∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = (pullEnv ρ' ξ).get v :=
    fun _ v => (pullEnv_get ρ' ξ v).symm
  have hev : (e.renameM ξ).eval ρ' = e.eval (pullEnv ρ' ξ) := Expr.renameM_eval e hmatch
  refine ⟨(exprFitsW_renameM w enc e ξ (pullEnv ρ' ξ) ρ' hmatch).2 fe,
    by rw [hev]; exact se, by rw [hev]; exact hP ρ' _ hF' hρ' hR' se pe, ?_⟩
  rw [exprWork_renameM opW e ξ (pullEnv ρ' ξ) ρ' hmatch]; exact hwe

end ExprRelRules

/-! ## §6. Complete 13-`Comp` Work-Normalized, Path-Refining, Relational Rules (`autoOKRelAcc_*`) -/

section CompRelRules

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {B : BaseAbs S enc}
  {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD O I}

theorem autoOKRelAcc_ret {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {e : Expr O Γ t} {Ue U : AbsVal B t} {Pe P : Env Γ → t.denote → Prop} {we used cap : Nat}
    (he : AutoExprOKRel w enc B W.f ε R e Ue Pe we)
    (hle : AbsVal.Le B t Ue U)
    (hP : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      AbsVal.Sat B w t Ue (e.eval ρ) → Pe ρ (e.eval ρ) → P ρ (e.eval ρ))
    (hw : used + we ≤ cap) :
    AutoOKRelAcc w enc B A Q W ε R (.ret e) U P used cap := fun ρ hF hρ hR => by
  obtain ⟨fe, se, pe, hwe⟩ := he ρ hF hρ hR
  refine ⟨fe, fun y hy => ?_, trivial, Nat.le_trans (Nat.add_le_add_left hwe used) hw⟩
  dsimp only [wireEval] at hy; cases mem_gsupp_pure hy
  exact ⟨AbsVal.sat_mono B w t Ue U _ hle se, hP ρ hF hρ hR se pe⟩

theorem autoOKRelAcc_ret_pair_check {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ}
    {R : Env Γ → Prop} {e₁ : Expr O Γ t} {e₂ : Expr O Γ u}
    {V₁ : AbsVal B t} {V₂ : AbsVal B u}
    {P₁ : Env Γ → t.denote → Prop} {P₂ : Env Γ → u.denote → Prop}
    {P : Env Γ → (t.denote × u.denote) → Prop} {w₁ w₂ wPair used cap : Nat}
    (h₁ : AutoExprOKRel w enc B W.f ε R e₁ V₁ P₁ w₁)
    (h₂ : AutoExprOKRel w enc B W.f ε R e₂ V₂ P₂ w₂)
    (hP : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      AbsVal.Sat B w t V₁ (e₁.eval ρ) → P₁ ρ (e₁.eval ρ) →
      AbsVal.Sat B w u V₂ (e₂.eval ρ) → P₂ ρ (e₂.eval ρ) →
      P ρ (e₁.eval ρ, e₂.eval ρ))
    (hPair : w₁ + w₂ ≤ wPair) (hw : used + wPair ≤ cap) :
    AutoOKRelAcc w enc B A Q W ε R (.ret (.pair e₁ e₂)) (V₁, V₂) P used cap :=
  autoOKRelAcc_ret (autoExprRel_pair_rel h₁ h₂ hP hPair)
    (AbsVal.le_refl B (.prod t u) (V₁, V₂)) (fun _ _ _ _ _ hp => hp) hw

theorem autoOKRelAcc_query_acc (G : IfAbsHooks I B) (hQ : G.QuerySound w A Q W.q) (g : I.Tag)
    {Γ : List (Ty S)} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {e : Expr O Γ (I.dom g)} {a : AbsVal B (I.dom g)} {Pe : Env Γ → (I.dom g).denote → Prop}
    {U : AbsVal B (I.cod g)} {P : Env Γ → (I.cod g).denote → Prop} {we used cap : Nat}
    (he : AutoExprOKRel w enc B W.f ε R e a Pe we)
    (out : AbsVal B (I.cod g)) (qw : Nat)
    (hdom : G.qDomCond g a)
    (hout : G.ansVal g a = out) (hwork : G.qWork g a = qw)
    (hcap : AbsVal.Caps B w (I.cod g) out)
    (hle : AbsVal.Le B (I.cod g) out U)
    (hP : ∀ ρ y, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      A g (e.eval ρ) y → AbsVal.Sat B w (I.cod g) out y → P ρ y)
    (hw : used + (we + qw) ≤ cap) :
    AutoOKRelAcc w enc B A Q W ε R (.query g e) U P used cap := fun ρ hF hρ hR => by
  obtain ⟨fe, se, _, hwe⟩ := he ρ hF hρ hR
  have hve := exprFitsW_val w enc e ρ hF fe
  obtain ⟨hqd, hwq, hans⟩ := hQ g a (e.eval ρ) hve se hdom
  rw [hout] at hans; rw [hwork] at hwq
  refine ⟨⟨fe, fun y hy => valFitsW_of_sat B w _ out y hcap (hans y hy)⟩, fun y hy => ?_,
    hqd, Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hwe hwq) used) hw⟩
  have hyA : A g (e.eval ρ) y := gsupp_query_inr_subset A g _ hy
  have hsy := hans y hyA
  exact ⟨AbsVal.sat_mono B w _ out U y hle hsy, hP ρ y hF hρ hR hyA hsy⟩

theorem autoOKRelAcc_sample_acc (G : IfAbsHooks I B) (hS : G.SmpSound w W.s) (s : I.smp.Samp)
    {Γ : List (Ty S)} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {e : Expr O Γ (I.smp.sDom s)} {a : AbsVal B (I.smp.sDom s)}
    {Pe : Env Γ → (I.smp.sDom s).denote → Prop}
    {U : AbsVal B (I.smp.sTy s)} {P : Env Γ → (I.smp.sTy s).denote → Prop} {we used cap : Nat}
    (he : AutoExprOKRel w enc B W.f ε R e a Pe we)
    (out : AbsVal B (I.smp.sTy s)) (sw : Nat)
    (hcond : G.smpCond s a)
    (hout : G.smpVal s a = out) (hwork : G.smpWork s a = sw)
    (hcap : AbsVal.Caps B w (I.smp.sTy s) out)
    (hle : AbsVal.Le B (I.smp.sTy s) out U)
    (hP : ∀ ρ y, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      y ∈ support (I.smp.samp s (e.eval ρ)) → AbsVal.Sat B w (I.smp.sTy s) out y → P ρ y)
    (hw : used + (we + sw) ≤ cap) :
    AutoOKRelAcc w enc B A Q W ε R (.sample s e) U P used cap := fun ρ hF hρ hR => by
  obtain ⟨fe, se, _, hwe⟩ := he ρ hF hρ hR
  have hve := exprFitsW_val w enc e ρ hF fe
  obtain ⟨hsat, hws⟩ := hS s a (e.eval ρ) hve se hcond
  rw [hout] at hsat; rw [hwork] at hws
  refine ⟨⟨fe, fun y hy => valFitsW_of_sat B w _ out y hcap (hsat y hy)⟩, fun y hy => ?_,
    trivial, Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hwe hws) used) hw⟩
  have hyS : y ∈ support (I.smp.samp s (e.eval ρ)) := gsupp_coins_subset A _ hy
  have hsy := hsat y hyS
  exact ⟨AbsVal.sat_mono B w _ out U y hle hsy, hP ρ y hF hρ hR hyS hsy⟩

/-- **General `AutoOKRelAcc.bind` WITHOUT `AbsVal.Caps`!** Uses `compFitsW_val` to obtain
`ValFitsW` on intermediate values automatically, and threads intermediate relational postcondition
`Pc ρ x` into `Rk (.cons x ρ)`! -/
theorem autoOKRelAcc_bind_val {Γ : List (Ty S)} {a t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {c : Comp O I Γ a} {k : Comp O I (a :: Γ) t}
    {Ua : AbsVal B a} {U : AbsVal B t}
    {Pc : Env Γ → a.denote → Prop} {Rk : Env (a :: Γ) → Prop} {P : Env Γ → t.denote → Prop}
    {wc used used' cap : Nat}
    (hc : AutoOKRel w enc B A Q W ε R c Ua Pc wc)
    (hRk : ∀ ρ x, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      x ∈ gsupp I A (wireEval c ρ) → AbsVal.Sat B w a Ua x → Pc ρ x → Rk (.cons x ρ))
    (hused : used + wc ≤ used') (hcap_le : used' ≤ cap)
    (hk : AutoOKRelAcc w enc B A Q W (.cons Ua ε) Rk k U (fun ρ' y => P (envTl ρ') y) used' cap) :
    AutoOKRelAcc w enc B A Q W ε R (.bind c k) U P used cap := fun ρ hF hρ hR => by
  obtain ⟨fc, sc, qc, hwc⟩ := hc ρ hF hρ hR
  have hkv : ∀ x (hx : x ∈ gsupp I A (wireEval c ρ)),
      ValFitsW w enc a x ∧
      compFitsW w enc A k (.cons x ρ) ∧
      (∀ y ∈ gsupp I A (wireEval k (.cons x ρ)), AbsVal.Sat B w t U y ∧ P ρ y) ∧
      compQFit A Q k (.cons x ρ) ∧
      used' + dynX A W k (.cons x ρ) ≤ cap := fun x hx => by
    have hvx := compFitsW_val w enc A c ρ hF fc x hx
    have hsc := sc x hx
    obtain ⟨fk, sk, qk, hwk⟩ := hk (.cons x ρ) ⟨hvx, hF⟩ ⟨hsc.1, hρ⟩
      (hRk ρ x hF hρ hR hx hsc.1 hsc.2)
    exact ⟨hvx, fk, sk, qk, hwk⟩
  refine ⟨⟨fc, fun x hx => ⟨(hkv x hx).1, (hkv x hx).2.1⟩⟩, fun y hy => ?_,
    ⟨qc, fun x hx => (hkv x hx).2.2.2.1⟩, ?_⟩
  · dsimp only [wireEval] at hy
    obtain ⟨x, hx, hyk⟩ := mem_gsupp_bind hy
    exact (hkv x hx).2.2.1 y hyk
  · dsimp only [dynX]
    have hsup : sSup ((fun x => dynX A W k (.cons x ρ)) '' gsupp I A (wireEval c ρ)) ≤ cap - used' := by
      refine csSup_le' ?_
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      have hwk := (hkv x hx).2.2.2.2
      omega
    omega

/-- Fused `.bind (.ret e) k` relational rule: passes `x = e.eval ρ` directly into `Rk`! -/
theorem autoOKRelAcc_bind_ret_acc {Γ : List (Ty S)} {a t : Ty S} {ε : AbsEnv B Γ}
    {R : Env Γ → Prop} {e : Expr O Γ a} {k : Comp O I (a :: Γ) t}
    {Ue : AbsVal B a} {U : AbsVal B t}
    {Pe : Env Γ → a.denote → Prop} {Rk : Env (a :: Γ) → Prop} {P : Env Γ → t.denote → Prop}
    {we used used' cap : Nat}
    (he : AutoExprOKRel w enc B W.f ε R e Ue Pe we)
    (hRk : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      AbsVal.Sat B w a Ue (e.eval ρ) → Pe ρ (e.eval ρ) → Rk (.cons (e.eval ρ) ρ))
    (hused : used + we ≤ used')
    (hk : AutoOKRelAcc w enc B A Q W (.cons Ue ε) Rk k U (fun ρ' y => P (envTl ρ') y) used' cap) :
    AutoOKRelAcc w enc B A Q W ε R (.bind (.ret e) k) U P used cap := fun ρ hF hρ hR => by
  obtain ⟨fe, se, pe, hwe⟩ := he ρ hF hρ hR
  have hve := exprFitsW_val w enc e ρ hF fe
  obtain ⟨fk, sk, qk, hwk⟩ := hk (.cons (e.eval ρ) ρ) ⟨hve, hF⟩ ⟨se, hρ⟩ (hRk ρ hF hρ hR se pe)
  refine ⟨⟨fe, fun x hx => by
      dsimp only [wireEval] at hx; cases mem_gsupp_pure hx; exact ⟨hve, fk⟩⟩,
    fun y hy => by
      dsimp only [wireEval] at hy
      obtain ⟨x, hx, hyk⟩ := mem_gsupp_bind hy
      cases mem_gsupp_pure hx; exact sk y hyk,
    ⟨trivial, fun x hx => by dsimp only [wireEval] at hx; cases mem_gsupp_pure hx; exact qk⟩, ?_⟩
  dsimp only [dynX]
  have hsup : sSup ((fun x => dynX A W k (.cons x ρ)) '' gsupp I A (pure (e.eval ρ))) ≤
      dynX A W k (.cons (e.eval ρ) ρ) := by
    refine csSup_le' ?_
    rintro _ ⟨x, hx, rfl⟩; cases mem_gsupp_pure hx; exact Nat.le_refl _
  exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hwe hsup) used)
    (by rw [← Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_right hused _) hwk)

/-- Fused `.bind (.query g e) k` relational rule: passes `A g (e.eval ρ) x` into `Rk`! -/
theorem autoOKRelAcc_bind_query_acc (G : IfAbsHooks I B) (hQ : G.QuerySound w A Q W.q) (g : I.Tag)
    {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {e : Expr O Γ (I.dom g)} {k : Comp O I (I.cod g :: Γ) t}
    {a : AbsVal B (I.dom g)} {Pe : Env Γ → (I.dom g).denote → Prop}
    {Rk : Env (I.cod g :: Γ) → Prop} {U : AbsVal B t} {P : Env Γ → t.denote → Prop}
    {we used used' cap : Nat}
    (he : AutoExprOKRel w enc B W.f ε R e a Pe we)
    (out : AbsVal B (I.cod g)) (qw : Nat)
    (hdom : G.qDomCond g a)
    (hout : G.ansVal g a = out) (hwork : G.qWork g a = qw)
    (hcap : AbsVal.Caps B w (I.cod g) out)
    (hRk : ∀ ρ x, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      A g (e.eval ρ) x → AbsVal.Sat B w (I.cod g) out x → Rk (.cons x ρ))
    (hused : used + (we + qw) ≤ used') (hcap_le : used' ≤ cap)
    (hk : AutoOKRelAcc w enc B A Q W (.cons out ε) Rk k U (fun ρ' y => P (envTl ρ') y) used' cap) :
    AutoOKRelAcc w enc B A Q W ε R (.bind (.query g e) k) U P used cap :=
  autoOKRelAcc_bind_val
    (autoOKRel_of_acc (autoOKRelAcc_query_acc G hQ g he out qw hdom hout hwork hcap
      (AbsVal.le_refl B _ out) (fun _ _ _ _ _ hyA _ => hyA) (Nat.le_of_eq (Nat.zero_add _))))
    (fun ρ x hF hρ hR _ hsx hAx => hRk ρ x hF hρ hR hAx hsx)
    hused hcap_le hk

/-- Fused `.bind (.sample s e) k` relational rule: passes `x ∈ support (I.smp.samp s (e.eval ρ))`
into `Rk`! -/
theorem autoOKRelAcc_bind_sample_acc (G : IfAbsHooks I B) (hS : G.SmpSound w W.s) (s : I.smp.Samp)
    {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {e : Expr O Γ (I.smp.sDom s)} {k : Comp O I (I.smp.sTy s :: Γ) t}
    {a : AbsVal B (I.smp.sDom s)} {Pe : Env Γ → (I.smp.sDom s).denote → Prop}
    {Rk : Env (I.smp.sTy s :: Γ) → Prop} {U : AbsVal B t} {P : Env Γ → t.denote → Prop}
    {we used used' cap : Nat}
    (he : AutoExprOKRel w enc B W.f ε R e a Pe we)
    (out : AbsVal B (I.smp.sTy s)) (sw : Nat)
    (hcond : G.smpCond s a)
    (hout : G.smpVal s a = out) (hwork : G.smpWork s a = sw)
    (hcap : AbsVal.Caps B w (I.smp.sTy s) out)
    (hRk : ∀ ρ x, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      x ∈ support (I.smp.samp s (e.eval ρ)) → AbsVal.Sat B w (I.smp.sTy s) out x → Rk (.cons x ρ))
    (hused : used + (we + sw) ≤ used') (hcap_le : used' ≤ cap)
    (hk : AutoOKRelAcc w enc B A Q W (.cons out ε) Rk k U (fun ρ' y => P (envTl ρ') y) used' cap) :
    AutoOKRelAcc w enc B A Q W ε R (.bind (.sample s e) k) U P used cap :=
  autoOKRelAcc_bind_val
    (autoOKRel_of_acc (autoOKRelAcc_sample_acc G hS s he out sw hcond hout hwork hcap
      (AbsVal.le_refl B _ out) (fun _ _ _ _ _ hyS _ => hyS) (Nat.le_of_eq (Nat.zero_add _))))
    (fun ρ x hF hρ hR _ hsx hSx => hRk ρ x hF hρ hR hSx hsx)
    hused hcap_le hk

theorem autoOKRelAcc_ite_bot {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {b : Expr O Γ .bool} {c d : Comp O I Γ t} {Pb : Env Γ → Bool → Prop}
    {U : AbsVal B t} {P : Env Γ → t.denote → Prop} {wb used cap : Nat}
    (hb : AutoExprOKRel w enc B W.f ε R b BoolAbs.bot Pb wb) :
    AutoOKRelAcc w enc B A Q W ε R (.ite b c d) U P used cap := fun ρ hF hρ hR =>
  False.elim (hb ρ hF hρ hR).2.1

theorem autoOKRelAcc_ite_tt_acc {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {b : Expr O Γ .bool} {c d : Comp O I Γ t} {Pb : Env Γ → Bool → Prop}
    {Rc : Env Γ → Prop} {U : AbsVal B t} {P : Env Γ → t.denote → Prop} {wb used used' cap : Nat}
    (hb : AutoExprOKRel w enc B W.f ε R b BoolAbs.tt Pb wb)
    (hRc : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ → b.eval ρ = true → Rc ρ)
    (hused : used + wb ≤ used')
    (hc : AutoOKRelAcc w enc B A Q W ε Rc c U P used' cap) :
    AutoOKRelAcc w enc B A Q W ε R (.ite b c d) U P used cap := fun ρ hF hρ hR => by
  obtain ⟨fb, sb, _, hwb⟩ := hb ρ hF hρ hR
  have hbt : b.eval ρ = true := sb
  obtain ⟨fc, sc, qc, hwc⟩ := hc ρ hF hρ (hRc ρ hF hρ hR hbt)
  refine ⟨⟨fb, by rw [hbt]; exact fc⟩,
    fun y hy => by dsimp only [wireEval] at hy; rw [hbt] at hy; exact sc y hy,
    by dsimp only [compQFit]; rw [hbt]; exact qc, ?_⟩
  dsimp only [dynX]; rw [hbt]; simp only [↓reduceIte]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hwb _) used)
    (by rw [← Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_right hused _) hwc)

theorem autoOKRelAcc_ite_ff_acc {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {b : Expr O Γ .bool} {c d : Comp O I Γ t} {Pb : Env Γ → Bool → Prop}
    {Rd : Env Γ → Prop} {U : AbsVal B t} {P : Env Γ → t.denote → Prop} {wb used used' cap : Nat}
    (hb : AutoExprOKRel w enc B W.f ε R b BoolAbs.ff Pb wb)
    (hRd : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ → b.eval ρ = false → Rd ρ)
    (hused : used + wb ≤ used')
    (hd : AutoOKRelAcc w enc B A Q W ε Rd d U P used' cap) :
    AutoOKRelAcc w enc B A Q W ε R (.ite b c d) U P used cap := fun ρ hF hρ hR => by
  obtain ⟨fb, sb, _, hwb⟩ := hb ρ hF hρ hR
  have hbf : b.eval ρ = false := sb
  obtain ⟨fd, sd, qd, hwd⟩ := hd ρ hF hρ (hRd ρ hF hρ hR hbf)
  refine ⟨⟨fb, by rw [hbf]; exact fd⟩,
    fun y hy => by dsimp only [wireEval] at hy; rw [hbf] at hy; exact sd y hy,
    by dsimp only [compQFit]; rw [hbf]; exact qd, ?_⟩
  dsimp only [dynX]; rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hwb _) used)
    (by rw [← Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_right hused _) hwd)

/-- Path-sensitive relational `Comp.ite` rule exposing `b.eval ρ = true` / `b.eval ρ = false` in
the two branch invariants `Rc` and `Rd`! -/
theorem autoOKRelAcc_ite_acc {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {b : Expr O Γ .bool} {c d : Comp O I Γ t} {bt : BoolAbs} {Pb : Env Γ → Bool → Prop}
    {Rc Rd : Env Γ → Prop} {U : AbsVal B t} {P : Env Γ → t.denote → Prop}
    {wb used used' cap : Nat}
    (hb : AutoExprOKRel w enc B W.f ε R b bt Pb wb)
    (hRc : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ → b.eval ρ = true → Rc ρ)
    (hRd : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ → b.eval ρ = false → Rd ρ)
    (hused : used + wb ≤ used')
    (hc : AutoOKRelAcc w enc B A Q W ε Rc c U P used' cap)
    (hd : AutoOKRelAcc w enc B A Q W ε Rd d U P used' cap) :
    AutoOKRelAcc w enc B A Q W ε R (.ite b c d) U P used cap := fun ρ hF hρ hR => by
  obtain ⟨fb, _, _, hwb⟩ := hb ρ hF hρ hR
  cases hbv : b.eval ρ with
  | true =>
      obtain ⟨fc, sc, qc, hwc⟩ := hc ρ hF hρ (hRc ρ hF hρ hR hbv)
      refine ⟨⟨fb, by rw [hbv]; exact fc⟩,
        fun y hy => by dsimp only [wireEval] at hy; rw [hbv] at hy; exact sc y hy,
        by dsimp only [compQFit]; rw [hbv]; exact qc, ?_⟩
      dsimp only [dynX]; rw [hbv]; simp only [↓reduceIte]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hwb _) used)
        (by rw [← Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_right hused _) hwc)
  | false =>
      obtain ⟨fd, sd, qd, hwd⟩ := hd ρ hF hρ (hRd ρ hF hρ hR hbv)
      refine ⟨⟨fb, by rw [hbv]; exact fd⟩,
        fun y hy => by dsimp only [wireEval] at hy; rw [hbv] at hy; exact sd y hy,
        by dsimp only [compQFit]; rw [hbv]; exact qd, ?_⟩
      dsimp only [dynX]; rw [hbv]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hwb _) used)
        (by rw [← Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_right hused _) hwd)

/-- **Path-sensitive `.lt (proj var) (.nat k)` refinement rule for `AutoOKRelAcc`**: tightens
`ε` to `ε.refineNatLt v p k` in the `then` branch AND threads `p.eval (ρ.get v) < k` /
`¬ (p.eval (ρ.get v) < k)` into `Rc` and `Rd`! -/
theorem autoOKRelAcc_ite_lt_nat_extract {Γ : List (Ty S)} {a t : Ty S} {ε : AbsEnv B Γ}
    {R Rc Rd : Env Γ → Prop} {lhs : Expr O Γ .nat} {v : Var Γ a} {p : PathProj a .nat} {k : Nat}
    {al : NatAbs} {Pl : Env Γ → Nat → Prop} {wl : Nat}
    {c d : Comp O I Γ t} {U : AbsVal B t} {P : Env Γ → t.denote → Prop} {used used' cap : Nat}
    (hex : extractPathVar lhs = some ⟨a, v, p⟩)
    (hlhs : AutoExprOKRel w enc B W.f ε R lhs al Pl wl)
    (hk : Fits w k)
    (hRc : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ → p.eval (ρ.get v) < k → Rc ρ)
    (hRd : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ → ¬ p.eval (ρ.get v) < k → Rd ρ)
    (hused : used + wl ≤ used')
    (hc : AutoOKRelAcc w enc B A Q W
      (Computational.Proofs.WordRAM.Compile.AutoAbsInt.RefinedAnalyzer.AbsEnv.refineNatLt B ε v p k)
      Rc c U P used' cap)
    (hd : AutoOKRelAcc w enc B A Q W ε Rd d U P used' cap) :
    AutoOKRelAcc w enc B A Q W ε R (.ite (.lt lhs (.nat k)) c d) U P used cap :=
  fun ρ hF hρ hR => by
    obtain ⟨fl, _, _, hwl⟩ := hlhs ρ hF hρ hR
    have hev : lhs.eval ρ = p.eval (ρ.get v) := extractPathVar_eval lhs hex ρ
    have hfb : exprFitsW w enc (.lt lhs (.nat k)) ρ := And.intro fl hk
    have hwb : exprWork W.f (.lt lhs (.nat k)) ρ ≤ wl := by
      dsimp only [exprWork]; rw [Nat.add_zero]; exact hwl
    cases hbv : decide (p.eval (ρ.get v) < k) with
    | true =>
        have hlt : p.eval (ρ.get v) < k := of_decide_eq_true hbv
        have hρ' := Computational.Proofs.WordRAM.Compile.AutoAbsInt.RefinedAnalyzer.AbsEnv.sat_refineNatLt B w ε v p k ρ hρ hlt
        obtain ⟨fc, sc, qc, hwc⟩ := hc ρ hF hρ' (hRc ρ hF hρ hR hlt)
        have hbe : (Expr.lt lhs (.nat k)).eval ρ = true := by
          dsimp only [Expr.eval]; rw [hev]; exact hbv
        refine ⟨⟨hfb, by rw [hbe]; exact fc⟩,
          fun y hy => by dsimp only [wireEval] at hy; rw [hbe] at hy; exact sc y hy,
          by dsimp only [compQFit]; rw [hbe]; exact qc, ?_⟩
        dsimp only [dynX]; rw [hbe]; simp only [↓reduceIte]
        exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hwb _) used)
          (by rw [← Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_right hused _) hwc)
    | false =>
        have hnlt : ¬ p.eval (ρ.get v) < k := of_decide_eq_false hbv
        obtain ⟨fd, sd, qd, hwd⟩ := hd ρ hF hρ (hRd ρ hF hρ hR hnlt)
        have hbe : (Expr.lt lhs (.nat k)).eval ρ = false := by
          dsimp only [Expr.eval]; rw [hev]; exact hbv
        refine ⟨⟨hfb, by rw [hbe]; exact fd⟩,
          fun y hy => by dsimp only [wireEval] at hy; rw [hbe] at hy; exact sd y hy,
          by dsimp only [compQFit]; rw [hbe]; exact qd, ?_⟩
        dsimp only [dynX]; rw [hbe]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hwb _) used)
          (by rw [← Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_right hused _) hwd)

theorem autoOKRelAcc_caseOpt_bot {Γ : List (Ty S)} {a t : Ty S} {ε : AbsEnv B Γ}
    {R : Env Γ → Prop} {e : Expr O Γ (.opt a)} {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    {ae : AbsVal B a} {Pe : Env Γ → Option a.denote → Prop}
    {U : AbsVal B t} {P : Env Γ → t.denote → Prop} {we used cap : Nat}
    (he : AutoExprOKRel w enc B W.f ε R e (.bot, ae) Pe we) :
    AutoOKRelAcc w enc B A Q W ε R (.caseOpt e n s) U P used cap := fun ρ hF hρ hR => by
  obtain ⟨_, se, _, _⟩ := he ρ hF hρ hR
  cases hx : e.eval ρ <;> rw [hx] at se <;> simp [AbsVal.Sat] at se

theorem autoOKRelAcc_caseOpt_none_acc {Γ : List (Ty S)} {a t : Ty S} {ε : AbsEnv B Γ}
    {R Rn : Env Γ → Prop} {e : Expr O Γ (.opt a)} {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    {ae : AbsVal B a} {Pe : Env Γ → Option a.denote → Prop}
    {U : AbsVal B t} {P : Env Γ → t.denote → Prop} {we used used' cap : Nat}
    (he : AutoExprOKRel w enc B W.f ε R e (.none, ae) Pe we)
    (hRn : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ → e.eval ρ = none → Rn ρ)
    (hused : used + we ≤ used')
    (hn : AutoOKRelAcc w enc B A Q W ε Rn n U P used' cap) :
    AutoOKRelAcc w enc B A Q W ε R (.caseOpt e n s) U P used cap := fun ρ hF hρ hR => by
  obtain ⟨fe, se, _, hwe⟩ := he ρ hF hρ hR
  cases hx : e.eval ρ with
  | some _ => rw [hx] at se; simp [AbsVal.Sat] at se
  | none =>
      obtain ⟨fn, sn, qn, hwn⟩ := hn ρ hF hρ (hRn ρ hF hρ hR hx)
      refine ⟨⟨fe, by rw [hx]; exact fn⟩,
        fun y hy => by dsimp only [wireEval] at hy; rw [hx] at hy; exact sn y hy,
        by dsimp only [compQFit]; rw [hx]; exact qn, ?_⟩
      dsimp only [dynX]; rw [hx]; dsimp only [Option.elim]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hwe _) used)
        (by rw [← Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_right hused _) hwn)

theorem autoOKRelAcc_caseOpt_some_acc {Γ : List (Ty S)} {a t : Ty S} {ε : AbsEnv B Γ}
    {R : Env Γ → Prop} {Rs : Env (a :: Γ) → Prop}
    {e : Expr O Γ (.opt a)} {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    {ae : AbsVal B a} {Pe : Env Γ → Option a.denote → Prop}
    {U : AbsVal B t} {P : Env Γ → t.denote → Prop} {we used used' cap : Nat}
    (he : AutoExprOKRel w enc B W.f ε R e (.some, ae) Pe we)
    (hRs : ∀ ρ x, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      e.eval ρ = some x → AbsVal.Sat B w a ae x → Rs (.cons x ρ))
    (hused : used + we ≤ used')
    (hs : AutoOKRelAcc w enc B A Q W (.cons ae ε) Rs s U (fun ρ' y => P (envTl ρ') y) used' cap) :
    AutoOKRelAcc w enc B A Q W ε R (.caseOpt e n s) U P used cap := fun ρ hF hρ hR => by
  obtain ⟨fe, se, _, hwe⟩ := he ρ hF hρ hR
  have hve := exprFitsW_val w enc e ρ hF fe
  cases hx : e.eval ρ with
  | none => rw [hx] at se; simp [AbsVal.Sat] at se
  | some v =>
      rw [hx] at se hve
      obtain ⟨fs, ss, qs, hws⟩ := hs (.cons v ρ) ⟨hve, hF⟩ ⟨se, hρ⟩ (hRs ρ v hF hρ hR hx se)
      refine ⟨⟨fe, by rw [hx]; exact fs⟩,
        fun y hy => by dsimp only [wireEval] at hy; rw [hx] at hy; exact ss y hy,
        by dsimp only [compQFit]; rw [hx]; exact qs, ?_⟩
      dsimp only [dynX]; rw [hx]; dsimp only [Option.elim]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hwe _) used)
        (by rw [← Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_right hused _) hws)

theorem autoOKRelAcc_caseOpt_acc {Γ : List (Ty S)} {a t : Ty S} {ε : AbsEnv B Γ}
    {R Rn : Env Γ → Prop} {Rs : Env (a :: Γ) → Prop}
    {e : Expr O Γ (.opt a)} {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    {tg : OptTag} {ae : AbsVal B a} {Pe : Env Γ → Option a.denote → Prop}
    {U : AbsVal B t} {P : Env Γ → t.denote → Prop} {we used used' cap : Nat}
    (he : AutoExprOKRel w enc B W.f ε R e (tg, ae) Pe we)
    (hRn : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ → e.eval ρ = none → Rn ρ)
    (hRs : ∀ ρ x, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      e.eval ρ = some x → AbsVal.Sat B w a ae x → Rs (.cons x ρ))
    (hused : used + we ≤ used')
    (hn : AutoOKRelAcc w enc B A Q W ε Rn n U P used' cap)
    (hs : AutoOKRelAcc w enc B A Q W (.cons ae ε) Rs s U (fun ρ' y => P (envTl ρ') y) used' cap) :
    AutoOKRelAcc w enc B A Q W ε R (.caseOpt e n s) U P used cap := fun ρ hF hρ hR => by
  obtain ⟨fe, se, _, hwe⟩ := he ρ hF hρ hR
  have hve := exprFitsW_val w enc e ρ hF fe
  cases hx : e.eval ρ with
  | none =>
      obtain ⟨fn, sn, qn, hwn⟩ := hn ρ hF hρ (hRn ρ hF hρ hR hx)
      refine ⟨⟨fe, by rw [hx]; exact fn⟩,
        fun y hy => by dsimp only [wireEval] at hy; rw [hx] at hy; exact sn y hy,
        by dsimp only [compQFit]; rw [hx]; exact qn, ?_⟩
      dsimp only [dynX]; rw [hx]; dsimp only [Option.elim]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hwe _) used)
        (by rw [← Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_right hused _) hwn)
  | some v =>
      rw [hx] at se hve
      have hsae : AbsVal.Sat B w a ae v := by cases tg <;> simp [AbsVal.Sat] at se <;> exact se
      obtain ⟨fs, ss, qs, hws⟩ := hs (.cons v ρ) ⟨hve, hF⟩ ⟨hsae, hρ⟩ (hRs ρ v hF hρ hR hx hsae)
      refine ⟨⟨fe, by rw [hx]; exact fs⟩,
        fun y hy => by dsimp only [wireEval] at hy; rw [hx] at hy; exact ss y hy,
        by dsimp only [compQFit]; rw [hx]; exact qs, ?_⟩
      dsimp only [dynX]; rw [hx]; dsimp only [Option.elim]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hwe _) used)
        (by rw [← Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_right hused _) hws)

theorem autoOKRelAcc_caseSum_bot {Γ : List (Ty S)} {a b t : Ty S} {ε : AbsEnv B Γ}
    {R : Env Γ → Prop} {e : Expr O Γ (.sum a b)} {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t}
    {al : AbsVal B a} {ar : AbsVal B b} {Pe : Env Γ → (a.denote ⊕ b.denote) → Prop}
    {U : AbsVal B t} {P : Env Γ → t.denote → Prop} {we used cap : Nat}
    (he : AutoExprOKRel w enc B W.f ε R e (.bot, al, ar) Pe we) :
    AutoOKRelAcc w enc B A Q W ε R (.caseSum e l r) U P used cap := fun ρ hF hρ hR => by
  obtain ⟨_, se, _, _⟩ := he ρ hF hρ hR
  cases hx : e.eval ρ <;> rw [hx] at se <;> simp [AbsVal.Sat] at se

theorem autoOKRelAcc_caseSum_inl_acc {Γ : List (Ty S)} {a b t : Ty S} {ε : AbsEnv B Γ}
    {R : Env Γ → Prop} {Rl : Env (a :: Γ) → Prop}
    {e : Expr O Γ (.sum a b)} {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t}
    {al : AbsVal B a} {ar : AbsVal B b} {Pe : Env Γ → (a.denote ⊕ b.denote) → Prop}
    {U : AbsVal B t} {P : Env Γ → t.denote → Prop} {we used used' cap : Nat}
    (he : AutoExprOKRel w enc B W.f ε R e (.inl, al, ar) Pe we)
    (hRl : ∀ ρ x, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      e.eval ρ = .inl x → AbsVal.Sat B w a al x → Rl (.cons x ρ))
    (hused : used + we ≤ used')
    (hl : AutoOKRelAcc w enc B A Q W (.cons al ε) Rl l U (fun ρ' y => P (envTl ρ') y) used' cap) :
    AutoOKRelAcc w enc B A Q W ε R (.caseSum e l r) U P used cap := fun ρ hF hρ hR => by
  obtain ⟨fe, se, _, hwe⟩ := he ρ hF hρ hR
  have hve := exprFitsW_val w enc e ρ hF fe
  cases hx : e.eval ρ with
  | inr _ => rw [hx] at se; simp [AbsVal.Sat] at se
  | inl x =>
      rw [hx] at se hve
      obtain ⟨fl, sl, ql, hwl⟩ := hl (.cons x ρ) ⟨hve, hF⟩ ⟨se, hρ⟩ (hRl ρ x hF hρ hR hx se)
      refine ⟨⟨fe, by rw [hx]; exact fl⟩,
        fun y hy => by dsimp only [wireEval] at hy; rw [hx] at hy; exact sl y hy,
        by dsimp only [compQFit]; rw [hx]; exact ql, ?_⟩
      dsimp only [dynX]; rw [hx]; dsimp only [Sum.elim]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hwe _) used)
        (by rw [← Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_right hused _) hwl)

theorem autoOKRelAcc_caseSum_inr_acc {Γ : List (Ty S)} {a b t : Ty S} {ε : AbsEnv B Γ}
    {R : Env Γ → Prop} {Rr : Env (b :: Γ) → Prop}
    {e : Expr O Γ (.sum a b)} {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t}
    {al : AbsVal B a} {ar : AbsVal B b} {Pe : Env Γ → (a.denote ⊕ b.denote) → Prop}
    {U : AbsVal B t} {P : Env Γ → t.denote → Prop} {we used used' cap : Nat}
    (he : AutoExprOKRel w enc B W.f ε R e (.inr, al, ar) Pe we)
    (hRr : ∀ ρ y, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      e.eval ρ = .inr y → AbsVal.Sat B w b ar y → Rr (.cons y ρ))
    (hused : used + we ≤ used')
    (hr : AutoOKRelAcc w enc B A Q W (.cons ar ε) Rr r U (fun ρ' y => P (envTl ρ') y) used' cap) :
    AutoOKRelAcc w enc B A Q W ε R (.caseSum e l r) U P used cap := fun ρ hF hρ hR => by
  obtain ⟨fe, se, _, hwe⟩ := he ρ hF hρ hR
  have hve := exprFitsW_val w enc e ρ hF fe
  cases hx : e.eval ρ with
  | inl _ => rw [hx] at se; simp [AbsVal.Sat] at se
  | inr y =>
      rw [hx] at se hve
      obtain ⟨fr, sr, qr, hwr⟩ := hr (.cons y ρ) ⟨hve, hF⟩ ⟨se, hρ⟩ (hRr ρ y hF hρ hR hx se)
      refine ⟨⟨fe, by rw [hx]; exact fr⟩,
        fun y hy => by dsimp only [wireEval] at hy; rw [hx] at hy; exact sr y hy,
        by dsimp only [compQFit]; rw [hx]; exact qr, ?_⟩
      dsimp only [dynX]; rw [hx]; dsimp only [Sum.elim]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hwe _) used)
        (by rw [← Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_right hused _) hwr)

theorem autoOKRelAcc_caseSum_acc {Γ : List (Ty S)} {a b t : Ty S} {ε : AbsEnv B Γ}
    {R : Env Γ → Prop} {Rl : Env (a :: Γ) → Prop} {Rr : Env (b :: Γ) → Prop}
    {e : Expr O Γ (.sum a b)} {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t}
    {tg : SumTag} {al : AbsVal B a} {ar : AbsVal B b} {Pe : Env Γ → (a.denote ⊕ b.denote) → Prop}
    {U : AbsVal B t} {P : Env Γ → t.denote → Prop} {we used used' cap : Nat}
    (he : AutoExprOKRel w enc B W.f ε R e (tg, al, ar) Pe we)
    (hRl : ∀ ρ x, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      e.eval ρ = .inl x → AbsVal.Sat B w a al x → Rl (.cons x ρ))
    (hRr : ∀ ρ y, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      e.eval ρ = .inr y → AbsVal.Sat B w b ar y → Rr (.cons y ρ))
    (hused : used + we ≤ used')
    (hl : AutoOKRelAcc w enc B A Q W (.cons al ε) Rl l U (fun ρ' y => P (envTl ρ') y) used' cap)
    (hr : AutoOKRelAcc w enc B A Q W (.cons ar ε) Rr r U (fun ρ' y => P (envTl ρ') y) used' cap) :
    AutoOKRelAcc w enc B A Q W ε R (.caseSum e l r) U P used cap := fun ρ hF hρ hR => by
  obtain ⟨fe, se, _, hwe⟩ := he ρ hF hρ hR
  have hve := exprFitsW_val w enc e ρ hF fe
  cases hx : e.eval ρ with
  | inl x =>
      rw [hx] at se hve
      have hsal : AbsVal.Sat B w a al x := by cases tg <;> simp [AbsVal.Sat] at se <;> exact se
      obtain ⟨fl, sl, ql, hwl⟩ := hl (.cons x ρ) ⟨hve, hF⟩ ⟨hsal, hρ⟩ (hRl ρ x hF hρ hR hx hsal)
      refine ⟨⟨fe, by rw [hx]; exact fl⟩,
        fun y hy => by dsimp only [wireEval] at hy; rw [hx] at hy; exact sl y hy,
        by dsimp only [compQFit]; rw [hx]; exact ql, ?_⟩
      dsimp only [dynX]; rw [hx]; dsimp only [Sum.elim]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hwe _) used)
        (by rw [← Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_right hused _) hwl)
  | inr y =>
      rw [hx] at se hve
      have hsar : AbsVal.Sat B w b ar y := by cases tg <;> simp [AbsVal.Sat] at se <;> exact se
      obtain ⟨fr, sr, qr, hwr⟩ := hr (.cons y ρ) ⟨hve, hF⟩ ⟨hsar, hρ⟩ (hRr ρ y hF hρ hR hx hsar)
      refine ⟨⟨fe, by rw [hx]; exact fr⟩,
        fun y hy => by dsimp only [wireEval] at hy; rw [hx] at hy; exact sr y hy,
        by dsimp only [compQFit]; rw [hx]; exact qr, ?_⟩
      dsimp only [dynX]; rw [hx]; dsimp only [Sum.elim]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hwe _) used)
        (by rw [← Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_right hused _) hwr)

private theorem exprCompile_loopX_le_min_mul {α : Type} (K M : Nat) (xs : List α) {f : α → Nat}
    (hf : ∀ x ∈ xs.take K, f x ≤ M) :
    Computational.Proofs.WordRAM.Compile.ExprCompile.loopX K xs f ≤ min K xs.length * M :=
  loopX_le_min_mul K M xs hf

/-- Step-indexed relational `Comp.iter` rule (via `compFitsW_val` — ZERO `AbsVal.Caps` needed!):
handles both constant invariants (`Inv _ := V, RInv _ := R0`) and growing invariants (`Inv k`,
`RInv k` such as `vrCostSum` / fuel counters)! -/
theorem autoOKRelAcc_iter_idx_acc {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {n : Nat} {e : Expr O Γ t} {body : Comp O I (t :: Γ) t}
    {ae U : AbsVal B t} {Pe : Env Γ → t.denote → Prop} {P : Env Γ → t.denote → Prop}
    (Inv : Nat → AbsVal B t) (RInv : Nat → Env Γ → t.denote → Prop)
    {we wb used cap : Nat}
    (hn : Fits w n)
    (he : AutoExprOKRel w enc B W.f ε R e ae Pe we)
    (hinit : AbsVal.Le B t ae (Inv 0))
    (hRinit : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      AbsVal.Sat B w t ae (e.eval ρ) → Pe ρ (e.eval ρ) → RInv 0 ρ (e.eval ρ))
    (hbody : ∀ k, k < n →
      AutoOKRel w enc B A Q W (.cons (Inv k) ε)
        (fun ρ' => R (envTl ρ') ∧ RInv k (envTl ρ') (ρ'.get .zero))
        body (Inv (k + 1)) (fun ρ' y => RInv (k + 1) (envTl ρ') y) wb)
    (hout : AbsVal.Le B t (Inv n) U)
    (hPout : ∀ ρ y, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      AbsVal.Sat B w t (Inv n) y → RInv n ρ y → P ρ y)
    (hw : used + (we + n * wb) ≤ cap) :
    AutoOKRelAcc w enc B A Q W ε R (.iter n e body) U P used cap := fun ρ hF hρ hR => by
  obtain ⟨fe, se, pe, hwe⟩ := he ρ hF hρ hR
  have hve := exprFitsW_val w enc e ρ hF fe
  have hReach : ∀ (k : Nat), k ≤ n →
      ∀ a ∈ gsupp I A (iterM (fun u => wireEval body (.cons u ρ)) k (e.eval ρ)),
        ValFitsW w enc t a ∧ AbsVal.Sat B w t (Inv k) a ∧ RInv k ρ a := by
    intro k
    induction k with
    | zero =>
        intro _ a ha; cases mem_gsupp_pure ha
        exact ⟨hve, AbsVal.sat_mono B w t ae (Inv 0) _ hinit se, hRinit ρ hF hρ hR se pe⟩
    | succ k ih =>
        intro hk a ha
        rw [Computational.Proofs.WordRAM.Compile.CompFitsVal.iterM_succ_right] at ha
        obtain ⟨a₀, ha₀, ha₁⟩ := mem_gsupp_bind ha
        obtain ⟨hva₀, hsa₀, hra₀⟩ := ih (Nat.le_of_succ_le hk) a₀ ha₀
        obtain ⟨fb, sb, _, _⟩ := hbody k (Nat.lt_of_succ_le hk) (.cons a₀ ρ)
          ⟨hva₀, hF⟩ ⟨hsa₀, hρ⟩ ⟨hR, hra₀⟩
        exact ⟨compFitsW_val w enc A body (.cons a₀ ρ) ⟨hva₀, hF⟩ fb a ha₁, sb a ha₁⟩
  refine ⟨⟨hn, fe, fun k hk a ha =>
      let ⟨hva, hsa, hra⟩ := hReach k (Nat.le_of_lt hk) a ha
      ⟨hva, (hbody k hk (.cons a ρ) ⟨hva, hF⟩ ⟨hsa, hρ⟩ ⟨hR, hra⟩).1⟩⟩,
    fun y hy =>
      let ⟨_, hsy, hry⟩ := hReach n (Nat.le_refl n) y hy
      ⟨AbsVal.sat_mono B w t (Inv n) U y hout hsy, hPout ρ y hF hρ hR hsy hry⟩,
    fun k hk a ha =>
      let ⟨hva, hsa, hra⟩ := hReach k (Nat.le_of_lt hk) a ha
      (hbody k hk (.cons a ρ) ⟨hva, hF⟩ ⟨hsa, hρ⟩ ⟨hR, hra⟩).2.2.1, ?_⟩
  dsimp only [dynX]
  have hsup : sSup {v | ∃ k < n, ∃ a ∈ gsupp I A
      (iterM (fun u => wireEval body (.cons u ρ)) k (e.eval ρ)),
      v = dynX A W body (.cons a ρ)} ≤ wb := by
    refine csSup_le' ?_
    rintro _ ⟨k, hk, a, ha, rfl⟩
    let ⟨hva, hsa, hra⟩ := hReach k (Nat.le_of_lt hk) a ha
    exact (hbody k hk (.cons a ρ) ⟨hva, hF⟩ ⟨hsa, hρ⟩ ⟨hR, hra⟩).2.2.2
  have hmul := Nat.mul_le_mul_left n hsup
  omega

/-- Constant-invariant relational `Comp.iter` rule (direct specialization of `iter_idx_acc`). -/
theorem autoOKRelAcc_iter_const_acc {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {R : Env Γ → Prop} {n : Nat} {e : Expr O Γ t} {body : Comp O I (t :: Γ) t}
    {ae Inv U : AbsVal B t} {Pe : Env Γ → t.denote → Prop}
    {RInv P : Env Γ → t.denote → Prop} {we wb used cap : Nat}
    (hn : Fits w n)
    (he : AutoExprOKRel w enc B W.f ε R e ae Pe we)
    (hinit : AbsVal.Le B t ae Inv)
    (hRinit : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      AbsVal.Sat B w t ae (e.eval ρ) → Pe ρ (e.eval ρ) → RInv ρ (e.eval ρ))
    (hbody : AutoOKRel w enc B A Q W (.cons Inv ε)
      (fun ρ' => R (envTl ρ') ∧ RInv (envTl ρ') (ρ'.get .zero))
      body Inv (fun ρ' y => RInv (envTl ρ') y) wb)
    (hout : AbsVal.Le B t Inv U)
    (hPout : ∀ ρ y, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      AbsVal.Sat B w t Inv y → RInv ρ y → P ρ y)
    (hw : used + (we + n * wb) ≤ cap) :
    AutoOKRelAcc w enc B A Q W ε R (.iter n e body) U P used cap :=
  autoOKRelAcc_iter_idx_acc (fun _ => Inv) (fun _ => RInv) hn he hinit hRinit
    (fun _ _ => hbody) hout hPout hw

theorem autoOKRelAcc_findM_acc {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {K : Nat} {l : Expr O Γ (.list t)} {p : Comp O I (t :: Γ) .bool}
    {L wl wp used cap : Nat} {ae : AbsVal B t} {bp : BoolAbs} {U : AbsVal B (.opt t)}
    {Pl : Env Γ → List t.denote → Prop} {Pp : Env (t :: Γ) → Bool → Prop}
    {P : Env Γ → Option t.denote → Prop}
    (hK : Fits w K)
    (hl : AutoExprOKRel w enc B W.f ε R l (L, ae) Pl wl)
    (hp : AutoOKRel w enc B A Q W (.cons ae ε) (fun ρ' => R (envTl ρ')) p bp Pp wp)
    (hout : AbsVal.Le B (.opt t) (.any, ae) U)
    (hP : ∀ ρ y, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      y ∈ gsupp I A (findML (fun x => wireEval p (.cons x ρ)) ((l.eval ρ).take K)) →
      AbsVal.Sat B w (.opt t) (.any, ae) y → P ρ y)
    (hw : used + (wl + min K L * wp) ≤ cap) :
    AutoOKRelAcc w enc B A Q W ε R (.findM K l p) U P used cap := fun ρ hF hρ hR => by
  obtain ⟨fl, sl, _, hwl⟩ := hl ρ hF hρ hR
  have hvl := exprFitsW_val w enc l ρ hF fl
  refine ⟨⟨hK, fl, fun x hx => (hp (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩
      ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩ hR).1⟩, fun y hy => ?_,
    fun x hx => (hp (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩
      ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩ hR).2.2.1, ?_⟩
  · have hsat : AbsVal.Sat B w (.opt t) (.any, ae) y := by
      cases y with
      | none => trivial
      | some x => exact sl.2 x (List.mem_of_mem_take (gsupp_findML_mem A _ ((l.eval ρ).take K) x hy))
    exact ⟨AbsVal.sat_mono B w (.opt t) (.any, ae) U y hout hsat, hP ρ y hF hρ hR hy hsat⟩
  · dsimp only [dynX]
    have hloop := exprCompile_loopX_le_min_mul K wp (l.eval ρ) fun x hx =>
      (hp (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩
        ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩ hR).2.2.2
    have hmin : min K (l.eval ρ).length ≤ min K L := min_le_min (Nat.le_refl K) sl.1
    have hmul := hloop.trans (Nat.mul_le_mul_right wp hmin)
    omega

theorem autoOKRelAcc_anyM_acc {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {K : Nat} {l : Expr O Γ (.list t)} {p : Comp O I (t :: Γ) .bool}
    {L wl wp used cap : Nat} {ae : AbsVal B t} {bp : BoolAbs} {U : AbsVal B .bool}
    {Pl : Env Γ → List t.denote → Prop} {Pp : Env (t :: Γ) → Bool → Prop}
    {P : Env Γ → Bool → Prop}
    (hK : Fits w K)
    (hl : AutoExprOKRel w enc B W.f ε R l (L, ae) Pl wl)
    (hp : AutoOKRel w enc B A Q W (.cons ae ε) (fun ρ' => R (envTl ρ')) p bp Pp wp)
    (hout : AbsVal.Le B .bool .top U)
    (hP : ∀ ρ y, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      y ∈ gsupp I A (anyML (fun x => wireEval p (.cons x ρ)) ((l.eval ρ).take K)) → P ρ y)
    (hw : used + (wl + min K L * wp) ≤ cap) :
    AutoOKRelAcc w enc B A Q W ε R (.anyM K l p) U P used cap := fun ρ hF hρ hR => by
  obtain ⟨fl, sl, _, hwl⟩ := hl ρ hF hρ hR
  have hvl := exprFitsW_val w enc l ρ hF fl
  refine ⟨⟨hK, fl, fun x hx => (hp (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩
      ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩ hR).1⟩,
    fun y hy => ⟨AbsVal.sat_mono B w .bool .top U y hout trivial, hP ρ y hF hρ hR hy⟩,
    fun x hx => (hp (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩
      ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩ hR).2.2.1, ?_⟩
  dsimp only [dynX]
  have hloop := exprCompile_loopX_le_min_mul K wp (l.eval ρ) fun x hx =>
    (hp (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩
      ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩ hR).2.2.2
  have hmin : min K (l.eval ρ).length ≤ min K L := min_le_min (Nat.le_refl K) sl.1
  have hmul := hloop.trans (Nat.mul_le_mul_right wp hmin)
  omega

theorem autoOKRelAcc_mapM_acc {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {K : Nat} {l : Expr O Γ (.list t)} {f : Comp O I (t :: Γ) u}
    {L wl wf used cap : Nat} {ae : AbsVal B t} {au : AbsVal B u} {U : AbsVal B (.list u)}
    {Pl : Env Γ → List t.denote → Prop} {Pf : Env (t :: Γ) → u.denote → Prop}
    {P : Env Γ → List u.denote → Prop}
    (hK : Fits w K)
    (hl : AutoExprOKRel w enc B W.f ε R l (L, ae) Pl wl)
    (hf : AutoOKRel w enc B A Q W (.cons ae ε) (fun ρ' => R (envTl ρ')) f au Pf wf)
    (hout : AbsVal.Le B (.list u) (min K L, au) U)
    (hP : ∀ ρ y, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      y ∈ gsupp I A (mapML (fun x => wireEval f (.cons x ρ)) ((l.eval ρ).take K)) →
      AbsVal.Sat B w (.list u) (min K L, au) y → P ρ y)
    (hw : used + (wl + min K L * wf) ≤ cap) :
    AutoOKRelAcc w enc B A Q W ε R (.mapM K l f) U P used cap := fun ρ hF hρ hR => by
  obtain ⟨fl, sl, _, hwl⟩ := hl ρ hF hρ hR
  have hvl := exprFitsW_val w enc l ρ hF fl
  refine ⟨⟨hK, fl, fun x hx => (hf (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩
      ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩ hR).1⟩, fun y hy => ?_,
    fun x hx => (hf (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩
      ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩ hR).2.2.1, ?_⟩
  · have hsat : AbsVal.Sat B w (.list u) (min K L, au) y := by
      obtain ⟨hlen, hmem⟩ := gsupp_mapML_mem A _ ((l.eval ρ).take K) y hy
      refine ⟨by rw [hlen, List.length_take]; exact min_le_min (Nat.le_refl K) sl.1, fun z hz => ?_⟩
      obtain ⟨x, hx, hzx⟩ := hmem z hz
      exact ((hf (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩
        ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩ hR).2.1 z hzx).1
    exact ⟨AbsVal.sat_mono B w (.list u) (min K L, au) U y hout hsat, hP ρ y hF hρ hR hy hsat⟩
  · dsimp only [dynX]
    have hloop := exprCompile_loopX_le_min_mul K wf (l.eval ρ) fun x hx =>
      (hf (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩
        ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩ hR).2.2.2
    have hmin : min K (l.eval ρ).length ≤ min K L := min_le_min (Nat.le_refl K) sl.1
    have hmul := hloop.trans (Nat.mul_le_mul_right wf hmin)
    omega

theorem autoOKRelAcc_consumeFirstM_acc {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ}
    {R : Env Γ → Prop} {K : Nat} {l : Expr O Γ (.list t)} {p : Comp O I (t :: Γ) .bool}
    {mk : Expr O (t :: Γ) t} {L wl wp wmk used cap : Nat}
    {ae amk : AbsVal B t} {bp : BoolAbs} {U : AbsVal B (.prod .bool (.list t))}
    {Pl : Env Γ → List t.denote → Prop} {Pp : Env (t :: Γ) → Bool → Prop}
    {Pmk : Env (t :: Γ) → t.denote → Prop} {P : Env Γ → (Bool × List t.denote) → Prop}
    (hK : Fits w K)
    (hl : AutoExprOKRel w enc B W.f ε R l (L, ae) Pl wl)
    (hp : AutoOKRel w enc B A Q W (.cons ae ε) (fun ρ' => R (envTl ρ')) p bp Pp wp)
    (hmk : AutoExprOKRel w enc B W.f (.cons ae ε) (fun ρ' => R (envTl ρ')) mk amk Pmk wmk)
    (hleMk : AbsVal.Le B t amk ae)
    (hout : AbsVal.Le B (.prod .bool (.list t)) (.top, (L, ae)) U)
    (hP : ∀ ρ y, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      y ∈ gsupp I A (consumeFirstML (fun x => wireEval p (.cons x ρ))
        (fun x => mk.eval (.cons x ρ)) ((l.eval ρ).take K)) →
      AbsVal.Sat B w (.prod .bool (.list t)) (.top, (L, ae)) y → P ρ y)
    (hw : used + (wl + min K L * (wp + wmk)) ≤ cap) :
    AutoOKRelAcc w enc B A Q W ε R (.consumeFirstM K l p mk) U P used cap := fun ρ hF hρ hR => by
  obtain ⟨fl, sl, _, hwl⟩ := hl ρ hF hρ hR
  have hvl := exprFitsW_val w enc l ρ hF fl
  refine ⟨⟨hK, fl, fun x hx =>
      ⟨(hp (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩
          ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩ hR).1,
       (hmk (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩
          ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩ hR).1⟩⟩, fun y hy => ?_,
    fun x hx => (hp (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩
      ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩ hR).2.2.1, ?_⟩
  · have hsat : AbsVal.Sat B w (.prod .bool (.list t)) (.top, (L, ae)) y := by
      obtain ⟨hlen, hsub⟩ := gsupp_consumeFirstML_mem A _ _ ((l.eval ρ).take K) y hy
      refine ⟨trivial, by rw [hlen, List.length_take]; exact Nat.le_trans (Nat.min_le_right K _) sl.1,
        fun z hz => ?_⟩
      obtain ⟨x, hx, hzx⟩ := hsub z hz
      rcases hzx with rfl | rfl
      · exact sl.2 z (List.mem_of_mem_take hx)
      · exact AbsVal.sat_mono B w t amk ae _ hleMk
          (hmk (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩
            ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩ hR).2.1
    exact ⟨AbsVal.sat_mono B w (.prod .bool (.list t)) (.top, (L, ae)) U y hout hsat,
      hP ρ y hF hρ hR hy hsat⟩
  · dsimp only [dynX]
    have hloop := exprCompile_loopX_le_min_mul K (wp + wmk) (l.eval ρ) fun x hx =>
      Nat.add_le_add
        (hp (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩
          ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩ hR).2.2.2
        (hmk (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩
          ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩ hR).2.2.2
    have hmin : min K (l.eval ρ).length ≤ min K L := min_le_min (Nat.le_refl K) sl.1
    have hmul := hloop.trans (Nat.mul_le_mul_right (wp + wmk) hmin)
    omega

/-- Step-indexed relational `Comp.foldM` rule (via `compFitsW_val` — ZERO `AbsVal.Caps` needed!):
handles both constant invariants and step-growing invariants `(Inv k, RInv k)`. -/
theorem autoOKRelAcc_foldM_idx_acc {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ}
    {R : Env Γ → Prop} {K : Nat} {l : Expr O Γ (.list t)} {z : Expr O Γ u}
    {f : Comp O I (t :: u :: Γ) u} {L wl wz wf used cap : Nat}
    {ae : AbsVal B t} {az U : AbsVal B u}
    {Pl : Env Γ → List t.denote → Prop} {Pz : Env Γ → u.denote → Prop}
    {P : Env Γ → u.denote → Prop}
    (Inv : Nat → AbsVal B u) (RInv : Nat → Env Γ → u.denote → Prop)
    (hK : Fits w K)
    (hl : AutoExprOKRel w enc B W.f ε R l (L, ae) Pl wl)
    (hz : AutoExprOKRel w enc B W.f ε R z az Pz wz)
    (hzLe : AbsVal.Le B u az (Inv 0))
    (hRz : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      AbsVal.Sat B w u az (z.eval ρ) → Pz ρ (z.eval ρ) → RInv 0 ρ (z.eval ρ))
    (hf : ∀ k, k < K →
      AutoOKRel w enc B A Q W (.cons ae (.cons (Inv k) ε))
        (fun ρ' => R (envTl (envTl ρ')) ∧ RInv k (envTl (envTl ρ')) (ρ'.get (.succ .zero)))
        f (Inv (k + 1)) (fun ρ' y => RInv (k + 1) (envTl (envTl ρ')) y) wf)
    (hout : ∀ m, m ≤ min K L → AbsVal.Le B u (Inv m) U)
    (hPout : ∀ m, m ≤ min K L → ∀ ρ y, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      AbsVal.Sat B w u (Inv m) y → RInv m ρ y → P ρ y)
    (hw : used + (wl + wz + K * wf) ≤ cap) :
    AutoOKRelAcc w enc B A Q W ε R (.foldM K l z f) U P used cap := fun ρ hF hρ hR => by
  obtain ⟨fl, sl, _, hwl⟩ := hl ρ hF hρ hR
  obtain ⟨fz, sz, pz, hwz⟩ := hz ρ hF hρ hR
  have hvl := exprFitsW_val w enc l ρ hF fl
  have hvz := exprFitsW_val w enc z ρ hF fz
  have hFold : ∀ (xs : List t.denote),
      xs.length ≤ K →
      (∀ x ∈ xs, ValFitsW w enc t x ∧ AbsVal.Sat B w t ae x) →
      ∀ y ∈ gsupp I A (foldML (fun x s => wireEval f (.cons x (.cons s ρ))) (z.eval ρ) xs),
        ValFitsW w enc u y ∧ AbsVal.Sat B w u (Inv xs.length) y ∧ RInv xs.length ρ y := by
    intro xs
    induction xs using List.reverseRecOn with
    | nil =>
        intro _ _ y hy; cases mem_gsupp_pure hy
        exact ⟨hvz, AbsVal.sat_mono B w u az (Inv 0) _ hzLe sz, hRz ρ hF hρ hR sz pz⟩
    | append_singleton xs x ih =>
        intro hlen hxs y hy
        rw [Computational.Proofs.WordRAM.Compile.CompFitsVal.foldML_append_single] at hy
        obtain ⟨acc, hacc, hy'⟩ := mem_gsupp_bind hy
        have hxs_len : xs.length < K := by simp only [List.length_append, List.length_singleton] at hlen; omega
        obtain ⟨hvacc, hsacc, hracc⟩ := ih (Nat.le_of_lt hxs_len)
          (fun v hv => hxs v (List.mem_append_left [x] hv)) acc hacc
        obtain ⟨hvx, hsx⟩ := hxs x (List.mem_append_right xs (List.mem_singleton_self x))
        obtain ⟨ff, sf, _, _⟩ := hf xs.length hxs_len (.cons x (.cons acc ρ))
          ⟨hvx, hvacc, hF⟩ ⟨hsx, hsacc, hρ⟩ ⟨hR, hracc⟩
        have hlenEq : (xs ++ [x]).length = xs.length + 1 := by simp
        rw [hlenEq]
        exact ⟨compFitsW_val w enc A f (.cons x (.cons acc ρ)) ⟨hvx, hvacc, hF⟩ ff y hy', sf y hy'⟩
  have hTake : ∀ k, k ≤ K → ∀ y ∈ gsupp I A (foldML (fun x s => wireEval f (.cons x (.cons s ρ)))
      (z.eval ρ) ((l.eval ρ).take k)),
      ValFitsW w enc u y ∧
      AbsVal.Sat B w u (Inv ((l.eval ρ).take k).length) y ∧
      RInv ((l.eval ρ).take k).length ρ y := fun k hk =>
    hFold ((l.eval ρ).take k) (by rw [List.length_take]; omega)
      (fun x hx => ⟨hvl.2 x (List.mem_of_mem_take hx), sl.2 x (List.mem_of_mem_take hx)⟩)
  refine ⟨⟨hK, fl, fz, fun k hk x hx acc hacc => by
      have hlen_lt : k < (l.eval ρ).length := by
        rcases Nat.lt_or_ge k (l.eval ρ).length with h | h
        · exact h
        · rw [List.getElem?_eq_none h] at hx; cases hx
      have htk_eq : ((l.eval ρ).take k).length = k := by rw [List.length_take]; omega
      obtain ⟨hvacc, hsacc, hracc⟩ := hTake k (Nat.le_of_lt hk) acc hacc
      rw [htk_eq] at hsacc hracc
      have hxm := List.mem_of_getElem? hx
      exact ⟨hvacc, (hf k hk (.cons x (.cons acc ρ))
        ⟨hvl.2 x hxm, hvacc, hF⟩ ⟨sl.2 x hxm, hsacc, hρ⟩ ⟨hR, hracc⟩).1⟩⟩,
    fun y hy => by
      obtain ⟨_, hsy, hry⟩ := hTake K (Nat.le_refl K) y hy
      have hm : ((l.eval ρ).take K).length ≤ min K L := by
        rw [List.length_take]; exact min_le_min (Nat.le_refl K) sl.1
      exact ⟨AbsVal.sat_mono B w u _ U y (hout _ hm) hsy, hPout _ hm ρ y hF hρ hR hsy hry⟩,
    fun k hk x hx acc hacc => by
      have hlen_lt : k < (l.eval ρ).length := by
        rcases Nat.lt_or_ge k (l.eval ρ).length with h | h
        · exact h
        · rw [List.getElem?_eq_none h] at hx; cases hx
      have htk_eq : ((l.eval ρ).take k).length = k := by rw [List.length_take]; omega
      obtain ⟨hvacc, hsacc, hracc⟩ := hTake k (Nat.le_of_lt hk) acc hacc
      rw [htk_eq] at hsacc hracc
      have hxm := List.mem_of_getElem? hx
      exact (hf k hk (.cons x (.cons acc ρ))
        ⟨hvl.2 x hxm, hvacc, hF⟩ ⟨sl.2 x hxm, hsacc, hρ⟩ ⟨hR, hracc⟩).2.2.1, ?_⟩
  dsimp only [dynX]
  have hsup : sSup {v | ∃ k < K, ∃ x ∈ (l.eval ρ).take K,
      ∃ acc ∈ gsupp I A (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ)))
        (z.eval ρ) ((l.eval ρ).take k)),
      v = dynX A W f (.cons x (.cons acc ρ))} ≤ wf := by
    refine csSup_le' ?_
    rintro _ ⟨k, hk, x, hx, acc, hacc, rfl⟩
    obtain ⟨hvacc, hsacc, hracc⟩ := hTake k (Nat.le_of_lt hk) acc hacc
    have htk_lt : ((l.eval ρ).take k).length < K := by rw [List.length_take]; omega
    have hxm := List.mem_of_mem_take hx
    exact (hf _ htk_lt (.cons x (.cons acc ρ))
      ⟨hvl.2 x hxm, hvacc, hF⟩ ⟨sl.2 x hxm, hsacc, hρ⟩ ⟨hR, hracc⟩).2.2.2
  have hmul := Nat.mul_le_mul_left K hsup
  omega

/-- Constant-invariant relational `Comp.foldM` rule (direct specialization of `foldM_idx_acc`). -/
theorem autoOKRelAcc_foldM_const_acc {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ}
    {R : Env Γ → Prop} {K : Nat} {l : Expr O Γ (.list t)} {z : Expr O Γ u}
    {f : Comp O I (t :: u :: Γ) u} {L wl wz wf used cap : Nat}
    {ae : AbsVal B t} {az Inv U : AbsVal B u}
    {Pl : Env Γ → List t.denote → Prop} {Pz : Env Γ → u.denote → Prop}
    {RInv P : Env Γ → u.denote → Prop}
    (hK : Fits w K)
    (hl : AutoExprOKRel w enc B W.f ε R l (L, ae) Pl wl)
    (hz : AutoExprOKRel w enc B W.f ε R z az Pz wz)
    (hzLe : AbsVal.Le B u az Inv)
    (hRz : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      AbsVal.Sat B w u az (z.eval ρ) → Pz ρ (z.eval ρ) → RInv ρ (z.eval ρ))
    (hf : AutoOKRel w enc B A Q W (.cons ae (.cons Inv ε))
      (fun ρ' => R (envTl (envTl ρ')) ∧ RInv (envTl (envTl ρ')) (ρ'.get (.succ .zero)))
      f Inv (fun ρ' y => RInv (envTl (envTl ρ')) y) wf)
    (hout : AbsVal.Le B u Inv U)
    (hPout : ∀ ρ y, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      AbsVal.Sat B w u Inv y → RInv ρ y → P ρ y)
    (hw : used + (wl + wz + K * wf) ≤ cap) :
    AutoOKRelAcc w enc B A Q W ε R (.foldM K l z f) U P used cap :=
  autoOKRelAcc_foldM_idx_acc (fun _ => Inv) (fun _ => RInv) hK hl hz hzLe hRz
    (fun _ _ => hf) (fun _ _ => hout) (fun _ _ => hPout) hw

theorem autoOKRelAcc_renameM {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {ε : AbsEnv B Γ} {ε' : AbsEnv B Δ}
    {R : Env Γ → Prop} {R' : Env Δ → Prop} {c : Comp O I Γ t}
    {U : AbsVal B t} {P : Env Γ → t.denote → Prop} {P' : Env Δ → t.denote → Prop}
    {used cap : Nat}
    (hξ : ∀ ⦃u⦄ (v : Var Γ u), AbsVal.Le B u (AbsEnv.get B ε' (ξ v)) (AbsEnv.get B ε v))
    (hR : ∀ ρ', EnvFitsW w enc ρ' → AbsEnv.Sat B w ε' ρ' → R' ρ' → R (pullEnv ρ' ξ))
    (hP : ∀ ρ' y, EnvFitsW w enc ρ' → AbsEnv.Sat B w ε' ρ' → R' ρ' →
      AbsVal.Sat B w t U y → P (pullEnv ρ' ξ) y → P' ρ' y)
    (hc : AutoOKRelAcc w enc B A Q W ε R c U P used cap) :
    AutoOKRelAcc w enc B A Q W ε' R' (c.renameM ξ) U P' used cap := fun ρ' hF' hρ' hR' => by
  obtain ⟨fc, sc, qc, hwc⟩ :=
    hc (pullEnv ρ' ξ) (pullEnv_fitsW ρ' hF' ξ) (pullEnv_sat ρ' hρ' ε ξ hξ) (hR ρ' hF' hρ' hR')
  have hmatch : ∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = (pullEnv ρ' ξ).get v :=
    fun _ v => (pullEnv_get ρ' ξ v).symm
  refine ⟨(compFitsW_renameM w enc A c ξ (pullEnv ρ' ξ) ρ' hmatch).2 fc, fun y hy => ?_,
    (compQFit_renameM A Q c ξ (pullEnv ρ' ξ) ρ' hmatch).2 qc, ?_⟩
  · rw [wireEval_renameM c ξ (pullEnv ρ' ξ) ρ' hmatch] at hy
    obtain ⟨hsy, hpy⟩ := sc y hy
    exact ⟨hsy, hP ρ' y hF' hρ' hR' hsy hpy⟩
  · rw [dynX_renameM A W c ξ (pullEnv ρ' ξ) ρ' hmatch]; exact hwc

end CompRelRules

end Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain
