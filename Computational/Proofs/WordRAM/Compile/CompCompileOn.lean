/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.ExtAssembleC  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ValFlatQuery  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CompLoops

/-!
# Tag-relativized computation compiler correctness

Untrusted, proof-side only. `CompCompile.compileComp_ok` takes `ExtOKC`, whose `query_ok` field
quantifies over **every** tag `g : I.Tag`. For interfaces with infinitely many tags (e.g. the
`ℕ+`-indexed `PTag`s of the PQ ifaces) no fixed-width word codec decodes every tag, so `query_ok`
cannot hold for all `g` at once. But a given program only queries finitely many (static) tags.

* `QueriesIn U cm`: every `Comp.query g _` node of `cm` has `U g` (structural, static).
* `QueryCodeOKOn U`: `QueryCodeOK` restricted to tags in `U`; `queryCodeOKOn_ofTagCode_loose` from
  per-tag `QueryTagOKLoose` on `U`.
* `asmCompileComp_ok_on`: `compileComp_ok` for `asmExtCodeC sc qc mc` from `QueryCodeOKOn U` and
  `QueriesIn U cm` (all other holes as in `asmExtOKC`); `concreteTagCompileComp_ok_on` for
  `concreteTagExtCodeC`.
* `queriesIn_true`, `QueriesIn.mono`: sanity / weakening (with `U := fun _ => True` this is
  `compileComp_ok ∘ asmExtOKC`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CompCompileOn

open OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec wireEval AnsPred)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK ExtCode ExtOK compileExpr_ok)
open Computational.Proofs.WordRAM.Compile.CompCompile (GenOKC ExtCodeC CompXB compileComp
  compLen compReq genC_bind)
open Computational.Proofs.WordRAM.Compile.SpecG (CompOKG_ret)
open Computational.Proofs.WordRAM.Compile.CompGen (PrimOKC genC_prim genC_ite genC_caseOpt
  genC_caseSum genC_sample eq_of_mem_gsupp_ret)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.CompIter (genC_iter)
open Computational.Proofs.WordRAM.Compile.CompLoops (genC_findM genC_anyM)
open Computational.Proofs.WordRAM.Compile.CompFoldM (genC_foldM)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (SampCode SampCodeOK QueryCode
  QueryTagCode CompMapCfmCode CompMapCfmOK asmExtCodeC concreteTagExtCodeC concreteCompMapCfmCode
  concreteCompMapCfmCode_ok)
open Computational.Proofs.WordRAM.Compile.ValFlatQuery (QueryTagOKLoose queryPrimOK_ofTagOKLoose)
open Computational.Proofs.WordRAM.Compile.QueryG (PrimOKC.mono_time)

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-! ## 1. Static query-tag set of a computation -/

/-- **Every query node of `cm` has its tag in `U`** (static, structural). -/
@[expose] def QueriesIn (U : I.Tag → Prop) : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Prop
  | _, _, .ret _ => True
  | _, _, .bind c k => QueriesIn U c ∧ QueriesIn U k
  | _, _, .ite _ c d => QueriesIn U c ∧ QueriesIn U d
  | _, _, .caseOpt _ n s => QueriesIn U n ∧ QueriesIn U s
  | _, _, .caseSum _ l r => QueriesIn U l ∧ QueriesIn U r
  | _, _, .sample _ _ => True
  | _, _, .query g _ => U g
  | _, _, .iter _ _ body => QueriesIn U body
  | _, _, .findM _ _ p => QueriesIn U p
  | _, _, .anyM _ _ p => QueriesIn U p
  | _, _, .mapM _ _ f => QueriesIn U f
  | _, _, .consumeFirstM _ _ p _ => QueriesIn U p
  | _, _, .foldM _ _ _ f => QueriesIn U f

theorem queriesIn_true : ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
    QueriesIn (fun _ => True) cm
  | _, _, .ret _ => trivial
  | _, _, .bind c k => ⟨queriesIn_true c, queriesIn_true k⟩
  | _, _, .ite _ c d => ⟨queriesIn_true c, queriesIn_true d⟩
  | _, _, .caseOpt _ n s => ⟨queriesIn_true n, queriesIn_true s⟩
  | _, _, .caseSum _ l r => ⟨queriesIn_true l, queriesIn_true r⟩
  | _, _, .sample _ _ => trivial
  | _, _, .query _ _ => trivial
  | _, _, .iter _ _ body => queriesIn_true body
  | _, _, .findM _ _ p => queriesIn_true p
  | _, _, .anyM _ _ p => queriesIn_true p
  | _, _, .mapM _ _ f => queriesIn_true f
  | _, _, .consumeFirstM _ _ p _ => queriesIn_true p
  | _, _, .foldM _ _ _ f => queriesIn_true f

theorem QueriesIn.mono {U V : I.Tag → Prop} (hUV : ∀ g, U g → V g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t), QueriesIn U cm → QueriesIn V cm
  | _, _, .ret _, _ => trivial
  | _, _, .bind c k, h => ⟨QueriesIn.mono hUV c h.1, QueriesIn.mono hUV k h.2⟩
  | _, _, .ite _ c d, h => ⟨QueriesIn.mono hUV c h.1, QueriesIn.mono hUV d h.2⟩
  | _, _, .caseOpt _ n s, h => ⟨QueriesIn.mono hUV n h.1, QueriesIn.mono hUV s h.2⟩
  | _, _, .caseSum _ l r, h => ⟨QueriesIn.mono hUV l h.1, QueriesIn.mono hUV r h.2⟩
  | _, _, .sample _ _, _ => trivial
  | _, _, .query g _, h => hUV g h
  | _, _, .iter _ _ body, h => QueriesIn.mono hUV body h
  | _, _, .findM _ _ p, h => QueriesIn.mono hUV p h
  | _, _, .anyM _ _ p, h => QueriesIn.mono hUV p h
  | _, _, .mapM _ _ f, h => QueriesIn.mono hUV f h
  | _, _, .consumeFirstM _ _ p _, h => QueriesIn.mono hUV p h
  | _, _, .foldM _ _ _ f, h => QueriesIn.mono hUV f h

/-! ## 2. Relativized query hypothesis -/

section Rel

variable [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
  {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
  {B : Nat}

/-- `QueryCodeOK` (= `CompGen.QueryOK`) restricted to the tags in `U`. -/
@[expose] def QueryCodeOKOn (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (B : Nat) (U : I.Tag → Prop) (qc : QueryCode I) : Prop :=
  ∀ g, U g → PrimOKC (O := O) w M enc A (qc.gQ g) (qc.lQ g) (qc.rQ g)
    (fun _ => Comp.query g (.var .zero)) (fun x => B * I.qCost g + qc.XQ g x)

/-- `QueryCodeOKOn U` for `QueryCode.ofTagCode qi` from `QueryTagOKLoose` on `U`. -/
theorem queryCodeOKOn_ofTagCode_loose (hw : 0 < w) {U : I.Tag → Prop}
    (qi : (g : I.Tag) → QueryTagCode I g)
    (hqi : ∀ g, U g → QueryTagOKLoose w M enc A g (qi g)) :
    QueryCodeOKOn (O := O) w M enc A B U (ExtAssembleC.QueryCode.ofTagCode qi) := by
  intro g hg
  exact PrimOKC.mono_time (queryPrimOK_ofTagOKLoose hw (hqi g hg))
    (fun _ => Nat.le_add_left _ (B * I.qCost g))

/-- `genC_query` at a single tag (only that tag's `PrimOKC` is used). -/
theorem genC_queryAt {Γ : List (Ty S)} (g : I.Tag) (e : Expr O Γ (I.dom g)) {ge : Gen}
    {le re : Nat} {Xe : Env Γ → Nat} {gQ : Gen} {lQ rQ : Nat} {XQ : (I.dom g).denote → Nat}
    (hP : PrimOKC (O := O) w M enc A gQ lQ rQ (fun _ => Comp.query g (.var .zero))
      (fun x => B * I.qCost g + XQ x))
    (hE : GenOK w M enc B ge le re Xe e) :
    GenOKC w M enc A B (CompGen.codePrim ge le gQ) (le + lQ + 6) (max 3 (max (re + 1) (rQ + 2)))
      (fun ρ => Xe ρ + (XQ (e.eval ρ) + 6)) (Comp.query g e) := by
  refine genC_prim e (fun _ => Comp.query g (.var .zero)) _ hE hP
    (fun ρ => by simp only [wireEval, Expr.eval]; rfl) ?_
    (fun ρ => by simp only [Comp.cost, Nat.mul_add]; omega)
  intro ρ he ⟨hx, hs⟩
  refine ⟨hx, fun x hxs => ?_⟩
  obtain rfl := eq_of_mem_gsupp_ret hxs
  exact ⟨exprFitsW_val w enc e ρ he hx, trivial, hs⟩

/-! ## 3. Relativized `compileComp_ok` -/

/-- **Tag-relativized `compileComp_ok` for `asmExtCodeC sc qc mc`**: as
`compileComp_ok E _ hE (asmExtOKC sc qc mc …)`, but the query code need only be correct on the tags
in `U`, provided `cm` only queries tags in `U`. -/
theorem asmCompileComp_ok_on (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    (mc : CompMapCfmCode) (U : I.Tag → Prop) (hE : ExtOK w M enc B E)
    (hsc : SampCodeOK (O := O) w M enc A B sc) (hqc : QueryCodeOKOn (O := O) w M enc A B U qc)
    (hmc : CompMapCfmOK (O := O) w M enc A B mc) (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → Nat}
    (hX : CompXB A E (asmExtCodeC sc qc mc) cm X) (hU : QueriesIn U cm) :
    GenOKC w M enc A B (compileComp w E (asmExtCodeC sc qc mc) cm)
      (compLen E (asmExtCodeC sc qc mc) cm) (compReq E (asmExtCodeC sc qc mc) cm) X cm := by
  have hExpr := fun {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t') =>
    compileExpr_ok (M := M) (enc := enc) E hE hB hw e
  induction hX with
  | ret e X h =>
    obtain ⟨hl, time, hb, ok⟩ := hExpr e
    refine ⟨hl, time, fun ρ => ?_, fun p offs dst room o hr hblk =>
      CompOKG_ret e (ok p offs dst room o hr hblk)⟩
    have := hb ρ; have := h ρ
    simp only [Comp.cost, Nat.mul_add, Nat.mul_one]
    omega
  | bind c k Xc Xk X _ _ h ihc ihk =>
    exact genC_bind c k (ihc hU.1) (ihk hU.2) h (by omega)
  | ite b c d Xc Xd X _ _ h ihc ihd =>
    exact (genC_ite b c d (hExpr b) (ihc hU.1) (ihd hU.2) (by omega)).mono_X h
  | caseOpt e n s Xn Xs X _ _ h ihn ihs =>
    exact (genC_caseOpt e n s (hExpr e) (ihn hU.1) (ihs hU.2) (by omega)).mono_X h
  | caseSum e l r Xl Xr X _ _ h ihl ihr =>
    exact (genC_caseSum e l r (hExpr e) (ihl hU.1) (ihr hU.2) (by omega)).mono_X h
  | sample s e X h => exact (genC_sample s e hsc (hExpr e)).mono_X h
  | query g e X h => exact (genC_queryAt g e (hqc g hU) (hExpr e)).mono_X h
  | iter n e body Xb Y X _ hY h ihb =>
    exact (genC_iter n e body Y (hExpr e) (ihb hU) hY (by omega)).mono_X h
  | findM K l p Xp X _ h ihp =>
    exact (genC_findM K l p (hExpr l) (ihp hU) (by omega)).mono_X h
  | anyM K l p Xp X _ h ihp =>
    exact (genC_anyM K l p (hExpr l) (ihp hU) (by omega)).mono_X h
  | mapM K l f Xf X _ h ihf =>
    exact (hmc.mapM_ok K l f _ _ _ _ _ _ _ _ (hExpr l) (ihf hU)).mono_X h
  | consumeFirstM K l p mk Xp X _ h ihp =>
    exact (hmc.consumeFirstM_ok K l p mk _ _ _ _ _ _ _ _ _ _ _ _ (hExpr l) (ihp hU)
      (hExpr mk)).mono_X h
  | foldM K l z f Xf Y X _ hY h ihf =>
    exact (genC_foldM K l z f Y (hExpr l) (hExpr z) (ihf hU) hY (by omega)).mono_X h

/-- **Tag-relativized `compileComp_ok` for `concreteTagExtCodeC sc qi`** (`35 ≤ B`), from per-tag
`QueryTagOKLoose` on `U` and `QueriesIn U cm`. -/
theorem concreteTagCompileComp_ok_on (E : ExtCode O) (sc : SampCode I)
    (qi : (g : I.Tag) → QueryTagCode I g) (U : I.Tag → Prop) (hw0 : 0 < w)
    (hE : ExtOK w M enc B E) (hsc : SampCodeOK (O := O) w M enc A B sc)
    (hqi : ∀ g, U g → QueryTagOKLoose w M enc A g (qi g)) (hB : 35 ≤ B)
    (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → Nat}
    (hX : CompXB A E (concreteTagExtCodeC sc qi) cm X) (hU : QueriesIn U cm) :
    GenOKC w M enc A B (compileComp w E (concreteTagExtCodeC sc qi) cm)
      (compLen E (concreteTagExtCodeC sc qi) cm) (compReq E (concreteTagExtCodeC sc qi) cm) X cm :=
  asmCompileComp_ok_on E sc _ concreteCompMapCfmCode U hE hsc
    (queryCodeOKOn_ofTagCode_loose hw0 qi hqi) (concreteCompMapCfmCode_ok hB) (by omega) hw hX hU

end Rel

end Computational.Proofs.WordRAM.Compile.CompCompileOn
