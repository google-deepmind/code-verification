/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompileOn  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CompLoops

/-!
# Tag-relativized `RedGenOK1`

Untrusted, proof-side only. `CompileSim.gen_of_extOKC1` needs a global `ExtOKC`, whose
`query_ok` field quantifies over every tag. For interfaces with infinitely many tags (the
`ℕ+`-indexed PQ tags) this is replaced by `CompCompileOn.QueryCodeOKOn U` together with
`CompCompileOn.QueriesIn U` for each of the three programs of the reduction.

* `gen_of_asmOn`: `RedGenOK1` for `asmExtCodeC sc qc mc`.
* `gen_of_extOKC1_on`: `RedGenOK1` for `concreteTagExtCodeC sc qi` (`35 ≤ B`) from per-tag
  `QueryTagOKLoose` on `U`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CompileSimOn

open OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface GameCodec CostedReduction)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec AnsPred)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode ExtOK)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn compileExpr_okOn)
open Computational.Proofs.WordRAM.Compile.CompCompile (GenOKC CompXB compileComp compLen compReq
  genC_bind)
open Computational.Proofs.WordRAM.Compile.SpecG (CompOKG_ret)
open Computational.Proofs.WordRAM.Compile.CompGen (genC_ite genC_caseOpt genC_caseSum genC_sample)
open Computational.Proofs.WordRAM.Compile.CompIter (genC_iter)
open Computational.Proofs.WordRAM.Compile.CompLoops (genC_findM genC_anyM)
open Computational.Proofs.WordRAM.Compile.CompFoldM (genC_foldM)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps CompOps RedOps)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (SampCode SampCodeOK QueryCode
  QueryTagCode CompMapCfmCode CompMapCfmOK asmExtCodeC concreteTagExtCodeC concreteCompMapCfmCode
  concreteCompMapCfmCode_ok)
open Computational.Proofs.WordRAM.Compile.ValFlatQuery (QueryTagOKLoose)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueryCodeOKOn genC_queryAt
  queryCodeOKOn_ofTagCode_loose asmCompileComp_ok_on concreteTagCompileComp_ok_on)

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **`QueriesIn U` for all three programs of a reduction.** -/
structure RedQueriesIn (U : I.Tag → Prop) (R : CostedReduction O I G Cd rIn aIn aOut out) :
    Prop where
  init : QueriesIn U R.init
  handle : QueriesIn U R.handle
  finish : QueriesIn U R.finish

/-- **Tag-relativized `RedGenOK1` for `asmExtCodeC sc qc mc`.** -/
theorem gen_of_asmOn {B w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode)
    (U : I.Tag → Prop) (R : CostedReduction O I G Cd rIn aIn aOut out)
    (hE : ExtOK w M enc B E) (hsc : SampCodeOK (O := O) w M enc A B sc)
    (hqc : QueryCodeOKOn (O := O) w M enc A B U qc) (hmc : CompMapCfmOK (O := O) w M enc A B mc)
    (hU : RedQueriesIn U R) (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B) :
    RedGenOK1 B w M enc A E (asmExtCodeC sc qc mc) R where
  init hX := asmCompileComp_ok_on E sc qc mc U hE hsc hqc hmc hB hw hX hU.init
  handle hX := asmCompileComp_ok_on E sc qc mc U hE hsc hqc hmc hB hw hX hU.handle
  finish hX := asmCompileComp_ok_on E sc qc mc U hE hsc hqc hmc hB hw hX hU.finish

/-- **Tag-relativized bridge to `RedGenOK1`** for `concreteTagExtCodeC sc qi` (`35 ≤ B`): per-tag
`QueryTagOKLoose` only on the tags in `U`, plus `QueriesIn U` for each program of `R`. -/
theorem gen_of_extOKC1_on {B w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} (E : ExtCode O) (sc : SampCode I) (qi : (g : I.Tag) → QueryTagCode I g)
    (U : I.Tag → Prop) (R : CostedReduction O I G Cd rIn aIn aOut out) (hw0 : 0 < w)
    (hE : ExtOK w M enc B E) (hsc : SampCodeOK (O := O) w M enc A B sc)
    (hqi : ∀ g, U g → QueryTagOKLoose w M enc A g (qi g)) (hU : RedQueriesIn U R)
    (hB : 35 ≤ B) (hw : 23 * w + 30 ≤ 128 * B) :
    RedGenOK1 B w M enc A E (concreteTagExtCodeC sc qi) R where
  init hX := concreteTagCompileComp_ok_on E sc qi U hw0 hE hsc hqi hB hw hX hU.init
  handle hX := concreteTagCompileComp_ok_on E sc qi U hw0 hE hsc hqi hB hw hX hU.handle
  finish hX := concreteTagCompileComp_ok_on E sc qi U hw0 hE hsc hqi hB hw hX hU.finish

/-! ## Combined op-relativized (`ExtOKOn P`) + tag-relativized (`QueryCodeOKOn U`) bridges -/

/-- **Op- and tag-relativized `compileComp` correctness for `asmExtCodeC sc qc mc`**: requires
expression holes only on ops in `P` (`ExtOKOn P` + `CompOps P cm`) and query holes only on tags in
`U` (`QueryCodeOKOn U` + `QueriesIn U cm`). -/
theorem asmCompileComp_okOn_on {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {P : O.Op → Prop}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode) (U : I.Tag → Prop)
    (hE : ExtOKOn P w M enc B E) (hsc : SampCodeOK (O := O) w M enc A B sc)
    (hqc : QueryCodeOKOn (O := O) w M enc A B U qc) (hmc : CompMapCfmOK (O := O) w M enc A B mc)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → Nat}
    (hX : CompXB A E (asmExtCodeC sc qc mc) cm X) (hO : CompOps P cm) (hU : QueriesIn U cm) :
    GenOKC w M enc A B (compileComp w E (asmExtCodeC sc qc mc) cm)
      (compLen E (asmExtCodeC sc qc mc) cm) (compReq E (asmExtCodeC sc qc mc) cm) X cm := by
  have hExpr := fun {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t') (he : ExprOps P e) =>
    compileExpr_okOn (M := M) (enc := enc) E hE hB hw e he
  revert hO hU
  induction hX with
  | ret e X h =>
    intro hO _
    obtain ⟨hl, time, hb, ok⟩ := hExpr e hO
    refine ⟨hl, time, fun ρ => ?_, fun p offs dst room o hr hblk =>
      CompOKG_ret e (ok p offs dst room o hr hblk)⟩
    have := hb ρ; have := h ρ
    simp only [Comp.cost, Nat.mul_add, Nat.mul_one]
    omega
  | bind c k Xc Xk X _ _ h ihc ihk =>
    intro hO hU
    exact genC_bind c k (ihc hO.1 hU.1) (ihk hO.2 hU.2) h (by omega)
  | ite b c d Xc Xd X _ _ h ihc ihd =>
    intro hO hU
    exact (genC_ite b c d (hExpr b hO.1) (ihc hO.2.1 hU.1) (ihd hO.2.2 hU.2) (by omega)).mono_X h
  | caseOpt e n s Xn Xs X _ _ h ihn ihs =>
    intro hO hU
    exact (genC_caseOpt e n s (hExpr e hO.1) (ihn hO.2.1 hU.1) (ihs hO.2.2 hU.2)
      (by omega)).mono_X h
  | caseSum e l r Xl Xr X _ _ h ihl ihr =>
    intro hO hU
    exact (genC_caseSum e l r (hExpr e hO.1) (ihl hO.2.1 hU.1) (ihr hO.2.2 hU.2)
      (by omega)).mono_X h
  | sample s e X h =>
    intro hO _
    exact (genC_sample s e hsc (hExpr e hO)).mono_X h
  | query g e X h =>
    intro hO hU
    exact (genC_queryAt g e (hqc g hU) (hExpr e hO)).mono_X h
  | iter n e body Xb Y X _ hY h ihb =>
    intro hO hU
    exact (genC_iter n e body Y (hExpr e hO.1) (ihb hO.2 hU) hY (by omega)).mono_X h
  | findM K l p Xp X _ h ihp =>
    intro hO hU
    exact (genC_findM K l p (hExpr l hO.1) (ihp hO.2 hU) (by omega)).mono_X h
  | anyM K l p Xp X _ h ihp =>
    intro hO hU
    exact (genC_anyM K l p (hExpr l hO.1) (ihp hO.2 hU) (by omega)).mono_X h
  | mapM K l f Xf X _ h ihf =>
    intro hO hU
    exact (hmc.mapM_ok K l f _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihf hO.2 hU)).mono_X h
  | consumeFirstM K l p mk Xp X _ h ihp =>
    intro hO hU
    exact (hmc.consumeFirstM_ok K l p mk _ _ _ _ _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihp hO.2.1 hU)
      (hExpr mk hO.2.2)).mono_X h
  | foldM K l z f Xf Y X _ hY h ihf =>
    intro hO hU
    exact (genC_foldM K l z f Y (hExpr l hO.1) (hExpr z hO.2.1) (ihf hO.2.2 hU) hY
      (by omega)).mono_X h

/-- **Op- and tag-relativized `compileComp` correctness for `concreteTagExtCodeC sc qi`**
(`35 ≤ B`), from `ExtOKOn P` + `CompOps P cm` and per-tag `QueryTagOKLoose` on `U` + `QueriesIn U cm`. -/
theorem concreteTagCompileComp_okOn_on {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {P : O.Op → Prop}
    (E : ExtCode O) (sc : SampCode I) (qi : (g : I.Tag) → QueryTagCode I g) (U : I.Tag → Prop)
    (hw0 : 0 < w) (hE : ExtOKOn P w M enc B E) (hsc : SampCodeOK (O := O) w M enc A B sc)
    (hqi : ∀ g, U g → QueryTagOKLoose w M enc A g (qi g)) (hB : 35 ≤ B)
    (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → Nat}
    (hX : CompXB A E (concreteTagExtCodeC sc qi) cm X) (hO : CompOps P cm) (hU : QueriesIn U cm) :
    GenOKC w M enc A B (compileComp w E (concreteTagExtCodeC sc qi) cm)
      (compLen E (concreteTagExtCodeC sc qi) cm) (compReq E (concreteTagExtCodeC sc qi) cm) X cm :=
  asmCompileComp_okOn_on E sc _ concreteCompMapCfmCode U hE hsc
    (queryCodeOKOn_ofTagCode_loose hw0 qi hqi) (concreteCompMapCfmCode_ok hB) (by omega) hw hX hO hU

/-- **Op- and tag-relativized `RedGenOK1` for `asmExtCodeC sc qc mc`.** -/
theorem gen_of_asmOn_ops {B w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {P : O.Op → Prop} (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    (mc : CompMapCfmCode) (U : I.Tag → Prop) (R : CostedReduction O I G Cd rIn aIn aOut out)
    (hE : ExtOKOn P w M enc B E) (hsc : SampCodeOK (O := O) w M enc A B sc)
    (hqc : QueryCodeOKOn (O := O) w M enc A B U qc) (hmc : CompMapCfmOK (O := O) w M enc A B mc)
    (hO : RedOps P R) (hU : RedQueriesIn U R) (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B) :
    RedGenOK1 B w M enc A E (asmExtCodeC sc qc mc) R where
  init hX := asmCompileComp_okOn_on E sc qc mc U hE hsc hqc hmc hB hw hX hO.1 hU.init
  handle hX := asmCompileComp_okOn_on E sc qc mc U hE hsc hqc hmc hB hw hX hO.2.1 hU.handle
  finish hX := asmCompileComp_okOn_on E sc qc mc U hE hsc hqc hmc hB hw hX hO.2.2 hU.finish

/-- **Op- and tag-relativized `RedGenOK1` for `concreteTagExtCodeC sc qi`** (`35 ≤ B`): requires
`ExtOKOn P` + `RedOps P R` (e.g. under `RAMMacros.none`) and per-tag `QueryTagOKLoose` on `U` +
`RedQueriesIn U R`. -/
theorem gen_of_extOKOn1_on {B w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {P : O.Op → Prop} (E : ExtCode O) (sc : SampCode I)
    (qi : (g : I.Tag) → QueryTagCode I g) (U : I.Tag → Prop)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (hw0 : 0 < w)
    (hE : ExtOKOn P w M enc B E) (hsc : SampCodeOK (O := O) w M enc A B sc)
    (hqi : ∀ g, U g → QueryTagOKLoose w M enc A g (qi g)) (hO : RedOps P R) (hU : RedQueriesIn U R)
    (hB : 35 ≤ B) (hw : 23 * w + 30 ≤ 128 * B) :
    RedGenOK1 B w M enc A E (concreteTagExtCodeC sc qi) R where
  init hX := concreteTagCompileComp_okOn_on E sc qi U hw0 hE hsc hqi hB hw hX hO.1 hU.init
  handle hX := concreteTagCompileComp_okOn_on E sc qi U hw0 hE hsc hqi hB hw hX hO.2.1 hU.handle
  finish hX := concreteTagCompileComp_okOn_on E sc qi U hw0 hE hsc hqi hB hw hX hO.2.2 hU.finish

end Computational.Proofs.WordRAM.Compile.CompileSimOn
