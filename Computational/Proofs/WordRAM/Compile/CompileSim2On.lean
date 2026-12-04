/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompileSim2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompileOn  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWordSpecSum  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CompileSimOn

/-!
# Tag-relativized two-stage `RedGenOK` and two-stage `g5_e2eSum` (`CompileSim2On`)

Untrusted, proof-side only. Two-stage counterparts of `CompileSimOn` and
`MacroWordSpecSum.g5_e2eSum`:

* `RedQueriesIn2 U R`: `CompCompileOn.QueriesIn U` for each of the six programs of a
  `TwoStageCostedReduction`.
* `gen2_of_extOKC1_on`: `CompileSim2.RedGenOK 35` for `concreteTagExtCodeC sc qi` from per-tag
  `QueryTagOKLoose` on `U` (mirrors `CompileSimOn.gen_of_extOKC1_on`).
* `phase_sum2_le`, `codecRC2_phaseOverhead_le_budget`, `compileRed235_time_le_budget`: the
  arithmetic of the `max`-combined two-stage time cap.
* `g5_e2eSum2`: per-phase `CompXB` witnesses bounded by honest site sums for all six programs,
  the `max`-combined phase-sum bound, and the `compileRed235` time bound `≤ ramTime`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CompileSim2On

open OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros)
open _root_.ReductionDsl (Sig Ty Ops Iface GameCodec TwoStageCostedReduction)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec AnsPred)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (SampCode SampCodeOK QueryCode QueryTagCode
  CompMapCfmCode CompMapCfmOK asmExtCodeC concreteTagExtCodeC)
open Computational.Proofs.WordRAM.Compile.ValFlatQuery (QueryTagOKLoose)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (asmCompileComp_okOn_on
  concreteTagCompileComp_okOn_on)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (codecRC2)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (Red2Ops)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (RedGenOK phaseOverhead compileRed235
  compileRed2B_time_cap_le codecRC2_phaseOverhead_le)

/-! ## 1. `RedQueriesIn2` and `gen2_of_*` -/

section Gen

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **`QueriesIn U` for all six programs of a two-stage reduction.** -/
structure RedQueriesIn2 (U : I.Tag → Prop)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) : Prop where
  init : QueriesIn U R.init
  handlePre : QueriesIn U R.handlePre
  chDone : QueriesIn U R.chDone
  resume : QueriesIn U R.resume
  handlePost : QueriesIn U R.handlePost
  finish : QueriesIn U R.finish

/-- **Op- and tag-relativized two-stage `RedGenOK` for `asmExtCodeC sc qc mc`.** -/
theorem gen2_of_asmOn_ops {B w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {P : O.Op → Prop} (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    (mc : CompMapCfmCode) (U : I.Tag → Prop)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (hE : ExtOKOn P w M enc B E) (hsc : SampCodeOK (O := O) w M enc A B sc)
    (hqc : QueryCodeOKOn (O := O) w M enc A B U qc) (hmc : CompMapCfmOK (O := O) w M enc A B mc)
    (hO : Red2Ops P R) (hU : RedQueriesIn2 U R) (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B) :
    RedGenOK B w M enc A E (asmExtCodeC sc qc mc) R where
  init hX := asmCompileComp_okOn_on E sc qc mc U hE hsc hqc hmc hB hw hX hO.1 hU.init
  handlePre hX := asmCompileComp_okOn_on E sc qc mc U hE hsc hqc hmc hB hw hX hO.2.1 hU.handlePre
  chDone hX := asmCompileComp_okOn_on E sc qc mc U hE hsc hqc hmc hB hw hX hO.2.2.1 hU.chDone
  resume hX := asmCompileComp_okOn_on E sc qc mc U hE hsc hqc hmc hB hw hX hO.2.2.2.1 hU.resume
  handlePost hX :=
    asmCompileComp_okOn_on E sc qc mc U hE hsc hqc hmc hB hw hX hO.2.2.2.2.1 hU.handlePost
  finish hX := asmCompileComp_okOn_on E sc qc mc U hE hsc hqc hmc hB hw hX hO.2.2.2.2.2 hU.finish

/-- **Op- and tag-relativized two-stage `RedGenOK` for `concreteTagExtCodeC sc qi`** (`35 ≤ B`):
requires `ExtOKOn P` + `Red2Ops P R` (e.g. under `RAMMacros.none`) and per-tag `QueryTagOKLoose`
on `U` + `RedQueriesIn2 U R`. -/
theorem gen2_of_extOKOn_on {B w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {P : O.Op → Prop} (E : ExtCode O) (sc : SampCode I)
    (qi : (g : I.Tag) → QueryTagCode I g) (U : I.Tag → Prop)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (hw0 : 0 < w) (hE : ExtOKOn P w M enc B E) (hsc : SampCodeOK (O := O) w M enc A B sc)
    (hqi : ∀ g, U g → QueryTagOKLoose w M enc A g (qi g)) (hO : Red2Ops P R)
    (hU : RedQueriesIn2 U R) (hB : 35 ≤ B) (hw : 23 * w + 30 ≤ 128 * B) :
    RedGenOK B w M enc A E (concreteTagExtCodeC sc qi) R where
  init hX := concreteTagCompileComp_okOn_on E sc qi U hw0 hE hsc hqi hB hw hX hO.1 hU.init
  handlePre hX :=
    concreteTagCompileComp_okOn_on E sc qi U hw0 hE hsc hqi hB hw hX hO.2.1 hU.handlePre
  chDone hX :=
    concreteTagCompileComp_okOn_on E sc qi U hw0 hE hsc hqi hB hw hX hO.2.2.1 hU.chDone
  resume hX :=
    concreteTagCompileComp_okOn_on E sc qi U hw0 hE hsc hqi hB hw hX hO.2.2.2.1 hU.resume
  handlePost hX :=
    concreteTagCompileComp_okOn_on E sc qi U hw0 hE hsc hqi hB hw hX hO.2.2.2.2.1 hU.handlePost
  finish hX :=
    concreteTagCompileComp_okOn_on E sc qi U hw0 hE hsc hqi hB hw hX hO.2.2.2.2.2 hU.finish

end Gen

/-! ## 2. Two-stage time arithmetic -/

section Time

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}

/-- `codecRC2`'s `max`-combined phase overhead against a cost budget, for a codec with
`cc.tD + cc.tS ≤ cC * (n + 1) + cC0`. -/
theorem codecRC2_phaseOverhead_le_budget (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (cc : CodecCode S)
    (FB HB dst xI xP xC xR xO xF : Nat) {costBudget q n cC cC0 : Nat}
    (hcc : cc.tD + cc.tS ≤ cC * (n + 1) + cC0)
    (hx : xI + q * max xP xO + max xC xR + xF ≤ costBudget) :
    let rc := codecRC2 w E EC R cc FB HB dst xI xP xC xR xO xF
    phaseOverhead rc.init + q * max (phaseOverhead rc.pre) (phaseOverhead rc.post) +
        max (phaseOverhead rc.cd) (phaseOverhead rc.res) + phaseOverhead rc.fin ≤
      1 * costBudget + (12 * cC + 12 * cC0 + 63) * (q + 1) * (n + 1) + 0 := by
  have h := codecRC2_phaseOverhead_le w E EC R cc FB HB dst xI xP xC xR xO xF q
  have h2 := Nat.mul_le_mul_left (12 * (q + 1)) hcc
  have h3 : 12 * (q + 1) * cC0 ≤ 12 * (q + 1) * cC0 * (n + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  dsimp only at h ⊢; nlinarith

/-- `B = 35` two-stage time cap against a cost budget (`totalCost q ≤ costBudget`). -/
theorem compileRed235_time_le_budget (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (rc : RedCode2)
    {costBudget q n cX cW c0 : Nat}
    (hover : phaseOverhead rc.init + q * max (phaseOverhead rc.pre) (phaseOverhead rc.post) +
        max (phaseOverhead rc.cd) (phaseOverhead rc.res) + phaseOverhead rc.fin ≤
      cX * costBudget + cW * (q + 1) * (n + 1) + c0)
    (hcost : R.totalCost q ≤ costBudget) :
    let P := compileRed235 w E EC R rc
    P.tInit + q * max P.tPre P.tPost + max P.tCD P.tRes + P.tFin ≤
      (35 + cX) * costBudget + cW * (q + 1) * (n + 1) + c0 := by
  have h := compileRed2B_time_cap_le 35 w E EC R rc q
  nlinarith

end Time

end Computational.Proofs.WordRAM.Compile.CompileSim2On
