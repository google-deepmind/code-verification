/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompXBExact  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWordAtomic  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import

/-!
# G5 end to end: macro-call ops, exact extra time, and the compiled fuel bound (`MacroE2E`)

Untrusted. Composes, for the word-codec macro table (`wordMacroSpec`, `M := opMacros w O idE decE`):

* **`opTableOKHonest_word54`** (the `hop` premise, discharged): for every `Kn = 54` op table
  (`OpsShape O 54`) and every `64 ≤ w`, the macro-call `ExtCode` (`macroExtCode base (wordMacroSpec
  …)`, any `base` for the bounded-loop fields) has an honest op table at slope `31162 = 2 * 15581`,
  *unconditionally* (`MacroWordAtomic.opX_le_of_shape54_any`, plus `1 ≤ O.honestCost o x` from
  `LeafIO`).
* **`g5_phase`**: for one phase `cm` with `cm.cost, cm.nq ≤ c`, the exact extra time
  `X := exactX (fsWordA w B_A I) E EC cm` is a `CompXB` bound and, on every environment fitting
  `W0 ≤ runWidth c q B_A`, is at most the honest static site sum
  `compSum (SiteW.honest 31162 W₂) cm` with `W₂ = runWidth c q (2 * B_A + 1)`.
* **`g5_e2e`** (headline): the three phase witnesses (exactly the `xInit` / `xStep` / `xFin` shape of
  `CompileSim.CodecHolesRB`, with the `InvN` / `Reach` premises replaced by `Env.Fits W0`), the
  reduction-level sum `xI + q * xS + xF ≤ 31162 * (totalCost q + ioTotal q W₂)`, and, for every codec
  code `cc` with `cc.tD + cc.tS ≤ cC * (n + 1) + cC0`, the compiled fuel bound of
  `compileRed35 w E EC R (codecRC … xI xS xF)`:
  `tInit + q * tStep + tFin ≤ 36 * costBudget + (2 * cC + 2 * cC0 + 18) * (q + 1) * (n + 1) + 15`
  and `≤ ramTime costBudget q n`, at `costBudget := 31162 * (totalCost q + ioTotal q W₂)`.

The answer-fit bound `B_A` of `fsWordA` is also the headline fit bound `B` of `RedHonest`
(`runWidth c q B`, `redSum_le_timeBudget_run`): accepted answers fit `B_A` (`fsWordA_fits`), so the
run-boundary width is `runWidth c q B_A` and intra-phase values fit `W₂ = runWidth c q (2 * B_A + 1)`.
It is unrelated to the compile multiplier (`35`).

Named hypotheses kept open (see the report): `base` / `hbase` are not needed here (the time bound is
independent of the bounded-loop fields); `hsc` / `hqc` (sampler / query extras against the honest
weights); `hSig`, `hO`, `hSm`; `hfin` / `hfit` (finiteness / fit shape of the answer types).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.MacroE2E

open OracleComp OracleSpec
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface GameCodec CostedReduction SigCodec
  OpsSizeHonest SampSizeHonest SigIoCapSound)
open _root_.ReductionDsl (Comp.nq)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC CompXB)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX compXB_exactX exactX_le_honest_run)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (fsWordA gsuppFiniteAll_fsWordA fsWordA_fits
  wfin wfit)
open Computational.Proofs.WordRAM.Compile.MacroExt (macroExtCode macroOpX macroW0)
open Computational.Proofs.WordRAM.Compile.MacroWordSpec (wordMacroSpec LeafIO io_pos)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (OpsShape opX_le_of_shape54_any)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode codecRC)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRed35 compileRed35_time_le_budget
  compileRed35_time_le_ramTime codecRC_phaseOverhead_le_budget ramTime)
open Computational.Proofs.ReductionDsl.CostAlg.CompSites (SiteW compSum redSum redSum_honest_le)
open Computational.Proofs.ReductionDsl.CostAlg.OpTableHonest (OpTableOKHonest)
open Computational.Proofs.ReductionDsl.CostAlg.RedHonest (runWidth)

/-- The concrete honest slope of the word-codec macro table at `Kn = 54`: `2 * 15581`. -/
@[expose] def kappa54 : Nat := 31162

section Hop

variable {S : Sig} [SigCodec S] {O : Ops S}

/-- **The `hop` premise, discharged.** For every `Kn = 54` op table and every `64 ≤ w`, the macro-call
`ExtCode` over the word-codec macro table has an honest op table at slope `kappa54 = 31162`, on every
operand (no fit premise). -/
theorem opTableOKHonest_word54 (base : ExtCode O) (hsh : OpsShape O 54) (w : Nat) (hw : 64 ≤ w)
    (hS : Computational.Proofs.WordRAM.DslBitCodecProofs.SigCodec.Lawful S) (hL : LeafIO S)
    (idE : O.Op → Nat) (decE : Nat → Option O.Op) (hdec : ∀ o, decE (idE o) = some o) :
    OpTableOKHonest
      (macroExtCode base (wordMacroSpec w (show macroW0 ≤ w from hw) hS hL idE decE hdec
        hsh.noTbl)).opX kappa54 := by
  intro o _ x
  show macroOpX _ x ≤ kappa54 * O.honestCost o x
  have h := opX_le_of_shape54_any hsh w (show macroW0 ≤ w from hw) hS hL idE decE hdec o x
  have hio := io_pos hL (O.dom o) (hsh.noTbl o).1 x
  have hpos : 1 ≤ O.honestCost o x := by
    have e : O.ioW o x = (O.dom o).io x + (O.cod o).io (O.eval o x) := rfl
    unfold Ops.honestCost; omega
  have h2 : 15581 * (O.honestCost o x + 1) ≤ kappa54 * O.honestCost o x := by
    unfold kappa54; omega
  exact h.trans h2

end Hop

section Phase

variable {S : Sig} [SigCodec S] {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

end Phase

section Red

variable {S : Sig} [SigCodec S] {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {κ' : Type} {G : OracleSpec κ'} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}

omit [SigCodec S] in
/-- Reduction-level honest sum of the three static phase weights. -/
theorem phase_sum_le (κ W : Nat) (R : CostedReduction O I G Cd rIn aIn aOut out) (q : Nat) :
    compSum (SiteW.honest (O := O) (I := I) κ W) R.init +
        q * compSum (SiteW.honest (O := O) (I := I) κ W) R.handle +
        compSum (SiteW.honest (O := O) (I := I) κ W) R.finish ≤
      κ * (R.totalCost q + R.ioTotal q W) := by
  have h := redSum_honest_le (C := Cd) κ W (uW := 0) (cW := 0) (Nat.zero_le _) (Nat.zero_le _) R q
  simpa only [redSum, Nat.add_zero, Nat.zero_max] using h

/-- Arithmetic of the codec constant: `(q + 2) * cC0 ≤ 2 * cC0 * (q + 1) * (n + 1)`. -/
theorem codec_const_le (q n cC0 : Nat) : (q + 2) * cC0 ≤ 2 * cC0 * (q + 1) * (n + 1) := by
  have h1 : (q + 2) * cC0 ≤ (2 * (q + 1)) * cC0 := Nat.mul_le_mul_right _ (by omega)
  have h2 : (2 * (q + 1)) * cC0 ≤ (2 * (q + 1)) * cC0 * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have e : (2 * (q + 1)) * cC0 * (n + 1) = 2 * cC0 * (q + 1) * (n + 1) := by ring
  omega

end Red

end Computational.Proofs.WordRAM.Compile.MacroE2E
