/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPCCapsChain  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseCount  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompXBExact  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.RedsHaltedHandleCostLB
import Computational.Proofs.E2E.Dsl.M4ReductionsIface
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.ReductionDsl.OpQueryWire
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble
import Computational.Proofs.WordRAM.Compile.CodeSizeComp
import Computational.Proofs.WordRAM.Compile.CodeSizeCompile
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeFuel
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileRed2
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSim2
import Computational.Proofs.WordRAM.Compile.CompileSim2On
import Computational.Proofs.WordRAM.Compile.CompileSimOn
import Computational.Proofs.WordRAM.Compile.Compiled
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Guard
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Simulation
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.StatefulChal
import Computational.Proofs.WordRAM.Compile.Transducer
import Computational.Proofs.WordRAM.Compile.TwoStage
import Computational.Proofs.WordRAM.Compile.UnifSamp
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Composition.CompiledHaltedAssembly
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompiledInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound
import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Form1.KindFuelSim2
import Computational.Proofs.WordRAM.Form1.KindHandle
import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
import Computational.Proofs.WordRAM.Form1.ReSampModelLink
import Computational.Proofs.WordRAM.Form1.TruncKindTransfer
import Computational.Proofs.WordRAM.Session.LiftCompile
import Computational.Proofs.WordRAM.Session.WireBijIso
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# Cost / fuel / extra-cost fields of `HaltedKindRedCodeResidualWide` (`HaltedKindCostInst`, ADV, #66)

Untrusted, proofs only (`Computational/Proofs/`). Discharges the arithmetic fields of
`HaltedCompPureKit.HaltedKindRedCodeResidualWide` at the phase code `kindNatRC` (
reused by `rfl` from `HaltedKindRedCodeInst`):

* `kindNatRC := compNatRC (hwFour hWin) E EC Rk (compNatFB nIO) (compNatHB nIO) kindXI
  (kindXS R_orig.handle.cost nIO) (kindXF R_orig.finish.cost) …` with the `HaltedPhaseWrappers`
  time budgets, `E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)`,
  `EC := concreteExtCodeC (compKindSampCode …) qcs.qc`, `Rk := haltedPureKindRedSat …`.
* `kind_params` (`kind_params_kindNatRC`): `B_orig = 60500`, `cXF = 250`, `kF = 2`, `kF0 = 0`,
  `kA = 533`, `kB = 450` (`2 + 533 + 450 + 36 = 1021 ≤ 1024`, `35 * 122 + 60500 + 250 = 65020`).
* `over_unif` (`over_unif_kindNatRC`): `cX_unif = 60750`, `cW_unif = 535`, `c0_unif = 0`.
* `cw_caps_le` (`cw_caps_le_inst`): maximal admissible choices.
* `xb_step` (`xb_step_exactX`): `XS := exactX qcs.A E EC Rk.handle`.
* kind-0 fuel coverage helper `phaseFuel_step_le_kindF0` (`phaseFuel 35 rc.step Rk.handle ≤ f0`).

All statements are unconditional (no hypothesis bundles): the only inputs are
`2 ^ 28 + 2 ^ 23 ≤ nIO`, `redsHalted_kindRed_unlifted_costs_le` and the proved handle-cost lower
bound `redsHalted_kindRed_handle_cost_ge : 8 * (ℓ / 32) + 42 ≤ R_orig.handle.cost`
(`RedsHaltedHandleCostLB`), which absorbs the `2304 * ℓ` term of `compNatRC_phaseOverhead_bounds`
into `9500 * R_orig.handle.cost`. `kindXS := 51000 * h + 285 * (nIO + 1)` is a proof-internal
constant and does not appear in any trusted specification or theorem statement.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst

open scoped BigOperators
open _root_.MainSecurity (BitCodec GameWireCodec LawfulBitCodec RAMWordWindow stepFuel)
open _root_.ReductionDsl (CostedReduction Iface Ops atomicSig bits)
open _root_.SignalPqxdh (QueryBudget Setup)
open CryptoVerification.E2E (bhE2ECostBudgetMin bhE2ECostBudgetByKindN)
open CryptoVerification.E2E.Abstract (ModelPrimBundle sessionAnsSlack sessionGameAnsBound
  sessionIOBound)
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.RedsHaltedHandleCostLB (redsHalted_kindRed_handle_cost_ge)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (phaseOverhead)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (compNatRC)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compKindAnsPred_active_finite
  compXB_exactX_on)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPureKindRedSat haltedPureKindRedSat_queriesIn_active)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseCount (cStepKC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (compNatFB compNatHB
  compNatRC_phaseOverhead_bounds compNatTDF compNatTDI compNatTDS compNatTSF compNatTSI compNatTSS
  two_pow_28_le_sessionIOBound)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface e2eActiveTag hwPos)

/-! ## §0. Shared abbreviations -/

/-- `qDR = ∑ i ∈ range qStart, qs i` (as in the residual). -/
@[expose] def qDRof (qStart : ℕ) (qs : ℕ → ℕ) : ℕ := ∑ i ∈ Finset.range qStart, qs i

/-- `qInst = sup (range qStart) qs` (as in the residual). -/
@[expose] def qInstOf (qStart : ℕ) (qs : ℕ → ℕ) : ℕ := Finset.sup (Finset.range qStart) qs

/-- `qTot = b.q_total + qStart + qDR` (as in the residual). -/
@[expose] def qTotOf (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) : ℕ :=
  b.q_total + qStart + qDRof qStart qs

/-- `18 * ℓ ≤ nIO`, hence `2304 * ℓ ≤ 128 * nIO` (`sessionAnsSlack` contains `18 * ℓ`). -/
theorem eighteen_ell_le_sessionIOBound (ℓ qep n : ℕ) : 18 * ℓ ≤ sessionIOBound ℓ qep n := by
  unfold sessionIOBound sessionGameAnsBound sessionAnsSlack
  omega

/-- `592 ≤ nIO + 1` (`2 ^ 28 ≤ nIO`). -/
theorem five92_le_sessionIOBound_succ (ℓ qep n : ℕ) : 592 ≤ sessionIOBound ℓ qep n + 1 := by
  have h := two_pow_28_le_sessionIOBound ℓ qep n
  have h28 : (2 : ℕ) ^ 28 + 2 ^ 23 = 276824064 := by norm_num
  change 2 ^ 28 + 2 ^ 23 ≤ _ at h
  omega

/-! ## §1. `cw_caps_le` with maximal admissible choices -/

section CwCaps

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep n : ℕ) (b : QueryBudget) (qStart : ℕ)
  (qs : ℕ → ℕ)

/-- The residual's `R_orig` (original `KeyInd` reduction). -/
abbrev rOrigB :=
  (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
    b qStart (qDRof qStart qs) (qInstOf qStart qs)).kindRed

/-- `cInit := R_orig.init.cost`. -/
@[expose] def cInitK : ℕ := (rOrigB S ℓ MP qep b qStart qs).init.cost
/-- `cFin := R_orig.finish.cost`. -/
@[expose] def cFinK : ℕ := (rOrigB S ℓ MP qep b qStart qs).finish.cost
/-- `cStepK := cStepKC` (kind `1` = `.roQuery` gets `min cost (2 * bits q_total + 1610)`). -/
@[expose] def cStepKK : Fin 2 → ℕ :=
  cStepKC S ℓ (mpArgsOfBundle MP) qep b qStart (qDRof qStart qs) (qInstOf qStart qs)
/-- `wInit := 21800 * cInit`. -/
@[expose] def wInitK : ℕ := 21800 * cInitK S ℓ MP qep b qStart qs
/-- `wFin := 21800 * cFin`. -/
@[expose] def wFinK : ℕ := 21800 * cFinK S ℓ MP qep b qStart qs
/-- `wStepK k := 21800 * cStepK k + 16 * (nIO + 1)`. -/
@[expose] def wStepKK (k : Fin 2) : ℕ :=
  21800 * cStepKK S ℓ MP qep b qStart qs k + 16 * (sessionIOBound ℓ qep n + 1)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] in
theorem cStepKK_zero :
    cStepKK S ℓ MP qep b qStart qs 0 = (rOrigB S ℓ MP qep b qStart qs).handle.cost := by
  simp [cStepKK, cStepKC]; rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] in
theorem cStepKK_one :
    cStepKK S ℓ MP qep b qStart qs 1 =
      min (rOrigB S ℓ MP qep b qStart qs).handle.cost
        (2 * bits (onlineClampedBudget b).q_total + 1610) := by
  simp [cStepKK, cStepKC]; rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] in
/-- **`cw_caps_le` field** at the maximal choices of §1 (exactly the residual's statement). -/
theorem cw_caps_le_inst :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let b_on := onlineClampedBudget b
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
      b qStart qDR qInst).kindRed
    cInitK S ℓ MP qep b qStart qs ≤ R_orig.init.cost ∧
    cFinK S ℓ MP qep b qStart qs ≤ R_orig.finish.cost ∧
    cStepKK S ℓ MP qep b qStart qs 0 ≤ R_orig.handle.cost ∧
    cStepKK S ℓ MP qep b qStart qs 1 ≤ min R_orig.handle.cost (2 * bits b_on.q_total + 1610) ∧
    wInitK S ℓ MP qep b qStart qs ≤ 21800 * R_orig.init.cost ∧
    wFinK S ℓ MP qep b qStart qs ≤ 21800 * R_orig.finish.cost ∧
    wStepKK S ℓ MP qep n b qStart qs 0 ≤ 21800 * R_orig.handle.cost + 16 * (nIO + 1) ∧
    wStepKK S ℓ MP qep n b qStart qs 1 ≤
      21800 * min R_orig.handle.cost (2 * bits b_on.q_total + 1610) + 16 * (nIO + 1) := by
  intro nIO qDR qInst b_on R_orig
  have h0 := cStepKK_zero S ℓ MP qep b qStart qs
  have h1 := cStepKK_one S ℓ MP qep b qStart qs
  refine ⟨le_rfl, le_rfl, h0.le, h1.le, le_rfl, le_rfl, ?_, ?_⟩
  · simp only [wStepKK, h0]; exact le_rfl
  · simp only [wStepKK, h1]; exact le_rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] in
/-- Handle words budget `M * cStepKC k + rIO` (from `HaltedKindWordsPerTag.Rk_handle_canon_and_words`
at `M = 21800`) fits `wStepKK k` whenever the `wtIO` part is `≤ 16 * (nIO + 1)`. -/
theorem handle_words_le_wStepKK (k : Fin 2) (rIO : ℕ)
    (hIO : rIO ≤ 16 * (sessionIOBound ℓ qep n + 1)) :
    21800 * cStepKC S ℓ (mpArgsOfBundle MP) qep b qStart (qDRof qStart qs) (qInstOf qStart qs) k +
      rIO ≤ wStepKK S ℓ MP qep n b qStart qs k := by
  unfold wStepKK cStepKK; omega

end CwCaps

/-! ## §2. Generic fuel helpers -/

/-- `phaseFuel B pc cm = phaseOverhead pc + B * cm.cost`. -/
theorem phaseFuel_eq_overhead {S₀ : _root_.ReductionDsl.Sig} {O : Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} (B : ℕ) (pc : _) {Γ : List (_root_.ReductionDsl.Ty S₀)}
    {t : _root_.ReductionDsl.Ty S₀} (cm : _root_.ReductionDsl.Comp O I Γ t) :
    phaseFuel B pc cm = phaseOverhead pc + B * cm.cost := by
  unfold phaseFuel phaseOverhead; omega


/-- Generic lower bound on a 2-kind `stepFuel`: anything below both the phase fuel and the
selected per-kind fuel is below `stepFuel`. -/
theorem le_stepFuel_two {ιG : Type} {G : OracleSpec ιG} (w' tStep f0 f1 x : ℕ)
    (game : GameWireCodec G) (t : G.Domain) (hT : x ≤ tStep)
    (hK : x ≤ [f0, f1].getD (game.kind t) tStep) :
    x ≤ stepFuel w' tStep [f0, f1] game t := by
  simp only [stepFuel]
  exact le_min hT (hK.trans (Nat.le_add_right _ _))

/-! ## §5. `xb_step` via `exactX` -/

section XbStep

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- **`xb_step` field** with `XS := exactX A E EC Rk.handle`, for any `A` with finite active
answer fibers and any `E`, `EC`. -/
theorem xb_step_exactX (A : AnsPred (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)))
    (hA : ∀ g, e2eActiveTag g → ∀ x, { y | A g x y }.Finite)
    (E : ExtCode (_root_.ReductionDsl.atomicPureOps ℓ Pt))
    (EC : ExtCodeC (_root_.ReductionDsl.atomicPureOps ℓ Pt)
      (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    CompXB A E EC Rk.handle (exactX A E EC Rk.handle) :=
  compXB_exactX_on A E EC hA _
    (haltedPureKindRedSat_queriesIn_active S ℓ (mpArgsOfBundle MP) qep w hWin b qStart _ _).handle

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- Finiteness of active answer fibers for any `A ⊆ compKindAnsPred … cap`. -/
theorem active_finite_of_le_compKindAnsPred (hLaw : LawfulBitCodec Pt) (cap : ℕ)
    (A : AnsPred (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)))
    (hle : ∀ g x y, A g x y → compKindAnsPred S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) cap g x y) :
    ∀ g, e2eActiveTag g → ∀ x, { y | A g x y }.Finite := fun g hg x =>
  (compKindAnsPred_active_finite (cap := cap) hLaw (mpArgsOfBundle MP) (hwPos hWin) g hg x).subset
    fun y hy => hle g x y hy

end XbStep

/-! ## §4. `compNatRC` overheads absorbed into `nIO` -/

section CompNat

variable {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
  {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}

/-- Pure arithmetic: `2304 * ℓ ≤ 9500 * H` from the handle-cost lower bound
`8 * (ℓ / 32) + 42 ≤ H`. -/
theorem ell_absorb_arith (l H : ℕ) (hH : 8 * (l / 32) + 42 ≤ H) : 2304 * l ≤ 9500 * H := by
  omega

/-- **`compNatRC` overheads** (generic restatement of `compNatRC_phaseOverhead_bounds` with the
phase-code `let`s generalized, so callers avoid unfolding the concrete reduction). -/
theorem compNatRC_overheads (hw4 : 4 ≤ w) (hw192 : w ≤ 192) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool .bool)
    (qep n xI xS xF : ℕ) :
    let nIO := sessionIOBound ℓ qep n
    let rc := compNatRC hw4 E EC R (compNatFB nIO) (compNatHB nIO) xI xS xF
      (compNatTDI w) compNatTSI (compNatTDS w nIO) (compNatTSS ℓ) (compNatTDF w) compNatTSF
    phaseOverhead rc.init + phaseOverhead rc.fin ≤ xI + xF + 592 ∧
    phaseOverhead rc.step ≤ xS + 2304 * ℓ + 247 * (nIO + 1) :=
  compNatRC_phaseOverhead_bounds hw4 hw192 E EC R qep n xI xS xF

end CompNat

/-! ## §6. The Wide residual at `kindNatRC` -/

/-- Init-phase extra cost of `kindNatRC`. -/
@[expose] def kindXI : ℕ := 50000000

/-- Step-phase extra cost of `kindNatRC` (`51000 * cHandleOrig + 285 * (nIO + 1)`). -/
@[expose] def kindXS (cHandleOrig nIO : ℕ) : ℕ := 51000 * cHandleOrig + 285 * (nIO + 1)

/-- Finish-phase extra cost of `kindNatRC`. -/
@[expose] def kindXF (cFinishOrig : ℕ) : ℕ := 250 * cFinishOrig + 50000000

/-- `100000592 ≤ nIO + 1` (`2 ^ 28 + 2 ^ 23 ≤ nIO`). -/
theorem big_le_sessionIOBound_succ (ℓ qep n : ℕ) : 100000592 ≤ sessionIOBound ℓ qep n + 1 := by
  have h := two_pow_28_le_sessionIOBound ℓ qep n
  have h28 : (2 : ℕ) ^ 28 + 2 ^ 23 = 276824064 := by norm_num
  rw [h28] at h
  omega

/-- Pure arithmetic behind `over_unif_kindNatRC`. -/
theorem over_unif_arith (I F H c s q m oi of : ℕ) (hIF : oi + of ≤ 250 * F + 100000592)
    (hS : s ≤ 60500 * H + 532 * (m + 1)) (hc : I + q * H + F ≤ c) (hm : 100000592 ≤ m + 1) :
    oi + q * s + of ≤ 60750 * c + 535 * ((q + 1) * (m + 1)) + 0 := by
  have hqs : q * s ≤ q * (60500 * H + 532 * (m + 1)) := Nat.mul_le_mul_left _ hS
  have e1 : q * (60500 * H + 532 * (m + 1)) = 60500 * (q * H) + 532 * (q * (m + 1)) := by ring
  have e2 : (q + 1) * (m + 1) = q * (m + 1) + (m + 1) := by ring
  rw [e1] at hqs
  rw [e2]
  generalize q * H = A at hqs hc
  generalize q * (m + 1) = B at hqs ⊢
  generalize q * s = C at hqs ⊢
  omega

/-- Pure arithmetic behind the init/fin conjunct of `kind_params_kindNatRC`. -/
theorem initFin_arith (I F K A B ov P Q : ℕ) (hIF : ov ≤ 250 * F + 100000592)
    (hK : (I + F) + A + B ≤ K) (hm : 100000592 ≤ Q) (hQ : Q ≤ P) :
    ov ≤ 250 * K + 2 * P := by
  omega

/-- Pure arithmetic behind `phaseFuel_step_le_kindF0`. -/
theorem fuel0_arith (ov R H m : ℕ) (hS : ov ≤ 60500 * H + 532 * (m + 1)) :
    ov + 35 * R ≤ 35 * R + 60500 * H + 533 * (m + 1) := by
  omega

section Wide

open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (TwoUncoveredInlineOps
  extraTblOfTwoOps CompKindQueryCodecSpec)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compFullEMF)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindSampCode)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (concreteExtCodeC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
  (redsHalted_kindRed_unlifted_costs_le)

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
  (twoOps : TwoUncoveredInlineOps ℓ Pt w)
  (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))

/-- **`kindNatRC`**: `compNatRC` at the `HaltedPhaseWrappers` time budgets with
extra costs `kindXI`, `kindXS R_orig.handle.cost nIO`, `kindXF R_orig.finish.cost`. -/
@[expose] def kindNatRC : RedCode :=
  compNatRC (hwFour hWin) (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps))
    (concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc)
    (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs))
    (compNatFB (sessionIOBound ℓ qep n)) (compNatHB (sessionIOBound ℓ qep n)) kindXI
    (kindXS (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
      b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).kindRed.handle.cost
      (sessionIOBound ℓ qep n))
    (kindXF (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
      b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).kindRed.finish.cost)
    (compNatTDI w) compNatTSI (compNatTDS w (sessionIOBound ℓ qep n)) (compNatTSS ℓ) (compNatTDF w)
    compNatTSF

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- **`kindNatRC` overheads**: `init + fin ≤ 250 * R_orig.finish.cost + 100000592` and
`step ≤ 60500 * R_orig.handle.cost + 532 * (nIO + 1)` (the `2304 * ℓ` term absorbed by
`redsHalted_kindRed_handle_cost_ge`). -/
theorem kindNatRC_overheads :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
      b qStart qDR qInst).kindRed
    let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
    phaseOverhead rc.init + phaseOverhead rc.fin ≤ 250 * R_orig.finish.cost + 100000592 ∧
    phaseOverhead rc.step ≤ 60500 * R_orig.handle.cost + 532 * (nIO + 1) := by
  intro nIO qDR qInst R_orig rc
  have hH := ell_absorb_arith ℓ R_orig.handle.cost
    (redsHalted_kindRed_handle_cost_ge (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
      b qStart qDR qInst)
  obtain ⟨h1, h2⟩ := compNatRC_overheads (hwFour hWin) hWin.2
    (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps))
    (concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc)
    (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst) qep n kindXI
    (kindXS R_orig.handle.cost nIO) (kindXF R_orig.finish.cost)
  refine ⟨h1.trans ?_, h2.trans ?_⟩
  · unfold kindXI kindXF; omega
  · unfold kindXS; omega

/-- Kind-0 per-kind fuel `f0`. -/
@[expose] def kindF0 : ℕ :=
  35 * (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).handle.cost +
    60500 * (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
      b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).kindRed.handle.cost +
    533 * (sessionIOBound ℓ qep n + 1)

/-- Kind-1 per-kind fuel `f1`. -/
@[expose] def kindF1 : ℕ :=
  35 * (122 * (2 * bits (onlineClampedBudget b).q_total + 1610)) +
    60500 * (2 * bits (onlineClampedBudget b).q_total + 1610) + 450 * (sessionIOBound ℓ qep n + 1)

/-- `XF := 2 * ((qTot + 1) * (nIO + 1))`. -/
@[expose] def kindXFw : ℕ :=
  2 * ((b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i + 1) * (sessionIOBound ℓ qep n + 1))

/-- `Xa := 533 * (nIO + 1)`. -/
@[expose] def kindXa : ℕ := 533 * (sessionIOBound ℓ qep n + 1)

/-- `Xb := 450 * (nIO + 1)`. -/
@[expose] def kindXb : ℕ := 450 * (sessionIOBound ℓ qep n + 1)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- **`kind_params` field** of `HaltedKindRedCodeResidualWide` at `rc := kindNatRC`,
`B_orig := 60500`, `cXF := 250`, `f0 := kindF0`, `f1 := kindF1`, `XF := kindXFw`, `Xa := kindXa`,
`Xb := kindXb`, `kF := 2`, `kF0 := 0`, `kA := 533`, `kB := 450`. -/
theorem kind_params_kindNatRC :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let b_on := onlineClampedBudget b
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
      b qStart qDR qInst).kindRed
    let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
    35 * 122 + 60500 + 250 ≤ 65536 ∧
      phaseOverhead rc.init + phaseOverhead rc.fin ≤
        250 * bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ + kindXFw ℓ qep n b qStart qs ∧
      kindF0 S ℓ MP qep w n hWin b qStart qs ≤ 35 * Rk.handle.cost + 60500 * R_orig.handle.cost +
        kindXa ℓ qep n ∧
      kindF1 ℓ qep n b ≤ 35 * (122 * (2 * bits b_on.q_total + 1610)) +
        60500 * (2 * bits b_on.q_total + 1610) + kindXb ℓ qep n ∧
      kindXFw ℓ qep n b qStart qs ≤ 2 * ((qTot + 1) * (nIO + 1)) + 0 ∧
      kindXa ℓ qep n ≤ 533 * (nIO + 1) ∧
      kindXb ℓ qep n ≤ 450 * (nIO + 1) ∧
      2 + 533 + 450 + 36 ≤ 1024 ∧
      0 ≤ 1024 := by
  intro nIO qDR qInst qTot b_on Rk R_orig rc
  refine ⟨by norm_num, ?_, by unfold kindF0 kindXa; exact le_rfl,
    by unfold kindF1 kindXb; exact le_rfl, by unfold kindXFw; exact Nat.le_add_right_of_le le_rfl,
    by unfold kindXa; exact le_rfl, by unfold kindXb; exact le_rfl, by norm_num, by norm_num⟩
  have hO := (kindNatRC_overheads S ℓ MP qep w n hWin b qStart qs twoOps qcs).1
  have hK := (redsHalted_kindRed_unlifted_costs_le (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep
    MP.sP.decT MP.sP.encT b qStart qs).2
  have hQ : nIO + 1 ≤ (qTot + 1) * (nIO + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  exact initFin_arith _ _ _ _ _ _ _ _ hO hK (big_le_sessionIOBound_succ ℓ qep n) hQ

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- **`over_unif` field** of `HaltedKindRedCodeResidualWide` at `rc := kindNatRC`,
`cX_unif := 60750`, `cW_unif := 535`, `c0_unif := 0`. -/
theorem over_unif_kindNatRC :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let c := bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
    let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
    (35 * 122 + 60750 ≤ 65536 ∧ 535 ≤ 1024 ∧ 0 ≤ 1024) ∧
      phaseOverhead rc.init + qTot * phaseOverhead rc.step + phaseOverhead rc.fin ≤
        60750 * c + 535 * ((qTot + 1) * (nIO + 1)) + 0 := by
  intro nIO qDR qInst qTot c rc
  refine ⟨by norm_num, ?_⟩
  obtain ⟨hIF, hS⟩ := kindNatRC_overheads S ℓ MP qep w n hWin b qStart qs twoOps qcs
  have hc := (redsHalted_kindRed_unlifted_costs_le (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep
    MP.sP.decT MP.sP.encT b qStart qs).1
  exact over_unif_arith _ _ _ _ _ _ _ _ _ hIF hS hc (big_le_sessionIOBound_succ ℓ qep n)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- **Kind-0 fuel coverage**: `phaseFuel 35 rc.step Rk.handle ≤ kindF0` at `rc := kindNatRC`. -/
theorem phaseFuel_step_le_kindF0 :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
    phaseFuel 35 rc.step Rk.handle ≤ kindF0 S ℓ MP qep w n hWin b qStart qs := by
  intro qDR qInst Rk rc
  rw [phaseFuel_eq_overhead]
  unfold kindF0
  exact fuel0_arith _ _ _ _ (kindNatRC_overheads S ℓ MP qep w n hWin b qStart qs twoOps qcs).2

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- **`xb_step` field** of `HaltedKindRedCodeResidualWide` with `XS := exactX qcs.A E EC Rk.handle`,
given finiteness of the active answer fibers of `qcs.A` (e.g. via
`active_finite_of_le_compKindAnsPred`). -/
theorem xb_step_kindNatRC
    (hA : ∀ g, e2eActiveTag g → ∀ x, { y | qcs.A g x y }.Finite) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
    CompXB qcs.A E EC Rk.handle (exactX qcs.A E EC Rk.handle) :=
  xb_step_exactX S ℓ MP qep w hWin b qStart qs qcs.A hA _ _

end Wide

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst
