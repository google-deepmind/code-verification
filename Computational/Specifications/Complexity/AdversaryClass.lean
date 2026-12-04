/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Complexity.Machine
public import Mathlib.Basic.ENNReal.Basic

/-!
# Parametric Adversary Complexity Model and Word-RAM Realizations (`AdversaryClass`)

**Trusted in part.** Layer 1 complexity-model module (`Computational/Specifications/Complexity/`),
unfolded by the promoted `HeadlineClean.lean` statements (see `Computational/docs/TRUSTED_BASE.md`
for the exact trusted-vs-checked partition). Its
import closure contains only `Complexity/Machine`, `MainSecurity/*`, and Mathlib/VCVio — nothing
from `Reductions/ReductionDsl/` or `Proofs/`.

Provides the minimal, parametric interface decoupling cryptographic oracle games from the concrete
Word-RAM machine model:

* **`OracleGame` & `AdversaryModel`:** universe-polymorphic abstractions covering both `Type 0`
  adversaries (e.g., `GapDhWithSignAdv`, `SessAdvA`) and `Type 1` two-stage stateful adversaries
  carrying a `State : Type` field (e.g., `KemShCrAdv`, `AeadIndCpaAdv`), together with
  `AdversaryModel.ofPred` and `AdversaryModel.restrict`.
* **Word-RAM game realizations (`WordRAMGameBudget`, `WordRAMGameRealizes`,
  `AdmissibleBudget.Realizes`):** bridges directly to `MainSecurity.GameAdvRAMWithinAt` /
  `GameAdvRAMWithinAns` / `GameAdvRAMWithin` by definitional equality (`rfl`), so downstream
  `old ↔ new` statement bridges are one-liners.
* **Oracle-augmented classes (`OracleAugmented`, `OracleAugmentedRel`):** captures the shared
  lifting pattern (`sim : ProgAdv → TargetAdv`) used across standalone PQXDH (`routeUnifAssoc`),
  single-session `SessPrimBundle` (`simSessAdv` / `simSessCoin`), and composed `ModelPrimBundle`
  (`simMPrimAdv` / `simMPrimCoin` / `routeMPrimToSigDdh` / `routeMPrimToPrimBase`).
-/

@[expose] public section

set_option autoImplicit false

namespace MainSecurity.Complexity

open scoped ENNReal
open OracleComp OracleSpec
open MainSecurity

universe u v w

/-! ## 1. Abstract oracle games and adversary complexity models -/

/-- Abstract cryptographic oracle game: a type of adversaries paired with each adversary's
non-negative extended-real advantage (`ℝ≥0∞`).

Universe-polymorphic in `u` so both `Type 0` adversaries and `Type 1` two-stage stateful
adversaries (`KemShCrAdv`, `AeadIndCpaAdv`) instantiate the same interface. -/
structure OracleGame where
  /-- Type of adversaries interacting with the game. -/
  Adv : Type u
  /-- Security advantage (e.g., distinguishing bias or winning probability) of each adversary. -/
  advantage : Adv → ℝ≥0∞

/-- Lift an `OracleGame.{u'}` to universe `max u' v'` without changing its advantage values. -/
def OracleGame.ulift.{v', u'} (G : OracleGame.{u'}) : OracleGame.{max u' v'} where
  Adv := ULift.{v'} G.Adv
  advantage A := G.advantage A.down

/-- Parametric computational complexity model specifying which adversaries of an `OracleGame`
are admissible within a resource budget. -/
structure AdversaryModel where
  /-- Resource-budget type for a given oracle game. -/
  Budget : OracleGame.{u} → Type v
  /-- Admissibility predicate asserting that adversary `A` runs within budget `b`. -/
  Admissible : (G : OracleGame.{u}) → Budget G → G.Adv → Prop

/-- Predicate-driven `AdversaryModel` whose budget for `G` is directly an admissibility predicate
`G.Adv → Prop`. -/
def AdversaryModel.ofPred : AdversaryModel.{u, u} where
  Budget G := G.Adv → Prop
  Admissible _ P A := P A

@[simp] theorem AdversaryModel.ofPred_admissible (G : OracleGame.{u})
    (P : G.Adv → Prop) (A : G.Adv) :
    AdversaryModel.ofPred.Admissible G P A ↔ P A :=
  Iff.rfl

/-- Restrict an `AdversaryModel` by conjoining an extra per-game predicate (e.g., syntactic
query-count bounds alongside Word-RAM resource bounds). -/
def AdversaryModel.restrict (M : AdversaryModel.{u, v}) : AdversaryModel.{u, max u v} where
  Budget G := M.Budget G × (G.Adv → Prop)
  Admissible G b A := M.Admissible G b.1 A ∧ b.2 A

@[simp] theorem AdversaryModel.restrict_admissible (M : AdversaryModel.{u, v})
    (G : OracleGame.{u}) (b : M.Budget G) (extra : G.Adv → Prop) (A : G.Adv) :
    M.restrict.Admissible G (b, extra) A ↔ M.Admissible G b A ∧ extra A :=
  Iff.rfl

/-! ## 2. Native Word-RAM game realizations -/

/-- Concrete resource budget for a native Word-RAM external game adversary (`RAMMacros.none`). -/
structure WordRAMGameBudget where
  /-- Fraction of the `w`-bit address space open to the external adversary. -/
  bankCap : AddressBankCap
  /-- Abstract Word-RAM word width `w` in bits. -/
  w : ℕ
  /-- Adversary query wire-bit cap `n`. -/
  n : ℕ
  /-- Uniform answer-bit allowance `nAns` on oracle responses. -/
  nAns : ℕ
  /-- Cumulative Word-RAM step budget `T`. -/
  steps : ℕ
  /-- Total non-coin oracle query cap `Q`. -/
  queries : ℕ
  /-- Self-delimiting program + default-output bit budget `D`. -/
  advice : ℕ
  deriving DecidableEq, Repr

/-- Native Word-RAM realization of an external game adversary `oa` within `b : WordRAMGameBudget`
(uniform answer-bit allowance `fun _ => b.nAns`).
Definitionally equal to
`GameAdvRAMWithinAt G (b.bankCap.toNat b.w) b.w b.n (fun _ => b.nAns) b.steps b.queries b.advice oa`. -/
def WordRAMGameRealizes {ι : Type} (G : OracleSpec ι)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (b : WordRAMGameBudget) (oa : OracleComp (unifSpec + G) Bool) : Prop :=
  GameAdvRAMWithinAt G (b.bankCap.toNat b.w) b.w b.n (fun _ => b.nAns) b.steps b.queries b.advice oa

/-- Native Word-RAM realization of an external game adversary `oa` with per-query answer-bit
allowance `ansBudget : G.Domain → ℕ`. Definitionally equal to
`GameAdvRAMWithinAt G (cap.toNat w) w n ansBudget steps queries advice oa`. -/
def WordRAMGameRealizesBudget {ι : Type} (G : OracleSpec ι)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (cap : AddressBankCap) (w n : ℕ) (ansBudget : G.Domain → ℕ) (steps queries advice : ℕ)
    (oa : OracleComp (unifSpec + G) Bool) : Prop :=
  GameAdvRAMWithinAt G (cap.toNat w) w n ansBudget steps queries advice oa

theorem wordRAMGameRealizes_eq_at {ι : Type} (G : OracleSpec ι)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (cap : AddressBankCap) (w n nAns T Q D : ℕ) (oa : OracleComp (unifSpec + G) Bool) :
    WordRAMGameRealizes G ⟨cap, w, n, nAns, T, Q, D⟩ oa =
      GameAdvRAMWithinAt G (cap.toNat w) w n (fun _ => nAns) T Q D oa :=
  rfl

theorem wordRAMGameRealizesBudget_eq_at {ι : Type} (G : OracleSpec ι)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (cap : AddressBankCap) (w n : ℕ) (ansBudget : G.Domain → ℕ) (T Q D : ℕ)
    (oa : OracleComp (unifSpec + G) Bool) :
    WordRAMGameRealizesBudget G cap w n ansBudget T Q D oa =
      GameAdvRAMWithinAt G (cap.toNat w) w n ansBudget T Q D oa :=
  rfl

theorem wordRAMGameRealizesBudget_single_eq {ι : Type} (G : OracleSpec ι)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (w n : ℕ) (ansBudget : G.Domain → ℕ) (T Q D : ℕ) (oa : OracleComp (unifSpec + G) Bool) :
    WordRAMGameRealizesBudget G .single w n ansBudget T Q D oa =
      GameAdvRAMWithinBudget G w n ansBudget T Q D oa :=
  rfl

theorem wordRAMGameRealizes_single_eq_ans {ι : Type} (G : OracleSpec ι)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (w n nAns T Q D : ℕ) (oa : OracleComp (unifSpec + G) Bool) :
    WordRAMGameRealizes G ⟨.single, w, n, nAns, T, Q, D⟩ oa =
      GameAdvRAMWithinAns G w n nAns T Q D oa :=
  rfl

theorem wordRAMGameRealizes_single_uniform_eq {ι : Type} (G : OracleSpec ι)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (w n T Q D : ℕ) (oa : OracleComp (unifSpec + G) Bool) :
    WordRAMGameRealizes G ⟨.single, w, n, n, T, Q, D⟩ oa =
      GameAdvRAMWithin G w n T Q D oa :=
  rfl

theorem wordRAMGameRealizes_double_eq {ι : Type} (G : OracleSpec ι)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (w n nAns T Q D : ℕ) (oa : OracleComp (unifSpec + G) Bool) :
    WordRAMGameRealizes G ⟨.double, w, n, nAns, T, Q, D⟩ oa =
      GameAdvRAMWithinAt G (2 * 2 ^ (w - 4)) w n (fun _ => nAns) T Q D oa :=
  rfl

theorem wordRAMGameRealizes_quad_eq {ι : Type} (G : OracleSpec ι)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (w n nAns T Q D : ℕ) (oa : OracleComp (unifSpec + G) Bool) :
    WordRAMGameRealizes G ⟨.quad, w, n, nAns, T, Q, D⟩ oa =
      GameAdvRAMWithinAt G (4 * 2 ^ (w - 4)) w n (fun _ => nAns) T Q D oa :=
  rfl

/-- Combine an `AdmissibleBudget req` with an answer allowance `nAns` and total query cap
`queries` into a `WordRAMGameBudget`. -/
def AdmissibleBudget.toGameBudget {req : MachineReq} (b : AdmissibleBudget req)
    (nAns queries : ℕ) : WordRAMGameBudget :=
  ⟨req.bankCap, b.w, b.n, nAns, b.steps, queries, b.advice⟩

/-- Native Word-RAM realization of external game adversary `oa` within `b : AdmissibleBudget req`,
uniform answer allowance `nAns`, and query cap `queries`. -/
def AdmissibleBudget.Realizes {req : MachineReq} {ι : Type} (G : OracleSpec ι)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (b : AdmissibleBudget req) (nAns queries : ℕ)
    (oa : OracleComp (unifSpec + G) Bool) : Prop :=
  WordRAMGameRealizes G (b.toGameBudget nAns queries) oa

/-- Native Word-RAM realization of external game adversary `oa` within `b : AdmissibleBudget req`,
per-query answer allowance `ansBudget : G.Domain → ℕ`, and query cap `queries`. -/
def AdmissibleBudget.RealizesBudget {req : MachineReq} {ι : Type} (G : OracleSpec ι)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (b : AdmissibleBudget req) (ansBudget : G.Domain → ℕ) (queries : ℕ)
    (oa : OracleComp (unifSpec + G) Bool) : Prop :=
  WordRAMGameRealizesBudget G req.bankCap b.w b.n ansBudget b.steps queries b.advice oa

theorem admissibleBudget_realizes_eq_at {req : MachineReq} {ι : Type} (G : OracleSpec ι)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (b : AdmissibleBudget req) (nAns queries : ℕ) (oa : OracleComp (unifSpec + G) Bool) :
    b.Realizes G nAns queries oa =
      GameAdvRAMWithinAt G (req.bankCap.toNat b.w) b.w b.n (fun _ => nAns) b.steps queries b.advice oa :=
  rfl

theorem admissibleBudget_realizesBudget_eq_at {req : MachineReq} {ι : Type} (G : OracleSpec ι)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (b : AdmissibleBudget req) (ansBudget : G.Domain → ℕ) (queries : ℕ)
    (oa : OracleComp (unifSpec + G) Bool) :
    b.RealizesBudget G ansBudget queries oa =
      GameAdvRAMWithinAt G (req.bankCap.toNat b.w) b.w b.n ansBudget b.steps queries b.advice oa :=
  rfl

/-- External game adversary class combining syntactic game bounds `extra A` (such as
`QueryBounded` / `MakesAtMostQueries`) with native Word-RAM realization of `toComp A`. -/
def WordRAMExternalClass {ι : Type} (G : OracleSpec ι)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {Adv : Type u} (toComp : Adv → OracleComp (unifSpec + G) Bool)
    (extra : Adv → Prop) (b : WordRAMGameBudget) (A : Adv) : Prop :=
  extra A ∧ WordRAMGameRealizes G b (toComp A)

/-! ## 3. Oracle-augmented adversary classes (`sim : ProgAdv → TargetAdv`) -/

/-- Lifts a class of pre-simulation adversary programs `ProgAdv` (with auxiliary primitive-oracle
access, e.g., `primSpec`, `sessPrimSpec`, or `MPrimGA`) into a target game's adversary type
`TargetAdv` via a simulation/routing map `sim : ProgAdv → TargetAdv`.

Captures the shared pattern across standalone PQXDH (`routeUnifAssoc`), single-session
`SessPrimBundle` (`simSessAdv` / `simSessCoin`), and composed `ModelPrimBundle`
(`simMPrimAdv` / `simMPrimCoin` / `routeMPrimToSigDdh` / `routeMPrimToPrimBase`). -/
structure OracleAugmented (ProgAdv : Type u) (TargetAdv : Type v) where
  /-- Simulation/routing map instantiating the auxiliary primitive oracle(s). -/
  sim : ProgAdv → TargetAdv
  /-- Resource and query-count admissibility predicate on the pre-simulation program `g`. -/
  progAdmissible : ProgAdv → Prop

/-- A target adversary `B : TargetAdv` is admissible in `aug` iff it is the simulation `aug.sim g`
of some `aug.progAdmissible` pre-simulation program `g`. -/
def OracleAugmented.Admissible {ProgAdv : Type u} {TargetAdv : Type v}
    (aug : OracleAugmented ProgAdv TargetAdv) (B : TargetAdv) : Prop :=
  ∃ g : ProgAdv, aug.progAdmissible g ∧ B = aug.sim g

theorem OracleAugmented.admissible_sim {ProgAdv : Type u} {TargetAdv : Type v}
    (aug : OracleAugmented ProgAdv TargetAdv) {g : ProgAdv} (hg : aug.progAdmissible g) :
    aug.Admissible (aug.sim g) :=
  ⟨g, hg, rfl⟩

/-- Pull back a target `OracleGame` along `aug.sim` to a game directly over pre-simulation
programs `ProgAdv`. -/
def OracleAugmented.pullbackGame {ProgAdv : Type u} (G : OracleGame.{v})
    (aug : OracleAugmented ProgAdv G.Adv) : OracleGame.{u} where
  Adv := ProgAdv
  advantage g := G.advantage (aug.sim g)

/-- Relational variant of `OracleAugmented.Admissible` for input-bounded simulation agreement
(e.g., agreeing on all challenge inputs `x` with `(BitCodec.encode x).length ≤ n_in`, as in
`GapSigNativeRAMWithin`, `GapDhNativeRAMWithin`, `SessPrgAdvRAMWithin`, and
`SessMPrimPrgAdvRAMWithin`). -/
def OracleAugmentedRel {ProgAdv : Type u} {TargetAdv : Type v}
    (progAdmissible : ProgAdv → Prop) (simRel : ProgAdv → TargetAdv → Prop)
    (B : TargetAdv) : Prop :=
  ∃ g : ProgAdv, progAdmissible g ∧ simRel g B

theorem OracleAugmented.admissible_eq_rel {ProgAdv : Type u} {TargetAdv : Type v}
    (aug : OracleAugmented ProgAdv TargetAdv) (B : TargetAdv) :
    aug.Admissible B = OracleAugmentedRel aug.progAdmissible (fun g B' => B' = aug.sim g) B :=
  rfl

end MainSecurity.Complexity
