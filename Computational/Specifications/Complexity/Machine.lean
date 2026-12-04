/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.RAMCore
public import Computational.Specifications.MainSecurity.RAMAdversaryNative

/-!
# Isolated Word-RAM Machine Parameters, Address Banks, and Advice Profiles (`Machine`)

**Trusted in part.** Layer 1 complexity-model module (`Computational/Specifications/Complexity/`),
unfolded by the promoted `HeadlineClean.lean` statements (see `Computational/docs/TRUSTED_BASE.md`
for the exact trusted-vs-checked partition). Its
import closure contains only `MainSecurity/{BitCodec,OracleWordRAM,RAMCore,RAMAdversaryNative}`
and Mathlib/VCVio — nothing from `Reductions/ReductionDsl/` or `Proofs/`.

Isolates the raw transdichotomous Word-RAM scalars and side conditions currently repeated across
the four promoted headline specifications:

* **Address-bank partitioning (`AddressBankCap`):** names the `1/16`, `1/8`, and `1/4` fractions of
  the `w`-bit address space (`2 ^ (w - 4)`, `2 * 2 ^ (w - 4)`, `4 * 2 ^ (w - 4)`) open to external
  game adversaries across Lemmas 1–3 and the Main CLI theorem.
* **Machine parameters & resource records (`WordRAMParams`, `AdvResources`, `MachineReq`,
  `AdmissibleBudget`):** bundles `(w, n, T_A, D_A)` together with `RAMWordWindow w`,
  `minWire ≤ n`, `RAMWidthOK w (addrScale * addrBudget T_A n) (ioBound n)`, and
  `Fits w (linkFactor * D_A + reductionAdvice)`, together with exact unbundling equivalences
  (`forall_admissibleBudget_iff`) for zero-drift `old ↔ new` statement bridges.
* **Named advice-budget profiles (`PqxdhAdvice`, `SessionAdvice`, `CompositionAdvice`,
  `CliAdvice`):** documents the exact compiled-reduction advice constants (`2 ^ 27`..`2 ^ 33`)
  used on `HEAD`.
-/

@[expose] public section

set_option autoImplicit false

namespace MainSecurity.Complexity

open MainSecurity

/-! ## 1. Address-bank partitioning -/

/-- Fraction of the `w`-bit Word-RAM address space open to an external game adversary.

The `w`-bit address space `[0, 2 ^ w)` is partitioned into 16 disjoint banks of `2 ^ (w - 4)`
words so multi-hop reductions can relocate the inner adversary without bank collisions:
* `single` (`2 ^ (w - 4)`, 1/16th): Lemma 1 (`PqxdhKeyIndAbstractδAt`,
  `PqxdhAuth1KeyAbstractδAt`) and the Main CLI theorem (`CliPqxdhSecurityForAbstractAt`).
* `double` (`2 * 2 ^ (w - 4)`, 1/8th): Lemma 3 (`ModelSecureAbstractAt`).
* `quad` (`4 * 2 ^ (w - 4)`, 1/4th): Lemma 2 (`SessionSecureAbstractAt`) and intermediate
  `KeyIndMPrimRAMWithin` (`Composition/HeadlineAbstract.lean`). -/
inductive AddressBankCap where
  | single
  | double
  | quad
  deriving DecidableEq, Repr

/-- Numeric address ceiling (`∀ a ∈ touched, a < cap.toNat w`) at word width `w`. -/
def AddressBankCap.toNat (cap : AddressBankCap) (w : ℕ) : ℕ :=
  match cap with
  | .single => 2 ^ (w - 4)
  | .double => 2 * 2 ^ (w - 4)
  | .quad   => 4 * 2 ^ (w - 4)

@[simp] theorem AddressBankCap.toNat_single (w : ℕ) :
    AddressBankCap.single.toNat w = 2 ^ (w - 4) := rfl

@[simp] theorem AddressBankCap.toNat_double (w : ℕ) :
    AddressBankCap.double.toNat w = 2 * 2 ^ (w - 4) := rfl

@[simp] theorem AddressBankCap.toNat_quad (w : ℕ) :
    AddressBankCap.quad.toNat w = 4 * 2 ^ (w - 4) := rfl

/-- Every address-bank ceiling fits strictly inside a `w`-bit word whenever `4 ≤ w`. -/
theorem AddressBankCap.fits_toNat (cap : AddressBankCap) {w : ℕ} (hw : 4 ≤ w) :
    Fits w (cap.toNat w) := by
  unfold Fits
  have hpow : 2 ^ w = 16 * 2 ^ (w - 4) := by
    have hsplit : w = (w - 4) + 4 := by omega
    conv_lhs => rw [hsplit, Nat.pow_add, Nat.mul_comm]
  have hpos : 0 < 2 ^ (w - 4) := Nat.two_pow_pos (w - 4)
  cases cap <;> simp only [AddressBankCap.toNat, hpow] <;> omega

/-! ## 2. Machine parameters, adversary resources, and admissible budgets -/

/-- Machine-level Word-RAM parameters `(w, n)` subject to the word-width window
`64 ≤ w ≤ 192` (`RAMWordWindow w`) and the statement's minimum wire bound `minWire ≤ n`.

`w` parameterizes the abstract Word-RAM cost model (not the target CPU's physical 64-bit register
width); a wider-word RAM simulates any narrower-word RAM cleanly. -/
structure WordRAMParams (minWire : ℕ) where
  /-- Abstract Word-RAM word width `w` in bits. -/
  w : ℕ
  /-- Upper bound `n` (in bits) on every game query emitted by the external adversary. -/
  n : ℕ
  /-- `64 ≤ w ≤ 192`: fits 32-bit counters while keeping bit-trie code within advice caps. -/
  hWindow : RAMWordWindow w
  /-- Query wire cap covers honest fixed-size wire messages (`minWire ≤ n`). -/
  hWireMin : minWire ≤ n

/-- Computational resources consumed by an external Word-RAM adversary: cumulative steps `T_A`
(1 per instruction plus I/O words) and self-delimiting description/advice length `D_A`. -/
structure AdvResources where
  /-- Cumulative Word-RAM step budget `T_A`. -/
  steps : ℕ
  /-- Binary program + default-output bit budget `D_A`. -/
  advice : ℕ
  deriving DecidableEq, Repr

/-- Statement-specific Word-RAM machine requirements as functions of adversary `(steps, wireBits)`.

Bundles the wire floor, adversary address-bank cap, transdichotomous addressability step budget,
boundary I/O bound, and linked-advice word-fit parameters (`linkFactor = ramLinkFactor` for
Lemma 3 and Main CLI; `linkFactor = 1, reductionAdvice = 0` when checking `Fits w D_A` directly
in Lemmas 1 and 2). -/
structure MachineReq where
  /-- Smallest permitted adversary query wire-bit cap (`2 ^ 16`, or `2 ^ 19` for Lemma 1b Auth). -/
  minWire : ℕ
  /-- Fraction of the `w`-bit address space open to the external adversary. -/
  bankCap : AddressBankCap
  /-- Data-memory addressability step ceiling as a function of `(T_A, n)`. -/
  addrBudget : ℕ → ℕ → ℕ
  /-- Boundary I/O bit allowance `nIO` as a function of query wire cap `n`. -/
  ioBound : ℕ → ℕ
  /-- Additive fixed reduction advice bits entering `Fits w (linkFactor * D_A + reductionAdvice)`. -/
  reductionAdvice : ℕ
  /-- Multiplicative advice-linking factor (defaults to `ramLinkFactor = 2 ^ 10`). -/
  linkFactor : ℕ := ramLinkFactor
  /-- Address-bank scaling factor in `RAMWidthOK w (addrScale * addrBudget T_A n) (ioBound n)`. -/
  addrScale : ℕ := 16

/-- Admissible Word-RAM resource configuration `(w, n, steps, advice)` satisfying all machine-level
side conditions of `req`. -/
structure AdmissibleBudget (req : MachineReq) where
  /-- Abstract Word-RAM word width `w` in bits. -/
  w : ℕ
  /-- External adversary query wire-bit cap `n`. -/
  n : ℕ
  /-- External adversary step budget `T_A`. -/
  steps : ℕ
  /-- External adversary description/advice bit budget `D_A`. -/
  advice : ℕ
  /-- `64 ≤ w ≤ 192`. -/
  hWindow : RAMWordWindow w
  /-- `req.minWire ≤ n`. -/
  hWireMin : req.minWire ≤ n
  /-- Transdichotomous addressability across all address banks and boundary I/O. -/
  hWidthOK : RAMWidthOK w (req.addrScale * req.addrBudget steps n) (req.ioBound n)
  /-- Linked adversary-plus-reduction description fits a single `w`-bit word. -/
  hAdviceFits : Fits w (req.linkFactor * advice + req.reductionAdvice)

namespace AdmissibleBudget

/-- Address ceiling `< b.memCap` enforced on the external adversary's touched memory cells. -/
def memCap {req : MachineReq} (b : AdmissibleBudget req) : ℕ :=
  req.bankCap.toNat b.w

/-- Linked advice bit count `req.linkFactor * b.advice + req.reductionAdvice`. -/
def linkedAdvice {req : MachineReq} (b : AdmissibleBudget req) : ℕ :=
  req.linkFactor * b.advice + req.reductionAdvice

/-- Boundary I/O bit allowance `req.ioBound b.n`. -/
def ioBits {req : MachineReq} (b : AdmissibleBudget req) : ℕ :=
  req.ioBound b.n

/-- Scaled addressability step limit `req.addrScale * req.addrBudget b.steps b.n`. -/
def addrLimit {req : MachineReq} (b : AdmissibleBudget req) : ℕ :=
  req.addrScale * req.addrBudget b.steps b.n

/-- Underlying machine-level `(w, n)` parameter record. -/
def toParams {req : MachineReq} (b : AdmissibleBudget req) : WordRAMParams req.minWire :=
  ⟨b.w, b.n, b.hWindow, b.hWireMin⟩

/-- Underlying adversary resource pair `(T_A, D_A)`. -/
def toResources {req : MachineReq} (b : AdmissibleBudget req) : AdvResources :=
  ⟨b.steps, b.advice⟩

end AdmissibleBudget

/-! ## 3. Arithmetic characterization & exact unbundling equivalences -/

/-- Exact arithmetic characterization of `RAMWidthOK`:
`Nat.log 2 ((T + n + 1) * (w + 1)) + 1 ≤ w ↔ (T + n + 1) * (w + 1) < 2 ^ w`. -/
theorem ramWidthOK_iff_lt_pow {w T n : ℕ} :
    RAMWidthOK w T n ↔ (T + n + 1) * (w + 1) < 2 ^ w := by
  unfold RAMWidthOK
  have hpos : (T + n + 1) * (w + 1) ≠ 0 := Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)
  rw [Nat.add_one_le_iff, Nat.log_lt_iff_lt_pow (by decide) hpos]

/-- Exact unbundling equivalence between universal quantification over `AdmissibleBudget req`
and the raw four-variable quantifier list `(w n T D : ℕ)` with explicit side conditions. -/
theorem forall_admissibleBudget_iff (req : MachineReq) (P : ℕ → ℕ → ℕ → ℕ → Prop) :
    (∀ b : AdmissibleBudget req, P b.w b.n b.steps b.advice) ↔
      ∀ (w n T D : ℕ),
        RAMWordWindow w →
        req.minWire ≤ n →
        RAMWidthOK w (req.addrScale * req.addrBudget T n) (req.ioBound n) →
        Fits w (req.linkFactor * D + req.reductionAdvice) →
        P w n T D := by
  constructor
  · intro h w n T D hWin hMin hW hFit
    exact h ⟨w, n, T, D, hWin, hMin, hW, hFit⟩
  · intro h b
    exact h b.w b.n b.steps b.advice b.hWindow b.hWireMin b.hWidthOK b.hAdviceFits

/-- Unbundling equivalence for headlines imposing the wire ceiling `n ≤ ramWireMax` (Lemma 1). -/
theorem forall_admissibleBudget_wireMax_iff (req : MachineReq) (P : ℕ → ℕ → ℕ → ℕ → Prop) :
    (∀ b : AdmissibleBudget req, b.n ≤ ramWireMax → P b.w b.n b.steps b.advice) ↔
      ∀ (w n T D : ℕ),
        RAMWordWindow w →
        req.minWire ≤ n →
        n ≤ ramWireMax →
        RAMWidthOK w (req.addrScale * req.addrBudget T n) (req.ioBound n) →
        Fits w (req.linkFactor * D + req.reductionAdvice) →
        P w n T D := by
  constructor
  · intro h w n T D hWin hMin hMax hW hFit
    exact h ⟨w, n, T, D, hWin, hMin, hW, hFit⟩ hMax
  · intro h b hMax
    exact h b.w b.n b.steps b.advice b.hWindow b.hWireMin hMax b.hWidthOK b.hAdviceFits

/-- Unbundling equivalence when `req.linkFactor = 1` and `req.reductionAdvice = 0`
(simplifying `Fits w (1 * D + 0)` to `Fits w D`, as in Lemmas 1 and 2). -/
theorem forall_admissibleBudget_directAdvice_iff (req : MachineReq)
    (hLink : req.linkFactor = 1) (hRed : req.reductionAdvice = 0)
    (P : ℕ → ℕ → ℕ → ℕ → Prop) :
    (∀ b : AdmissibleBudget req, P b.w b.n b.steps b.advice) ↔
      ∀ (w n T D : ℕ),
        RAMWordWindow w →
        req.minWire ≤ n →
        RAMWidthOK w (req.addrScale * req.addrBudget T n) (req.ioBound n) →
        Fits w D →
        P w n T D := by
  rw [forall_admissibleBudget_iff]
  simp only [hLink, hRed, Nat.one_mul, Nat.add_zero]

/-! ## 4. Named advice-budget profiles matching `HEAD` defaults -/

/-- Advice-bit budgets for Lemma 1 (`Pqxdh/Security/HeadlineAbstract.lean`):
* `keyInd = 2 ^ 27` (`16 MiB`): 3 macro-free PQXDH `KeyInd` reductions.
* `auth   = 2 ^ 30` (`128 MiB`): 7 macro-free PQXDH `Auth` reductions. -/
structure PqxdhAdvice where
  keyInd : ℕ := 2 ^ 27
  auth : ℕ := 2 ^ 30
  deriving DecidableEq, Repr

/-- Default Lemma 1 advice profile (`keyInd = 2 ^ 27`, `auth = 2 ^ 30`). -/
def PqxdhAdvice.default : PqxdhAdvice := {}

/-- Advice-bit budget for Lemma 2 (`Session/HeadlineAbstract.lean`):
* `session = 2 ^ 33` (`1 GiB`): site-aware tight bank relocation across all 34 Session
  reductions (`≤ 8` stages + driver/capper glue). -/
structure SessionAdvice where
  session : ℕ := 2 ^ 33
  deriving DecidableEq, Repr

/-- Default Lemma 2 advice profile (`session = 2 ^ 33`). -/
def SessionAdvice.default : SessionAdvice := {}

/-- Advice-bit budgets for Lemma 3 (`Composition/HeadlineAbstract.lean`), all with flat exponent `1`
on `ramLinkFactor`:
* `comp       = 2 ^ 28` (`32 MiB`): multi-session `kindRed` composition reduction.
* `keyIndPrim = 2 ^ 31` (`256 MiB`): flat-linked Clause-2 PQXDH primitive reductions.
* `session    = 2 ^ 33` (`1 GiB`): multi-session Session reduction chain. -/
structure CompositionAdvice where
  comp : ℕ := 2 ^ 28
  keyIndPrim : ℕ := 2 ^ 31
  session : ℕ := 2 ^ 33
  deriving DecidableEq, Repr

/-- Default Lemma 3 advice profile (`comp = 2 ^ 28`, `keyIndPrim = 2 ^ 31`, `session = 2 ^ 33`). -/
def CompositionAdvice.default : CompositionAdvice := {}

/-- Advice-bit budgets for the Main CLI theorem (`LibsignalCli/HeadlineAbstract.lean`), all with
flat exponent `1` on `ramLinkFactor`:
* `cli        = 2 ^ 29` (`64 MiB`): flat-linked 2-stage (`adapter + kindRed`) Clause-1 reduction.
* `keyIndPrim = 2 ^ 31` (`256 MiB`): flat-linked 3-stage (`adapter + kindRed + PQXDH`) Clause-2
  reductions.
* `session    = 2 ^ 33` (`1 GiB`): flat-linked CLI + Session reduction chain. -/
structure CliAdvice where
  cli : ℕ := 2 ^ 29
  keyIndPrim : ℕ := 2 ^ 31
  session : ℕ := 2 ^ 33
  deriving DecidableEq, Repr

/-- Default Main CLI advice profile (`cli = 2 ^ 29`, `keyIndPrim = 2 ^ 31`, `session = 2 ^ 33`). -/
def CliAdvice.default : CliAdvice := {}

end MainSecurity.Complexity
