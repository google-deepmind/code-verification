/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Complexity.Machine
public import Computational.Specifications.Composition.HeadlineClean
public import Computational.Specifications.LibsignalCli.HeadlineClean
public import Computational.Specifications.Pqxdh.Security.HeadlineClean
public import Computational.Specifications.Pqxdh.Security.HeadlineHndlClean
public import Computational.Specifications.Session.HeadlineClean

/-!
# Named Reduction Constants, Advice Profiles, and Pure-Data Overheads (`Overhead`)

**Checked by Lean.** Layer 1 complexity-model module (`Computational/Specifications/Complexity/`),
strictly additive and outside `Computational/Theorems/` closure. Its import closure contains only
`Complexity/Machine`, the modular `*HeadlineClean` specifications, `MainSecurity/*`, and
Mathlib/VCVio — nothing from `Reductions/ReductionDsl/` or `Proofs/`.

Centralizes every reduction-cost constant, compiled-reduction advice profile, and pure-`ℕ`
overhead summary projection across Lemmas 1–3 and the Main CLI theorem without duplicating the
existing overhead structures of `*HeadlineClean.lean`:

1. **Named Word-RAM reduction constants:** documents `ramLinkFactor = 2 ^ 10 = 1,024`,
   `ramTimeK = 2 ^ 16 = 65,536`, `ramQueryIOK = ramTime0 = 1,024`, `ramComposeD = 2 ^ 20`,
   `stepCostLead = 2 ^ 16 + 64 * (authMaxWireLen - 32) = 587,776 ≈ 2 ^ 19.16`,
   `ratchetCounterSlack = maxForwardJumps + 2 = 25,002` (`DEV-LS19`), `addrSafetyFactor = 16`,
   and the `1/16`, `1/8`, `1/4` address-bank caps (`2 ^ (w - 4)`, `2 * 2 ^ (w - 4)`,
   `4 * 2 ^ (w - 4)`), each with kernel-checked numeric equalities.
2. **Unified advice bundle (`AdviceProfile`):** packages `PqxdhAdvice`, `SessionAdvice`,
   `CompositionAdvice`, and `CliAdvice` (reused verbatim from `Complexity/Machine.lean`) together
   with `rfl` bridges to every live `*AdviceBudget` constant in `*AbstractInSec.lean` /
   `CliBudgets.lean`.
3. **Pure-data overhead projections (`Overhead.{PqxdhOverhead, SessionOverhead,
   MultiSessionOverhead, CompositionOverhead, CliOverhead}`):** projects the pure-`ℕ` budget tuples
   `(T_ki, T_prim, T_sess, D_B, D_prim, D_sessH, cAdvK, cSess, addrBudget, ioBound)` directly from
   the live `*HeadlineClean.lean` overhead structures, plus monotonicity and dominance lemmas
   (`ramTime_mono`, `pqxdhTimeH_le_pqxdhAddrBudget`, `pqxdhDescH_mono`, `sessionDescH_mono`).
-/

@[expose] public section

set_option autoImplicit false

namespace MainSecurity.Complexity

open MainSecurity
open SignalPqxdh SignalPqxdh.Security SignalPqxdh.Security.Abstract
open CryptoGames.LibsignalSession (maxForwardJumps)
open CryptoVerification.E2E.Abstract

/-! ## 1. Named Word-RAM & Protocol Reduction Constants -/

/-- Leading quadratic step-cost coefficient of PQXDH `stepCostBudgetRAM` / `stepCostBudgetSplitRAM`:
`2 ^ 16 + 64 * (authMaxWireLen - 32) = 587,776 ≈ 2 ^ 19.16` (covering 8,192-byte `PreKeyMsg` wire
handling inside each online query step). -/
def stepCostLead : ℕ :=
  2 ^ 16 + 64 * ((authMaxWireLen : ℕ) - 32)

/-- Ratchet `u32` counter safety slack (`maxForwardJumps + 2 = 25,002`, `DEV-LS19`), appearing in
`2 * (q + 1) + 25002 < 2 ^ 32` across Lemma 2, Lemma 3, and the Main CLI theorem. -/
def ratchetCounterSlack : ℕ :=
  maxForwardJumps + 2

/-- Address-space safety multiplier (`16 = 2 ^ 4`) in `RAMWidthOK w (16 * addrBudget) nIO`,
matching the 16 disjoint `2 ^ (w - 4)`-word address banks partitioned out of `[0, 2 ^ w)`. -/
def addrSafetyFactor : ℕ := 16

/-- `ramLinkFactor = 2 ^ 10 = 1,024` (multiplicative code-linking factor for static `.query`
call/return stubbing in call-free `OracleWordRAM`). -/
theorem ramLinkFactor_eq : ramLinkFactor = 1024 := rfl

/-- `ramTimeK = 2 ^ 16 = 65,536` (Word-RAM step multiplier per abstract cost unit). -/
theorem ramTimeK_eq : ramTimeK = 65536 := rfl

/-- `ramQueryIOK = 1,024` (per-query boundary I/O multiplier in `ramTime`). -/
theorem ramQueryIOK_eq : ramQueryIOK = 1024 := rfl

/-- `ramTime0 = 1,024` (additive prologue/epilogue step constant in `ramTime`). -/
theorem ramTime0_eq : ramTime0 = 1024 := rfl

/-- `ramComposeD = 2 ^ 20 = 1,048,576` bits (`128 KiB`, fixed linking driver + query capper size). -/
theorem ramComposeD_eq : ramComposeD = 1048576 := rfl

/-- Exact value `stepCostLead = 587,776`. -/
theorem stepCostLead_eq : stepCostLead = 587776 := by
  dsimp [stepCostLead, authMaxWireLen]

/-- Tight power-of-2 bracket `2 ^ 19 < stepCostLead < 2 ^ 20` (`≈ 2 ^ 19.16`). -/
theorem stepCostLead_bounds : 2 ^ 19 < stepCostLead ∧ stepCostLead < 2 ^ 20 := by
  rw [stepCostLead_eq]
  omega

/-- Exact value `ratchetCounterSlack = 25,002` (`maxForwardJumps = 25,000` plus 2 header steps). -/
theorem ratchetCounterSlack_eq : ratchetCounterSlack = 25002 := rfl

/-- `addrSafetyFactor = 2 ^ 4 = 16`. -/
theorem addrSafetyFactor_eq_pow : addrSafetyFactor = 2 ^ 4 := rfl

/-- `16` single-bank regions of `2 ^ (w - 4)` words partition `[0, 2 ^ w)` exactly for `4 ≤ w`. -/
theorem addrSafetyFactor_mul_singleBank {w : ℕ} (hw : 4 ≤ w) :
    addrSafetyFactor * AddressBankCap.single.toNat w = 2 ^ w := by
  have hsplit : w = (w - 4) + 4 := by omega
  dsimp only [addrSafetyFactor, AddressBankCap.toNat]
  conv_rhs => rw [hsplit, Nat.pow_add, Nat.mul_comm]

/-- `double` address-bank cap is `2 * 2 ^ (w - 4)` (Lemma 3 `ModelSecure`). -/
theorem doubleBank_eq (w : ℕ) : AddressBankCap.double.toNat w = 2 * 2 ^ (w - 4) := rfl

/-- `single` address-bank cap is `2 ^ (w - 4)` (Lemma 1 `Pqxdh` and Main CLI theorem). -/
theorem singleBank_eq (w : ℕ) : AddressBankCap.single.toNat w = 2 ^ (w - 4) := rfl

/-- `quad` address-bank cap is `4 * 2 ^ (w - 4)` (Lemma 2 `SessionSecure` and `KeyIndMPrim`). -/
theorem quadBank_eq (w : ℕ) : AddressBankCap.quad.toNat w = 4 * 2 ^ (w - 4) := rfl

/-! ## 2. Unified Compiled-Reduction Advice Bundle (`AdviceProfile`) -/

/-- Unified collection of all default compiled-reduction advice profiles across Lemmas 1–3 and the
Main CLI theorem, reusing `PqxdhAdvice`, `SessionAdvice`, `CompositionAdvice`, and `CliAdvice`
verbatim from `Complexity/Machine.lean`. -/
structure AdviceProfile where
  /-- Lemma 1 PQXDH advice budgets (`keyInd = 2 ^ 27`, `auth = 2 ^ 30`). -/
  pqxdh : PqxdhAdvice := PqxdhAdvice.default
  /-- Lemma 2 single-session advice budget (`session = 2 ^ 33`). -/
  session : SessionAdvice := SessionAdvice.default
  /-- Lemma 3 composed-model advice budgets (`comp = 2 ^ 28`, `keyIndPrim = 2 ^ 31`, `session = 2 ^ 33`). -/
  composition : CompositionAdvice := CompositionAdvice.default
  /-- Main CLI advice budgets (`cli = 2 ^ 29`, `keyIndPrim = 2 ^ 31`, `session = 2 ^ 33`). -/
  cli : CliAdvice := CliAdvice.default
  deriving DecidableEq, Repr

/-- Default compiled-reduction advice profile matching all live `HeadlineAbstract.lean` constants. -/
def AdviceProfile.default : AdviceProfile := {}

/-- Every field of `AdviceProfile.default` equals the corresponding live `*AdviceBudget` constant
in `HeadlineAbstract.lean` by `rfl`. -/
theorem adviceProfile_default_bridges :
    AdviceProfile.default.pqxdh.keyInd = keyIndAdviceBudget ∧
    AdviceProfile.default.pqxdh.auth = authAdviceBudget ∧
    AdviceProfile.default.session.session = sessionAdviceBudget ∧
    AdviceProfile.default.composition.comp = modelAdviceBudget ∧
    AdviceProfile.default.composition.keyIndPrim = modelKeyIndPrimAdviceBudget ∧
    AdviceProfile.default.composition.session = sessionAdviceBudget ∧
    AdviceProfile.default.cli.cli = cliAdviceBudget ∧
    AdviceProfile.default.cli.keyIndPrim = cliKeyIndPrimAdviceBudget ∧
    AdviceProfile.default.cli.session = sessionAdviceBudget :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Monotonicity chain of all default advice budgets from `16 MiB` (`2 ^ 27` bits) to `1 GiB`
(`2 ^ 33` bits). -/
theorem adviceProfile_default_chain :
    AdviceProfile.default.pqxdh.keyInd ≤ AdviceProfile.default.composition.comp ∧
    AdviceProfile.default.composition.comp ≤ AdviceProfile.default.cli.cli ∧
    AdviceProfile.default.cli.cli ≤ AdviceProfile.default.pqxdh.auth ∧
    AdviceProfile.default.pqxdh.auth ≤ AdviceProfile.default.cli.keyIndPrim ∧
    AdviceProfile.default.cli.keyIndPrim ≤ AdviceProfile.default.session.session := by
  dsimp [AdviceProfile.default, PqxdhAdvice.default, SessionAdvice.default,
    CompositionAdvice.default, CliAdvice.default]
  omega

/-! ## 3. Pure-Data (`ℕ`-Only) Reduction Overhead Summary Views -/

namespace Overhead

/-- Pure-`ℕ` overhead summary for Lemma 1 (`KeyInd`, `Auth1Key`, and `HNDL`), wrapping the live
`PqxdhKeyIndOverhead`, `PqxdhAuth1KeyOverhead`, and `PqxdhHndlOverhead` structs alongside their
`addrBudget` and `ioBound` machine bounds. -/
structure PqxdhOverhead where
  /-- Split-aware reduction step budget `T_prim = pqxdhTimeH ...`. -/
  T_prim : ℕ
  /-- Linked reduction advice budget `D_prim = pqxdhDescH D_red D_A`. -/
  D_prim : ℕ
  /-- Data-memory addressability ceiling `pqxdhAddrBudget S b T_A nIO`. -/
  addrBudget : ℕ
  /-- Boundary I/O bit allowance `nIO`. -/
  ioBound : ℕ
  deriving DecidableEq, Repr

/-- Project Lemma 1a (`KeyInd`) pure-data overhead from `pqxdhKeyIndOverhead` and `res`. -/
def PqxdhOverhead.ofKeyInd (D_red : ℕ) (S : Setup) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhKeyIndMachineReq S b)) : PqxdhOverhead :=
  let ov := pqxdhKeyIndOverhead D_red S b res
  { T_prim := ov.primSteps
    D_prim := ov.primAdvice
    addrBudget := (pqxdhKeyIndMachineReq S b).addrBudget res.steps res.n
    ioBound := ov.ioBits }

/-- Project Lemma 1b (`Auth1Key`) pure-data overhead from `pqxdhAuthOverhead` and `res`. -/
def PqxdhOverhead.ofAuth (D_red : ℕ) (S : Setup) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhAuthMachineReq S b)) : PqxdhOverhead :=
  let ov := pqxdhAuthOverhead D_red S b res
  { T_prim := ov.primSteps
    D_prim := ov.primAdvice
    addrBudget := (pqxdhAuthMachineReq S b).addrBudget res.steps res.n
    ioBound := ov.ioBits }

/-- Project Lemma 1 HNDL / Hybrid pure-data overhead from `pqxdhHndlOverhead` and `res`. -/
def PqxdhOverhead.ofHndl (D_red : ℕ) (S : Setup) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhHndlMachineReq S b)) : PqxdhOverhead :=
  let ov := pqxdhHndlOverhead D_red S b res
  { T_prim := ov.primSteps
    D_prim := ov.primAdvice
    addrBudget := (pqxdhHndlMachineReq S b).addrBudget res.steps res.n
    ioBound := ov.ioBits }

/-- Pure-`ℕ` overhead summary for Lemma 2 (`SessionSecure`), stripping the noncomputable
`evalInSecs : SessInSecValues` field from `CryptoVerification.E2E.Abstract.SessionOverhead` and
recording `addrBudget` and `ioBound`. -/
structure SessionOverhead where
  /-- 8-hop Word-RAM step budget `T_sess = sessionTimeH ℓ qep q T_A n`. -/
  T_sess : ℕ
  /-- Linked Session description/advice budget `D_sessH = sessionDescH advice.session D_A`. -/
  D_sessH : ℕ
  /-- Primitive-oracle call cap `cSess = sessionPrimCap ℓ qep q`. -/
  cSess : ℕ
  /-- Data-memory addressability ceiling `sessionTimeH ℓ qep q T_A n`. -/
  addrBudget : ℕ
  /-- Boundary I/O bit allowance `sessionIOBound ℓ qep n`. -/
  ioBound : ℕ
  deriving DecidableEq, Repr

/-- Project Lemma 2 pure-data overhead directly from `(sc, advice, qp, res)`. -/
def SessionOverhead.ofScenario {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ} (sc : SessionScenario Pt ℓ) (advice : SessionAdvice)
    (qp : SessionQueryProfile) (res : AdmissibleBudget (sc.machineReq qp)) : SessionOverhead :=
  { T_sess := sessionTimeH ℓ sc.qep qp.q res.steps res.n
    D_sessH := sessionDescH advice.session res.advice
    cSess := sessionPrimCap ℓ sc.qep qp.q
    addrBudget := (sc.machineReq qp).addrBudget res.steps res.n
    ioBound := res.ioBits }

/-- Pure-`ℕ` multi-session reduction overhead tuple shared by Lemma 3 (`ModelSecure`) and the
Main CLI theorem (`CliBinaryCorrectAndSecure`), projecting
`(T_ki, T_prim, T_sess, D_B, D_prim, D_sessH, cAdvK, cSess, addrBudget, ioBound)` without the
noncomputable `ℝ≥0∞`/`Prop` security terms of `CompositionOverhead` / `CliOverhead`. -/
structure MultiSessionOverhead where
  /-- Intermediate `KeyInd` reduction step budget (`T_ki`). -/
  T_ki : ℕ
  /-- Clause-2 PQXDH primitive reduction step budget (`T_prim = 3 * pqxdhTimeH ...`). -/
  T_prim : ℕ
  /-- Session primitive reduction step budget (`T_sess`). -/
  T_sess : ℕ
  /-- Flat-linked Clause-1 advice budget (`D_B = ramLinkFactor * D_A + D_stage`). -/
  D_B : ℕ
  /-- Flat-linked Clause-2 PQXDH primitive advice budget (`D_prim`). -/
  D_prim : ℕ
  /-- Flat-linked Session reduction advice budget (`D_sessH`). -/
  D_sessH : ℕ
  /-- `MPrimGA` oracle call cap for the `KeyInd` reduction (`cAdvK`). -/
  cAdvK : ℕ
  /-- `MPrimGA` oracle call cap for the Session reduction chain (`cSess`). -/
  cSess : ℕ
  /-- Single data-memory addressability step ceiling (`modelAddrBudget` or `cliAddrBudget`). -/
  addrBudget : ℕ
  /-- Boundary I/O bit allowance (`sessionIOBound ℓ qep n`). -/
  ioBound : ℕ
  deriving DecidableEq, Repr

/-- Pure-data overhead summary for Lemma 3 (`ModelSecure`), sharing `MultiSessionOverhead`. -/
abbrev CompositionOverhead := MultiSessionOverhead

/-- Pure-data overhead summary for the Main CLI theorem, sharing `MultiSessionOverhead`. -/
abbrev CliOverhead := MultiSessionOverhead

/-- Project Lemma 3 pure-data overhead directly from `(sc, advice, qp, res)`. -/
def CompositionOverhead.ofScenario {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {S : Setup} {ℓ : ℕ} (sc : CompositionScenario Pt S ℓ)
    (advice : CompositionAdvice) (qp : MultiSessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq advice qp)) : CompositionOverhead :=
  let b_ki := qp.b_ki S
  let T_ki := modelTimeKi S ℓ sc.qep qp.b qp.qStart qp.qs res.steps res.n
  { T_ki := T_ki
    T_prim := 3 * pqxdhTimeH S b_ki b_ki.q_ro T_ki (res.n + 2 ^ 18)
    T_sess := modelTimeSess S ℓ sc.qep qp.b qp.qStart qp.qs res.steps res.n
    D_B := ramLinkFactor * res.advice + advice.comp
    D_prim := ramLinkFactor * res.advice + advice.keyIndPrim
    D_sessH := ramLinkFactor * res.advice + advice.session
    cAdvK := modelAdvKMPrimCap S ℓ sc.qep qp.b qp.qStart qp.qs
    cSess := modelSessMPrimCap S ℓ sc.qep qp.b qp.qStart qp.qs
    addrBudget := (sc.machineReq advice qp).addrBudget res.steps res.n
    ioBound := res.ioBits }

/-- Project Main CLI pure-data overhead directly from `(sc, advice, qp, res)`. -/
def CliOverhead.ofScenario {kem : KemChoice} {S : Setup} {ℓ : ℕ} (sc : CliScenario kem S ℓ)
    (advice : CliAdvice) (qp : MultiSessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq advice qp)) : CliOverhead :=
  let b_ki := qp.b_ki S
  let T_ki := cliTimeKi S ℓ sc.qep qp.b qp.qStart qp.qs res.steps res.n
  { T_ki := T_ki
    T_prim := 3 * pqxdhTimeH S b_ki b_ki.q_ro T_ki (res.n + 2 ^ 18)
    T_sess := cliTimeSess S ℓ sc.qep qp.b qp.qStart qp.qs res.steps res.n
    D_B := ramLinkFactor * res.advice + advice.cli
    D_prim := ramLinkFactor * res.advice + advice.keyIndPrim
    D_sessH := ramLinkFactor * res.advice + advice.session
    cAdvK := cliAdvKMPrimCap S ℓ sc.qep qp.b qp.qStart qp.qs
    cSess := cliSessMPrimCap S ℓ sc.qep qp.b qp.qStart qp.qs
    addrBudget := (sc.machineReq advice qp).addrBudget res.steps res.n
    ioBound := res.ioBits }

/-! ## 4. Bridge & Monotonicity Theorems -/

/-- `SessionOverhead.ofScenario` matches every numeric field of `SessionScenario.overhead`. -/
theorem sessionOverhead_ofScenario_eq {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ} (sc : SessionScenario Pt ℓ) (advice : SessionAdvice)
    (qp : SessionQueryProfile) (res : AdmissibleBudget (sc.machineReq qp)) :
    let d := SessionOverhead.ofScenario sc advice qp res
    let ov := sc.overhead advice qp res
    d.T_sess = ov.T_H ∧ d.D_sessH = ov.D_H ∧ d.cSess = ov.primCap :=
  ⟨rfl, rfl, rfl⟩

/-- `CompositionOverhead.ofScenario` matches all 8 numeric fields of `CompositionScenario.overhead`. -/
theorem compositionOverhead_ofScenario_eq {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {S : Setup} {ℓ : ℕ} (sc : CompositionScenario Pt S ℓ)
    (advice : CompositionAdvice) (qp : MultiSessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq advice qp)) :
    let d := CompositionOverhead.ofScenario sc advice qp res
    let ov := sc.overhead advice qp res
    d.T_ki = ov.T_ki ∧ d.T_prim = ov.T_prim ∧ d.T_sess = ov.T_sess ∧
    d.D_B = ov.D_B ∧ d.D_prim = ov.D_prim ∧ d.D_sessH = ov.D_sessH ∧
    d.cAdvK = ov.cAdvK ∧ d.cSess = ov.cSess :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `CliOverhead.ofScenario` matches all 8 numeric fields of `CliScenario.overhead`. -/
theorem cliOverhead_ofScenario_eq {kem : KemChoice} {S : Setup} {ℓ : ℕ} (sc : CliScenario kem S ℓ)
    (advice : CliAdvice) (qp : MultiSessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq advice qp)) :
    let d := CliOverhead.ofScenario sc advice qp res
    let ov := sc.overhead advice qp res
    d.T_ki = ov.T_ki ∧ d.T_prim = ov.T_prim ∧ d.T_sess = ov.T_sess ∧
    d.D_B = ov.D_B ∧ d.D_prim = ov.D_prim ∧ d.D_sessH = ov.D_sessH ∧
    d.cAdvK = ov.cAdvK ∧ d.cSess = ov.cSess :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `ramTime` is monotone in abstract cost `c`, query count `q`, and wire bound `n`. -/
theorem ramTime_mono {c₁ c₂ q₁ q₂ n₁ n₂ : ℕ}
    (hc : c₁ ≤ c₂) (hq : q₁ ≤ q₂) (hn : n₁ ≤ n₂) :
    ramTime c₁ q₁ n₁ ≤ ramTime c₂ q₂ n₂ := by
  unfold ramTime
  have h1 : ramTimeK * c₁ ≤ ramTimeK * c₂ := Nat.mul_le_mul_left _ hc
  have h2 : (q₁ + 1) * (n₁ + 1) ≤ (q₂ + 1) * (n₂ + 1) :=
    Nat.mul_le_mul (Nat.add_le_add_right hq 1) (Nat.add_le_add_right hn 1)
  have h3 : ramQueryIOK * ((q₁ + 1) * (n₁ + 1)) ≤ ramQueryIOK * ((q₂ + 1) * (n₂ + 1)) :=
    Nat.mul_le_mul_left _ h2
  omega

/-- The split-aware PQXDH reduction time budget `pqxdhTimeH` at any offline-RO count
`q_off ≤ b.q_ro + b.q_roRoot` (covering both `KeyInd` at `b.q_ro` and `Auth1Key` at
`b.q_ro + b.q_roRoot`) is dominated by the split-aware addressability step budget
`pqxdhAddrBudget`. -/
theorem pqxdhTimeH_le_pqxdhAddrBudget (S : Setup) (b : QueryBudget) (q_off T_A nIO : ℕ)
    (hq : q_off ≤ b.q_ro + b.q_roRoot) :
    pqxdhTimeH S b q_off T_A nIO ≤ pqxdhAddrBudget S b T_A nIO := by
  unfold pqxdhAddrBudget pqxdhTimeH
  dsimp only
  have hSplit : stepCostBudgetSplitRAM S b q_off ≤
      stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot) := by
    unfold stepCostBudgetSplitRAM
    dsimp only
    have hMoff : min q_off b.q_total ≤ min (b.q_ro + b.q_roRoot) b.q_total := by omega
    have hLog : Nat.log 2 (min q_off b.q_total + 2 * min b.q_on b.q_total + 1) ≤
        Nat.log 2 (min (b.q_ro + b.q_roRoot) b.q_total + 2 * min b.q_on b.q_total + 1) :=
      Nat.log_mono_right (by omega)
    have hT1 : 2 ^ 10 * (min b.q_on b.q_total + min q_off b.q_total + 1) *
          (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) ≤
        2 ^ 10 * (min b.q_on b.q_total + min (b.q_ro + b.q_roRoot) b.q_total + 1) *
          (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    have hT2 : 2 ^ 13 * (min q_off b.q_total + min b.q_on b.q_total) *
          (Nat.log 2 (min q_off b.q_total + 2 * min b.q_on b.q_total + 1) + 1 + 4) ≤
        2 ^ 13 * (min (b.q_ro + b.q_roRoot) b.q_total + min b.q_on b.q_total) *
          (Nat.log 2 (min (b.q_ro + b.q_roRoot) b.q_total + 2 * min b.q_on b.q_total + 1) + 1 + 4) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    have hT3 : 2 ^ 13 * min q_off b.q_total * min b.q_on b.q_total ≤
        2 ^ 13 * min (b.q_ro + b.q_roRoot) b.q_total * min b.q_on b.q_total :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hMoff)
    omega
  have hc : min (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b q_off) ≤
      min (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) := by omega
  have h1 := ramTime_mono (q₁ := b.q_total) (q₂ := b.q_total) (n₁ := nIO) (n₂ := nIO) hc le_rfl le_rfl
  have h2 := Nat.mul_le_mul_right (nIO + 64) hc
  omega

/-- Monotonicity of `pqxdhDescH` in both reduction advice `D_red` and adversary advice `D_A`. -/
theorem pqxdhDescH_mono {D₁ D₂ A₁ A₂ : ℕ} (hD : D₁ ≤ D₂) (hA : A₁ ≤ A₂) :
    pqxdhDescH D₁ A₁ ≤ pqxdhDescH D₂ A₂ := by
  unfold pqxdhDescH
  have hMul : ramLinkFactor * A₁ ≤ ramLinkFactor * A₂ := Nat.mul_le_mul_left _ hA
  omega

/-- Monotonicity of `sessionDescH` in both reduction advice `D_sess` and adversary advice `D_A`. -/
theorem sessionDescH_mono {D₁ D₂ A₁ A₂ : ℕ} (hD : D₁ ≤ D₂) (hA : A₁ ≤ A₂) :
    sessionDescH D₁ A₁ ≤ sessionDescH D₂ A₂ := by
  unfold sessionDescH
  have hMul : ramLinkFactor * A₁ ≤ ramLinkFactor * A₂ := Nat.mul_le_mul_left _ hA
  omega

end Overhead

end MainSecurity.Complexity
