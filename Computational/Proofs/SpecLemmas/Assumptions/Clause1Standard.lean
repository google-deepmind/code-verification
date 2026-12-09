/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Complexity.ConcreteSecurity
public import Computational.Specifications.Composition.HeadlineClean
public import Computational.Specifications.LibsignalCli.HeadlineClean
import Computational.Proofs.SpecLemmas.Complexity.ConcreteSecurityLemmas
import Computational.Proofs.SpecLemmas.Complexity.TwoClauseLemmas

/-!
# Clause 1: Standard-Model Real-HKDF Handshake Assumption (`Clause1Standard`)

**Checked by Lean.** Layer 2 modular assumption module (`Computational/Specifications/Assumptions/`),
strictly additive and outside `Computational/Theorems/` closure. Its import closure contains only
`Complexity/*`, `Composition/HeadlineClean`, `LibsignalCli/HeadlineClean`, `MainSecurity/*`, and
Mathlib/VCVio — nothing from `Proofs/ReductionDsl/` or `Proofs/`.

## What Clause 1 Assumes (and Why It Needs Zero Random-Oracle Hypothesis)

Both Lemma 3 (`ModelSecureAt`) and the Main CLI theorem (`CliRunnerSecure` /
`CliBinaryCorrectAndSecure`) state their **Clause 1** bound directly against the protocol-level
real-HKDF handshake insecurity `InSecKeyInd1KeyRealMPrim`:

* **What the game gives the adversary:** an adversary `B : BoundedAdv (KeyIndAdversary S) b_ki`
  in `KeyIndMPrimRAMWithin` (`w`-bit Word-RAM, quad address bank `a < 4 * 2 ^ (w - 4)`, query wire
  cap `n_ki`, cumulative steps `T_ki`, description bits `D_B`, and up to `cAdvK` calls to
  `MPrimGA ℓ Pt = primSpec + sessPrimSpec ℓ Pt`) interacts with `pqxdhKeyIndImpl1KeyReal`
  (`Assumptions/KeyInd1KeyReal.lean`):
  1. single-scalar X25519/XEdDSA identities (`.initPrin`);
  2. **concrete** `MP.P.hkdfDerive96` on both handshake derivations and `.roQuery` (no lazy random
     oracle);
  3. `.revealDhSecrets` disabled (classical `-D DH` freshness regime).
* **Zero random-oracle heuristic & zero `ramWireMax` cap:** because `modelIface` and the real
  `libsignal-cli` ELF already run concrete HKDF-SHA256 (`P.hkdfDerive96`), Clause 1 never invokes
  `KeyIndRoSoundMPrimAt` (`DEV-CLI16`) and imposes **no** `res.n ≤ ramWireMax` wire ceiling.
  The factor `2` in `2 * InSecKeyInd1KeyRealMPrim` accounts for the two-sided real-to-ideal
  handshake key-replacement hop across promoted sessions.
-/

@[expose] public section

set_option autoImplicit false

namespace CryptoVerification.E2E.Abstract

open scoped ENNReal
open OracleComp OracleSpec
open MainSecurity MainSecurity.Complexity
open SignalPqxdh SignalPqxdh.Security.Abstract
open CryptoGames.RFC7748
open CryptoGames.LibsignalSession (GhostState)
open CryptoVerification.E2E CryptoVerification.SignalSession

/-! ## 1. Clause 1 parameter bundle & `HardnessClaim` wrapper -/

/-- Parameter tuple `(w, n_ki, T_ki, D_B, b_ki, cAdvK)` indexing Clause 1's standard-model
real-HKDF handshake insecurity `InSecKeyInd1KeyRealMPrim`. -/
structure Clause1Params where
  /-- Abstract Word-RAM word width `w`. -/
  w : ℕ
  /-- Handshake query wire-bit cap `n_ki` (unbounded above in Clause 1 — no `ramWireMax` cap). -/
  n_ki : ℕ
  /-- Intermediate `KeyInd` reduction step budget `T_ki`. -/
  T_ki : ℕ
  /-- Flat-linked Clause-1 advice budget `D_B = ramLinkFactor * D_A + D_stage`. -/
  D_B : ℕ
  /-- Intermediate `KeyInd` query budget `b_ki = keyIndReductionBudget S qStart b`. -/
  b_ki : QueryBudget
  /-- `MPrimGA` primitive-oracle call cap `cAdvK`. -/
  cAdvK : ℕ

/-- Extract `Clause1Params` from a Lemma 3 (`ModelSecure`) configuration. -/
def Clause1Params.ofComposition {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {S : Setup} {ℓ : ℕ}
    (sc : CompositionScenario Pt S ℓ) (advice : CompositionAdvice)
    (qp : MultiSessionQueryProfile) (res : AdmissibleBudget (sc.machineReq advice qp)) :
    Clause1Params where
  w := res.w
  n_ki := res.n
  T_ki := modelTimeKi S ℓ sc.qep qp.b qp.qStart qp.qs res.steps res.n
  D_B := ramLinkFactor * res.advice + advice.comp
  b_ki := qp.b_ki S
  cAdvK := modelAdvKMPrimCap S ℓ sc.qep qp.b qp.qStart qp.qs

/-- Extract `Clause1Params` from a Main CLI (`CliRunnerSecure`) configuration. -/
def Clause1Params.ofCli {kem : KemChoice} {S : Setup} {ℓ : ℕ}
    (sc : CliScenario kem S ℓ) (advice : CliAdvice)
    (qp : MultiSessionQueryProfile) (res : AdmissibleBudget (sc.machineReq advice qp)) :
    Clause1Params where
  w := res.w
  n_ki := res.n
  T_ki := cliTimeKi S ℓ sc.qep qp.b qp.qStart qp.qs res.steps res.n
  D_B := ramLinkFactor * res.advice + advice.cli
  b_ki := qp.b_ki S
  cAdvK := cliAdvKMPrimCap S ℓ sc.qep qp.b qp.qStart qp.qs

/-- Standard-model Clause-1 insecurity term `InSecKeyInd1KeyRealMPrim` evaluated at `p`. -/
noncomputable def Clause1Params.inSec {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (p : Clause1Params) (S : Setup) (MP : ModelPrimBundle ℓ Pt) : ℝ≥0∞ :=
  InSecKeyInd1KeyRealMPrim ℓ Pt S MP p.w p.n_ki p.T_ki p.D_B p.b_ki p.cAdvK

/-- Concrete `HardnessClaim` wrapping `p.inSec S MP ≤ eps` (zero random-oracle assumption). -/
noncomputable def Clause1Params.hardnessClaim {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (p : Clause1Params) (S : Setup) (MP : ModelPrimBundle ℓ Pt) (eps : ℝ≥0∞) :
    HardnessClaim.{0} where
  Adv := BoundedAdv (KeyIndAdversary S) p.b_ki
  admissible B := KeyIndMPrimRAMWithin ℓ Pt S MP p.w p.n_ki p.T_ki p.D_B p.b_ki.q_total p.cAdvK
    B.1.run
  advantage B := KeyInd1KeyRealAdvantage S MP.P B.1
  eps := eps

/-- The insecurity supremum of `p.hardnessClaim S MP eps` equals `p.inSec S MP` definitionally. -/
theorem Clause1Params.inSecOf_hardnessClaim {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (p : Clause1Params) (S : Setup) (MP : ModelPrimBundle ℓ Pt) (eps : ℝ≥0∞) :
    inSecOf (p.hardnessClaim S MP eps).admissible (p.hardnessClaim S MP eps).advantage =
      p.inSec S MP :=
  rfl

/-- `Clause1Params.ofComposition` recovers the composition overhead's `inSecKeyIndReal` term. -/
theorem Clause1Params.ofComposition_inSec_eq {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {S : Setup} {ℓ : ℕ}
    (sc : CompositionScenario Pt S ℓ) (advice : CompositionAdvice)
    (qp : MultiSessionQueryProfile) (res : AdmissibleBudget (sc.machineReq advice qp)) :
    (Clause1Params.ofComposition sc advice qp res).inSec S sc.primBundle =
      (sc.overhead advice qp res).inSecKeyIndReal :=
  rfl

/-- `Clause1Params.ofCli` recovers the CLI overhead's `inSecKeyIndReal` term. -/
theorem Clause1Params.ofCli_inSec_eq {kem : KemChoice} {S : Setup} {ℓ : ℕ}
    (sc : CliScenario kem S ℓ) (advice : CliAdvice)
    (qp : MultiSessionQueryProfile) (res : AdmissibleBudget (sc.machineReq advice qp)) :
    (Clause1Params.ofCli sc advice qp res).inSec S (kem.modelPrimsBundle ℓ) =
      (sc.overhead advice qp res).inSecKeyIndReal :=
  rfl

/-! ## 2. Direct projections tying Clause 1 to `TwoClauseSecurity.standardModel` -/

/-- Projection of standard-model Clause 1 from `TwoClauseSecurity` with zero wire-cap or
random-oracle soundness premise. -/
theorem twoClause_clause1_bound
    {adv commonTerms realKeyIndTerm roPrimTerm : ℝ≥0∞}
    {roSound : ℝ≥0∞ → Prop} {wireBits : ℕ}
    (hTC : TwoClauseSecurity adv commonTerms realKeyIndTerm roPrimTerm roSound wireBits) :
    adv ≤ 2 * realKeyIndTerm + commonTerms :=
  hTC.standardModel

/-- Concrete instantiation of `TwoClauseSecurity.standardModel`: if the Clause-1 real-HKDF
hardness claim holds at `eps`, then `adv ≤ 2 * eps + commonTerms` (no ROM hypothesis). -/
theorem twoClause_clause1_of_holds {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {S : Setup} {MP : ModelPrimBundle ℓ Pt}
    {p : Clause1Params} {adv commonTerms roPrimTerm eps : ℝ≥0∞}
    {roSound : ℝ≥0∞ → Prop} {wireBits : ℕ}
    (hTC : TwoClauseSecurity adv commonTerms (p.inSec S MP) roPrimTerm roSound wireBits)
    (hHolds : (p.hardnessClaim S MP eps).Holds) :
    adv ≤ 2 * eps + commonTerms :=
  hTC.standardModel.trans (add_le_add_left (mul_le_mul_right hHolds 2) commonTerms)

/-- Contrapositive refutation for Clause 1 alone: any attack beating `2 * eps + commonTerms`
directly witnesses an explicit admissible Word-RAM adversary breaking real-HKDF PQXDH beyond
`eps` (zero ROM caveat). -/
theorem twoClause_clause1_attack_breaks {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {S : Setup} {MP : ModelPrimBundle ℓ Pt}
    {p : Clause1Params} {adv commonTerms roPrimTerm eps : ℝ≥0∞}
    {roSound : ℝ≥0∞ → Prop} {wireBits : ℕ}
    (hTC : TwoClauseSecurity adv commonTerms (p.inSec S MP) roPrimTerm roSound wireBits)
    (hAttack : 2 * eps + commonTerms < adv) :
    (p.hardnessClaim S MP eps).Broken := by
  rw [← Computational.Proofs.SpecLemmas.Complexity.ConcreteSecurityLemmas.not_holds_iff_broken]
  intro hHolds
  exact not_lt_of_ge (twoClause_clause1_of_holds hTC hHolds) hAttack

/-- Direct standard-model Clause 1 projection from Lemma 3 (`ModelSecureAt`), requiring neither
`res.n ≤ ramWireMax` nor any `KeyIndRoSoundMPrimAt` hypothesis. -/
theorem modelSecure_clause1 {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {advice : CompositionAdvice} {S : Setup} {ℓ : ℕ}
    (hSec : ModelSecureAt (Pt := Pt) advice S ℓ)
    (sc : CompositionScenario Pt S ℓ) (qp : MultiSessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq advice qp))
    (A : OracleComp (composedSpec S ℓ (GhostState Bytes)) Bool)
    (hBnd : qp.BoundsModel A)
    (hCoins : ModelHonestSendCoins A)
    (hRAM : res.RealizesBudget (BhGA S ℓ) sc.gameAnsBudget qp.qTot (modelAdvRun A)) :
    let ov := sc.overhead advice qp res
    sc.composedAdvantage A ≤
      2 * (Clause1Params.ofComposition sc advice qp res).inSec S sc.primBundle +
        (ov.sessionBoundSum + sc.spqrKemFailTerm qp) :=
  (hSec sc qp res A hBnd hCoins hRAM).standardModel

/-- Direct standard-model Clause 1 projection from the Main CLI headline (`CliRunnerSecure`),
requiring neither `res.n ≤ ramWireMax` nor any `KeyIndRoSoundMPrimAt` hypothesis. -/
theorem cliRunnerSecure_clause1 {advice : CliAdvice} {kem : KemChoice}
    {run : CliRun} {exc? : Option (Inputs → Prop)} {S : Setup} {ℓ : ℕ}
    (hSec : CliRunnerSecure advice kem run exc? S ℓ)
    (sc : CliScenario kem S ℓ) (qp : MultiSessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq advice qp))
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hBnd : qp.BoundsCli A)
    (hCoins : CliHonestSendCoins A)
    (hRAM : res.RealizesBudget (BhCliGA S ℓ) sc.gameAnsBudget qp.qTot
      (cliGameAdversaryReassoc A)) :
    let ov := sc.overhead advice qp res
    sc.advantage run A ≤
      2 * (Clause1Params.ofCli sc advice qp res).inSec S (kem.modelPrimsBundle ℓ) +
        (ov.sessionBoundSum + sc.kemFailureTerms qp + sc.excusedAbortTerm run exc? A) :=
  (hSec sc qp res A hBnd hCoins hRAM).standardModel

end CryptoVerification.E2E.Abstract
