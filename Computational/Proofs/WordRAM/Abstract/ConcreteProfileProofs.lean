/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Complexity.ConcreteSecurity
public import Computational.Specifications.Complexity.HeadlineConcrete
public import Computational.Specifications.Complexity.NonVacuity
public import Computational.Specifications.Pqxdh.Security.HeadlineClean
public import Computational.Specifications.LibsignalCli.HeadlineClean
public import Computational.Specifications.LibsignalCli.HeadlineKeygenClean
public import Computational.Specifications.LibsignalCli.ConcreteProfiles
public import Computational.Specifications.LibsignalCli.ConcreteProfilesPreKeygen
public import Computational.Proofs.WordRAM.Abstract.HeadlineConcreteProofs -- proof-setup: allow-public-import

/-!
# Concrete `(t, ε) → (t', ε')` Combinator Proofs & Parameter Non-Vacuity Witnesses

**Checked by Lean.** Proof-side companion to `Computational/Specifications/LibsignalCli/ConcreteProfiles.lean`:
contains the Lemma 1a (`PqxdhKeyIndSecure`) concrete combinators, `keygen`-backed and pre-`keygen`
Main CLI Clause 1 & Clause 2 forward/refutation combinator theorems
(`cliKeygen_concrete_secure_clause*`, `cliKeygen_attack_breaks_clause*`, `cliBinaryKeygen_*`,
`cli_concrete_secure_clause*`, `cli_attack_breaks_clause*`), and concrete `w = 64` / `w = 96`
parameter non-vacuity witnesses (`keygenSmallSetup`, `keygenSmallCliBudget64`, `keygenTeamSetup`,
`keygenTeamCliBudget96`, `smallSetup`, `smallCliBudget64`, `moderateTeamSetup`,
`moderateTeamCliBudget96`), keeping `LibsignalCli/ConcreteProfiles.lean` strictly limited to the
promoted theorem statements.
-/

public section

set_option autoImplicit false

open scoped BigOperators ENNReal
open OracleComp OracleSpec

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto maxForwardJumps)
open CryptoGames.RFC7748 (X25519Pt)
open CryptoVerification.E2E (CliGameAdversary CliHonestSendCoins SetupMatchesKeygen bhAdapterCostBudget bhAdapterCostBudgetByKind bhE2ECostBudget bhE2ECostBudgetByKindN bhE2ECostBudgetMin bhE2ECostBudgetMin_le_unsplit cliGameAdversaryReassoc keyIndReductionBudget)
open CryptoVerification.E2E.Abstract (BhCliGA BhKeygenCliGA CliKeygenRunnerSecure CliOverhead CliRunnerSecure CliScenario InSecGapDhMPrim InSecGapSigMPrim InSecKemShCrMPrim InSecKeyInd1KeyRealMPrim KemChoice KeygenCliOverhead KeygenCliScenario ModelPrimBundle MultiSessionQueryProfile SessInSecValues cliAdapterStepCostMin cliAddrBudget cliKeygenAdapterStepCostMin cliKeygenAddrBudget cliKeygenTimeAdapted cliKeygenWireMin cliTimeAdapted cliWireMin evalSessMPrimInSecs fsRatchetCostBudgetA keygenModelPrimsBundle modelAddrBudget ratchetCostBudgetA ratchetFsAdapterBudgetA sessionAbstractBound sessionAnsSlack sessionCostSum sessionGameAnsBound sessionIOBound sessionPrimCap sessionStepTimeMax sessionTimeH spkHopBudgetA spkLeakRedUBudgetA)
open CryptoVerification.LibsignalCli.Abstract (CliBinaryCorrectAndSecure CliBinaryKeygenSecure)
open CryptoVerification.LibsignalCli.Concrete (CliBinaryAttackBreaksClause1 CliBinaryAttackBreaksClause2 CliBinaryConcreteSecureClause1 CliBinaryConcreteSecureClause2 PqxdhMPrimConcreteAssumptions SessionMPrimConcreteAssumptions chainPrgMPrimClaim ckaMPrimClaim gapDhMPrimClaim gapSigMPrimClaim kemShCrMPrimClaim keyIndRealMPrimClaim)
open CryptoVerification.SignalSession (CliRun Inputs)
open MainSecurity (BitCodec Fits linkOverhead ramLinkFactor)
open MainSecurity.Complexity (AdmissibleBudget CliAdvice HardnessClaim MachineReq WeightedTerm attack_breaks_some_claim concrete_bound_of_hardness inSecOf inSecOf_ulift ramWidthOK_iff_lt_pow weightedEpsSum weightedInSecSum weightedInSecSum_le_weightedEpsSum)
open MainSecurity.RAMBound (RAMWidthOK ramQueryIOK ramTime ramTime0 ramTimeK ramWireMax)
open SignalPqxdh (BoundedAdv KeyIndAdversary Primitives QueryBudget Setup authMaxWireLen keyIndSpec pqxdhKeyIndBoundActive)
open SignalPqxdh.Security (gdhPrimQueryBudget gdhQueryBudget pqxdhKeyIndAdvantageBoundActiveδ primQueryBudget stepCostBudgetRAM stepCostBudgetSplitRAM)
open SignalPqxdh.Security.Abstract (InSecGapDh InSecGapSig InSecKemShCr PqxdhKeyIndOverhead PqxdhKeyIndSecureAt PqxdhScenario SetupFits32 pqxdhAddrBudget pqxdhKeyIndMachineReq pqxdhKeyIndOverhead pqxdhTimeH)

namespace Computational.Proofs.WordRAM.Abstract.ConcreteProfileProofs


/-! ## 1. Standalone PQXDH `HardnessClaim` constructors and Lemma 1a `(t, ε) → (t', ε')` -/

/-- Concrete `HardnessClaim` wrapping `InSecGapSig P w T D q_sig q_ddh q_prim ≤ eps`
(alias of `HeadlineConcreteProofs.gapSigClaim`). -/
noncomputable abbrev gapSigClaim (P : Primitives) (w T D q_sig q_ddh q_prim : ℕ) (eps : ℝ≥0∞) :
    HardnessClaim.{0} :=
  HeadlineConcreteProofs.gapSigClaim P w T D q_sig q_ddh q_prim eps

/-- Concrete `HardnessClaim` wrapping `InSecKemShCr P w T D q_prim ≤ eps`
(alias of `HeadlineConcreteProofs.kemShCrClaim`). -/
noncomputable abbrev kemShCrClaim (P : Primitives) (w T D q_prim : ℕ) (eps : ℝ≥0∞) :
    HardnessClaim.{1} :=
  HeadlineConcreteProofs.kemShCrClaim P w T D q_prim eps

/-- Concrete `HardnessClaim` wrapping `InSecGapDh P w T D q_ddh q_sig q_prim ≤ eps`
(alias of `HeadlineConcreteProofs.gapDhClaim`). -/
noncomputable abbrev gapDhClaim (P : Primitives) (w T D q_ddh q_sig q_prim : ℕ) (eps : ℝ≥0∞) :
    HardnessClaim.{0} :=
  HeadlineConcreteProofs.gapDhClaim P w T D q_ddh q_sig q_prim eps

theorem inSecOf_gapSigClaim (P : Primitives) (w T D q_sig q_ddh q_prim : ℕ) (eps : ℝ≥0∞) :
    inSecOf (gapSigClaim P w T D q_sig q_ddh q_prim eps).admissible
        (gapSigClaim P w T D q_sig q_ddh q_prim eps).advantage =
      InSecGapSig P w T D q_sig q_ddh q_prim :=
  HeadlineConcreteProofs.inSecOf_gapSigClaim P w T D q_sig q_ddh q_prim eps

theorem inSecOf_kemShCrClaim (P : Primitives) (w T D q_prim : ℕ) (eps : ℝ≥0∞) :
    inSecOf (kemShCrClaim P w T D q_prim eps).admissible
        (kemShCrClaim P w T D q_prim eps).advantage =
      InSecKemShCr P w T D q_prim :=
  HeadlineConcreteProofs.inSecOf_kemShCrClaim P w T D q_prim eps

theorem inSecOf_gapDhClaim (P : Primitives) (w T D q_ddh q_sig q_prim : ℕ) (eps : ℝ≥0∞) :
    inSecOf (gapDhClaim P w T D q_ddh q_sig q_prim eps).admissible
        (gapDhClaim P w T D q_ddh q_sig q_prim eps).advantage =
      InSecGapDh P w T D q_ddh q_sig q_prim :=
  HeadlineConcreteProofs.inSecOf_gapDhClaim P w T D q_ddh q_sig q_prim eps

/-- Union-bound multiplier on `GapSig` in `pqxdhKeyIndBoundActive`
(alias of `HeadlineConcreteProofs.keyIndActiveSigCoeff`). -/
noncomputable abbrev pqxdhSigCoeff (S : Setup) (q_on : ℕ) : ℝ≥0∞ :=
  HeadlineConcreteProofs.keyIndActiveSigCoeff S q_on

/-- Union-bound multiplier on `KemShCr` in `pqxdhKeyIndBoundActive`
(alias of `HeadlineConcreteProofs.keyIndActiveKemShCrCoeff`). -/
noncomputable abbrev pqxdhKemShCrCoeff (S : Setup) (q_on : ℕ) : ℝ≥0∞ :=
  HeadlineConcreteProofs.keyIndActiveKemShCrCoeff S q_on

/-- Union-bound multiplier on `GapDh` in `pqxdhKeyIndBoundActive`
(alias of `HeadlineConcreteProofs.keyIndActiveGapDhCoeff`). -/
noncomputable abbrev pqxdhGapDhCoeff (S : Setup) (q_on : ℕ) : ℝ≥0∞ :=
  HeadlineConcreteProofs.keyIndActiveGapDhCoeff S q_on

/-- Statistical collision + KEM decapsulation-failure tail of `pqxdhKeyIndAdvantageBoundActiveδ`
(alias of `HeadlineConcreteProofs.keyIndActiveStatTerm`). -/
noncomputable abbrev pqxdhStatTerm (S : Setup) (q_on : ℕ) (δ : ℝ≥0∞) : ℝ≥0∞ :=
  HeadlineConcreteProofs.keyIndActiveStatTerm S q_on δ

private theorem pqxdhBoundActiveδ_eq_weighted
    (S : Setup) (q_on : ℕ) (δ eSig eKem eDh : ℝ≥0∞) :
    pqxdhSigCoeff S q_on * eSig +
        (pqxdhKemShCrCoeff S q_on * eKem +
          (pqxdhGapDhCoeff S q_on * eDh + 0)) +
        pqxdhStatTerm S q_on δ =
      pqxdhKeyIndAdvantageBoundActiveδ S q_on δ eSig eKem eDh := by
  simp only [pqxdhKeyIndAdvantageBoundActiveδ, pqxdhKeyIndBoundActive,
    pqxdhSigCoeff, pqxdhKemShCrCoeff, pqxdhGapDhCoeff, pqxdhStatTerm,
    HeadlineConcreteProofs.keyIndActiveSigCoeff, HeadlineConcreteProofs.keyIndActiveKemShCrCoeff,
    HeadlineConcreteProofs.keyIndActiveGapDhCoeff, HeadlineConcreteProofs.keyIndActiveStatTerm, add_zero]
  ac_rfl

/-- Concrete `(t, ε)` primitive hardness thresholds `(epsSig, epsKemShCr, epsGapDh)` for Lemma 1a
(`PqxdhKeyIndSecure`). -/
structure PqxdhConcreteAssumptions where
  /-- Claimed upper bound on `InSecGapSig` at the Lemma 1a reduction budget. -/
  epsSig : ℝ≥0∞
  /-- Claimed upper bound on `InSecKemShCr` at `(2 * T_H, D_H)`. -/
  epsKemShCr : ℝ≥0∞
  /-- Claimed upper bound on `InSecGapDh` at the Lemma 1a reduction budget. -/
  epsGapDh : ℝ≥0∞

namespace PqxdhConcreteAssumptions

/-- Standalone `GapSig` hardness claim at `(sc, b, res, ov)`. -/
@[expose] noncomputable def sigClaim {S : Setup} (a : PqxdhConcreteAssumptions)
    (sc : PqxdhScenario S) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhKeyIndMachineReq S b)) (ov : PqxdhKeyIndOverhead) :
    HardnessClaim.{0} :=
  gapSigClaim sc.P res.w ov.primSteps ov.primAdvice
    (2 * min S.N_spk_tot S.N_recv) (gdhQueryBudget S b) (gdhPrimQueryBudget S b) a.epsSig

/-- Standalone `KemShCr` hardness claim at `(sc, b, res, ov)` (2-stage step budget `2 * T_H`). -/
@[expose] noncomputable def kemClaim {S : Setup} (a : PqxdhConcreteAssumptions)
    (sc : PqxdhScenario S) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhKeyIndMachineReq S b)) (ov : PqxdhKeyIndOverhead) :
    HardnessClaim.{1} :=
  kemShCrClaim sc.P res.w (2 * ov.primSteps) ov.primAdvice (primQueryBudget S b) a.epsKemShCr

/-- Standalone `GapDh` hardness claim at `(sc, b, res, ov)`. -/
@[expose] noncomputable def dhClaim {S : Setup} (a : PqxdhConcreteAssumptions)
    (sc : PqxdhScenario S) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhKeyIndMachineReq S b)) (ov : PqxdhKeyIndOverhead) :
    HardnessClaim.{0} :=
  gapDhClaim sc.P res.w ov.primSteps ov.primAdvice
    (gdhQueryBudget S b) (2 * min S.N_spk_tot S.N_recv) (gdhPrimQueryBudget S b) a.epsGapDh

/-- The 3 weighted primitive terms of Lemma 1a packaged as `List WeightedTerm.{1}`. -/
@[expose] noncomputable def weightedTerms {S : Setup} (a : PqxdhConcreteAssumptions)
    (sc : PqxdhScenario S) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhKeyIndMachineReq S b)) (ov : PqxdhKeyIndOverhead) :
    List WeightedTerm.{1} :=
  [ ⟨pqxdhSigCoeff S b.q_on, (a.sigClaim sc b res ov).ulift.{1}⟩,
    ⟨pqxdhKemShCrCoeff S b.q_on, a.kemClaim sc b res ov⟩,
    ⟨pqxdhGapDhCoeff S b.q_on, (a.dhClaim sc b res ov).ulift.{1}⟩ ]

/-- All 3 standalone primitive `(t, ε)` assumptions hold. -/
@[expose] def Holds {S : Setup} (a : PqxdhConcreteAssumptions)
    (sc : PqxdhScenario S) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhKeyIndMachineReq S b)) (ov : PqxdhKeyIndOverhead) : Prop :=
  (a.sigClaim sc b res ov).Holds ∧
    (a.kemClaim sc b res ov).Holds ∧
    (a.dhClaim sc b res ov).Holds

/-- At least one of `GapSig`, `KemShCr`, or `GapDh` is broken by an explicit admissible Word-RAM
adversary strictly exceeding its claimed `ε_i`. -/
@[expose] def AnyBroken {S : Setup} (a : PqxdhConcreteAssumptions)
    (sc : PqxdhScenario S) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhKeyIndMachineReq S b)) (ov : PqxdhKeyIndOverhead) : Prop :=
  (a.sigClaim sc b res ov).Broken ∨
    (a.kemClaim sc b res ov).Broken ∨
    (a.dhClaim sc b res ov).Broken

/-- Closed-form target bound `pqxdhKeyIndAdvantageBoundActiveδ` at `(epsSig, epsKemShCr, epsGapDh)`. -/
@[expose] noncomputable def totalBound {S : Setup} (a : PqxdhConcreteAssumptions)
    (sc : PqxdhScenario S) (b : QueryBudget) : ℝ≥0∞ :=
  pqxdhKeyIndAdvantageBoundActiveδ S b.q_on sc.δ_kem a.epsSig a.epsKemShCr a.epsGapDh

theorem weightedInSecSum_add_stat {S : Setup} (a : PqxdhConcreteAssumptions)
    (sc : PqxdhScenario S) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhKeyIndMachineReq S b)) (ov : PqxdhKeyIndOverhead) :
    weightedInSecSum (a.weightedTerms sc b res ov) + pqxdhStatTerm S b.q_on sc.δ_kem =
      sc.keyIndInSecBound b res ov := by
  simp only [weightedTerms, weightedInSecSum, MainSecurity.Complexity.HardnessClaim.ulift, inSecOf_ulift,
    sigClaim, kemClaim, dhClaim,
    inSecOf_gapSigClaim, inSecOf_kemShCrClaim, inSecOf_gapDhClaim]
  exact pqxdhBoundActiveδ_eq_weighted S b.q_on sc.δ_kem _ _ _

theorem weightedEpsSum_add_stat {S : Setup} (a : PqxdhConcreteAssumptions)
    (sc : PqxdhScenario S) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhKeyIndMachineReq S b)) (ov : PqxdhKeyIndOverhead) :
    weightedEpsSum (a.weightedTerms sc b res ov) + pqxdhStatTerm S b.q_on sc.δ_kem =
      a.totalBound sc b := by
  simp only [weightedTerms, weightedEpsSum, MainSecurity.Complexity.HardnessClaim.ulift, sigClaim, kemClaim, dhClaim,
    gapSigClaim, kemShCrClaim, gapDhClaim, HeadlineConcreteProofs.gapSigClaim,
    HeadlineConcreteProofs.kemShCrClaim, HeadlineConcreteProofs.gapDhClaim, totalBound]
  exact pqxdhBoundActiveδ_eq_weighted S b.q_on sc.δ_kem a.epsSig a.epsKemShCr a.epsGapDh

end PqxdhConcreteAssumptions

/-- **Lemma 1a forward concrete `(t, ε) → (t', ε')` security theorem:**
if `PqxdhKeyIndSecureAt D_red S` holds, all 3 standalone primitive `(t, ε)` assumptions
(`GapSig`, `KemShCr`, `GapDh`) hold at `(T_H, D_H)`, and `assump.totalBound sc b ≤ epsTarget`,
then every admissible Word-RAM adversary `A` achieves `KeyInd1KeyRoAdvantage ≤ epsTarget`. -/
theorem pqxdhKeyInd_concrete_secure {D_red : ℕ} {S : Setup}
    (hSec : PqxdhKeyIndSecureAt D_red S)
    (sc : PqxdhScenario S) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhKeyIndMachineReq S b))
    (hWire : res.n ≤ ramWireMax)
    (assump : PqxdhConcreteAssumptions)
    {epsTarget : ℝ≥0∞}
    (hHolds : assump.Holds sc b res (pqxdhKeyIndOverhead D_red S b res))
    (hBudget : assump.totalBound sc b ≤ epsTarget) :
    ∀ (A : BoundedAdv (KeyIndAdversary S) b),
      res.Realizes (keyIndSpec S) res.n b.q_total A.1.run →
      sc.keyIndRoAdvantage A.1 ≤ epsTarget := by
  intro A hRAM
  let ov := pqxdhKeyIndOverhead D_red S b res
  have hRed :
      sc.keyIndRoAdvantage A.1 ≤
        weightedInSecSum (assump.weightedTerms sc b res ov) + pqxdhStatTerm S b.q_on sc.δ_kem := by
    rw [assump.weightedInSecSum_add_stat sc b res ov]
    exact hSec sc b res hWire A hRAM
  have hBudget' :
      weightedEpsSum (assump.weightedTerms sc b res ov) + pqxdhStatTerm S b.q_on sc.δ_kem ≤
        epsTarget := by
    rw [assump.weightedEpsSum_add_stat sc b res ov]
    exact hBudget
  refine concrete_bound_of_hardness hRed ?_ hBudget'
  intro t ht
  simp only [PqxdhConcreteAssumptions.weightedTerms, List.mem_cons, List.not_mem_nil,
    or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact (MainSecurity.Complexity.HardnessClaim.ulift_holds_iff _).mpr hHolds.1
  · exact hHolds.2.1
  · exact (MainSecurity.Complexity.HardnessClaim.ulift_holds_iff _).mpr hHolds.2.2

/-- **Lemma 1a contrapositive refutation theorem (attack-based disproof contract):**
any admissible Word-RAM adversary `A` achieving `epsTarget < KeyInd1KeyRoAdvantage` (where
`assump.totalBound sc b ≤ epsTarget`) witnesses an explicit admissible Word-RAM adversary breaking
`GapSig`, `KemShCr`, or `GapDh` strictly beyond its claimed `ε_i`. -/
theorem pqxdhKeyInd_attack_breaks_assumption {D_red : ℕ} {S : Setup}
    (hSec : PqxdhKeyIndSecureAt D_red S)
    (sc : PqxdhScenario S) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhKeyIndMachineReq S b))
    (hWire : res.n ≤ ramWireMax)
    (assump : PqxdhConcreteAssumptions)
    {epsTarget : ℝ≥0∞}
    (hBudget : assump.totalBound sc b ≤ epsTarget)
    (A : BoundedAdv (KeyIndAdversary S) b)
    (hRAM : res.Realizes (keyIndSpec S) res.n b.q_total A.1.run)
    (hAttack : epsTarget < sc.keyIndRoAdvantage A.1) :
    assump.AnyBroken sc b res (pqxdhKeyIndOverhead D_red S b res) := by
  let ov := pqxdhKeyIndOverhead D_red S b res
  have hRed :
      sc.keyIndRoAdvantage A.1 ≤
        weightedInSecSum (assump.weightedTerms sc b res ov) + pqxdhStatTerm S b.q_on sc.δ_kem := by
    rw [assump.weightedInSecSum_add_stat sc b res ov]
    exact hSec sc b res hWire A hRAM
  have hBudget' :
      weightedEpsSum (assump.weightedTerms sc b res ov) + pqxdhStatTerm S b.q_on sc.δ_kem ≤
        epsTarget := by
    rw [assump.weightedEpsSum_add_stat sc b res ov]
    exact hBudget
  rcases attack_breaks_some_claim hRed hBudget' hAttack with ⟨t, ht, hBreak⟩
  simp only [PqxdhConcreteAssumptions.weightedTerms, List.mem_cons, List.not_mem_nil,
    or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact Or.inl ((MainSecurity.Complexity.HardnessClaim.ulift_broken_iff _).mp hBreak)
  · exact Or.inr (Or.inl hBreak)
  · exact Or.inr (Or.inr ((MainSecurity.Complexity.HardnessClaim.ulift_broken_iff _).mp hBreak))


/-! ## 2. `MPrimGA` `inSecOf` & assumption-bundle helper lemmas -/

theorem inSecOf_keyIndRealMPrimClaim (ℓ : ℕ) (Pt : Type)
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (MP : ModelPrimBundle ℓ Pt)
    (w n_ki T D : ℕ) (b : QueryBudget) (q_mprim : ℕ) (eps : ℝ≥0∞) :
    inSecOf (keyIndRealMPrimClaim ℓ Pt S MP w n_ki T D b q_mprim eps).admissible
        (keyIndRealMPrimClaim ℓ Pt S MP w n_ki T D b q_mprim eps).advantage =
      InSecKeyInd1KeyRealMPrim ℓ Pt S MP w n_ki T D b q_mprim :=
  rfl


theorem inSecOf_gapSigMPrimClaim (ℓ : ℕ) (Pt : Type)
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimBundle ℓ Pt) (w T D q_sig q_ddh q_prim q_sess : ℕ) (eps : ℝ≥0∞) :
    inSecOf (gapSigMPrimClaim ℓ Pt MP w T D q_sig q_ddh q_prim q_sess eps).admissible
        (gapSigMPrimClaim ℓ Pt MP w T D q_sig q_ddh q_prim q_sess eps).advantage =
      InSecGapSigMPrim ℓ Pt MP w T D q_sig q_ddh q_prim q_sess :=
  HeadlineConcreteProofs.inSecOf_modelGapSigMPrimClaim ℓ Pt MP w T D q_sig q_ddh q_prim q_sess eps

theorem inSecOf_kemShCrMPrimClaim (ℓ : ℕ) (Pt : Type)
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimBundle ℓ Pt) (w T D q_prim q_sess : ℕ) (eps : ℝ≥0∞) :
    inSecOf (kemShCrMPrimClaim ℓ Pt MP w T D q_prim q_sess eps).admissible
        (kemShCrMPrimClaim ℓ Pt MP w T D q_prim q_sess eps).advantage =
      InSecKemShCrMPrim ℓ Pt MP w T D q_prim q_sess :=
  HeadlineConcreteProofs.inSecOf_modelKemShCrMPrimClaim ℓ Pt MP w T D q_prim q_sess eps

theorem inSecOf_gapDhMPrimClaim (ℓ : ℕ) (Pt : Type)
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimBundle ℓ Pt) (w T D q_ddh q_sig q_prim q_sess : ℕ) (eps : ℝ≥0∞) :
    inSecOf (gapDhMPrimClaim ℓ Pt MP w T D q_ddh q_sig q_prim q_sess eps).admissible
        (gapDhMPrimClaim ℓ Pt MP w T D q_ddh q_sig q_prim q_sess eps).advantage =
      InSecGapDhMPrim ℓ Pt MP w T D q_ddh q_sig q_prim q_sess :=
  HeadlineConcreteProofs.inSecOf_modelGapDhMPrimClaim ℓ Pt MP w T D q_ddh q_sig q_prim q_sess eps


/-- The 3 weighted Clause-2 PQXDH `MPrim` terms packaged as `List WeightedTerm.{1}`. -/
@[expose] noncomputable def pqxdhMPrimWeightedTerms {kem : KemChoice} {S : Setup} {ℓ : ℕ}
    (a : PqxdhMPrimConcreteAssumptions) (qp : MultiSessionQueryProfile)
    (w : ℕ) (ov : CliOverhead) : List WeightedTerm.{1} :=
  let b_ki := qp.b_ki S
  [ ⟨pqxdhSigCoeff S b_ki.q_on, (a.sigClaim (kem := kem) (S := S) (ℓ := ℓ) qp w ov).ulift.{1}⟩,
    ⟨pqxdhKemShCrCoeff S b_ki.q_on, a.kemClaim (kem := kem) (S := S) (ℓ := ℓ) qp w ov⟩,
    ⟨pqxdhGapDhCoeff S b_ki.q_on, (a.dhClaim (kem := kem) (S := S) (ℓ := ℓ) qp w ov).ulift.{1}⟩ ]


theorem pqxdhMPrim_weightedInSecSum_add_stat {kem : KemChoice} {S : Setup} {ℓ : ℕ}
    (a : PqxdhMPrimConcreteAssumptions) (advice : CliAdvice) (sc : CliScenario kem S ℓ)
    (qp : MultiSessionQueryProfile) (res : AdmissibleBudget (sc.machineReq advice qp)) :
    let ov := sc.overhead advice qp res
    weightedInSecSum (pqxdhMPrimWeightedTerms a (kem := kem) (S := S) (ℓ := ℓ) qp res.w ov) +
        pqxdhStatTerm S (qp.b_ki S).q_on sc.δ_kem =
      ov.pqxdhPrimBound := by
  simp only [pqxdhMPrimWeightedTerms, weightedInSecSum, MainSecurity.Complexity.HardnessClaim.ulift, inSecOf_ulift,
    CryptoVerification.LibsignalCli.Concrete.PqxdhMPrimConcreteAssumptions.sigClaim, CryptoVerification.LibsignalCli.Concrete.PqxdhMPrimConcreteAssumptions.kemClaim, CryptoVerification.LibsignalCli.Concrete.PqxdhMPrimConcreteAssumptions.dhClaim, CryptoVerification.E2E.Abstract.CliScenario.overhead,
    inSecOf_gapSigMPrimClaim, inSecOf_kemShCrMPrimClaim, inSecOf_gapDhMPrimClaim]
  exact pqxdhBoundActiveδ_eq_weighted S (qp.b_ki S).q_on sc.δ_kem _ _ _

theorem pqxdhMPrim_weightedEpsSum_add_stat {kem : KemChoice} {S : Setup} {ℓ : ℕ}
    (a : PqxdhMPrimConcreteAssumptions) (sc : CliScenario kem S ℓ)
    (qp : MultiSessionQueryProfile) (w : ℕ) (ov : CliOverhead) :
    weightedEpsSum (pqxdhMPrimWeightedTerms a (kem := kem) (S := S) (ℓ := ℓ) qp w ov) +
        pqxdhStatTerm S (qp.b_ki S).q_on sc.δ_kem =
      a.totalBound sc qp := by
  simp only [pqxdhMPrimWeightedTerms, weightedEpsSum, MainSecurity.Complexity.HardnessClaim.ulift, CryptoVerification.LibsignalCli.Concrete.PqxdhMPrimConcreteAssumptions.sigClaim, CryptoVerification.LibsignalCli.Concrete.PqxdhMPrimConcreteAssumptions.kemClaim, CryptoVerification.LibsignalCli.Concrete.PqxdhMPrimConcreteAssumptions.dhClaim,
    gapSigMPrimClaim, kemShCrMPrimClaim, gapDhMPrimClaim, MainSecurity.Complexity.HeadlineConcrete.modelGapSigMPrimClaim,
    MainSecurity.Complexity.HeadlineConcrete.modelKemShCrMPrimClaim, MainSecurity.Complexity.HeadlineConcrete.modelGapDhMPrimClaim, CryptoVerification.LibsignalCli.Concrete.PqxdhMPrimConcreteAssumptions.totalBound]
  exact pqxdhBoundActiveδ_eq_weighted S (qp.b_ki S).q_on sc.δ_kem a.epsSig a.epsKemShCr a.epsGapDh


section SessionMPrimClaimLemmas

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]

theorem inSecOf_ckaMPrimClaim (MP : ModelPrimBundle ℓ Pt) (qep q w T D q_mprim : ℕ) (eps : ℝ≥0∞) :
    inSecOf (ckaMPrimClaim ℓ Pt MP qep q w T D q_mprim eps).admissible
        (ckaMPrimClaim ℓ Pt MP qep q w T D q_mprim eps).advantage =
      (evalSessMPrimInSecs ℓ Pt MP qep q w T D q_mprim).cka :=
  HeadlineConcreteProofs.inSecOf_modelCkaMPrimClaim ℓ Pt MP qep q w T D q_mprim eps

theorem inSecOf_chainPrgMPrimClaim (MP : ModelPrimBundle ℓ Pt) (qep q w T D q_mprim : ℕ)
    (eps : ℝ≥0∞) :
    inSecOf (chainPrgMPrimClaim ℓ Pt MP q w T D q_mprim eps).admissible
        (chainPrgMPrimClaim ℓ Pt MP q w T D q_mprim eps).advantage =
      (evalSessMPrimInSecs ℓ Pt MP qep q w T D q_mprim).chainPrg :=
  HeadlineConcreteProofs.inSecOf_modelChainPrgMPrimClaim ℓ Pt MP qep q w T D q_mprim eps

end SessionMPrimClaimLemmas

/-- Monotonicity of `sessionAbstractBound` in all 8 components of `SessInSecValues`
(delegates to `HeadlineConcreteProofs.sessionAbstractBound_mono`). -/
theorem sessionAbstractBound_mono {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → CryptoVerification.E2E.Bytes)
    (qep q : ℕ) (δ : ℝ≥0∞) {E₁ E₂ : SessInSecValues}
    (hCka : E₁.cka ≤ E₂.cka) (hPrng : E₁.prng ≤ E₂.prng)
    (hChain : E₁.chainPrg ≤ E₂.chainPrg) (hSalt : E₁.saltPrf ≤ E₂.saltPrf)
    (hWire : E₁.multiWireOtcca ≤ E₂.multiWireOtcca) (hRoot : E₁.rootPrg ≤ E₂.rootPrg)
    (hExt : E₁.extractPrf ≤ E₂.extractPrf) (hExp : E₁.expandPrg ≤ E₂.expandPrg) :
    sessionAbstractBound C Dh encPt qep q δ E₁ ≤ sessionAbstractBound C Dh encPt qep q δ E₂ :=
  HeadlineConcreteProofs.sessionAbstractBound_mono C Dh encPt qep q δ
    hCka hPrng hChain hSalt hWire hRoot hExt hExp


theorem sessionMPrim_not_anyBroken_iff_holds {kem : KemChoice} {S : Setup} {ℓ : ℕ}
    (a : SessionMPrimConcreteAssumptions) (sc : CliScenario kem S ℓ)
    (qp : MultiSessionQueryProfile) (w : ℕ) (ov : CliOverhead) :
    ¬ a.AnyBroken sc qp w ov ↔ a.Holds sc qp w ov := by
  constructor
  · intro hNo k hk
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken] <;>
      intro hB
    · exact hNo ⟨k, hk, Or.inl hB⟩
    · exact hNo ⟨k, hk, Or.inr (Or.inl hB)⟩
    · exact hNo ⟨k, hk, Or.inr (Or.inr (Or.inl hB))⟩
    · exact hNo ⟨k, hk, Or.inr (Or.inr (Or.inr (Or.inl hB)))⟩
    · exact hNo ⟨k, hk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hB))))⟩
    · exact hNo ⟨k, hk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hB)))))⟩
    · exact hNo ⟨k, hk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hB))))))⟩
    · exact hNo ⟨k, hk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hB))))))⟩
  · rintro hHolds ⟨k, hk, hBrk⟩
    rcases hHolds k hk with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    rcases hBrk with hB | hB | hB | hB | hB | hB | hB | hB
    · exact (MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken _).mp h1 hB
    · exact (MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken _).mp h2 hB
    · exact (MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken _).mp h3 hB
    · exact (MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken _).mp h4 hB
    · exact (MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken _).mp h5 hB
    · exact (MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken _).mp h6 hB
    · exact (MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken _).mp h7 hB
    · exact (MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken _).mp h8 hB

theorem sessionMPrim_boundSum_le_of_holds {kem : KemChoice} {S : Setup} {ℓ : ℕ}
    (a : SessionMPrimConcreteAssumptions) (advice : CliAdvice)
    (sc : CliScenario kem S ℓ) (qp : MultiSessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq advice qp))
    (hHolds : a.Holds sc qp res.w (sc.overhead advice qp res)) :
    (sc.overhead advice qp res).sessionBoundSum ≤ a.boundSum sc qp := by
  dsimp only [CryptoVerification.E2E.Abstract.CliScenario.overhead, CryptoVerification.LibsignalCli.Concrete.SessionMPrimConcreteAssumptions.boundSum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hkLt : k < qp.qStart := Finset.mem_range.mp hk
  rcases hHolds k hkLt with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  rw [MainSecurity.Complexity.HardnessClaim.Holds, inSecOf_ckaMPrimClaim] at h1
  rw [MainSecurity.Complexity.HardnessClaim.Holds, inSecOf_chainPrgMPrimClaim] at h3
  exact sessionAbstractBound_mono _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8


/-! ## 3. Main CLI concrete `(t, ε) → (t', ε')` bounds & contrapositive refutations -/

/-- **Main CLI Clause 1 (standard model) forward concrete `(t, ε) → (t', ε')` theorem:**
with zero random-oracle heuristic, if the real-HKDF `KeyInd` `MPrim` claim (`ε_ki`) and all
`qStart` session primitive claims (`sessAssump`) hold, and the explicit concrete sum (including
`kemFailureTerms` and `excusedAbortTerm`) is at most `epsTarget`, then `sc.advantage run A ≤ epsTarget`. -/
theorem cli_concrete_secure_clause1 {advice : CliAdvice} {kem : KemChoice}
    {run : CliRun} {exc? : Option (Inputs → Prop)} {S : Setup} {ℓ : ℕ}
    (hSec : CliRunnerSecure advice kem run exc? S ℓ)
    (sc : CliScenario kem S ℓ) (qp : MultiSessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq advice qp))
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hBnd : qp.BoundsCli A)
    (hHC : CliHonestSendCoins A)
    (hRAM : res.RealizesBudget (BhCliGA S ℓ) sc.gameAnsBudget qp.qTot
      (cliGameAdversaryReassoc A))
    {epsKeyIndReal epsTarget : ℝ≥0∞}
    (sessAssump : SessionMPrimConcreteAssumptions)
    (hKeyInd :
      let ov := sc.overhead advice qp res
      (keyIndRealMPrimClaim ℓ X25519Pt S (kem.modelPrimsBundle ℓ) res.w res.n
        ov.T_ki ov.D_B (qp.b_ki S) ov.cAdvK epsKeyIndReal).Holds)
    (hSess : sessAssump.Holds sc qp res.w (sc.overhead advice qp res))
    (hBudget :
      2 * epsKeyIndReal +
        (sessAssump.boundSum sc qp + sc.kemFailureTerms qp + sc.excusedAbortTerm run exc? A) ≤
        epsTarget) :
    sc.advantage run A ≤ epsTarget := by
  have hTC := hSec sc qp res A hBnd hHC hRAM
  have h1 : 2 * (sc.overhead advice qp res).inSecKeyIndReal ≤ 2 * epsKeyIndReal :=
    mul_le_mul_right hKeyInd 2
  have h2 : (sc.overhead advice qp res).sessionBoundSum ≤ sessAssump.boundSum sc qp :=
    sessionMPrim_boundSum_le_of_holds sessAssump advice sc qp res hSess
  have hCommon :
      (sc.overhead advice qp res).sessionBoundSum + sc.kemFailureTerms qp +
          sc.excusedAbortTerm run exc? A ≤
        sessAssump.boundSum sc qp + sc.kemFailureTerms qp + sc.excusedAbortTerm run exc? A :=
    add_le_add_left (add_le_add_left h2 _) _
  exact hTC.standardModel.trans ((add_le_add h1 hCommon).trans hBudget)

/-- **Main CLI Clause 1 (standard model) contrapositive refutation theorem:**
any admissible Word-RAM CLI attack strictly beating `epsTarget` refutes either the protocol-level
real-HKDF `KeyInd` `MPrim` assumption at `(T_ki, D_B)` or one of the 8 session primitive
assumptions at `(T_sess, D_sessH)` for some promoted session `k < qStart` (zero ROM caveat). -/
theorem cli_attack_breaks_clause1 {advice : CliAdvice} {kem : KemChoice}
    {run : CliRun} {exc? : Option (Inputs → Prop)} {S : Setup} {ℓ : ℕ}
    (hSec : CliRunnerSecure advice kem run exc? S ℓ)
    (sc : CliScenario kem S ℓ) (qp : MultiSessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq advice qp))
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hBnd : qp.BoundsCli A)
    (hHC : CliHonestSendCoins A)
    (hRAM : res.RealizesBudget (BhCliGA S ℓ) sc.gameAnsBudget qp.qTot
      (cliGameAdversaryReassoc A))
    {epsKeyIndReal epsTarget : ℝ≥0∞}
    (sessAssump : SessionMPrimConcreteAssumptions)
    (hBudget :
      2 * epsKeyIndReal +
        (sessAssump.boundSum sc qp + sc.kemFailureTerms qp + sc.excusedAbortTerm run exc? A) ≤
        epsTarget)
    (hAttack : epsTarget < sc.advantage run A) :
    let ov := sc.overhead advice qp res
    (keyIndRealMPrimClaim ℓ X25519Pt S (kem.modelPrimsBundle ℓ) res.w res.n
      ov.T_ki ov.D_B (qp.b_ki S) ov.cAdvK epsKeyIndReal).Broken ∨
    sessAssump.AnyBroken sc qp res.w ov := by
  by_contra hNoBreak
  have hKeyInd :
      (keyIndRealMPrimClaim ℓ X25519Pt S (kem.modelPrimsBundle ℓ) res.w res.n
        (sc.overhead advice qp res).T_ki (sc.overhead advice qp res).D_B
        (qp.b_ki S) (sc.overhead advice qp res).cAdvK epsKeyIndReal).Holds :=
    (MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken _).mpr fun hB => hNoBreak (Or.inl hB)
  have hSess : sessAssump.Holds sc qp res.w (sc.overhead advice qp res) :=
    (sessionMPrim_not_anyBroken_iff_holds sessAssump sc qp res.w (sc.overhead advice qp res)).mp
      fun hB => hNoBreak (Or.inr hB)
  exact not_lt_of_ge
    (cli_concrete_secure_clause1 hSec sc qp res A hBnd hHC hRAM sessAssump hKeyInd hSess hBudget)
    hAttack

/-- **Main CLI Clause 2 (shared lazy RO, `DEV-CLI16`) forward concrete `(t, ε) → (t', ε')`
theorem:** under `res.n ≤ ramWireMax`, a shared-RO soundness witness `ov.sharedRoSound ε_ro`,
all 3 PQXDH `MPrim` primitive assumptions (`pqAssump`), and all `qStart` session primitive
assumptions (`sessAssump`), concludes `sc.advantage run A ≤ epsTarget`. -/
theorem cli_concrete_secure_clause2 {advice : CliAdvice} {kem : KemChoice}
    {run : CliRun} {exc? : Option (Inputs → Prop)} {S : Setup} {ℓ : ℕ}
    (hSec : CliRunnerSecure advice kem run exc? S ℓ)
    (sc : CliScenario kem S ℓ) (qp : MultiSessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq advice qp))
    (hWire : res.n ≤ ramWireMax)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hBnd : qp.BoundsCli A)
    (hHC : CliHonestSendCoins A)
    (hRAM : res.RealizesBudget (BhCliGA S ℓ) sc.gameAnsBudget qp.qTot
      (cliGameAdversaryReassoc A))
    {ε_ro epsTarget : ℝ≥0∞}
    (pqAssump : PqxdhMPrimConcreteAssumptions)
    (sessAssump : SessionMPrimConcreteAssumptions)
    (hRoSound : (sc.overhead advice qp res).sharedRoSound ε_ro)
    (hPq : pqAssump.Holds (kem := kem) (S := S) (ℓ := ℓ) qp res.w (sc.overhead advice qp res))
    (hSess : sessAssump.Holds sc qp res.w (sc.overhead advice qp res))
    (hBudget :
      2 * (pqAssump.totalBound sc qp + ε_ro) +
        (sessAssump.boundSum sc qp + sc.kemFailureTerms qp + sc.excusedAbortTerm run exc? A) ≤
        epsTarget) :
    sc.advantage run A ≤ epsTarget := by
  let ov := sc.overhead advice qp res
  have hTC := hSec sc qp res A hBnd hHC hRAM
  have hPqLe : ov.pqxdhPrimBound ≤ pqAssump.totalBound sc qp := by
    rw [← pqxdhMPrim_weightedInSecSum_add_stat pqAssump advice sc qp res,
      ← pqxdhMPrim_weightedEpsSum_add_stat pqAssump sc qp res.w ov]
    refine add_le_add_left (weightedInSecSum_le_weightedEpsSum ?_) _
    intro t ht
    simp only [pqxdhMPrimWeightedTerms, List.mem_cons, List.not_mem_nil,
      or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (MainSecurity.Complexity.HardnessClaim.ulift_holds_iff _).mpr hPq.1
    · exact hPq.2.1
    · exact (MainSecurity.Complexity.HardnessClaim.ulift_holds_iff _).mpr hPq.2.2
  have h1 : 2 * (ov.pqxdhPrimBound + ε_ro) ≤ 2 * (pqAssump.totalBound sc qp + ε_ro) :=
    mul_le_mul_right (add_le_add_left hPqLe ε_ro) 2
  have h2 : ov.sessionBoundSum ≤ sessAssump.boundSum sc qp :=
    sessionMPrim_boundSum_le_of_holds sessAssump advice sc qp res hSess
  have hCommon :
      ov.sessionBoundSum + sc.kemFailureTerms qp + sc.excusedAbortTerm run exc? A ≤
        sessAssump.boundSum sc qp + sc.kemFailureTerms qp + sc.excusedAbortTerm run exc? A :=
    add_le_add_left (add_le_add_left h2 _) _
  exact (hTC.underSharedRo hWire ε_ro hRoSound).trans ((add_le_add h1 hCommon).trans hBudget)

/-- **Main CLI Clause 2 (shared lazy RO, `DEV-CLI16`) contrapositive refutation theorem
(with explicit `roSound` disjunct):** any admissible Word-RAM CLI attack beating `epsTarget` at
`res.n ≤ ramWireMax` refutes either the shared-RO soundness witness `ov.sharedRoSound ε_ro`, one of
the 3 PQXDH `MPrim` primitive assumptions, or one of the `qStart` session primitive assumptions. -/
theorem cli_attack_breaks_clause2_or_roSound {advice : CliAdvice} {kem : KemChoice}
    {run : CliRun} {exc? : Option (Inputs → Prop)} {S : Setup} {ℓ : ℕ}
    (hSec : CliRunnerSecure advice kem run exc? S ℓ)
    (sc : CliScenario kem S ℓ) (qp : MultiSessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq advice qp))
    (hWire : res.n ≤ ramWireMax)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hBnd : qp.BoundsCli A)
    (hHC : CliHonestSendCoins A)
    (hRAM : res.RealizesBudget (BhCliGA S ℓ) sc.gameAnsBudget qp.qTot
      (cliGameAdversaryReassoc A))
    {ε_ro epsTarget : ℝ≥0∞}
    (pqAssump : PqxdhMPrimConcreteAssumptions)
    (sessAssump : SessionMPrimConcreteAssumptions)
    (hBudget :
      2 * (pqAssump.totalBound sc qp + ε_ro) +
        (sessAssump.boundSum sc qp + sc.kemFailureTerms qp + sc.excusedAbortTerm run exc? A) ≤
        epsTarget)
    (hAttack : epsTarget < sc.advantage run A) :
    let ov := sc.overhead advice qp res
    ¬ ov.sharedRoSound ε_ro ∨
      pqAssump.AnyBroken (kem := kem) (S := S) (ℓ := ℓ) qp res.w ov ∨
      sessAssump.AnyBroken sc qp res.w ov := by
  by_contra hNoBreak
  have hRoSound : (sc.overhead advice qp res).sharedRoSound ε_ro := by
    by_contra hNotRo
    exact hNoBreak (Or.inl hNotRo)
  have hPq : pqAssump.Holds (kem := kem) (S := S) (ℓ := ℓ) qp res.w (sc.overhead advice qp res) :=
    ⟨(MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken _).mpr fun hB => hNoBreak (Or.inr (Or.inl (Or.inl hB))),
     (MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken _).mpr fun hB =>
       hNoBreak (Or.inr (Or.inl (Or.inr (Or.inl hB)))),
     (MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken _).mpr fun hB =>
       hNoBreak (Or.inr (Or.inl (Or.inr (Or.inr hB))))⟩
  have hSess : sessAssump.Holds sc qp res.w (sc.overhead advice qp res) :=
    (sessionMPrim_not_anyBroken_iff_holds sessAssump sc qp res.w (sc.overhead advice qp res)).mp
      fun hB => hNoBreak (Or.inr (Or.inr hB))
  exact not_lt_of_ge
    (cli_concrete_secure_clause2 hSec sc qp res hWire A hBnd hHC hRAM pqAssump sessAssump
      hRoSound hPq hSess hBudget)
    hAttack

/-- **Main CLI Clause 2 contrapositive refutation theorem (given `ov.sharedRoSound ε_ro`):**
under `KeyIndRoSoundMPrimAt ... ε_ro`, any admissible Word-RAM CLI attack strictly beating
`epsTarget` witnesses an explicit admissible Word-RAM attack breaking one of the 3 PQXDH `MPrim`
primitive assumptions (`GapSigMPrim`, `KemShCrMPrim`, `GapDhMPrim`) or one of the 8 session
primitive assumptions for some promoted session `k < qStart`. -/
theorem cli_attack_breaks_clause2 {advice : CliAdvice} {kem : KemChoice}
    {run : CliRun} {exc? : Option (Inputs → Prop)} {S : Setup} {ℓ : ℕ}
    (hSec : CliRunnerSecure advice kem run exc? S ℓ)
    (sc : CliScenario kem S ℓ) (qp : MultiSessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq advice qp))
    (hWire : res.n ≤ ramWireMax)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hBnd : qp.BoundsCli A)
    (hHC : CliHonestSendCoins A)
    (hRAM : res.RealizesBudget (BhCliGA S ℓ) sc.gameAnsBudget qp.qTot
      (cliGameAdversaryReassoc A))
    {ε_ro epsTarget : ℝ≥0∞}
    (pqAssump : PqxdhMPrimConcreteAssumptions)
    (sessAssump : SessionMPrimConcreteAssumptions)
    (hRoSound : (sc.overhead advice qp res).sharedRoSound ε_ro)
    (hBudget :
      2 * (pqAssump.totalBound sc qp + ε_ro) +
        (sessAssump.boundSum sc qp + sc.kemFailureTerms qp + sc.excusedAbortTerm run exc? A) ≤
        epsTarget)
    (hAttack : epsTarget < sc.advantage run A) :
    let ov := sc.overhead advice qp res
    pqAssump.AnyBroken (kem := kem) (S := S) (ℓ := ℓ) qp res.w ov ∨
      sessAssump.AnyBroken sc qp res.w ov := by
  rcases cli_attack_breaks_clause2_or_roSound hSec sc qp res hWire A hBnd hHC hRAM
      pqAssump sessAssump hBudget hAttack with hNotRo | hRest
  · exact (hNotRo hRoSound).elim
  · exact hRest


/-! ## 3b. `keygen`-backed Main CLI concrete `(t, ε) → (t', ε')` bounds & contrapositive refutations -/

/-- The 3 weighted Clause-2 PQXDH `MPrim` terms for the `keygen`-backed CLI theorem. -/
@[expose] noncomputable def pqxdhMPrimKeygenWeightedTerms {S : Setup} {ℓ : ℕ}
    (a : PqxdhMPrimConcreteAssumptions) (qp : MultiSessionQueryProfile)
    (w : ℕ) (ov : KeygenCliOverhead) : List WeightedTerm.{1} :=
  let b_ki := qp.b_ki S
  [ ⟨pqxdhSigCoeff S b_ki.q_on, (a.sigClaimKeygen (S := S) (ℓ := ℓ) qp w ov).ulift.{1}⟩,
    ⟨pqxdhKemShCrCoeff S b_ki.q_on, a.kemClaimKeygen (S := S) (ℓ := ℓ) qp w ov⟩,
    ⟨pqxdhGapDhCoeff S b_ki.q_on, (a.dhClaimKeygen (S := S) (ℓ := ℓ) qp w ov).ulift.{1}⟩ ]

theorem pqxdhMPrimKeygen_weightedInSecSum_add_stat {S : Setup} {ℓ : ℕ}
    (a : PqxdhMPrimConcreteAssumptions) (advice : CliAdvice) (sc : KeygenCliScenario S ℓ)
    (qp : MultiSessionQueryProfile) (res : AdmissibleBudget (sc.machineReq advice qp)) :
    let ov := sc.overhead advice qp res
    weightedInSecSum (pqxdhMPrimKeygenWeightedTerms a (S := S) (ℓ := ℓ) qp res.w ov) +
        pqxdhStatTerm S (qp.b_ki S).q_on sc.δ_kem =
      ov.pqxdhPrimBound := by
  simp only [pqxdhMPrimKeygenWeightedTerms, weightedInSecSum,
    MainSecurity.Complexity.HardnessClaim.ulift, inSecOf_ulift,
    CryptoVerification.LibsignalCli.Concrete.PqxdhMPrimConcreteAssumptions.sigClaimKeygen,
    CryptoVerification.LibsignalCli.Concrete.PqxdhMPrimConcreteAssumptions.kemClaimKeygen,
    CryptoVerification.LibsignalCli.Concrete.PqxdhMPrimConcreteAssumptions.dhClaimKeygen,
    CryptoVerification.E2E.Abstract.KeygenCliScenario.overhead,
    inSecOf_gapSigMPrimClaim, inSecOf_kemShCrMPrimClaim, inSecOf_gapDhMPrimClaim]
  exact pqxdhBoundActiveδ_eq_weighted S (qp.b_ki S).q_on sc.δ_kem _ _ _

theorem pqxdhMPrimKeygen_weightedEpsSum_add_stat {S : Setup} {ℓ : ℕ}
    (a : PqxdhMPrimConcreteAssumptions) (sc : KeygenCliScenario S ℓ)
    (qp : MultiSessionQueryProfile) (w : ℕ) (ov : KeygenCliOverhead) :
    weightedEpsSum (pqxdhMPrimKeygenWeightedTerms a (S := S) (ℓ := ℓ) qp w ov) +
        pqxdhStatTerm S (qp.b_ki S).q_on sc.δ_kem =
      a.totalBoundKeygen sc qp := by
  simp only [pqxdhMPrimKeygenWeightedTerms, weightedEpsSum,
    MainSecurity.Complexity.HardnessClaim.ulift,
    CryptoVerification.LibsignalCli.Concrete.PqxdhMPrimConcreteAssumptions.sigClaimKeygen,
    CryptoVerification.LibsignalCli.Concrete.PqxdhMPrimConcreteAssumptions.kemClaimKeygen,
    CryptoVerification.LibsignalCli.Concrete.PqxdhMPrimConcreteAssumptions.dhClaimKeygen,
    gapSigMPrimClaim, kemShCrMPrimClaim, gapDhMPrimClaim,
    MainSecurity.Complexity.HeadlineConcrete.modelGapSigMPrimClaim,
    MainSecurity.Complexity.HeadlineConcrete.modelKemShCrMPrimClaim,
    MainSecurity.Complexity.HeadlineConcrete.modelGapDhMPrimClaim,
    CryptoVerification.LibsignalCli.Concrete.PqxdhMPrimConcreteAssumptions.totalBoundKeygen]
  exact pqxdhBoundActiveδ_eq_weighted S (qp.b_ki S).q_on sc.δ_kem a.epsSig a.epsKemShCr a.epsGapDh

theorem sessionMPrimKeygen_not_anyBroken_iff_holds {S : Setup} {ℓ : ℕ}
    (a : SessionMPrimConcreteAssumptions) (sc : KeygenCliScenario S ℓ)
    (qp : MultiSessionQueryProfile) (w : ℕ) (ov : KeygenCliOverhead) :
    ¬ a.AnyBrokenKeygen sc qp w ov ↔ a.HoldsKeygen sc qp w ov := by
  constructor
  · intro hNo k hk
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken] <;>
      intro hB
    · exact hNo ⟨k, hk, Or.inl hB⟩
    · exact hNo ⟨k, hk, Or.inr (Or.inl hB)⟩
    · exact hNo ⟨k, hk, Or.inr (Or.inr (Or.inl hB))⟩
    · exact hNo ⟨k, hk, Or.inr (Or.inr (Or.inr (Or.inl hB)))⟩
    · exact hNo ⟨k, hk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hB))))⟩
    · exact hNo ⟨k, hk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hB)))))⟩
    · exact hNo ⟨k, hk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hB))))))⟩
    · exact hNo ⟨k, hk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hB))))))⟩
  · rintro hHolds ⟨k, hk, hBrk⟩
    rcases hHolds k hk with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    rcases hBrk with hB | hB | hB | hB | hB | hB | hB | hB
    · exact (MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken _).mp h1 hB
    · exact (MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken _).mp h2 hB
    · exact (MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken _).mp h3 hB
    · exact (MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken _).mp h4 hB
    · exact (MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken _).mp h5 hB
    · exact (MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken _).mp h6 hB
    · exact (MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken _).mp h7 hB
    · exact (MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken _).mp h8 hB

theorem sessionMPrimKeygen_boundSum_le_of_holds {S : Setup} {ℓ : ℕ}
    (a : SessionMPrimConcreteAssumptions) (advice : CliAdvice)
    (sc : KeygenCliScenario S ℓ) (qp : MultiSessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq advice qp))
    (hHolds : a.HoldsKeygen sc qp res.w (sc.overhead advice qp res)) :
    (sc.overhead advice qp res).sessionBoundSum ≤ a.boundSumKeygen sc qp := by
  dsimp only [CryptoVerification.E2E.Abstract.KeygenCliScenario.overhead,
    CryptoVerification.LibsignalCli.Concrete.SessionMPrimConcreteAssumptions.boundSumKeygen]
  refine Finset.sum_le_sum fun k hk => ?_
  have hkLt : k < qp.qStart := Finset.mem_range.mp hk
  rcases hHolds k hkLt with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  rw [MainSecurity.Complexity.HardnessClaim.Holds, inSecOf_ckaMPrimClaim] at h1
  rw [MainSecurity.Complexity.HardnessClaim.Holds, inSecOf_chainPrgMPrimClaim] at h3
  exact sessionAbstractBound_mono _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8

/-- **`keygen`-backed Main CLI Clause 1 (standard model) forward concrete `(t, ε) → (t', ε')`
theorem.** -/
theorem cliKeygen_concrete_secure_clause1 {advice : CliAdvice}
    {run : CliRun} {exc? : Option (Inputs → Prop)} {S : Setup} {ℓ : ℕ}
    (hSec : CliKeygenRunnerSecure advice run exc? S ℓ)
    (sc : KeygenCliScenario S ℓ) (qp : MultiSessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq advice qp))
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hBnd : qp.BoundsKeygenCli A)
    (hHC : CliHonestSendCoins A)
    (hRAM : res.RealizesBudget (BhKeygenCliGA S ℓ) sc.gameAnsBudget qp.qTot
      (cliGameAdversaryReassoc A))
    {epsKeyIndReal epsTarget : ℝ≥0∞}
    (sessAssump : SessionMPrimConcreteAssumptions)
    (hKeyInd :
      let ov := sc.overhead advice qp res
      (keyIndRealMPrimClaim ℓ X25519Pt S (keygenModelPrimsBundle ℓ) res.w res.n
        ov.T_ki ov.D_B (qp.b_ki S) ov.cAdvK epsKeyIndReal).Holds)
    (hSess : sessAssump.HoldsKeygen sc qp res.w (sc.overhead advice qp res))
    (hBudget :
      2 * epsKeyIndReal +
        (sessAssump.boundSumKeygen sc qp + sc.kemFailureTerms qp +
          sc.excusedAbortTerm run exc? A) ≤
        epsTarget) :
    sc.advantage run A ≤ epsTarget := by
  have hTC := hSec sc qp res A hBnd hHC hRAM
  have h1 : 2 * (sc.overhead advice qp res).inSecKeyIndReal ≤ 2 * epsKeyIndReal :=
    mul_le_mul_right hKeyInd 2
  have h2 : (sc.overhead advice qp res).sessionBoundSum ≤ sessAssump.boundSumKeygen sc qp :=
    sessionMPrimKeygen_boundSum_le_of_holds sessAssump advice sc qp res hSess
  have hCommon :
      (sc.overhead advice qp res).sessionBoundSum + sc.kemFailureTerms qp +
          sc.excusedAbortTerm run exc? A ≤
        sessAssump.boundSumKeygen sc qp + sc.kemFailureTerms qp +
          sc.excusedAbortTerm run exc? A :=
    add_le_add_left (add_le_add_left h2 _) _
  exact hTC.standardModel.trans ((add_le_add h1 hCommon).trans hBudget)

/-- **`keygen`-backed Main CLI Clause 1 (standard model) contrapositive refutation theorem.** -/
theorem cliKeygen_attack_breaks_clause1 {advice : CliAdvice}
    {run : CliRun} {exc? : Option (Inputs → Prop)} {S : Setup} {ℓ : ℕ}
    (hSec : CliKeygenRunnerSecure advice run exc? S ℓ)
    (sc : KeygenCliScenario S ℓ) (qp : MultiSessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq advice qp))
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hBnd : qp.BoundsKeygenCli A)
    (hHC : CliHonestSendCoins A)
    (hRAM : res.RealizesBudget (BhKeygenCliGA S ℓ) sc.gameAnsBudget qp.qTot
      (cliGameAdversaryReassoc A))
    {epsKeyIndReal epsTarget : ℝ≥0∞}
    (sessAssump : SessionMPrimConcreteAssumptions)
    (hBudget :
      2 * epsKeyIndReal +
        (sessAssump.boundSumKeygen sc qp + sc.kemFailureTerms qp +
          sc.excusedAbortTerm run exc? A) ≤
        epsTarget)
    (hAttack : epsTarget < sc.advantage run A) :
    let ov := sc.overhead advice qp res
    (keyIndRealMPrimClaim ℓ X25519Pt S (keygenModelPrimsBundle ℓ) res.w res.n
      ov.T_ki ov.D_B (qp.b_ki S) ov.cAdvK epsKeyIndReal).Broken ∨
    sessAssump.AnyBrokenKeygen sc qp res.w ov := by
  by_contra hNoBreak
  have hKeyInd :
      (keyIndRealMPrimClaim ℓ X25519Pt S (keygenModelPrimsBundle ℓ) res.w res.n
        (sc.overhead advice qp res).T_ki (sc.overhead advice qp res).D_B
        (qp.b_ki S) (sc.overhead advice qp res).cAdvK epsKeyIndReal).Holds :=
    (MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken _).mpr fun hB => hNoBreak (Or.inl hB)
  have hSess : sessAssump.HoldsKeygen sc qp res.w (sc.overhead advice qp res) :=
    (sessionMPrimKeygen_not_anyBroken_iff_holds sessAssump sc qp res.w
        (sc.overhead advice qp res)).mp
      fun hB => hNoBreak (Or.inr hB)
  exact not_lt_of_ge
    (cliKeygen_concrete_secure_clause1 hSec sc qp res A hBnd hHC hRAM sessAssump hKeyInd hSess hBudget)
    hAttack

/-- **`keygen`-backed Main CLI Clause 2 (shared lazy RO, `DEV-CLI16`) forward concrete
`(t, ε) → (t', ε')` theorem.** -/
theorem cliKeygen_concrete_secure_clause2 {advice : CliAdvice}
    {run : CliRun} {exc? : Option (Inputs → Prop)} {S : Setup} {ℓ : ℕ}
    (hSec : CliKeygenRunnerSecure advice run exc? S ℓ)
    (sc : KeygenCliScenario S ℓ) (qp : MultiSessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq advice qp))
    (hWire : res.n ≤ ramWireMax)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hBnd : qp.BoundsKeygenCli A)
    (hHC : CliHonestSendCoins A)
    (hRAM : res.RealizesBudget (BhKeygenCliGA S ℓ) sc.gameAnsBudget qp.qTot
      (cliGameAdversaryReassoc A))
    {ε_ro epsTarget : ℝ≥0∞}
    (pqAssump : PqxdhMPrimConcreteAssumptions)
    (sessAssump : SessionMPrimConcreteAssumptions)
    (hRoSound : (sc.overhead advice qp res).sharedRoSound ε_ro)
    (hPq : pqAssump.HoldsKeygen (S := S) (ℓ := ℓ) qp res.w (sc.overhead advice qp res))
    (hSess : sessAssump.HoldsKeygen sc qp res.w (sc.overhead advice qp res))
    (hBudget :
      2 * (pqAssump.totalBoundKeygen sc qp + ε_ro) +
        (sessAssump.boundSumKeygen sc qp + sc.kemFailureTerms qp +
          sc.excusedAbortTerm run exc? A) ≤
        epsTarget) :
    sc.advantage run A ≤ epsTarget := by
  let ov := sc.overhead advice qp res
  have hTC := hSec sc qp res A hBnd hHC hRAM
  have hPqLe : ov.pqxdhPrimBound ≤ pqAssump.totalBoundKeygen sc qp := by
    rw [← pqxdhMPrimKeygen_weightedInSecSum_add_stat pqAssump advice sc qp res,
      ← pqxdhMPrimKeygen_weightedEpsSum_add_stat pqAssump sc qp res.w ov]
    refine add_le_add_left (weightedInSecSum_le_weightedEpsSum ?_) _
    intro t ht
    simp only [pqxdhMPrimKeygenWeightedTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (MainSecurity.Complexity.HardnessClaim.ulift_holds_iff _).mpr hPq.1
    · exact hPq.2.1
    · exact (MainSecurity.Complexity.HardnessClaim.ulift_holds_iff _).mpr hPq.2.2
  have h1 : 2 * (ov.pqxdhPrimBound + ε_ro) ≤ 2 * (pqAssump.totalBoundKeygen sc qp + ε_ro) :=
    mul_le_mul_right (add_le_add_left hPqLe ε_ro) 2
  have h2 : ov.sessionBoundSum ≤ sessAssump.boundSumKeygen sc qp :=
    sessionMPrimKeygen_boundSum_le_of_holds sessAssump advice sc qp res hSess
  have hCommon :
      ov.sessionBoundSum + sc.kemFailureTerms qp + sc.excusedAbortTerm run exc? A ≤
        sessAssump.boundSumKeygen sc qp + sc.kemFailureTerms qp +
          sc.excusedAbortTerm run exc? A :=
    add_le_add_left (add_le_add_left h2 _) _
  exact (hTC.underSharedRo hWire ε_ro hRoSound).trans ((add_le_add h1 hCommon).trans hBudget)

/-- **`keygen`-backed Main CLI Clause 2 contrapositive refutation theorem (with explicit
`¬ ov.sharedRoSound ε_ro` disjunct).** -/
theorem cliKeygen_attack_breaks_clause2_or_roSound {advice : CliAdvice}
    {run : CliRun} {exc? : Option (Inputs → Prop)} {S : Setup} {ℓ : ℕ}
    (hSec : CliKeygenRunnerSecure advice run exc? S ℓ)
    (sc : KeygenCliScenario S ℓ) (qp : MultiSessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq advice qp))
    (hWire : res.n ≤ ramWireMax)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hBnd : qp.BoundsKeygenCli A)
    (hHC : CliHonestSendCoins A)
    (hRAM : res.RealizesBudget (BhKeygenCliGA S ℓ) sc.gameAnsBudget qp.qTot
      (cliGameAdversaryReassoc A))
    {ε_ro epsTarget : ℝ≥0∞}
    (pqAssump : PqxdhMPrimConcreteAssumptions)
    (sessAssump : SessionMPrimConcreteAssumptions)
    (hBudget :
      2 * (pqAssump.totalBoundKeygen sc qp + ε_ro) +
        (sessAssump.boundSumKeygen sc qp + sc.kemFailureTerms qp +
          sc.excusedAbortTerm run exc? A) ≤
        epsTarget)
    (hAttack : epsTarget < sc.advantage run A) :
    let ov := sc.overhead advice qp res
    ¬ ov.sharedRoSound ε_ro ∨
      pqAssump.AnyBrokenKeygen (S := S) (ℓ := ℓ) qp res.w ov ∨
      sessAssump.AnyBrokenKeygen sc qp res.w ov := by
  by_contra hNoBreak
  have hRoSound : (sc.overhead advice qp res).sharedRoSound ε_ro := by
    by_contra hNotRo
    exact hNoBreak (Or.inl hNotRo)
  have hPq : pqAssump.HoldsKeygen (S := S) (ℓ := ℓ) qp res.w (sc.overhead advice qp res) :=
    ⟨(MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken _).mpr fun hB =>
        hNoBreak (Or.inr (Or.inl (Or.inl hB))),
     (MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken _).mpr fun hB =>
        hNoBreak (Or.inr (Or.inl (Or.inr (Or.inl hB)))),
     (MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken _).mpr fun hB =>
        hNoBreak (Or.inr (Or.inl (Or.inr (Or.inr hB))))⟩
  have hSess : sessAssump.HoldsKeygen sc qp res.w (sc.overhead advice qp res) :=
    (sessionMPrimKeygen_not_anyBroken_iff_holds sessAssump sc qp res.w
        (sc.overhead advice qp res)).mp
      fun hB => hNoBreak (Or.inr (Or.inr hB))
  exact not_lt_of_ge
    (cliKeygen_concrete_secure_clause2 hSec sc qp res hWire A hBnd hHC hRAM pqAssump sessAssump
      hRoSound hPq hSess hBudget)
    hAttack

/-- **`keygen`-backed Main CLI Clause 2 contrapositive refutation theorem (given
`ov.sharedRoSound ε_ro`).** -/
theorem cliKeygen_attack_breaks_clause2 {advice : CliAdvice}
    {run : CliRun} {exc? : Option (Inputs → Prop)} {S : Setup} {ℓ : ℕ}
    (hSec : CliKeygenRunnerSecure advice run exc? S ℓ)
    (sc : KeygenCliScenario S ℓ) (qp : MultiSessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq advice qp))
    (hWire : res.n ≤ ramWireMax)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hBnd : qp.BoundsKeygenCli A)
    (hHC : CliHonestSendCoins A)
    (hRAM : res.RealizesBudget (BhKeygenCliGA S ℓ) sc.gameAnsBudget qp.qTot
      (cliGameAdversaryReassoc A))
    {ε_ro epsTarget : ℝ≥0∞}
    (pqAssump : PqxdhMPrimConcreteAssumptions)
    (sessAssump : SessionMPrimConcreteAssumptions)
    (hRoSound : (sc.overhead advice qp res).sharedRoSound ε_ro)
    (hBudget :
      2 * (pqAssump.totalBoundKeygen sc qp + ε_ro) +
        (sessAssump.boundSumKeygen sc qp + sc.kemFailureTerms qp +
          sc.excusedAbortTerm run exc? A) ≤
        epsTarget)
    (hAttack : epsTarget < sc.advantage run A) :
    let ov := sc.overhead advice qp res
    pqAssump.AnyBrokenKeygen (S := S) (ℓ := ℓ) qp res.w ov ∨
      sessAssump.AnyBrokenKeygen sc qp res.w ov := by
  rcases cliKeygen_attack_breaks_clause2_or_roSound hSec sc qp res hWire A hBnd hHC hRAM
      pqAssump sessAssump hBudget hAttack with hNotRo | hRest
  · exact (hNotRo hRoSound).elim
  · exact hRest

/-- Direct Clause 1 concrete `(t, ε) → (t', ε')` corollary on `CliBinaryKeygenSecure bytes`. -/
theorem cliBinaryKeygen_concrete_secure_clause1 {bytes : List (BitVec 8)}
    (hBin : CliBinaryKeygenSecure bytes) :
    CliBinaryConcreteSecureClause1 bytes := by
  rcases hBin with ⟨elf, hParse, hSec⟩
  refine ⟨elf, hParse, fun S ℓ sc qp res A hBnd hHC hRAM epsKi epsT sessAssump hKi hS hBud =>
    cliKeygen_concrete_secure_clause1 (hSec S ℓ) sc qp res A hBnd hHC hRAM sessAssump hKi hS hBud⟩

/-- Direct Clause 1 contrapositive refutation corollary on `CliBinaryKeygenSecure bytes`. -/
theorem cliBinaryKeygen_attack_breaks_clause1 {bytes : List (BitVec 8)}
    (hBin : CliBinaryKeygenSecure bytes) :
    CliBinaryAttackBreaksClause1 bytes := by
  rcases hBin with ⟨elf, hParse, hSec⟩
  refine ⟨elf, hParse, fun S ℓ sc qp res A hBnd hHC hRAM epsKi epsT sessAssump hBud hAtk =>
    cliKeygen_attack_breaks_clause1 (hSec S ℓ) sc qp res A hBnd hHC hRAM sessAssump hBud hAtk⟩

/-- Direct Clause 2 concrete `(t, ε) → (t', ε')` corollary on `CliBinaryKeygenSecure bytes`. -/
theorem cliBinaryKeygen_concrete_secure_clause2 {bytes : List (BitVec 8)}
    (hBin : CliBinaryKeygenSecure bytes) :
    CliBinaryConcreteSecureClause2 bytes := by
  rcases hBin with ⟨elf, hParse, hSec⟩
  refine ⟨elf, hParse,
    fun S ℓ sc qp res hWire A hBnd hHC hRAM ε_ro epsT pqA sessA hRo hPq hS hBud =>
      cliKeygen_concrete_secure_clause2 (hSec S ℓ) sc qp res hWire A hBnd hHC hRAM pqA sessA
        hRo hPq hS hBud⟩

/-- Direct Clause 2 contrapositive refutation corollary on `CliBinaryKeygenSecure bytes`. -/
theorem cliBinaryKeygen_attack_breaks_clause2 {bytes : List (BitVec 8)}
    (hBin : CliBinaryKeygenSecure bytes) :
    CliBinaryAttackBreaksClause2 bytes := by
  rcases hBin with ⟨elf, hParse, hSec⟩
  refine ⟨elf, hParse,
    fun S ℓ sc qp res hWire A hBnd hHC hRAM ε_ro epsT pqA sessA hRo hBud hAtk =>
      cliKeygen_attack_breaks_clause2 (hSec S ℓ) sc qp res hWire A hBnd hHC hRAM pqA sessA
        hRo hBud hAtk⟩

/-! ## 4. Fast concrete parameter non-vacuity checks (`w = 64` small & `w = 96` team) -/

/-- Exact `MachineReq` used by `CliScenario.machineReq` at `(S, ℓ, qep, advice, qp)`. -/
@[expose] def cliMachineReqFor (S : Setup) (ℓ qep : ℕ) (advice : CliAdvice)
    (qp : MultiSessionQueryProfile) : MachineReq where
  minWire := cliWireMin
  bankCap := .single
  addrBudget := fun T_A n => cliAddrBudget S ℓ qep qp.b qp.qStart qp.qs T_A n
  ioBound := fun n => sessionIOBound ℓ qep n
  reductionAdvice := advice.cli

theorem cliScenario_machineReq_eq {kem : KemChoice} {S : Setup} {ℓ : ℕ}
    (sc : CliScenario kem S ℓ) (advice : CliAdvice) (qp : MultiSessionQueryProfile) :
    sc.machineReq advice qp = cliMachineReqFor S ℓ sc.qep advice qp :=
  rfl

/-- Small concrete setup (`2` principals, `2` bundles/principal, `2` OPKs/bundle, `8` send slots). -/
@[expose] def smallSetup : Setup := ⟨2, 2, 2, 2, 2, 2⟩

theorem smallSetup_fits32 : SetupFits32 smallSetup := by
  dsimp [SetupFits32, smallSetup]
  omega

/-- Small concrete `MultiSessionQueryProfile` (`q_ro = 1, q_total = 2, q_on = 1, qStart = 1, qs = 1`). -/
@[expose] def smallQueryProfile : MultiSessionQueryProfile where
  b := ⟨1, 0, 2, 1⟩
  qStart := 1
  qs := fun _ => 1
  hCounterFits32 := by intro _ _; omega

/-- Monotonicity of `RAMWidthOK` in the step budget. -/
theorem ramWidthOK_mono_steps {w T₁ T₂ n : ℕ} (h : T₁ ≤ T₂) (hOK : RAMWidthOK w T₂ n) :
    RAMWidthOK w T₁ n := by
  rw [ramWidthOK_iff_lt_pow] at hOK ⊢
  exact lt_of_le_of_lt
    (Nat.mul_le_mul_right (w + 1) (Nat.add_le_add_right (Nat.add_le_add_right h n) 1)) hOK

/-- Split-aware `pqxdhAddrBudget` never exceeds its unsplit (`stepCostBudgetRAM`) counterpart. -/
theorem pqxdhAddrBudget_le_unsplit (S : Setup) (b : QueryBudget) (T_A nIO : ℕ) :
    pqxdhAddrBudget S b T_A nIO ≤
      T_A + 4 * ramTime (stepCostBudgetRAM S b) b.q_total nIO +
        linkOverhead b.q_total nIO + stepCostBudgetRAM S b * (nIO + 64) := by
  dsimp only [pqxdhAddrBudget, pqxdhTimeH, ramTime]
  have hc : min (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) ≤
      stepCostBudgetRAM S b := Nat.min_le_left _ _
  have h1 := Nat.mul_le_mul_left ramTimeK hc
  have h2 := Nat.mul_le_mul_right (nIO + 64) hc
  omega

private theorem cliAddrBudget_le_unsplit (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (T_A n : ℕ) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let b_ki := keyIndReductionBudget S qStart b
    let nIO := sessionIOBound ℓ qep n
    let cAdapt := bhAdapterCostBudget S b qStart qDR ℓ
    let tAdapt := 4 * ramTime cAdapt qTot nIO + linkOverhead qTot nIO + 2 ^ 17 * cAdapt
    let cBoth := bhE2ECostBudget S b qStart qDR qInst qep ℓ +
      bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ
    let tCompBoth := 4 * ramTime cBoth qTot nIO + linkOverhead qTot nIO + 2 ^ 17 * cBoth
    let cPq := stepCostBudgetRAM S b_ki
    let pqAddr := 4 * ramTime cPq b_ki.q_total (n + 2 ^ 18) +
      linkOverhead b_ki.q_total (n + 2 ^ 18) + cPq * ((n + 2 ^ 18) + 64)
    cliAddrBudget S ℓ qep b qStart qs T_A n ≤
      (T_A + tAdapt) + tCompBoth + pqAddr + sessionTimeH ℓ qep qInst 0 n := by
  dsimp only [cliAddrBudget, modelAddrBudget, cliTimeAdapted, cliAdapterStepCostMin]
  have hAdapt :
      min (bhAdapterCostBudget S b qStart (∑ k ∈ Finset.range qStart, qs k) ℓ)
          (bhAdapterCostBudgetByKind S b qStart (∑ k ∈ Finset.range qStart, qs k) ℓ) ≤
        bhAdapterCostBudget S b qStart (∑ k ∈ Finset.range qStart, qs k) ℓ :=
    Nat.min_le_left _ _
  have hE2E :
      bhE2ECostBudgetMin S b qStart (∑ k ∈ Finset.range qStart, qs k)
          (Finset.sup (Finset.range qStart) qs) qep ℓ ≤
        bhE2ECostBudget S b qStart (∑ k ∈ Finset.range qStart, qs k)
          (Finset.sup (Finset.range qStart) qs) qep ℓ :=
    bhE2ECostBudgetMin_le_unsplit _ _ _ _ _ _ _
  have hPq := pqxdhAddrBudget_le_unsplit S (keyIndReductionBudget S qStart b) 0 (n + 2 ^ 18)
  dsimp only [ramTime] at hPq ⊢
  have hA1 := Nat.mul_le_mul_left ramTimeK hAdapt
  have hC1 := Nat.mul_le_mul_left ramTimeK (Nat.add_le_add_right hE2E
    (bhE2ECostBudgetByKindN S b qStart (∑ k ∈ Finset.range qStart, qs k)
      (Finset.sup (Finset.range qStart) qs) qep ℓ))
  omega

theorem smallCli_widthOK64 :
    RAMWidthOK 64
      (16 * cliAddrBudget smallSetup 64 1 smallQueryProfile.b smallQueryProfile.qStart
        smallQueryProfile.qs (2 ^ 20) (2 ^ 16))
      (sessionIOBound 64 1 (2 ^ 16)) := by
  refine ramWidthOK_mono_steps
    (Nat.mul_le_mul_left 16 (cliAddrBudget_le_unsplit smallSetup 64 1 smallQueryProfile.b
      smallQueryProfile.qStart smallQueryProfile.qs (2 ^ 20) (2 ^ 16))) ?_
  rw [ramWidthOK_iff_lt_pow]
  have hLog2 : Nat.log 2 2 = 1 := by decide
  have hLog4 : Nat.log 2 4 = 2 := by decide
  have hLog8 : Nat.log 2 8 = 3 := by decide
  have hLog16 : Nat.log 2 16 = 4 := by decide
  have hLog22 : Nat.log 2 22 = 4 := by decide
  have hLog24 : Nat.log 2 24 = 4 := by decide
  have hLog1 : Nat.log 2 1 = 0 := by decide
  have hLog3 : Nat.log 2 3 = 1 := by decide
  have hLog12 : Nat.log 2 12 = 3 := by decide
  have hSum : ∑ _k ∈ Finset.range 1, (1 : ℕ) = 1 := by norm_num
  have hSup : Finset.sup (Finset.range 1) (fun _ : ℕ => (1 : ℕ)) = 1 := by
    rw [Finset.sup_const (by decide)]
  dsimp only [bhAdapterCostBudget, bhE2ECostBudget, bhE2ECostBudgetByKindN, stepCostBudgetRAM,
    keyIndReductionBudget, sessionTimeH, sessionStepTimeMax, sessionPrimCap, sessionCostSum,
    ratchetCostBudgetA, ratchetFsAdapterBudgetA, fsRatchetCostBudgetA, spkHopBudgetA,
    spkLeakRedUBudgetA, sessionIOBound, sessionGameAnsBound, sessionAnsSlack,
    ramTime, ramTimeK, ramTime0, ramQueryIOK, linkOverhead, maxForwardJumps, authMaxWireLen,
    smallSetup, smallQueryProfile, SignalPqxdh.Setup.N_spk_tot, SignalPqxdh.Setup.N_opk_tot, SignalPqxdh.Setup.N_no_opk_tot,
    SignalPqxdh.Setup.N_recv_tot, SignalPqxdh.Setup.N_send_opk_tot, SignalPqxdh.Setup.N_send_no_opk_tot, SignalPqxdh.Setup.N_send_tot,
    SignalPqxdh.Setup.N_sess_tot, SignalPqxdh.Setup.N_dh]
  rw [hSum, hSup]
  norm_num [hLog1, hLog2, hLog3, hLog4, hLog8, hLog12, hLog16, hLog22, hLog24]

/-- Concrete `AdmissibleBudget` witness for the real CLI `machineReq` at `w = 64`
(`n = 2 ^ 16, T_A = 2 ^ 20, D_A = 2 ^ 20`, `CliAdvice.default`). -/
@[expose] def smallCliBudget64 :
    AdmissibleBudget (cliMachineReqFor smallSetup 64 1 MainSecurity.Complexity.CliAdvice.default smallQueryProfile) where
  w := 64
  n := 2 ^ 16
  steps := 2 ^ 20
  advice := 2 ^ 20
  hWindow := ⟨by omega, by omega⟩
  hWireMin := le_rfl
  hWidthOK := smallCli_widthOK64
  hAdviceFits := by
    dsimp [Fits, cliMachineReqFor, ramLinkFactor, MainSecurity.Complexity.CliAdvice.default]
    norm_num

/-- Non-vacuity of the real CLI `AdmissibleBudget` at `w = 64` for every concrete `CliScenario`
matching `(smallSetup, ℓ = 64, qep = 1)`. -/
theorem smallCliBudget_nonempty {kem : KemChoice}
    (sc : CliScenario kem smallSetup 64) (hqep : sc.qep = 1) :
    Nonempty (AdmissibleBudget (sc.machineReq MainSecurity.Complexity.CliAdvice.default smallQueryProfile)) := by
  rw [cliScenario_machineReq_eq, hqep]
  exact ⟨smallCliBudget64⟩

/-- Realistic moderate team setup (`N_id = 2 ^ 10`, `4` bundles/principal, `8` OPKs/bundle,
`16` OPK-send + `4` no-OPK-send sessions/principal). -/
@[expose] def moderateTeamSetup : Setup := ⟨2 ^ 10, 4, 8, 4, 16, 4⟩

theorem moderateTeamSetup_fits32 : SetupFits32 moderateTeamSetup := by
  dsimp [SetupFits32, moderateTeamSetup]
  omega

/-- Realistic moderate team `MultiSessionQueryProfile` (`q_ro = 2 ^ 10`, `q_total = 2 ^ 10`,
`q_on = 2 ^ 8`, `qStart = 16` promoted sessions, `qs k = 64` SM queries per session). -/
@[expose] def moderateTeamQueryProfile : MultiSessionQueryProfile where
  b := ⟨2 ^ 10, 0, 2 ^ 10, 2 ^ 8⟩
  qStart := 16
  qs := fun _ => 64
  hCounterFits32 := by intro _ _; omega

theorem moderateTeamCli_widthOK96 :
    RAMWidthOK 96
      (16 * cliAddrBudget moderateTeamSetup 1024 16 moderateTeamQueryProfile.b
        moderateTeamQueryProfile.qStart moderateTeamQueryProfile.qs (2 ^ 40) (2 ^ 16))
      (sessionIOBound 1024 16 (2 ^ 16)) := by
  refine ramWidthOK_mono_steps
    (Nat.mul_le_mul_left 16 (cliAddrBudget_le_unsplit moderateTeamSetup 1024 16
      moderateTeamQueryProfile.b moderateTeamQueryProfile.qStart moderateTeamQueryProfile.qs
      (2 ^ 40) (2 ^ 16))) ?_
  rw [ramWidthOK_iff_lt_pow]
  have hLog16 : Nat.log 2 16 = 4 := by decide
  have hLog17 : Nat.log 2 17 = 4 := by decide
  have hLog65 : Nat.log 2 65 = 6 := by decide
  have hLog1024 : Nat.log 2 1024 = 10 := by decide
  have hLog4096 : Nat.log 2 4096 = 12 := by decide
  have hLog32768 : Nat.log 2 32768 = 15 := by decide
  have hLog20480 : Nat.log 2 20480 = 14 := by decide
  have hLog58368 : Nat.log 2 58368 = 15 := by decide
  have hLog69632 : Nat.log 2 69632 = 16 := by decide
  have hLog3617 : Nat.log 2 3617 = 11 := by decide
  have hSum : ∑ _k ∈ Finset.range 16, (64 : ℕ) = 1024 := by norm_num
  have hSup : Finset.sup (Finset.range 16) (fun _ : ℕ => (64 : ℕ)) = 64 := by
    rw [Finset.sup_const (by decide)]
  dsimp only [bhAdapterCostBudget, bhE2ECostBudget, bhE2ECostBudgetByKindN, stepCostBudgetRAM,
    keyIndReductionBudget, sessionTimeH, sessionStepTimeMax, sessionPrimCap, sessionCostSum,
    ratchetCostBudgetA, ratchetFsAdapterBudgetA, fsRatchetCostBudgetA, spkHopBudgetA,
    spkLeakRedUBudgetA, sessionIOBound, sessionGameAnsBound, sessionAnsSlack,
    ramTime, ramTimeK, ramTime0, ramQueryIOK, linkOverhead, maxForwardJumps, authMaxWireLen,
    moderateTeamSetup, moderateTeamQueryProfile, SignalPqxdh.Setup.N_spk_tot, SignalPqxdh.Setup.N_opk_tot,
    SignalPqxdh.Setup.N_no_opk_tot, SignalPqxdh.Setup.N_recv_tot, SignalPqxdh.Setup.N_send_opk_tot, SignalPqxdh.Setup.N_send_no_opk_tot,
    SignalPqxdh.Setup.N_send_tot, SignalPqxdh.Setup.N_sess_tot, SignalPqxdh.Setup.N_dh]
  rw [hSum, hSup]
  norm_num [hLog16, hLog17, hLog65, hLog1024, hLog4096, hLog32768, hLog20480, hLog58368,
    hLog69632, hLog3617]

/-- Concrete `AdmissibleBudget` witness for the real CLI `machineReq` at the moderate team profile
(`w = 96, n = 2 ^ 16, T_A = 2 ^ 40, D_A = 2 ^ 32`, `CliAdvice.default`). -/
@[expose] def moderateTeamCliBudget96 :
    AdmissibleBudget
      (cliMachineReqFor moderateTeamSetup 1024 16 MainSecurity.Complexity.CliAdvice.default moderateTeamQueryProfile) where
  w := 96
  n := 2 ^ 16
  steps := 2 ^ 40
  advice := 2 ^ 32
  hWindow := ⟨by omega, by omega⟩
  hWireMin := le_rfl
  hWidthOK := moderateTeamCli_widthOK96
  hAdviceFits := by
    dsimp [Fits, cliMachineReqFor, ramLinkFactor, MainSecurity.Complexity.CliAdvice.default]
    norm_num

/-- Non-vacuity of the real CLI `AdmissibleBudget` at `w = 96` for every concrete `CliScenario`
matching `(moderateTeamSetup, ℓ = 1024, qep = 16)`. -/
theorem moderateTeamCliBudget_nonempty {kem : KemChoice}
    (sc : CliScenario kem moderateTeamSetup 1024) (hqep : sc.qep = 16) :
    Nonempty (AdmissibleBudget (sc.machineReq MainSecurity.Complexity.CliAdvice.default moderateTeamQueryProfile)) := by
  rw [cliScenario_machineReq_eq, hqep]
  exact ⟨moderateTeamCliBudget96⟩

/-! ### 4b. `keygen`-realizable concrete setups (`SetupMatchesKeygen S`: `N_recv = 1, N_opk ≤ 100`) -/

/-- Exact `MachineReq` used by `KeygenCliScenario.machineReq` at `(S, ℓ, qep, advice, qp)`. -/
@[expose] def keygenCliMachineReqFor (S : Setup) (ℓ qep : ℕ) (advice : CliAdvice)
    (qp : MultiSessionQueryProfile) : MachineReq where
  minWire := cliKeygenWireMin
  bankCap := .single
  addrBudget := fun T_A n => cliKeygenAddrBudget S ℓ qep qp.b qp.qStart qp.qs T_A n
  ioBound := fun n => sessionIOBound ℓ qep n
  reductionAdvice := advice.cli

theorem keygenCliScenario_machineReq_eq {S : Setup} {ℓ : ℕ}
    (sc : KeygenCliScenario S ℓ) (advice : CliAdvice) (qp : MultiSessionQueryProfile) :
    sc.machineReq advice qp = keygenCliMachineReqFor S ℓ sc.qep advice qp :=
  rfl

/-- Small `keygen`-realizable setup (`N_id = 2`, `N_recv = 1`, `N_opk = 2 ≤ 100`, `2` no-OPK
receives, `2` OPK-send + `2` no-OPK-send per principal; satisfies `SetupMatchesKeygen`). -/
@[expose] def keygenSmallSetup : Setup := ⟨2, 1, 2, 2, 2, 2⟩

theorem keygenSmallSetup_matchesKeygen : SetupMatchesKeygen keygenSmallSetup := by
  dsimp [SetupMatchesKeygen, SetupFits32, keygenSmallSetup]
  omega

theorem keygenSmallCli_widthOK64 :
    RAMWidthOK 64
      (16 * cliKeygenAddrBudget keygenSmallSetup 64 1 smallQueryProfile.b smallQueryProfile.qStart
        smallQueryProfile.qs (2 ^ 20) (2 ^ 16))
      (sessionIOBound 64 1 (2 ^ 16)) := by
  change RAMWidthOK 64
    (16 * cliAddrBudget keygenSmallSetup 64 1 smallQueryProfile.b smallQueryProfile.qStart
      smallQueryProfile.qs (2 ^ 20) (2 ^ 16))
    (sessionIOBound 64 1 (2 ^ 16))
  refine ramWidthOK_mono_steps
    (Nat.mul_le_mul_left 16 (cliAddrBudget_le_unsplit keygenSmallSetup 64 1 smallQueryProfile.b
      smallQueryProfile.qStart smallQueryProfile.qs (2 ^ 20) (2 ^ 16))) ?_
  rw [ramWidthOK_iff_lt_pow]
  have hLog1 : Nat.log 2 1 = 0 := by decide
  have hLog2 : Nat.log 2 2 = 1 := by decide
  have hLog3 : Nat.log 2 3 = 1 := by decide
  have hLog4 : Nat.log 2 4 = 2 := by decide
  have hLog8 : Nat.log 2 8 = 3 := by decide
  have hLog10 : Nat.log 2 10 = 3 := by decide
  have hLog16 : Nat.log 2 16 = 4 := by decide
  have hSum : ∑ _k ∈ Finset.range 1, (1 : ℕ) = 1 := by norm_num
  have hSup : Finset.sup (Finset.range 1) (fun _ : ℕ => (1 : ℕ)) = 1 := by
    rw [Finset.sup_const (by decide)]
  dsimp only [bhAdapterCostBudget, bhE2ECostBudget, bhE2ECostBudgetByKindN, stepCostBudgetRAM,
    keyIndReductionBudget, sessionTimeH, sessionStepTimeMax, sessionPrimCap, sessionCostSum,
    ratchetCostBudgetA, ratchetFsAdapterBudgetA, fsRatchetCostBudgetA, spkHopBudgetA,
    spkLeakRedUBudgetA, sessionIOBound, sessionGameAnsBound, sessionAnsSlack,
    ramTime, ramTimeK, ramTime0, ramQueryIOK, linkOverhead, maxForwardJumps, authMaxWireLen,
    keygenSmallSetup, smallQueryProfile, SignalPqxdh.Setup.N_spk_tot, SignalPqxdh.Setup.N_opk_tot,
    SignalPqxdh.Setup.N_no_opk_tot, SignalPqxdh.Setup.N_recv_tot, SignalPqxdh.Setup.N_send_opk_tot,
    SignalPqxdh.Setup.N_send_no_opk_tot, SignalPqxdh.Setup.N_send_tot, SignalPqxdh.Setup.N_sess_tot,
    SignalPqxdh.Setup.N_dh]
  rw [hSum, hSup]
  norm_num [hLog1, hLog2, hLog3, hLog4, hLog8, hLog10, hLog16]

/-- Concrete `AdmissibleBudget` witness for the `keygen`-backed CLI `machineReq` at `w = 64`
(`keygenSmallSetup`, `n = 2 ^ 16, T_A = 2 ^ 20, D_A = 2 ^ 20`, `CliAdvice.default`). -/
@[expose] def keygenSmallCliBudget64 :
    AdmissibleBudget
      (keygenCliMachineReqFor keygenSmallSetup 64 1 MainSecurity.Complexity.CliAdvice.default
        smallQueryProfile) where
  w := 64
  n := 2 ^ 16
  steps := 2 ^ 20
  advice := 2 ^ 20
  hWindow := ⟨by omega, by omega⟩
  hWireMin := le_rfl
  hWidthOK := keygenSmallCli_widthOK64
  hAdviceFits := by
    dsimp [Fits, keygenCliMachineReqFor, ramLinkFactor, MainSecurity.Complexity.CliAdvice.default]
    norm_num

/-- Non-vacuity of the `keygen`-backed CLI `AdmissibleBudget` at `w = 64` for every
`KeygenCliScenario keygenSmallSetup 64` with `sc.qep = 1`. -/
theorem keygenSmallCliBudget_nonempty
    (sc : KeygenCliScenario keygenSmallSetup 64) (hqep : sc.qep = 1) :
    Nonempty (AdmissibleBudget
      (sc.machineReq MainSecurity.Complexity.CliAdvice.default smallQueryProfile)) := by
  rw [keygenCliScenario_machineReq_eq, hqep]
  exact ⟨keygenSmallCliBudget64⟩

/-- Realistic `keygen`-realizable moderate team setup (`N_id = 2 ^ 10`, `N_recv = 1`,
`N_opk = 8 ≤ 100` OPKs/principal, `4` no-OPK receives, `16` OPK-send + `4` no-OPK-send per
principal; satisfies `SetupMatchesKeygen`). -/
@[expose] def keygenTeamSetup : Setup := ⟨2 ^ 10, 1, 8, 4, 16, 4⟩

theorem keygenTeamSetup_matchesKeygen : SetupMatchesKeygen keygenTeamSetup := by
  dsimp [SetupMatchesKeygen, SetupFits32, keygenTeamSetup]
  omega

theorem keygenTeamCli_widthOK96 :
    RAMWidthOK 96
      (16 * cliKeygenAddrBudget keygenTeamSetup 1024 16 moderateTeamQueryProfile.b
        moderateTeamQueryProfile.qStart moderateTeamQueryProfile.qs (2 ^ 40) (2 ^ 16))
      (sessionIOBound 1024 16 (2 ^ 16)) := by
  change RAMWidthOK 96
    (16 * cliAddrBudget keygenTeamSetup 1024 16 moderateTeamQueryProfile.b
      moderateTeamQueryProfile.qStart moderateTeamQueryProfile.qs (2 ^ 40) (2 ^ 16))
    (sessionIOBound 1024 16 (2 ^ 16))
  refine ramWidthOK_mono_steps
    (Nat.mul_le_mul_left 16 (cliAddrBudget_le_unsplit keygenTeamSetup 1024 16
      moderateTeamQueryProfile.b moderateTeamQueryProfile.qStart moderateTeamQueryProfile.qs
      (2 ^ 40) (2 ^ 16))) ?_
  rw [ramWidthOK_iff_lt_pow]
  have hLog16 : Nat.log 2 16 = 4 := by decide
  have hLog17 : Nat.log 2 17 = 4 := by decide
  have hLog65 : Nat.log 2 65 = 6 := by decide
  have hLog1024 : Nat.log 2 1024 = 10 := by decide
  have hLog3617 : Nat.log 2 3617 = 11 := by decide
  have hLog4096 : Nat.log 2 4096 = 12 := by decide
  have hLog8192 : Nat.log 2 8192 = 13 := by decide
  have hLog12288 : Nat.log 2 12288 = 13 := by decide
  have hLog20480 : Nat.log 2 20480 = 14 := by decide
  have hLog30720 : Nat.log 2 30720 = 14 := by decide
  have hLog32768 : Nat.log 2 32768 = 15 := by decide
  have hSum : ∑ _k ∈ Finset.range 16, (64 : ℕ) = 1024 := by norm_num
  have hSup : Finset.sup (Finset.range 16) (fun _ : ℕ => (64 : ℕ)) = 64 := by
    rw [Finset.sup_const (by decide)]
  dsimp only [bhAdapterCostBudget, bhE2ECostBudget, bhE2ECostBudgetByKindN, stepCostBudgetRAM,
    keyIndReductionBudget, sessionTimeH, sessionStepTimeMax, sessionPrimCap, sessionCostSum,
    ratchetCostBudgetA, ratchetFsAdapterBudgetA, fsRatchetCostBudgetA, spkHopBudgetA,
    spkLeakRedUBudgetA, sessionIOBound, sessionGameAnsBound, sessionAnsSlack,
    ramTime, ramTimeK, ramTime0, ramQueryIOK, linkOverhead, maxForwardJumps, authMaxWireLen,
    keygenTeamSetup, moderateTeamQueryProfile, SignalPqxdh.Setup.N_spk_tot,
    SignalPqxdh.Setup.N_opk_tot, SignalPqxdh.Setup.N_no_opk_tot, SignalPqxdh.Setup.N_recv_tot,
    SignalPqxdh.Setup.N_send_opk_tot, SignalPqxdh.Setup.N_send_no_opk_tot,
    SignalPqxdh.Setup.N_send_tot, SignalPqxdh.Setup.N_sess_tot, SignalPqxdh.Setup.N_dh]
  rw [hSum, hSup]
  norm_num [hLog16, hLog17, hLog65, hLog1024, hLog3617, hLog4096, hLog8192, hLog12288, hLog20480,
    hLog30720, hLog32768]

/-- Concrete `AdmissibleBudget` witness for the `keygen`-backed CLI `machineReq` at the moderate
team profile (`keygenTeamSetup`, `w = 96, n = 2 ^ 16, T_A = 2 ^ 40, D_A = 2 ^ 32`,
`CliAdvice.default`). -/
@[expose] def keygenTeamCliBudget96 :
    AdmissibleBudget
      (keygenCliMachineReqFor keygenTeamSetup 1024 16 MainSecurity.Complexity.CliAdvice.default
        moderateTeamQueryProfile) where
  w := 96
  n := 2 ^ 16
  steps := 2 ^ 40
  advice := 2 ^ 32
  hWindow := ⟨by omega, by omega⟩
  hWireMin := le_rfl
  hWidthOK := keygenTeamCli_widthOK96
  hAdviceFits := by
    dsimp [Fits, keygenCliMachineReqFor, ramLinkFactor, MainSecurity.Complexity.CliAdvice.default]
    norm_num

/-- Non-vacuity of the `keygen`-backed CLI `AdmissibleBudget` at `w = 96` for every
`KeygenCliScenario keygenTeamSetup 1024` with `sc.qep = 16`. -/
theorem keygenTeamCliBudget_nonempty
    (sc : KeygenCliScenario keygenTeamSetup 1024) (hqep : sc.qep = 16) :
    Nonempty (AdmissibleBudget
      (sc.machineReq MainSecurity.Complexity.CliAdvice.default moderateTeamQueryProfile)) := by
  rw [keygenCliScenario_machineReq_eq, hqep]
  exact ⟨keygenTeamCliBudget96⟩


end Computational.Proofs.WordRAM.Abstract.ConcreteProfileProofs
