/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.ConcreteProfiles
public import Computational.Specifications.LibsignalCli.HeadlineClean

/-!
# Pre-`keygen` Concrete Assumption Helpers (`PqxdhMPrimConcreteAssumptions`, `SessionMPrimConcreteAssumptions`)

**Checked by Lean.** Companion module holding the pre-`keygen` (`CliScenario` / `CliOverhead` /
`realPEParams`) methods on `PqxdhMPrimConcreteAssumptions` and `SessionMPrimConcreteAssumptions`,
used by `BugInjection/Framework/ComputationalDisproof.lean` and pre-`keygen` proof showcases in
`Computational/Proofs/WordRAM/Abstract/`.

Kept outside `Computational/Specifications/LibsignalCli/ConcreteProfiles.lean` (and outside
`Computational/Theorems/Main.lean` and `comparator/ComparatorChallenge/`) so that
`ConcreteProfiles.lean` stays strictly module-level and constant-closure decoupled from
`HeadlineClean.lean`, `CliBudgets.lean`, `ElfNative.lean`, and `L4` (`CliBinaryPq.lean`,
`PqDir.lean`, `SmDir.lean`, `RecordCodecs/Proto.lean`).
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators ENNReal

namespace CryptoVerification.LibsignalCli.Concrete

open MainSecurity.Complexity
open SignalPqxdh SignalPqxdh.Security
open CryptoGames.RFC7748 (X25519Pt x25519Dh x25519EncPt x25519Delta)
open CryptoVerification.SignalSession (realPEParams)
open CryptoVerification.E2E.Abstract (CliOverhead CliScenario KemChoice MultiSessionQueryProfile
  sessionAbstractBound)

namespace PqxdhMPrimConcreteAssumptions

noncomputable def sigClaim {kem : KemChoice} {S : Setup} {ℓ : ℕ}
    (a : PqxdhMPrimConcreteAssumptions) (qp : MultiSessionQueryProfile)
    (w : ℕ) (ov : CliOverhead) : HardnessClaim.{0} :=
  let b_ki := qp.b_ki S
  gapSigMPrimClaim ℓ X25519Pt (kem.modelPrimsBundle ℓ) w ov.T_prim ov.D_prim
    (2 * min S.N_spk_tot S.N_recv) (gdhQueryBudget S b_ki)
    (gdhPrimQueryBudget S b_ki + ov.cAdvK) ov.cAdvK a.epsSig

noncomputable def kemClaim {kem : KemChoice} {S : Setup} {ℓ : ℕ}
    (a : PqxdhMPrimConcreteAssumptions) (qp : MultiSessionQueryProfile)
    (w : ℕ) (ov : CliOverhead) : HardnessClaim.{1} :=
  let b_ki := qp.b_ki S
  kemShCrMPrimClaim ℓ X25519Pt (kem.modelPrimsBundle ℓ) w (2 * ov.T_prim) ov.D_prim
    (primQueryBudget S b_ki + ov.cAdvK) ov.cAdvK a.epsKemShCr

noncomputable def dhClaim {kem : KemChoice} {S : Setup} {ℓ : ℕ}
    (a : PqxdhMPrimConcreteAssumptions) (qp : MultiSessionQueryProfile)
    (w : ℕ) (ov : CliOverhead) : HardnessClaim.{0} :=
  let b_ki := qp.b_ki S
  gapDhMPrimClaim ℓ X25519Pt (kem.modelPrimsBundle ℓ) w ov.T_prim ov.D_prim
    (gdhQueryBudget S b_ki) (2 * min S.N_spk_tot S.N_recv)
    (gdhPrimQueryBudget S b_ki + ov.cAdvK) ov.cAdvK a.epsGapDh

/-- All 3 Clause-2 PQXDH `MPrim` primitive `(t, ε)` assumptions hold (pre-`keygen` CLI). -/
def Holds {kem : KemChoice} {S : Setup} {ℓ : ℕ}
    (a : PqxdhMPrimConcreteAssumptions) (qp : MultiSessionQueryProfile)
    (w : ℕ) (ov : CliOverhead) : Prop :=
  (a.sigClaim (kem := kem) (S := S) (ℓ := ℓ) qp w ov).Holds ∧
    (a.kemClaim (kem := kem) (S := S) (ℓ := ℓ) qp w ov).Holds ∧
    (a.dhClaim (kem := kem) (S := S) (ℓ := ℓ) qp w ov).Holds

/-- At least one of `GapSigMPrim`, `KemShCrMPrim`, or `GapDhMPrim` is broken by an explicit
admissible Word-RAM adversary (pre-`keygen` CLI). -/
def AnyBroken {kem : KemChoice} {S : Setup} {ℓ : ℕ}
    (a : PqxdhMPrimConcreteAssumptions) (qp : MultiSessionQueryProfile)
    (w : ℕ) (ov : CliOverhead) : Prop :=
  (a.sigClaim (kem := kem) (S := S) (ℓ := ℓ) qp w ov).Broken ∨
    (a.kemClaim (kem := kem) (S := S) (ℓ := ℓ) qp w ov).Broken ∨
    (a.dhClaim (kem := kem) (S := S) (ℓ := ℓ) qp w ov).Broken

/-- Closed-form Clause-2 PQXDH bound evaluated at `(epsSig, epsKemShCr, epsGapDh)` (pre-`keygen`). -/
noncomputable def totalBound {kem : KemChoice} {S : Setup} {ℓ : ℕ}
    (a : PqxdhMPrimConcreteAssumptions) (sc : CliScenario kem S ℓ)
    (qp : MultiSessionQueryProfile) : ℝ≥0∞ :=
  pqxdhKeyIndAdvantageBoundActiveδ S (qp.b_ki S).q_on sc.δ_kem a.epsSig a.epsKemShCr a.epsGapDh

end PqxdhMPrimConcreteAssumptions

namespace SessionMPrimConcreteAssumptions

/-- All 8 Session `MPrim` primitive hardness claims hold for promoted session `k` (pre-`keygen`). -/
def HoldsAt {kem : KemChoice} {S : Setup} {ℓ : ℕ}
    (a : SessionMPrimConcreteAssumptions) (sc : CliScenario kem S ℓ)
    (qp : MultiSessionQueryProfile) (w : ℕ) (ov : CliOverhead) (k : ℕ) : Prop :=
  let MP := kem.modelPrimsBundle ℓ
  let q := qp.qs k
  let e := a.sessEps k
  (ckaMPrimClaim ℓ X25519Pt MP sc.qep q w ov.T_sess ov.D_sessH ov.cSess e.cka).Holds ∧
  (prngMPrimClaim ℓ X25519Pt MP q w ov.T_sess ov.D_sessH ov.cSess e.prng).Holds ∧
  (chainPrgMPrimClaim ℓ X25519Pt MP q w ov.T_sess ov.D_sessH ov.cSess e.chainPrg).Holds ∧
  (saltPrfMPrimClaim ℓ X25519Pt MP q w ov.T_sess ov.D_sessH ov.cSess e.saltPrf).Holds ∧
  (multiWireOtccaMPrimClaim ℓ X25519Pt MP q w ov.T_sess ov.D_sessH ov.cSess e.multiWireOtcca).Holds ∧
  (rootPrgMPrimClaim ℓ X25519Pt MP w ov.T_sess ov.D_sessH ov.cSess e.rootPrg).Holds ∧
  (extractPrfMPrimClaim ℓ X25519Pt MP q w ov.T_sess ov.D_sessH ov.cSess e.extractPrf).Holds ∧
  (expandPrgMPrimClaim ℓ X25519Pt MP w ov.T_sess ov.D_sessH ov.cSess e.expandPrg).Holds

/-- At least one of the 8 Session `MPrim` primitive hardness claims at session `k` is broken
(pre-`keygen`). -/
def BrokenAt {kem : KemChoice} {S : Setup} {ℓ : ℕ}
    (a : SessionMPrimConcreteAssumptions) (sc : CliScenario kem S ℓ)
    (qp : MultiSessionQueryProfile) (w : ℕ) (ov : CliOverhead) (k : ℕ) : Prop :=
  let MP := kem.modelPrimsBundle ℓ
  let q := qp.qs k
  let e := a.sessEps k
  (ckaMPrimClaim ℓ X25519Pt MP sc.qep q w ov.T_sess ov.D_sessH ov.cSess e.cka).Broken ∨
  (prngMPrimClaim ℓ X25519Pt MP q w ov.T_sess ov.D_sessH ov.cSess e.prng).Broken ∨
  (chainPrgMPrimClaim ℓ X25519Pt MP q w ov.T_sess ov.D_sessH ov.cSess e.chainPrg).Broken ∨
  (saltPrfMPrimClaim ℓ X25519Pt MP q w ov.T_sess ov.D_sessH ov.cSess e.saltPrf).Broken ∨
  (multiWireOtccaMPrimClaim ℓ X25519Pt MP q w ov.T_sess ov.D_sessH ov.cSess e.multiWireOtcca).Broken ∨
  (rootPrgMPrimClaim ℓ X25519Pt MP w ov.T_sess ov.D_sessH ov.cSess e.rootPrg).Broken ∨
  (extractPrfMPrimClaim ℓ X25519Pt MP q w ov.T_sess ov.D_sessH ov.cSess e.extractPrf).Broken ∨
  (expandPrgMPrimClaim ℓ X25519Pt MP w ov.T_sess ov.D_sessH ov.cSess e.expandPrg).Broken

/-- Every Session `MPrim` primitive assumption holds across all `k < qp.qStart` (pre-`keygen`). -/
def Holds {kem : KemChoice} {S : Setup} {ℓ : ℕ}
    (a : SessionMPrimConcreteAssumptions) (sc : CliScenario kem S ℓ)
    (qp : MultiSessionQueryProfile) (w : ℕ) (ov : CliOverhead) : Prop :=
  ∀ k < qp.qStart, a.HoldsAt sc qp w ov k

/-- Some promoted session `k < qp.qStart` breaks one of the 8 Session `MPrim` assumptions
(pre-`keygen`). -/
def AnyBroken {kem : KemChoice} {S : Setup} {ℓ : ℕ}
    (a : SessionMPrimConcreteAssumptions) (sc : CliScenario kem S ℓ)
    (qp : MultiSessionQueryProfile) (w : ℕ) (ov : CliOverhead) : Prop :=
  ∃ k < qp.qStart, a.BrokenAt sc qp w ov k

/-- Sum of `sessionAbstractBound` evaluated at `a.sessEps k` (pre-`keygen`). -/
noncomputable def boundSum {kem : KemChoice} {S : Setup} {ℓ : ℕ}
    (a : SessionMPrimConcreteAssumptions) (sc : CliScenario kem S ℓ)
    (qp : MultiSessionQueryProfile) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range qp.qStart,
    sessionAbstractBound realPEParams.C x25519Dh x25519EncPt sc.qep (qp.qs k) x25519Delta
      (a.sessEps k)

end SessionMPrimConcreteAssumptions

end CryptoVerification.LibsignalCli.Concrete
