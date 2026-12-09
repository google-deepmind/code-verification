/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Complexity.ConcreteSecurity
public import Computational.Specifications.Complexity.HeadlineConcrete
public import Computational.Specifications.LibsignalCli.HeadlineKeygenClean

/-!
# Concrete Hardness Claims and Binary Security Profiles for `libsignal-cli`

**Trusted: the statement.** Defines the `MPrim`-augmented `HardnessClaim` constructors and
assumption bundles (`PqxdhMPrimConcreteAssumptions`, `SessionMPrimConcreteAssumptions`) used by
`ConcreteBenchmark.lean`, together with the parameterized `(t, ε) → (t', ε')` security and
contrapositive attack-refutation predicates (`CliBinaryConcreteSecureClause{1,2}`,
`CliBinaryAttackBreaksClause{1,2}`) over `keygen`-backed execution (`KeygenCliScenario`).

Pre-`keygen` assumption helpers live in `ConcreteProfilesPreKeygen.lean`; proofs and concrete
parameter instantiations live in `Computational/Proofs/WordRAM/Abstract/ConcreteProfileProofs.lean`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators ENNReal
open OracleComp OracleSpec

namespace CryptoVerification.LibsignalCli.Concrete

open MainSecurity MainSecurity.Complexity
open SignalPqxdh SignalPqxdh.Security SignalPqxdh.Security.Abstract
open CryptoGames.RFC7748 (X25519Pt x25519Dh x25519EncPt x25519Delta)
open CryptoVerification.SignalSession (CliReachesSampleNttStuckKeygen cliRun realPEParamsWithKeygen)
open CryptoVerification.E2E (CliGameAdversary CliHonestSendCoins cliGameAdversaryReassoc)
open CryptoVerification.E2E.Abstract (BhKeygenCliGA KeygenCliOverhead KeygenCliScenario
  ModelPrimBundle MultiSessionQueryProfile SessInSecValues keygenModelPrimsBundle
  sessionAbstractBound)

/-! ## 1. `MPrimGA`-enabled `HardnessClaim` constructors (PQXDH & Session) -/

/-- Concrete `HardnessClaim` wrapping `InSecKeyInd1KeyRealMPrim` (Clause 1 standard-model
protocol-level real-HKDF handshake assumption; alias of
`HeadlineConcrete.modelKeyIndRealMPrimClaim`). -/
noncomputable abbrev keyIndRealMPrimClaim (ℓ : ℕ) (Pt : Type)
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (MP : ModelPrimBundle ℓ Pt)
    (w n_ki T D : ℕ) (b : QueryBudget) (q_mprim : ℕ) (eps : ℝ≥0∞) : HardnessClaim.{0} :=
  HeadlineConcrete.modelKeyIndRealMPrimClaim ℓ Pt S MP w n_ki T D b q_mprim eps

/-- Concrete `HardnessClaim` wrapping `InSecGapSigMPrim`
(alias of `HeadlineConcrete.modelGapSigMPrimClaim`). -/
noncomputable abbrev gapSigMPrimClaim (ℓ : ℕ) (Pt : Type)
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimBundle ℓ Pt) (w T D q_sig q_ddh q_prim q_sess : ℕ) (eps : ℝ≥0∞) :
    HardnessClaim.{0} :=
  HeadlineConcrete.modelGapSigMPrimClaim ℓ Pt MP w T D q_sig q_ddh q_prim q_sess eps

/-- Concrete `HardnessClaim` wrapping `InSecKemShCrMPrim`
(alias of `HeadlineConcrete.modelKemShCrMPrimClaim`). -/
noncomputable abbrev kemShCrMPrimClaim (ℓ : ℕ) (Pt : Type)
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimBundle ℓ Pt) (w T D q_prim q_sess : ℕ) (eps : ℝ≥0∞) :
    HardnessClaim.{1} :=
  HeadlineConcrete.modelKemShCrMPrimClaim ℓ Pt MP w T D q_prim q_sess eps

/-- Concrete `HardnessClaim` wrapping `InSecGapDhMPrim`
(alias of `HeadlineConcrete.modelGapDhMPrimClaim`). -/
noncomputable abbrev gapDhMPrimClaim (ℓ : ℕ) (Pt : Type)
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimBundle ℓ Pt) (w T D q_ddh q_sig q_prim q_sess : ℕ) (eps : ℝ≥0∞) :
    HardnessClaim.{0} :=
  HeadlineConcrete.modelGapDhMPrimClaim ℓ Pt MP w T D q_ddh q_sig q_prim q_sess eps

/-- Concrete Clause-2 PQXDH `MPrim` primitive thresholds `(epsSig, epsKemShCr, epsGapDh)`. -/
structure PqxdhMPrimConcreteAssumptions where
  epsSig : ℝ≥0∞
  epsKemShCr : ℝ≥0∞
  epsGapDh : ℝ≥0∞

namespace PqxdhMPrimConcreteAssumptions

/-- Concrete `GapSigEufCma` (`MPrim`) hardness claim instantiated at `keygen`-backed CLI budgets. -/
noncomputable def sigClaimKeygen {S : Setup} {ℓ : ℕ}
    (a : PqxdhMPrimConcreteAssumptions) (qp : MultiSessionQueryProfile)
    (w : ℕ) (ov : KeygenCliOverhead) : HardnessClaim.{0} :=
  let b_ki := qp.b_ki S
  gapSigMPrimClaim ℓ X25519Pt (keygenModelPrimsBundle ℓ) w ov.T_prim ov.D_prim
    (2 * min S.N_spk_tot S.N_recv) (gdhQueryBudget S b_ki)
    (gdhPrimQueryBudget S b_ki + ov.cAdvK) ov.cAdvK a.epsSig

/-- Concrete `KemShCr` (`MPrim`) hardness claim instantiated at `keygen`-backed CLI budgets. -/
noncomputable def kemClaimKeygen {S : Setup} {ℓ : ℕ}
    (a : PqxdhMPrimConcreteAssumptions) (qp : MultiSessionQueryProfile)
    (w : ℕ) (ov : KeygenCliOverhead) : HardnessClaim.{1} :=
  let b_ki := qp.b_ki S
  kemShCrMPrimClaim ℓ X25519Pt (keygenModelPrimsBundle ℓ) w (2 * ov.T_prim) ov.D_prim
    (primQueryBudget S b_ki + ov.cAdvK) ov.cAdvK a.epsKemShCr

/-- Concrete `GapDhWithSign` (`MPrim`) hardness claim instantiated at `keygen`-backed CLI budgets. -/
noncomputable def dhClaimKeygen {S : Setup} {ℓ : ℕ}
    (a : PqxdhMPrimConcreteAssumptions) (qp : MultiSessionQueryProfile)
    (w : ℕ) (ov : KeygenCliOverhead) : HardnessClaim.{0} :=
  let b_ki := qp.b_ki S
  gapDhMPrimClaim ℓ X25519Pt (keygenModelPrimsBundle ℓ) w ov.T_prim ov.D_prim
    (gdhQueryBudget S b_ki) (2 * min S.N_spk_tot S.N_recv)
    (gdhPrimQueryBudget S b_ki + ov.cAdvK) ov.cAdvK a.epsGapDh

/-- All 3 Clause-2 PQXDH `MPrim` primitive `(t, ε)` assumptions hold (`keygen`-backed CLI). -/
def HoldsKeygen {S : Setup} {ℓ : ℕ}
    (a : PqxdhMPrimConcreteAssumptions) (qp : MultiSessionQueryProfile)
    (w : ℕ) (ov : KeygenCliOverhead) : Prop :=
  (a.sigClaimKeygen (S := S) (ℓ := ℓ) qp w ov).Holds ∧
    (a.kemClaimKeygen (S := S) (ℓ := ℓ) qp w ov).Holds ∧
    (a.dhClaimKeygen (S := S) (ℓ := ℓ) qp w ov).Holds

/-- At least one of `GapSigMPrim`, `KemShCrMPrim`, or `GapDhMPrim` is broken by an explicit
admissible Word-RAM adversary (`keygen`-backed CLI). -/
def AnyBrokenKeygen {S : Setup} {ℓ : ℕ}
    (a : PqxdhMPrimConcreteAssumptions) (qp : MultiSessionQueryProfile)
    (w : ℕ) (ov : KeygenCliOverhead) : Prop :=
  (a.sigClaimKeygen (S := S) (ℓ := ℓ) qp w ov).Broken ∨
    (a.kemClaimKeygen (S := S) (ℓ := ℓ) qp w ov).Broken ∨
    (a.dhClaimKeygen (S := S) (ℓ := ℓ) qp w ov).Broken

/-- Closed-form Clause-2 PQXDH bound evaluated at `(epsSig, epsKemShCr, epsGapDh)`
(`keygen`-backed CLI). -/
noncomputable def totalBoundKeygen {S : Setup} {ℓ : ℕ}
    (a : PqxdhMPrimConcreteAssumptions) (sc : KeygenCliScenario S ℓ)
    (qp : MultiSessionQueryProfile) : ℝ≥0∞ :=
  pqxdhKeyIndAdvantageBoundActiveδ S (qp.b_ki S).q_on sc.δ_kem a.epsSig a.epsKemShCr a.epsGapDh

end PqxdhMPrimConcreteAssumptions

/-! ### The 8 Session `MPrim` `HardnessClaim` constructors -/

section SessionMPrimClaims

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]

/-- CKA `HardnessClaim` over `MPrimGA`, uniformly across heal epochs `h_ep ≤ qep + 2`
(alias of `HeadlineConcrete.modelCkaMPrimClaim`). -/
noncomputable abbrev ckaMPrimClaim (MP : ModelPrimBundle ℓ Pt) (qep q w T D q_mprim : ℕ)
    (eps : ℝ≥0∞) : HardnessClaim.{0} :=
  HeadlineConcrete.modelCkaMPrimClaim ℓ Pt MP qep q w T D q_mprim eps

/-- PRF-PRNG `HardnessClaim` over `MPrimGA` (alias of `HeadlineConcrete.modelPrngMPrimClaim`). -/
noncomputable abbrev prngMPrimClaim (MP : ModelPrimBundle ℓ Pt) (q w T D q_mprim : ℕ)
    (eps : ℝ≥0∞) : HardnessClaim.{0} :=
  HeadlineConcrete.modelPrngMPrimClaim ℓ Pt MP q w T D q_mprim eps

/-- Chain-KDF PRG `HardnessClaim` over `MPrimGA`, uniformly across `idx < fsSlotCount (fsQA q)`
(alias of `HeadlineConcrete.modelChainPrgMPrimClaim`). -/
noncomputable abbrev chainPrgMPrimClaim (MP : ModelPrimBundle ℓ Pt) (q w T D q_mprim : ℕ)
    (eps : ℝ≥0∞) : HardnessClaim.{0} :=
  HeadlineConcrete.modelChainPrgMPrimClaim ℓ Pt MP q w T D q_mprim eps

/-- Salt-PRF `HardnessClaim` over `MPrimGA`
(alias of `HeadlineConcrete.modelSaltPrfMPrimClaim`). -/
noncomputable abbrev saltPrfMPrimClaim (MP : ModelPrimBundle ℓ Pt) (q w T D q_mprim : ℕ)
    (eps : ℝ≥0∞) : HardnessClaim.{0} :=
  HeadlineConcrete.modelSaltPrfMPrimClaim ℓ Pt MP q w T D q_mprim eps

/-- Multi-slot wire OT-CCA AEAD `HardnessClaim` over `MPrimGA`
(alias of `HeadlineConcrete.modelMultiWireOtccaMPrimClaim`). -/
noncomputable abbrev multiWireOtccaMPrimClaim (MP : ModelPrimBundle ℓ Pt) (q w T D q_mprim : ℕ)
    (eps : ℝ≥0∞) : HardnessClaim.{0} :=
  HeadlineConcrete.modelMultiWireOtccaMPrimClaim ℓ Pt MP q w T D q_mprim eps

/-- Root-KDF PRG `HardnessClaim` over `MPrimGA`
(alias of `HeadlineConcrete.modelRootPrgMPrimClaim`). -/
noncomputable abbrev rootPrgMPrimClaim (MP : ModelPrimBundle ℓ Pt) (w T D q_mprim : ℕ)
    (eps : ℝ≥0∞) : HardnessClaim.{0} :=
  HeadlineConcrete.modelRootPrgMPrimClaim ℓ Pt MP w T D q_mprim eps

/-- HKDF-Extract PRF `HardnessClaim` over `MPrimGA`
(alias of `HeadlineConcrete.modelExtractPrfMPrimClaim`). -/
noncomputable abbrev extractPrfMPrimClaim (MP : ModelPrimBundle ℓ Pt) (q w T D q_mprim : ℕ)
    (eps : ℝ≥0∞) : HardnessClaim.{0} :=
  HeadlineConcrete.modelExtractPrfMPrimClaim ℓ Pt MP q w T D q_mprim eps

/-- HKDF-Expand PRG `HardnessClaim` over `MPrimGA`
(alias of `HeadlineConcrete.modelExpandPrgMPrimClaim`). -/
noncomputable abbrev expandPrgMPrimClaim (MP : ModelPrimBundle ℓ Pt) (w T D q_mprim : ℕ)
    (eps : ℝ≥0∞) : HardnessClaim.{0} :=
  HeadlineConcrete.modelExpandPrgMPrimClaim ℓ Pt MP w T D q_mprim eps

end SessionMPrimClaims

/-- Per-session concrete `(t_sess, ε_{k,j})` hardness thresholds for the 8 Session primitives
across all `qStart` promoted sessions of a CLI run. -/
structure SessionMPrimConcreteAssumptions where
  /-- Claimed 8-tuple of Session primitive thresholds for promoted session `k < qStart`. -/
  sessEps : ℕ → SessInSecValues

namespace SessionMPrimConcreteAssumptions

/-- All 8 Session `MPrim` primitive hardness claims hold for promoted session `k`
(`keygen`-backed CLI). -/
def HoldsAtKeygen {S : Setup} {ℓ : ℕ}
    (a : SessionMPrimConcreteAssumptions) (sc : KeygenCliScenario S ℓ)
    (qp : MultiSessionQueryProfile) (w : ℕ) (ov : KeygenCliOverhead) (k : ℕ) : Prop :=
  let MP := keygenModelPrimsBundle ℓ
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

/-- At least one of the 8 Session `MPrim` primitive hardness claims at session `k` is broken by an
explicit admissible Word-RAM adversary (`keygen`-backed CLI). -/
def BrokenAtKeygen {S : Setup} {ℓ : ℕ}
    (a : SessionMPrimConcreteAssumptions) (sc : KeygenCliScenario S ℓ)
    (qp : MultiSessionQueryProfile) (w : ℕ) (ov : KeygenCliOverhead) (k : ℕ) : Prop :=
  let MP := keygenModelPrimsBundle ℓ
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

/-- Every Session `MPrim` primitive assumption holds across all `k < qp.qStart`
(`keygen`-backed CLI). -/
def HoldsKeygen {S : Setup} {ℓ : ℕ}
    (a : SessionMPrimConcreteAssumptions) (sc : KeygenCliScenario S ℓ)
    (qp : MultiSessionQueryProfile) (w : ℕ) (ov : KeygenCliOverhead) : Prop :=
  ∀ k < qp.qStart, a.HoldsAtKeygen sc qp w ov k

/-- Some promoted session `k < qp.qStart` has an explicit admissible Word-RAM attack breaking one
of the 8 Session `MPrim` primitive assumptions (`keygen`-backed CLI). -/
def AnyBrokenKeygen {S : Setup} {ℓ : ℕ}
    (a : SessionMPrimConcreteAssumptions) (sc : KeygenCliScenario S ℓ)
    (qp : MultiSessionQueryProfile) (w : ℕ) (ov : KeygenCliOverhead) : Prop :=
  ∃ k < qp.qStart, a.BrokenAtKeygen sc qp w ov k

/-- Sum of `sessionAbstractBound` evaluated at the claimed concrete thresholds `a.sessEps k`
(`keygen`-backed CLI). -/
noncomputable def boundSumKeygen {S : Setup} {ℓ : ℕ}
    (a : SessionMPrimConcreteAssumptions) (sc : KeygenCliScenario S ℓ)
    (qp : MultiSessionQueryProfile) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range qp.qStart,
    sessionAbstractBound realPEParamsWithKeygen.base.C x25519Dh x25519EncPt sc.qep (qp.qs k)
      x25519Delta (a.sessEps k)

end SessionMPrimConcreteAssumptions

/-! ## 2. `keygen`-backed ELF-binary concrete security and refutation profiles -/

/-- Clause 1 (standard model) concrete `(t, ε) → (t', ε')` security profile on `bytes`: whenever
real-HKDF PQXDH and the `qStart` session primitives satisfy their concrete hardness claims, every
admissible Word-RAM adversary has distinguishing advantage at most `epsTarget`. -/
def CliBinaryConcreteSecureClause1 (bytes : List (BitVec 8)) : Prop :=
  ∃ elf, Arm64.Process.ElfImage.parse bytes = .ok elf ∧
    ∀ (S : Setup) (ℓ : ℕ)
      (sc : KeygenCliScenario S ℓ) (qp : MultiSessionQueryProfile)
      (res : AdmissibleBudget (sc.machineReq CliAdvice.default qp))
      (A : CliGameAdversary S ℓ (BitVec 512)),
      qp.BoundsKeygenCli A →
      CliHonestSendCoins A →
      res.RealizesBudget (BhKeygenCliGA S ℓ) sc.gameAnsBudget qp.qTot
        (cliGameAdversaryReassoc A) →
      ∀ (epsKeyIndReal epsTarget : ℝ≥0∞) (sessAssump : SessionMPrimConcreteAssumptions),
        let ov := sc.overhead CliAdvice.default qp res
        (keyIndRealMPrimClaim ℓ X25519Pt S (keygenModelPrimsBundle ℓ) res.w res.n
          ov.T_ki ov.D_B (qp.b_ki S) ov.cAdvK epsKeyIndReal).Holds →
        sessAssump.HoldsKeygen sc qp res.w ov →
        2 * epsKeyIndReal +
          (sessAssump.boundSumKeygen sc qp + sc.kemFailureTerms qp +
            sc.excusedAbortTerm (cliRun elf) (some (CliReachesSampleNttStuckKeygen elf)) A) ≤
          epsTarget →
        sc.advantage (cliRun elf) A ≤ epsTarget

/-- Clause 1 (standard model) contrapositive refutation profile on `bytes`: any admissible Word-RAM
attack strictly beating `epsTarget` refutes either real-HKDF PQXDH or one of the `qStart` session
primitive claims. -/
def CliBinaryAttackBreaksClause1 (bytes : List (BitVec 8)) : Prop :=
  ∃ elf, Arm64.Process.ElfImage.parse bytes = .ok elf ∧
    ∀ (S : Setup) (ℓ : ℕ)
      (sc : KeygenCliScenario S ℓ) (qp : MultiSessionQueryProfile)
      (res : AdmissibleBudget (sc.machineReq CliAdvice.default qp))
      (A : CliGameAdversary S ℓ (BitVec 512)),
      qp.BoundsKeygenCli A →
      CliHonestSendCoins A →
      res.RealizesBudget (BhKeygenCliGA S ℓ) sc.gameAnsBudget qp.qTot
        (cliGameAdversaryReassoc A) →
      ∀ (epsKeyIndReal epsTarget : ℝ≥0∞) (sessAssump : SessionMPrimConcreteAssumptions),
        let ov := sc.overhead CliAdvice.default qp res
        2 * epsKeyIndReal +
          (sessAssump.boundSumKeygen sc qp + sc.kemFailureTerms qp +
            sc.excusedAbortTerm (cliRun elf) (some (CliReachesSampleNttStuckKeygen elf)) A) ≤
          epsTarget →
        epsTarget < sc.advantage (cliRun elf) A →
        (keyIndRealMPrimClaim ℓ X25519Pt S (keygenModelPrimsBundle ℓ) res.w res.n
          ov.T_ki ov.D_B (qp.b_ki S) ov.cAdvK epsKeyIndReal).Broken ∨
        sessAssump.AnyBrokenKeygen sc qp res.w ov

/-- Clause 2 (shared lazy RO, `DEV-CLI16`) concrete `(t, ε) → (t', ε')` security profile on
`bytes`: under the wire cap and shared-RO soundness witness `ε_ro`, whenever the three PQXDH
primitives and `qStart` session primitives meet their hardness claims, advantage is at most
`epsTarget`. -/
def CliBinaryConcreteSecureClause2 (bytes : List (BitVec 8)) : Prop :=
  ∃ elf, Arm64.Process.ElfImage.parse bytes = .ok elf ∧
    ∀ (S : Setup) (ℓ : ℕ)
      (sc : KeygenCliScenario S ℓ) (qp : MultiSessionQueryProfile)
      (res : AdmissibleBudget (sc.machineReq CliAdvice.default qp))
      (_hWire : res.n ≤ ramWireMax)
      (A : CliGameAdversary S ℓ (BitVec 512)),
      qp.BoundsKeygenCli A →
      CliHonestSendCoins A →
      res.RealizesBudget (BhKeygenCliGA S ℓ) sc.gameAnsBudget qp.qTot
        (cliGameAdversaryReassoc A) →
      ∀ (ε_ro epsTarget : ℝ≥0∞)
        (pqAssump : PqxdhMPrimConcreteAssumptions)
        (sessAssump : SessionMPrimConcreteAssumptions),
        let ov := sc.overhead CliAdvice.default qp res
        ov.sharedRoSound ε_ro →
        pqAssump.HoldsKeygen (S := S) (ℓ := ℓ) qp res.w ov →
        sessAssump.HoldsKeygen sc qp res.w ov →
        2 * (pqAssump.totalBoundKeygen sc qp + ε_ro) +
          (sessAssump.boundSumKeygen sc qp + sc.kemFailureTerms qp +
            sc.excusedAbortTerm (cliRun elf) (some (CliReachesSampleNttStuckKeygen elf)) A) ≤
          epsTarget →
        sc.advantage (cliRun elf) A ≤ epsTarget

/-- Clause 2 (shared lazy RO, `DEV-CLI16`) contrapositive refutation profile on `bytes`: under the
wire cap and shared-RO soundness witness `ε_ro`, any admissible attack strictly beating `epsTarget`
breaks one of the three PQXDH primitives or one of the `qStart` session primitives. -/
def CliBinaryAttackBreaksClause2 (bytes : List (BitVec 8)) : Prop :=
  ∃ elf, Arm64.Process.ElfImage.parse bytes = .ok elf ∧
    ∀ (S : Setup) (ℓ : ℕ)
      (sc : KeygenCliScenario S ℓ) (qp : MultiSessionQueryProfile)
      (res : AdmissibleBudget (sc.machineReq CliAdvice.default qp))
      (_hWire : res.n ≤ ramWireMax)
      (A : CliGameAdversary S ℓ (BitVec 512)),
      qp.BoundsKeygenCli A →
      CliHonestSendCoins A →
      res.RealizesBudget (BhKeygenCliGA S ℓ) sc.gameAnsBudget qp.qTot
        (cliGameAdversaryReassoc A) →
      ∀ (ε_ro epsTarget : ℝ≥0∞)
        (pqAssump : PqxdhMPrimConcreteAssumptions)
        (sessAssump : SessionMPrimConcreteAssumptions),
        let ov := sc.overhead CliAdvice.default qp res
        ov.sharedRoSound ε_ro →
        2 * (pqAssump.totalBoundKeygen sc qp + ε_ro) +
          (sessAssump.boundSumKeygen sc qp + sc.kemFailureTerms qp +
            sc.excusedAbortTerm (cliRun elf) (some (CliReachesSampleNttStuckKeygen elf)) A) ≤
          epsTarget →
        epsTarget < sc.advantage (cliRun elf) A →
        pqAssump.AnyBrokenKeygen (S := S) (ℓ := ℓ) qp res.w ov ∨
          sessAssump.AnyBrokenKeygen sc qp res.w ov

end CryptoVerification.LibsignalCli.Concrete
