/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Complexity.ConcreteSecurity
public import Computational.Specifications.Composition.AbstractInSec

/-!
# Polymorphic `MPrimGA` Primitive `HardnessClaim` Constructors (Layer 2)

**Trusted: definitions used by the statement.** Layer 2 pure-specification `HardnessClaim`
constructors for the 4 PQXDH `MPrim` primitives (`KeyIndReal`, `GapSig`, `KemShCr`, `GapDh`) and
the 8 Session `MPrim` primitives (`Cka`, `Prng`, `ChainPrg`, `SaltPrf`, `MultiWireOtcca`,
`RootPrg`, `ExtractPrf`, `ExpandPrg`), unfolded directly by the promoted concrete CLI security and
contrapositive refutation corollaries in `LibsignalCli/ConcreteProfiles.lean` and
`Computational/Theorems/Main.lean`.

Non-promoted combinators and standalone `(t, ε) → (t', ε')` / contrapositive refutation theorems
for `Auth1Key`, `Session`, `Model`, and `PqxdhHndl` live in
`Computational/Proofs/WordRAM/Abstract/HeadlineConcreteProofs.lean`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators ENNReal
open OracleComp OracleSpec

namespace MainSecurity.Complexity.HeadlineConcrete

open MainSecurity MainSecurity.Complexity
open SignalPqxdh SignalPqxdh.Security SignalPqxdh.Security.Abstract
open CryptoGames CryptoGames.LibsignalSM Ratchet LibsignalInst LibsignalSession
  HMAC HKDF CBC LibsignalAead SM SM.Construction CKA AEADScheme MACScheme WireAEAD FSAEAD
  CryptoGames.Ratchet.LibsignalSim
  CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.LibsignalSpqrV1
  CryptoVerification.E2E CryptoVerification.E2E.Abstract

section ModelMPrimClaims

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]

/-- Polymorphic Clause-1 real-HKDF `KeyInd` `HardnessClaim` over `MPrimGA ℓ Pt`. -/
noncomputable def modelKeyIndRealMPrimClaim [Inhabited Pt] (S : Setup) (MP : ModelPrimBundle ℓ Pt)
    (w n_ki T D : ℕ) (b : QueryBudget) (q_mprim : ℕ) (eps : ℝ≥0∞) : HardnessClaim.{0} where
  Adv := BoundedAdv (KeyIndAdversary S) b
  admissible B := KeyIndMPrimRAMWithin ℓ Pt S MP w n_ki T D b.q_total q_mprim B.1.run
  advantage B := KeyInd1KeyRealAdvantage S MP.P B.1
  eps := eps

/-- Polymorphic `GapSigMPrim` `HardnessClaim` over `MPrimGA ℓ Pt`. -/
noncomputable def modelGapSigMPrimClaim (MP : ModelPrimBundle ℓ Pt)
    (w T D q_sig q_ddh q_prim q_sess : ℕ) (eps : ℝ≥0∞) : HardnessClaim.{0} where
  Adv := GapSigEufCmaAdv
  admissible A :=
    (A.Bounded ∧ A.q_sig ≤ q_sig ∧ A.q_ddh ≤ q_ddh ∧ A.q_prim ≤ q_prim) ∧
      GapSigMPrimRAMWithin ℓ Pt MP.sP w T D q_sess A
  advantage A := GapSigEufCma MP.P MP.P.isValidDhTriple A
  eps := eps

/-- Polymorphic `KemShCrMPrim` `HardnessClaim` over `MPrimGA ℓ Pt`. -/
noncomputable def modelKemShCrMPrimClaim (MP : ModelPrimBundle ℓ Pt)
    (w T D q_prim q_sess : ℕ) (eps : ℝ≥0∞) : HardnessClaim.{1} where
  Adv := KemShCrAdv
  admissible A := (A.Bounded ∧ A.q_prim ≤ q_prim) ∧ KemShCrMPrimRAMWithin ℓ Pt MP.sP w T D q_sess A
  advantage A := KemShCr MP.P A
  eps := eps

/-- Polymorphic `GapDhMPrim` `HardnessClaim` over `MPrimGA ℓ Pt`. -/
noncomputable def modelGapDhMPrimClaim (MP : ModelPrimBundle ℓ Pt)
    (w T D q_ddh q_sig q_prim q_sess : ℕ) (eps : ℝ≥0∞) : HardnessClaim.{0} where
  Adv := GapDhWithSignAdv
  admissible A :=
    (A.Bounded ∧ A.q_ddh ≤ q_ddh ∧ A.q_sig ≤ q_sig ∧ A.q_prim ≤ q_prim) ∧
      GapDhMPrimRAMWithin ℓ Pt MP.sP w T D q_sess A
  advantage A := GapDhWithSign MP.P MP.P.isValidDhTriple MP.P.pow8 A
  eps := eps


/-- Polymorphic CKA `HardnessClaim` over `MPrimGA ℓ Pt`. -/
noncomputable def modelCkaMPrimClaim (MP : ModelPrimBundle ℓ Pt) (qep q w T D q_mprim : ℕ)
    (eps : ℝ≥0∞) : HardnessClaim.{0} where
  Adv := Σ _h_ep : ℕ, CKA.Adversary (CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
  admissible p :=
    p.1 ≤ qep + 2 ∧
      (CKA.MakesAtMostQueries p.2 (2 + 2 * q) ∧
        SessMPrimOracleAdvRAMWithin ℓ Pt (CkaGA Pt) ckaAnsBudget MP w T D (2 + 2 * q) q_mprim p.2)
  advantage p := CKA.advantage (dhScheme MP.sP.Dh) 1 p.1 p.2
  eps := eps

/-- Polymorphic PRF-PRNG `HardnessClaim` over `MPrimGA ℓ Pt`. -/
noncomputable def modelPrngMPrimClaim (MP : ModelPrimBundle ℓ Pt) (q w T D q_mprim : ℕ)
    (eps : ℝ≥0∞) : HardnessClaim.{0} where
  Adv := PRFPRNG.Adversary (BitVec 256) Pt (BitVec 256)
  admissible B :=
    PRFPRNG.MakesAtMostQueries B (min (2 + 2 * q) (q + 3)) ∧
      SessMPrimOracleAdvRAMWithin ℓ Pt (PrngGA Pt) prngAnsBudget MP w T D
        (min (2 + 2 * q) (q + 3)) q_mprim B
  advantage B := PRFPRNG.advantage (rootPRNG MP.sP.C.F MP.sP.encPt) B
  eps := eps

/-- Polymorphic Chain-KDF PRG `HardnessClaim` over `MPrimGA ℓ Pt`. -/
noncomputable def modelChainPrgMPrimClaim (MP : ModelPrimBundle ℓ Pt) (q w T D q_mprim : ℕ)
    (eps : ℝ≥0∞) : HardnessClaim.{0} where
  Adv := Σ _idx : ℕ, PRGScheme.PRGAdversary (BitVec 256 × BitVec 256)
  admissible p :=
    p.1 < fsSlotCount (fsQA q) ∧ SessMPrimPrgAdvRAMWithin ℓ Pt MP w T D q_mprim p.2
  advantage p := (lChainPRG MP.sP.C.F p.1).prgAdvantage p.2
  eps := eps

/-- Polymorphic Salt-PRF `HardnessClaim` over `MPrimGA ℓ Pt`. -/
noncomputable def modelSaltPrfMPrimClaim (MP : ModelPrimBundle ℓ Pt) (q w T D q_mprim : ℕ)
    (eps : ℝ≥0∞) : HardnessClaim.{0} where
  Adv := MACScheme.PRFAdversary Salt32 DerivedMessageKeys
  admissible B :=
    SessMPrimOracleAdvRAMWithin ℓ Pt SaltPrfGA saltPrfAnsBudget MP w T D (fsQA q) q_mprim B
  advantage B := (lSaltPRF32 MP.sP.C.F).prfAdvantage B
  eps := eps

/-- Polymorphic multi-slot wire OT-CCA AEAD `HardnessClaim` over `MPrimGA ℓ Pt`. -/
noncomputable def modelMultiWireOtccaMPrimClaim (MP : ModelPrimBundle ℓ Pt) (q w T D q_mprim : ℕ)
    (eps : ℝ≥0∞) : HardnessClaim.{0} where
  Adv := OracleComp (unifSpec + MultiSlotWireGA Pt ℓ) Bool
  admissible B :=
    SessMPrimOracleAdvRAMWithin ℓ Pt (MultiSlotWireGA Pt ℓ) (multiSlotWireAnsBudget ℓ) MP w T D
      (fsQA q) q_mprim B
  advantage B :=
    (lWire MP.sP.C protoSignalCodec ℓ).multiWireOtccaAdvantage
      (lMultiWireRedOfIds MP.sP.C protoSignalCodec ℓ MP.sP.encT B)
  eps := eps

/-- Polymorphic Root-KDF PRG `HardnessClaim` over `MPrimGA ℓ Pt`. -/
noncomputable def modelRootPrgMPrimClaim (MP : ModelPrimBundle ℓ Pt) (w T D q_mprim : ℕ)
    (eps : ℝ≥0∞) : HardnessClaim.{0} where
  Adv := PRGScheme.PRGAdversary (BitVec 256 × BitVec 256)
  admissible B := SessMPrimPrgAdvRAMWithin ℓ Pt MP w T D q_mprim B
  advantage B := (rootKdfAsPrg MP.sP.C.F (MP.sP.encPt 0)).prgAdvantage B
  eps := eps

/-- Polymorphic HKDF-Extract PRF `HardnessClaim` over `MPrimGA ℓ Pt`. -/
noncomputable def modelExtractPrfMPrimClaim (MP : ModelPrimBundle ℓ Pt) (q w T D q_mprim : ℕ)
    (eps : ℝ≥0∞) : HardnessClaim.{0} where
  Adv := MACScheme.PRFAdversary Pt (BitVec 256)
  admissible B :=
    SessMPrimOracleAdvRAMWithin ℓ Pt (PtPrfGA Pt) ptPrfAnsBudget MP w T D (q + 1) q_mprim B
  advantage B := (extractPRF MP.sP.C.F MP.sP.encPt).prfAdvantage B
  eps := eps

/-- Polymorphic HKDF-Expand PRG `HardnessClaim` over `MPrimGA ℓ Pt`. -/
noncomputable def modelExpandPrgMPrimClaim (MP : ModelPrimBundle ℓ Pt) (w T D q_mprim : ℕ)
    (eps : ℝ≥0∞) : HardnessClaim.{0} where
  Adv := PRGScheme.PRGAdversary (BitVec 256 × BitVec 256)
  admissible B := SessMPrimPrgAdvRAMWithin ℓ Pt MP w T D q_mprim B
  advantage B := (Ratchet.expandPRG MP.sP.C.F).prgAdvantage B
  eps := eps


end ModelMPrimClaims

end MainSecurity.Complexity.HeadlineConcrete
