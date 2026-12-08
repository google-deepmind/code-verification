/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Composition.HeadlineClean

/-!
# Multi-Session Composition Security Statements (Lemmas 3a & 3b)

**Trusted: the statement.**

Top-level statements for Lemma 3 (`CryptoVerification.E2E.model_secure_abstract`):
- **Lemma 3a (`ModelSecureStandardModelReadable`):** standard-model multi-session reduction to
  protocol-level real-HKDF PQXDH key indistinguishability, `qStart` Double Ratchet + SPQR sessions,
  and SPQR ML-KEM failure (`2 * qDR * δ_spqr`), with no random oracle, wire cap, or `δ_kem` premise;
- **Lemma 3b (`ModelSecureRandomOracleReadable`):** shared random-oracle HKDF instantiation
  (`DEV-CLI16`, under `ramWireMax`), expanding the PQXDH term into XEdDSA, Kyber, X25519, active
  KEM decapsulation failure (`DEV-PQ21`), and `ε_ro`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators ENNReal
open OracleComp OracleSpec

namespace CryptoVerification.E2E.Readable

open MainSecurity (BitCodec ramWireMax)
open MainSecurity.Complexity (AdmissibleBudget CompositionAdvice MachineReq)
open SignalPqxdh (
  CryptoWellFormedPrimitivesδ Primitives Setup pqxdhKeyIndBoundActive pqxdhKeyIndImpl1KeyReal
)
open SignalPqxdh.Security (
  gdhPrimQueryBudget gdhQueryBudget kemDecapsFailureTermActive primQueryBudget
)
open SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded pqxdhTimeH)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto GhostState PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (
  Bytes ComposedAdvantage ModelHonestSendCoins composedSpec modelAdvRun modelIface
)
open CryptoVerification.E2E.Abstract (
  BhGA CompositionScenario FixedWidthPt InSecGapDhMPrim InSecGapSigMPrim InSecKemShCrMPrim
  InSecKeyInd1KeyRealMPrim KeyIndRoSoundMPrimAt ModelPrimBundle MultiSessionQueryProfile
  SessionGroupAndKemOK evalSessMPrimInSecs modelAddrBudget modelAdvKMPrimCap
  modelGameAnsBudget modelSessMPrimCap modelTimeKi modelTimeSess modelWireMin sessionAbstractBound
  sessionIOBound
)

/-- Multi-session cryptographic instantiation for Lemma 3a (`CompositionScenario` without the
`δ_kem` fields, which are only used in Lemma 3b's random-oracle handshake reduction). -/
structure CompositionBaseScenario (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) where
  /-- Fixed-width lossless bit codec on curve points `Pt`. -/
  ptCodec : FixedWidthPt Pt
  /-- Replication capacities of `S` fit in 32-bit counters (`≤ 2 ^ 32`). -/
  hSetup : SetupFits32 S
  /-- PQXDH handshake primitive implementation. -/
  P : Primitives
  /-- Double Ratchet symmetric cryptography bundle. -/
  C : Crypto
  /-- ML-KEM instance driving SPQR V1 sessions. -/
  K : MlKem
  /-- Maximum ratchet epoch depth `qep` per session. -/
  qep : ℕ
  /-- Wire public-key decoder into `Option Pt`. -/
  decT : PublicKey → Option Pt
  /-- Wire public-key encoder from `Pt`. -/
  encT : Pt → PublicKey
  /-- Diffie-Hellman group action on `(BitVec 256, Pt)`. -/
  Dh : DHFun (BitVec 256) Pt
  /-- Canonical byte encoding of `Pt` for HKDF-Extract. -/
  encPt : Pt → Bytes
  /-- Diffie-Hellman base-point collision bound `δ_dh`. -/
  δ_dh : ℝ≥0∞
  /-- Average-case SPQR V1 ML-KEM decapsulation-failure bound `δ_spqr` (`DEV-SPQR6`). -/
  δ_spqr : ℝ≥0∞
  /-- Algebraic and cryptographic well-formedness of `P`. -/
  hWF : CryptoWellFormedPrimitivesδ P
  /-- Unguarded SPQR output-length growth bound for `primSpec`. -/
  hSpqr : SpqrOutBounded P
  /-- Algebraic, symmetric-roundtrip, plaintext-length (`ℓ < 10 ^ 6`), and KEM totality laws. -/
  hGroupKem : SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh
  /-- Honest single-exchange SPQR V1 ML-KEM δ-correctness (`DEV-SPQR6`). -/
  hSpqrKem : K.CorrectWith δ_spqr

namespace CompositionBaseScenario

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  {S : Setup} {ℓ : ℕ}

/-- Combined handshake + session primitive bundle exposed via `MPrimGA ℓ Pt`. -/
def primBundle (sc : CompositionBaseScenario Pt S ℓ) : ModelPrimBundle ℓ Pt :=
  ⟨sc.P, ⟨sc.C, sc.K, sc.Dh, sc.encPt, sc.encT, sc.decT, 0⟩⟩

/-- Per-query honest game-side answer-bit allowance `modelGameAnsBudget S ℓ sc.qep`. -/
def gameAnsBudget (sc : CompositionBaseScenario Pt S ℓ) : (BhGA S ℓ).Domain → ℕ :=
  modelGameAnsBudget S ℓ sc.qep

/-- Word-RAM machine requirements for Lemma 3a. -/
def machineReq (sc : CompositionBaseScenario Pt S ℓ) (advice : CompositionAdvice)
    (qp : MultiSessionQueryProfile) : MachineReq where
  minWire := modelWireMin
  bankCap := .double
  addrBudget := fun T_A n => modelAddrBudget S ℓ sc.qep qp.b qp.qStart qp.qs T_A n
  ioBound := fun n => sessionIOBound ℓ sc.qep n
  reductionAdvice := advice.comp

/-- Multi-session model distinguishing advantage against `modelIface` (real-HKDF handshake). -/
noncomputable def composedAdvantage (sc : CompositionBaseScenario Pt S ℓ)
    (A : OracleComp (composedSpec S ℓ (GhostState Bytes)) Bool) : ℝ≥0∞ :=
  ComposedAdvantage
    (modelIface (ℓ := ℓ) sc.P (pqxdhKeyIndImpl1KeyReal S sc.P) sc.C sc.K sc.qep sc.decT sc.encT) A

/-- Drop `δ_kem` / `hKem` from a `CompositionScenario`. -/
def ofScenario (sc : CompositionScenario Pt S ℓ) : CompositionBaseScenario Pt S ℓ where
  ptCodec := sc.ptCodec
  hSetup := sc.hSetup
  P := sc.P
  C := sc.C
  K := sc.K
  qep := sc.qep
  decT := sc.decT
  encT := sc.encT
  Dh := sc.Dh
  encPt := sc.encPt
  δ_dh := sc.δ_dh
  δ_spqr := sc.δ_spqr
  hWF := sc.hWF
  hSpqr := sc.hSpqr
  hGroupKem := sc.hGroupKem
  hSpqrKem := sc.hSpqrKem

end CompositionBaseScenario

/-- **Lemma 3a (standard-model multi-session composition).** Reduces composed model advantage (under
honest uniform SPQR send coins) to protocol-level real-HKDF PQXDH key indistinguishability, the
`qStart` Double Ratchet + SPQR session bounds, and `2 * qDR * δ_spqr`, with no random oracle or
wire-length cap. -/
def ModelSecureStandardModelReadable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) : Prop :=
  ∀ (sc : CompositionBaseScenario Pt S ℓ)
    (qp : MultiSessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq CompositionAdvice.default qp))
    (A : OracleComp (composedSpec S ℓ (GhostState Bytes)) Bool),
    qp.BoundsModel A →
    ModelHonestSendCoins A →
    res.RealizesBudget (BhGA S ℓ) sc.gameAnsBudget qp.qTot (modelAdvRun A) →
    let MP     := sc.primBundle
    let b_ki   := qp.b_ki S
    let T_ki   := modelTimeKi S ℓ sc.qep qp.b qp.qStart qp.qs res.steps res.n
    let D_ki   := 2 ^ 10 * res.advice + 2 ^ 28
    let T_sess := modelTimeSess S ℓ sc.qep qp.b qp.qStart qp.qs res.steps res.n
    let D_sess := 2 ^ 10 * res.advice + 2 ^ 33
    let cAdvK  := modelAdvKMPrimCap S ℓ sc.qep qp.b qp.qStart qp.qs
    let cSess  := modelSessMPrimCap S ℓ sc.qep qp.b qp.qStart qp.qs
    sc.composedAdvantage A ≤
      2 * InSecKeyInd1KeyRealMPrim ℓ Pt S MP res.w res.n T_ki D_ki b_ki cAdvK +
      (∑ k ∈ Finset.range qp.qStart,
        sessionAbstractBound sc.C sc.Dh sc.encPt sc.qep (qp.qs k) sc.δ_dh
          (evalSessMPrimInSecs ℓ Pt MP sc.qep (qp.qs k) res.w T_sess D_sess cSess)) +
      2 * (qp.qDR : ℝ≥0∞) * sc.δ_spqr

/-- **Lemma 3b (shared random-oracle HKDF multi-session composition, `DEV-CLI16`, `DEV-PQ21`).**
Under `ramWireMax` and a shared-RO soundness witness `ε_ro`, expands the PQXDH term into XEdDSA,
Kyber, and X25519 insecurities plus active KEM decapsulation failure and `ε_ro`. -/
def ModelSecureRandomOracleReadable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) : Prop :=
  ∀ (sc : CompositionScenario Pt S ℓ)
    (qp : MultiSessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq CompositionAdvice.default qp))
    (_hWire : res.n ≤ ramWireMax)
    (A : OracleComp (composedSpec S ℓ (GhostState Bytes)) Bool),
    qp.BoundsModel A →
    ModelHonestSendCoins A →
    res.RealizesBudget (BhGA S ℓ) sc.gameAnsBudget qp.qTot (modelAdvRun A) →
    let MP     := sc.primBundle
    let b_ki   := qp.b_ki S
    let T_ki   := modelTimeKi S ℓ sc.qep qp.b qp.qStart qp.qs res.steps res.n
    let D_ki   := 2 ^ 10 * res.advice + 2 ^ 28
    let T_prim := 3 * pqxdhTimeH S b_ki b_ki.q_ro T_ki (res.n + 2 ^ 18)
    let D_prim := 2 ^ 10 * res.advice + 2 ^ 31
    let T_sess := modelTimeSess S ℓ sc.qep qp.b qp.qStart qp.qs res.steps res.n
    let D_sess := 2 ^ 10 * res.advice + 2 ^ 33
    let cAdvK  := modelAdvKMPrimCap S ℓ sc.qep qp.b qp.qStart qp.qs
    let cSess  := modelSessMPrimCap S ℓ sc.qep qp.b qp.qStart qp.qs
    ∀ (ε_ro : ℝ≥0∞),
      KeyIndRoSoundMPrimAt ℓ Pt S MP res.w res.n T_ki D_ki b_ki cAdvK ε_ro →
      sc.composedAdvantage A ≤
        2 * (pqxdhKeyIndBoundActive S b_ki.q_on
              (InSecGapSigMPrim ℓ Pt MP res.w T_prim D_prim
                (2 * min S.N_spk_tot S.N_recv) (gdhQueryBudget S b_ki)
                (gdhPrimQueryBudget S b_ki + cAdvK) cAdvK)
              (InSecKemShCrMPrim ℓ Pt MP res.w (2 * T_prim) D_prim
                (primQueryBudget S b_ki + cAdvK) cAdvK)
              (InSecGapDhMPrim ℓ Pt MP res.w T_prim D_prim
                (gdhQueryBudget S b_ki) (2 * min S.N_spk_tot S.N_recv)
                (gdhPrimQueryBudget S b_ki + cAdvK) cAdvK) +
             kemDecapsFailureTermActive S b_ki.q_on sc.δ_kem +
             ε_ro) +
        (∑ k ∈ Finset.range qp.qStart,
          sessionAbstractBound sc.C sc.Dh sc.encPt sc.qep (qp.qs k) sc.δ_dh
            (evalSessMPrimInSecs ℓ Pt MP sc.qep (qp.qs k) res.w T_sess D_sess cSess)) +
        2 * (qp.qDR : ℝ≥0∞) * sc.δ_spqr

end CryptoVerification.E2E.Readable
