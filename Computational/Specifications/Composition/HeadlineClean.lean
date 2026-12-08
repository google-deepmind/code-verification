/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Complexity.TwoClause
public import Computational.Specifications.Composition.AbstractInSec
public import Computational.Specifications.Session.HeadlineClean

/-!
# Multi-Session Composition Scenario, Budgets, and Security Predicate (Lemma 3)

**Trusted: the statement.** Supporting multi-session query profile (`MultiSessionQueryProfile`),
cryptographic scenario (`CompositionScenario`), Word-RAM machine requirements and reduction
overhead, and two-clause security predicates (`ModelSecureAt`, `ModelSecure`) for Lemma 3, used by
`Computational/Specifications/Composition/ReadableHeadline.lean`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open OracleComp OracleSpec ENNReal

namespace CryptoVerification.E2E.Abstract

open MainSecurity MainSecurity.Complexity
open SignalPqxdh SignalPqxdh.Security SignalPqxdh.Security.Abstract
open CryptoGames CryptoGames.LibsignalSM Ratchet LibsignalInst LibsignalSession
  HMAC HKDF CBC LibsignalAead SM SM.Construction CKA AEADScheme MACScheme WireAEAD FSAEAD
  CryptoGames.Ratchet.LibsignalSim
  CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.LibsignalSpqrV1
  CryptoVerification.E2E
  SessionPrim

/-! ## 1. Multi-session query profile, composition scenario, and overhead -/

/-- Query profile for a multi-session composed adversary (shared by Lemma 3 and the Main CLI
theorem): bundles the PQXDH `QueryBudget`, the promoted-session count `qStart`, per-session SM
query caps `qs`, and the 32-bit ratchet counter headroom for every promoted session. -/
structure MultiSessionQueryProfile where
  /-- PQXDH handshake query budget `(q_ro, q_roRoot, q_total, q_on)`. -/
  b : QueryBudget
  /-- Maximum number of `startDR` session-promotion queries. -/
  qStart : ℕ
  /-- Per-session Double Ratchet + SPQR query cap `qs k` for session `k < qStart`. -/
  qs : ℕ → ℕ
  /-- Every promoted session's 32-bit ratchet counters stay strictly below `2 ^ 32`. -/
  hCounterFits32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32

namespace MultiSessionQueryProfile

/-- Total Double Ratchet + SPQR queries summed across all `qStart` sessions. -/
def qDR (qp : MultiSessionQueryProfile) : ℕ :=
  ∑ k ∈ Finset.range qp.qStart, qp.qs k

/-- Total non-coin oracle queries (`KeyInd + startDR + SM`) made by the composed adversary. -/
def qTot (qp : MultiSessionQueryProfile) : ℕ :=
  qp.b.q_total + qp.qStart + qp.qDR

/-- Intermediate `KeyInd` query budget for the composed reduction, accounting for the `testSession`
and `revealSpkSk` queries issued per `startDR`. -/
def b_ki (qp : MultiSessionQueryProfile) (S : Setup) : QueryBudget :=
  keyIndReductionBudget S qp.qStart qp.b

/-- Syntactic per-instance query-bound predicate on a multi-session model adversary `A`. -/
def BoundsModel (qp : MultiSessionQueryProfile) {S : Setup} {ℓ : ℕ}
    (A : OracleComp (composedSpec S ℓ (GhostState Bytes)) Bool) : Prop :=
  ModelAdversaryPerInstanceBounded A qp.b qp.qStart qp.qs

end MultiSessionQueryProfile

/-- Well-formed cryptographic instantiation for Lemma 3 (`ModelSecure`) at setup `S` and plaintext
length `ℓ`: bundles all handshake and session primitives together with their well-formedness,
SPQR output-growth, KEM `δ_kem`-correctness (`DEV-PQ21`), and group/KEM invariants. -/
structure CompositionScenario (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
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
  /-- Honest PQXDH KEM decapsulation-failure bound `δ_kem` (`DEV-PQ21`). -/
  δ_kem : ℝ≥0∞
  /-- Diffie-Hellman base-point collision bound `δ_dh`. -/
  δ_dh : ℝ≥0∞
  /-- Average-case SPQR V1 ML-KEM decapsulation-failure bound `δ_spqr` (`DEV-SPQR6`, FIPS 203
  ML-KEM-768 `δ_spqr = 2 ^ -164.8`). -/
  δ_spqr : ℝ≥0∞
  /-- Algebraic and cryptographic well-formedness of `P`. -/
  hWF : CryptoWellFormedPrimitivesδ P
  /-- Unguarded SPQR output-length growth bound for `primSpec`. -/
  hSpqr : SpqrOutBounded P
  /-- Honest PQXDH KEM exchange fails with probability at most `δ_kem` (`DEV-PQ21`). -/
  hKem : KemDeltaCorrect P δ_kem
  /-- Algebraic, symmetric-roundtrip, plaintext-length (`ℓ < 10 ^ 6`), and KEM totality laws. -/
  hGroupKem : SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh
  /-- Honest single-exchange SPQR V1 ML-KEM δ-correctness (`MlKem.CorrectWith K δ_spqr`,
  `DEV-SPQR6`). -/
  hSpqrKem : K.CorrectWith δ_spqr

/-- Derived reduction budgets and Clause-1 / Clause-2 security terms for Lemma 3 (`ModelSecure`),
unified on `MultiSessionOverhead`. -/
abbrev CompositionOverhead := MultiSessionOverhead

namespace CompositionScenario

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  {S : Setup} {ℓ : ℕ}

/-- Combined handshake + session primitive bundle exposed via `MPrimGA ℓ Pt`. -/
def primBundle (sc : CompositionScenario Pt S ℓ) : ModelPrimBundle ℓ Pt :=
  ⟨sc.P, ⟨sc.C, sc.K, sc.Dh, sc.encPt, sc.encT, sc.decT, 0⟩⟩

/-- Honest game-side answer-bit allowance `sessionGameAnsBound ℓ sc.qep n`. -/
def gameAnsBound (sc : CompositionScenario Pt S ℓ) (n : ℕ) : ℕ :=
  sessionGameAnsBound ℓ sc.qep n

/-- Per-query honest game-side answer-bit allowance `modelGameAnsBudget S ℓ sc.qep`. -/
def gameAnsBudget (sc : CompositionScenario Pt S ℓ) : (BhGA S ℓ).Domain → ℕ :=
  modelGameAnsBudget S ℓ sc.qep

/-- Word-RAM machine requirements for Lemma 3. -/
def machineReq (sc : CompositionScenario Pt S ℓ) (advice : CompositionAdvice)
    (qp : MultiSessionQueryProfile) : MachineReq where
  minWire := modelWireMin
  bankCap := .double
  addrBudget := fun T_A n => modelAddrBudget S ℓ sc.qep qp.b qp.qStart qp.qs T_A n
  ioBound := fun n => sessionIOBound ℓ sc.qep n
  reductionAdvice := advice.comp

/-- Compute all Lemma 3 reduction budgets and Clause-1 / Clause-2 security terms at
`(advice, qp, res)`. -/
noncomputable def overhead (sc : CompositionScenario Pt S ℓ) (advice : CompositionAdvice)
    (qp : MultiSessionQueryProfile) (res : AdmissibleBudget (sc.machineReq advice qp)) :
    CompositionOverhead :=
  let MP := sc.primBundle
  let b_ki := qp.b_ki S
  let T_ki := modelTimeKi S ℓ sc.qep qp.b qp.qStart qp.qs res.steps res.n
  let D_B := ramLinkFactor * res.advice + advice.comp
  let T_prim := 3 * pqxdhTimeH S b_ki b_ki.q_ro T_ki (res.n + 2 ^ 18)
  let D_prim := ramLinkFactor * res.advice + advice.keyIndPrim
  let T_sess := modelTimeSess S ℓ sc.qep qp.b qp.qStart qp.qs res.steps res.n
  let D_sessH := ramLinkFactor * res.advice + advice.session
  let cAdvK := modelAdvKMPrimCap S ℓ sc.qep qp.b qp.qStart qp.qs
  let cSess := modelSessMPrimCap S ℓ sc.qep qp.b qp.qStart qp.qs
  { T_ki := T_ki
    T_prim := T_prim
    T_sess := T_sess
    D_B := D_B
    D_prim := D_prim
    D_sessH := D_sessH
    cAdvK := cAdvK
    cSess := cSess
    sessionBoundSum := ∑ k ∈ Finset.range qp.qStart,
      sessionAbstractBound sc.C sc.Dh sc.encPt sc.qep (qp.qs k) sc.δ_dh
        (evalSessMPrimInSecs ℓ Pt MP sc.qep (qp.qs k) res.w T_sess D_sessH cSess)
    inSecKeyIndReal := InSecKeyInd1KeyRealMPrim ℓ Pt S MP res.w res.n T_ki D_B b_ki cAdvK
    pqxdhPrimBound :=
      pqxdhKeyIndMPrimInSecBoundδ ℓ Pt S MP b_ki sc.δ_kem res.w T_prim D_prim cAdvK
    sharedRoSound := KeyIndRoSoundMPrimAt ℓ Pt S MP res.w res.n T_ki D_B b_ki cAdvK }

/-- Multi-session model distinguishing advantage against `modelIface` (real-HKDF handshake). -/
noncomputable def composedAdvantage (sc : CompositionScenario Pt S ℓ)
    (A : OracleComp (composedSpec S ℓ (GhostState Bytes)) Bool) : ℝ≥0∞ :=
  ComposedAdvantage
    (modelIface (ℓ := ℓ) sc.P (pqxdhKeyIndImpl1KeyReal S sc.P) sc.C sc.K sc.qep sc.decT sc.encT) A

/-- Statistical multi-session SPQR V1 ML-KEM decapsulation-failure bound `2 * qDR * δ_spqr` under
honest uniform send coins (`ModelHonestSendCoins`, linear in total DR queries with zero
cross-session pooling, `DEV-SPQR6`). -/
noncomputable def spqrKemFailTerm (sc : CompositionScenario Pt S ℓ)
    (qp : MultiSessionQueryProfile) : ℝ≥0∞ :=
  2 * (qp.qDR : ℝ≥0∞) * sc.δ_spqr

end CompositionScenario

/-! ## 2. Parameterized security predicate -/

/-- **Lemma 3 (multi-session composed model security, parameterized by `advice`).** In the
classical DH regime (`DEV-C5`), every admissible Word-RAM adversary using honest uniform SPQR send
coins satisfies both standard-model Clause 1 and shared-RO Clause 2 (`DEV-CLI16`) with per-session
bounds and `2 * qDR * δ_spqr` (`DEV-SPQR6`). -/
def ModelSecureAt {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (advice : CompositionAdvice) (S : Setup) (ℓ : ℕ) : Prop :=
  ∀ (sc : CompositionScenario Pt S ℓ)
    (qp : MultiSessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq advice qp))
    (A : OracleComp (composedSpec S ℓ (GhostState Bytes)) Bool),
    qp.BoundsModel A →
    ModelHonestSendCoins A →
    res.RealizesBudget (BhGA S ℓ) sc.gameAnsBudget qp.qTot (modelAdvRun A) →
    let ov := sc.overhead advice qp res
    TwoClauseSecurity
      (adv            := sc.composedAdvantage A)
      (commonTerms    := ov.sessionBoundSum + sc.spqrKemFailTerm qp)
      (realKeyIndTerm := ov.inSecKeyIndReal)
      (roPrimTerm     := ov.pqxdhPrimBound)
      (roSound        := ov.sharedRoSound)
      (wireBits       := res.n)

/-- Lemma 3 at `CompositionAdvice.default` (`2 ^ 28`, `2 ^ 31`, `2 ^ 33`). -/
abbrev ModelSecure {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) : Prop :=
  ModelSecureAt (Pt := Pt) CompositionAdvice.default S ℓ

end CryptoVerification.E2E.Abstract
