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
# Clean Modular Multi-Session Composition Security Statement (Lemma 3)

**Trusted: the statement.** Layer 2 & Layer 3 clean modular specification for Lemma 3 (`ModelSecure`),
unfolded directly by `CryptoVerification.E2E.model_secure_abstract` in
`Computational/Theorems/Lemmas.lean`. Its import closure contains only `Complexity/*`,
`Assumptions/*`, `Pqxdh/*`, `Session/*`, `Composition/*`, `Game/*`, `MainSecurity/*`,
`LibsignalBinary/Specifications/*`, and Mathlib/VCVio — nothing from `ReductionDsl/` or `Proofs/`.

## Structure

* **Multi-session query profile (`MultiSessionQueryProfile`):** bundles the handshake `QueryBudget`
  `b`, promoted session count `qStart`, per-session SM query caps `qs`, and the 32-bit ratchet
  counter headroom across all `k < qStart`, together with derived helpers `qDR`, `qTot`, `b_ki`.
* **Cryptographic scenario (`CompositionScenario`):** replaces 19 positional binders with one
  record carrying `FixedWidthPt Pt`, `SetupFits32 S`, handshake + session primitives
  `(P, C, K, qep, decT, encT, Dh, encPt, δ_kem, δ_dh)`, and all four validity invariants
  (`CryptoWellFormedPrimitivesδ`, `SpqrOutBounded`, `KemDeltaCorrect` (`DEV-PQ21`),
  `SessionGroupAndKemOK`).
* **Machine requirements & reduction overhead (`CompositionScenario.machineReq`,
  `CompositionOverhead`):** isolates the `double` address-bank cap (`2 * 2 ^ (w - 4)`), wire floor
  `modelWireMin = 2 ^ 16`, linked advice check `Fits w (ramLinkFactor * D_A + advice.comp)`,
  all reduction budgets `(T_ki, T_prim, T_sess, D_B, D_prim, D_sessH, cAdvK, cSess)`, and the
  derived Clause-1 / Clause-2 security terms.
* **One-screen Layer 3 headline (`ModelSecureAt`, `ModelSecure`):** fits in `≤ 20` lines using
  `TwoClauseSecurity`, factoring out `sessionBoundSum + 2 * kemFailProb` (`DEV-KFF1`) once across
  standard-model Clause 1 and shared-lazy-RO Clause 2 (`DEV-CLI16`, `DEV-C5`).
* **Kernel-checked zero-drift equivalences (`std3`-only):** `modelSecureAt_iff_abstract` and
  `modelSecure_iff_abstract`.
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
  /-- Algebraic and cryptographic well-formedness of `P`. -/
  hWF : CryptoWellFormedPrimitivesδ P
  /-- Unguarded SPQR output-length growth bound for `primSpec`. -/
  hSpqr : SpqrOutBounded P
  /-- Honest PQXDH KEM exchange fails with probability at most `δ_kem` (`DEV-PQ21`). -/
  hKem : KemDeltaCorrect P δ_kem
  /-- Algebraic, symmetric-roundtrip, plaintext-length (`ℓ < 10 ^ 6`), and KEM totality laws. -/
  hGroupKem : SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh

/-- Derived reduction budgets and Clause-1 / Clause-2 security terms for Lemma 3 (`ModelSecure`). -/
structure CompositionOverhead where
  /-- Intermediate `KeyInd` reduction step budget (`T_A + kindRed`). -/
  T_ki : ℕ
  /-- Clause-2 PQXDH primitive reduction step budget (`3 * pqxdhTimeH`). -/
  T_prim : ℕ
  /-- Session primitive reduction step budget (`T_A + prefixRed + Session hops`). -/
  T_sess : ℕ
  /-- Flat-linked Clause-1 composition advice budget (`ramLinkFactor * D_A + advice.comp`). -/
  D_B : ℕ
  /-- Flat-linked Clause-2 PQXDH primitive advice budget (`ramLinkFactor * D_A + advice.keyIndPrim`). -/
  D_prim : ℕ
  /-- Flat-linked Session reduction advice budget (`ramLinkFactor * D_A + advice.session`). -/
  D_sessH : ℕ
  /-- `MPrimGA` oracle call cap for `kindRed`. -/
  cAdvK : ℕ
  /-- `MPrimGA` oracle call cap for `prefixRed` + Session hops. -/
  cSess : ℕ
  /-- Sum of `sessionAbstractBound` across all `qStart` promoted sessions. -/
  sessionBoundSum : ℝ≥0∞
  /-- Clause-1 (standard model) protocol-level real-HKDF `KeyInd` insecurity over `MPrimGA`. -/
  inSecKeyIndReal : ℝ≥0∞
  /-- Clause-2 (shared lazy RO) 3-primitive PQXDH insecurity bound over `MPrimGA`. -/
  pqxdhPrimBound : ℝ≥0∞
  /-- Clause-2 shared-lazy-RO soundness predicate `KeyIndRoSoundMPrimAt` (`DEV-CLI16`). -/
  sharedRoSound : ℝ≥0∞ → Prop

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

/-- Word-RAM machine requirements for Lemma 3: `double` address bank (`2 * 2 ^ (w - 4)`), wire
floor `modelWireMin = 2 ^ 16`, boundary I/O `sessionIOBound ℓ qep n`, flat-linked advice fit
`Fits w (ramLinkFactor * D_A + advice.comp)`, and addressability over `16 * modelAddrBudget`. -/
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

/-- Multi-session send-coin-logged SPQR V1 ML-KEM decapsulation-failure probability (`DEV-KFF1`). -/
noncomputable def kemFailProb (sc : CompositionScenario Pt S ℓ)
    (A : OracleComp (composedSpec S ℓ (GhostState Bytes)) Bool) : ℝ≥0∞ :=
  ModelKemFailProb S sc.P sc.C sc.K ℓ sc.qep sc.decT sc.encT A

end CompositionScenario

/-! ## 2. Clean Layer 3 headline (`≤ 20` lines) -/

/-- **Lemma 3 (Clean Multi-Session Composed Model Security, parameterized by `advice`).**
In the classical (`-D DH`) single-scalar regime (`DEV-C5`), every admissible Word-RAM multi-session
model adversary `A` satisfies `TwoClauseSecurity`:
1. **Clause 1 (standard model):** bounded via `ov.inSecKeyIndReal` plus `ov.sessionBoundSum` and
   `2 * sc.kemFailProb A` (`DEV-KFF1`);
2. **Clause 2 (shared lazy RO, `DEV-CLI16`, for `res.n ≤ ramWireMax`):** bounded via
   `ov.pqxdhPrimBound + ε_ro` plus the same session and KEM-failure terms. -/
def ModelSecureAt {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (advice : CompositionAdvice) (S : Setup) (ℓ : ℕ) : Prop :=
  ∀ (sc : CompositionScenario Pt S ℓ)
    (qp : MultiSessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq advice qp))
    (A : OracleComp (composedSpec S ℓ (GhostState Bytes)) Bool),
    qp.BoundsModel A →
    res.RealizesBudget (BhGA S ℓ) sc.gameAnsBudget qp.qTot (modelAdvRun A) →
    let ov := sc.overhead advice qp res
    TwoClauseSecurity
      (adv            := sc.composedAdvantage A)
      (commonTerms    := ov.sessionBoundSum + 2 * sc.kemFailProb A)
      (realKeyIndTerm := ov.inSecKeyIndReal)
      (roPrimTerm     := ov.pqxdhPrimBound)
      (roSound        := ov.sharedRoSound)
      (wireBits       := res.n)

/-- Clean Lemma 3 instantiated at `CompositionAdvice.default` (`2 ^ 28`, `2 ^ 31`, `2 ^ 33`). -/
abbrev ModelSecure {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) : Prop :=
  ModelSecureAt (Pt := Pt) CompositionAdvice.default S ℓ

end CryptoVerification.E2E.Abstract
