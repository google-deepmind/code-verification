/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Complexity.InSec
public import Computational.Specifications.Session.AbstractInSec

/-!
# Clean Modular Single-Session Double Ratchet + SPQR Security Statement (Lemma 2)

**Trusted: the statement.** Layer 2 & Layer 3 clean modular specification for Lemma 2 (`SessionSecure`),
unfolded directly by `CryptoVerification.E2E.session_secure` in `Computational/Theorems/Lemmas.lean`.
Its import closure contains only `Complexity/*`, `Session/*`, `MainSecurity/*`,
`LibsignalBinary/Specifications/*`, and Mathlib/VCVio — nothing from `ReductionDsl/` or `Proofs/`.

## Structure

* **Fixed-width curve-point codec (`FixedWidthPt`):** bundles `LawfulBitCodec Pt` together with a
  fixed bit width `width ≤ 512` (reused in `Composition/HeadlineClean.lean`).
* **Cryptographic scenario & query profile (`SessionScenario`, `SessionQueryProfile`):** bundles
  all cryptographic instantiation parameters `(C, K, qep, decT, encT, Dh, encPt, δ_dh, idA, idB, s)`
  with `SessionGroupAndKemOK` (carrying `ℓ < 10 ^ 6`) and the 32-bit ratchet counter ceiling
  `2 * (q + 1) + 25002 < 2 ^ 32`.
* **Machine requirements & reduction overhead (`SessionScenario.machineReq`, `SessionOverhead`):**
  isolates the `quad` address-bank cap (`4 * 2 ^ (w - 4)`), wire floor `sessionWireMin = 2 ^ 16`
  (with no `ramWireMax` cap), honest game answer slack `sessionGameAnsBound ℓ qep n`, 8-hop
  step/advice/primitive budgets `(T_H, D_H, primCap)`, and the 8 evaluated primitive insecurities
  `evalInSecs`.
* **One-screen Layer 3 headline (`SessionSecureAt`, `SessionSecure`):** fits in `≤ 15` lines and
  explicitly accounts for the chosen-coin SPQR V1 KEM failure event `sessionKemFailProbSingle`
  (`DEV-KFF1`).
* **Kernel-checked zero-drift equivalences (`std3`-only):** `sessionSecureAt_iff_abstract` and
  `sessionSecure_iff_abstract`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open OracleComp OracleSpec ENNReal

namespace CryptoVerification.E2E.Abstract

open MainSecurity MainSecurity.Complexity
open CryptoGames CryptoGames.LibsignalSM Ratchet LibsignalInst LibsignalSession
  HMAC HKDF CBC LibsignalAead SM SM.Construction CKA AEADScheme MACScheme WireAEAD FSAEAD
  CryptoGames.Ratchet.LibsignalSim CryptoGames.FSAEAD.Thm5
  CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.LibsignalSpqrV1
  CryptoVerification.E2E
  SessionPrim

/-! ## 1. Fixed-width curve-point codec, session scenario, and query profile -/

/-- Fixed-width lossless `BitCodec` witness for a curve-point type `Pt` (`width ≤ 512` bits). -/
structure FixedWidthPt (Pt : Type) [BitCodec Pt] where
  /-- Round-trip lawfulness of `BitCodec Pt`. -/
  hLawful : LawfulBitCodec Pt
  /-- Uniform encoded bit width of every `Pt` element (`≤ 512`). -/
  width : ℕ
  /-- Bit-width upper bound `width ≤ 512`. -/
  hWidthLe : width ≤ 512
  /-- Every point encodes to exactly `width` bits. -/
  hEncodeLen : ∀ p : Pt, (BitCodec.encode p).length = width

/-- Cryptographic instantiation of a single Double Ratchet + SPQR V1 session at plaintext length
`ℓ`, bundling all primitive parameters, identities, signed pre-key coins, and algebraic/KEM
well-formedness invariants (`SessionGroupAndKemOK`, including `ℓ < 10 ^ 6`). -/
structure SessionScenario (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (ℓ : ℕ) where
  /-- Fixed-width lossless bit codec on `Pt`. -/
  ptCodec : FixedWidthPt Pt
  /-- Symmetric cryptography bundle (HMAC, HKDF, AES-CBC, AEAD). -/
  C : Crypto
  /-- Concrete ML-KEM instance driving SPQR V1. -/
  K : MlKem
  /-- Maximum ratchet epoch depth `qep`. -/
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
  /-- Initiator (Alice) identity key. -/
  idA : IdentityKey
  /-- Responder (Bob) identity key. -/
  idB : IdentityKey
  /-- Responder's fixed signed pre-key scalar `s`. -/
  s : BitVec 256
  /-- Algebraic, symmetric-roundtrip, plaintext-length (`ℓ < 10 ^ 6`), and KEM totality laws. -/
  hGroupKem : SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh

/-- Query profile for a single-session Double Ratchet + SPQR adversary: bounds total SM oracle
queries `q` so that all 32-bit ratchet message counters fit without overflow. -/
structure SessionQueryProfile where
  /-- Maximum number of `SM.gameR` oracle queries. -/
  q : ℕ
  /-- 32-bit ratchet counter headroom (`2 * (q + 1) + 25002 < 2 ^ 32`). -/
  hCounterFits32 : 2 * (q + 1) + 25002 < 2 ^ 32

/-- Derived reduction budgets and evaluated primitive insecurities for Lemma 2 (`SessionSecure`). -/
structure SessionOverhead where
  /-- 8-hop Word-RAM step budget `sessionTimeH ℓ qep q T_A n`. -/
  T_H : ℕ
  /-- Linked description/advice budget `sessionDescH advice.session D_A`. -/
  D_H : ℕ
  /-- Primitive-oracle query cap `sessionPrimCap ℓ qep q` across all 8 hops. -/
  primCap : ℕ
  /-- The 8 standalone Session primitive insecurities evaluated at `(w, T_H, D_H, primCap)`. -/
  evalInSecs : SessInSecValues

namespace SessionScenario

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  {ℓ : ℕ}

/-- Plaintext-length upper bound `ℓ < 10 ^ 6` carried by `sc.hGroupKem`. -/
theorem hℓ (sc : SessionScenario Pt ℓ) : ℓ < 10 ^ 6 :=
  sc.hGroupKem.plain_bound

/-- Concrete `SessPrimBundle` exposed via `sessPrimSpec ℓ Pt` to Session assumption adversaries. -/
def primBundle (sc : SessionScenario Pt ℓ) : SessPrimBundle ℓ Pt :=
  ⟨sc.C, sc.K, sc.Dh, sc.encPt, sc.encT, sc.decT, 0⟩

/-- Honest game-side answer-bit allowance `sessionGameAnsBound ℓ sc.qep n`. -/
def gameAnsBound (sc : SessionScenario Pt ℓ) (n : ℕ) : ℕ :=
  sessionGameAnsBound ℓ sc.qep n

/-- Per-query honest game-side answer-bit allowance `sessGameAnsBudget ℓ sc.qep`. -/
def gameAnsBudget (sc : SessionScenario Pt ℓ) : (SessGA ℓ).Domain → ℕ :=
  sessGameAnsBudget ℓ sc.qep

/-- Word-RAM machine requirements for Lemma 2: `quad` address bank (`4 * 2 ^ (w - 4)`), wire floor
`sessionWireMin = 2 ^ 16` (no `ramWireMax` cap), boundary I/O `sessionIOBound ℓ qep n`, direct
adversary advice check `Fits w D_A`, and addressability over `16 * sessionTimeH`. -/
def machineReq (sc : SessionScenario Pt ℓ) (qp : SessionQueryProfile) : MachineReq where
  minWire := sessionWireMin
  bankCap := .quad
  addrBudget := fun T_A n => sessionTimeH ℓ sc.qep qp.q T_A n
  ioBound := fun n => sessionIOBound ℓ sc.qep n
  reductionAdvice := 0
  linkFactor := 1

/-- Compute Lemma 2 reduction overhead and evaluate all 8 Session primitive insecurities at
`(advice, qp, res)`. -/
noncomputable def overhead (sc : SessionScenario Pt ℓ) (advice : SessionAdvice)
    (qp : SessionQueryProfile) (res : AdmissibleBudget (sc.machineReq qp)) : SessionOverhead :=
  let T_H := sessionTimeH ℓ sc.qep qp.q res.steps res.n
  let D_H := sessionDescH advice.session res.advice
  let primCap := sessionPrimCap ℓ sc.qep qp.q
  { T_H := T_H
    D_H := D_H
    primCap := primCap
    evalInSecs := evalSessInSecs ℓ Pt sc.primBundle sc.qep qp.q res.w T_H D_H primCap }

/-- Single-session `SM.gameR` distinguishing bias (`boolBias`) of `A` on `sessionSchemeFixedSpk`
under `configRefuseEarlyBobCorr`. -/
noncomputable def advantage (sc : SessionScenario Pt ℓ) (A : SessAdvA ℓ) : ℝ≥0∞ :=
  𝒟[SM.gameR
      (sessionSchemeFixedSpk
        (paramsIdsWithSpqr sc.C (spqrV1SessionUniformCoins sc.C.F sc.K) sc.idA sc.idB) ℓ sc.s)
      3 sc.qep (configRefuseEarlyBobCorr sc.decT sc.encT) A].boolBias

/-- Closed-form scalar Session advantage bound evaluated at `ov.evalInSecs`. -/
noncomputable def sessionBound (sc : SessionScenario Pt ℓ) (qp : SessionQueryProfile)
    (ov : SessionOverhead) : ℝ≥0∞ :=
  sessionAbstractBound sc.C sc.Dh sc.encPt sc.qep qp.q sc.δ_dh ov.evalInSecs

/-- Honest send-tape SPQR V1 ML-KEM decapsulation-failure probability (`DEV-KFF1`). -/
noncomputable def kemFailProb (sc : SessionScenario Pt ℓ) (A : SessAdvA ℓ) : ℝ≥0∞ :=
  sessionKemFailProbSingle sc.C sc.K ℓ sc.decT sc.encT sc.qep sc.idA sc.idB sc.s A

end SessionScenario

/-! ## 2. Clean Layer 3 headline (`≤ 15` lines) -/

/-- **Lemma 2 (Clean Single-Session Double Ratchet + SPQR Security, parameterized by `advice`).**
For every valid session scenario `sc`, 32-bit-bounded query profile `qp`, and admissible Word-RAM
session adversary `A` (no `ramWireMax` cap), the `SM.gameR` bias is bounded by the closed-form
8-primitive `sessionBound` plus twice the explicit SPQR V1 send-tape KEM failure probability
(`DEV-KFF1`). -/
def SessionSecureAt {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (advice : SessionAdvice) (ℓ : ℕ) : Prop :=
  ∀ (sc : SessionScenario Pt ℓ)
    (qp : SessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq qp))
    (A : SessAdvA ℓ),
    SM.MakesAtMostQueries A qp.q →
    res.RealizesBudget (SessGA ℓ) sc.gameAnsBudget qp.q A →
    let ov := sc.overhead advice qp res
    sc.advantage A ≤ sc.sessionBound qp ov + 2 * sc.kemFailProb A

/-- Clean Lemma 2 instantiated at `SessionAdvice.default` (`2 ^ 33` bits = `1 GiB`). -/
abbrev SessionSecure {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (ℓ : ℕ) : Prop :=
  SessionSecureAt (Pt := Pt) SessionAdvice.default ℓ

end CryptoVerification.E2E.Abstract
