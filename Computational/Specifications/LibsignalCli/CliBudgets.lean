/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.ElfNative
public import Computational.Specifications.Composition.AbstractInSec
public import Computational.Specifications.Pqxdh.Security.AbstractInSec
public import Computational.Specifications.Pqxdh.Bound
public import Computational.Specifications.Assumptions.KeyInd1KeyRo
public import Computational.Specifications.Assumptions.Kyber1024Correct
public import LibsignalBinary.Specifications.CryptoGames.KEM.Kyber1024KeyGen

/-!
# Concrete `libsignal-cli` Game Codecs, Primitive Bundles, & Budgets (Layer 2, Pre-`keygen`)

**Checked by Lean.** Used by the pre-`keygen` / KEM-generic intermediate statement
`Computational/Specifications/LibsignalCli/HeadlineClean.lean` (outside
`scripts/trust_banner_headlines.txt`); the promoted `keygen`-backed Main Theorem and concrete
corollaries unfold the L4-decoupled `KeygenBudgets.lean` instead. See
`Computational/docs/TRUSTED_BASE.md`.

Contains the concrete `X25519Pt` CLI wire-game codecs (`BhCliGA`, `cliWireMin`, `cliGameAnsBudget`),
primitive bundles (`cliSessPrimsA`, `cliModelPrimsA`), and split-aware adapter/composition
time/addressability/advice budgets. The retired CPS (`ForRuns`) and monolithic
`CliAbstractConclusion` / `CliPqxdhSecurityForAbstractAt` statements have been relocated out of
`Computational/Specifications/`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open OracleComp OracleSpec ENNReal

namespace CryptoVerification.E2E.Abstract

open MainSecurity
open SignalPqxdh SignalPqxdh.Security SignalPqxdh.Security.Abstract
open CryptoGames CryptoGames.RFC7748 CryptoGames.LibsignalSM Ratchet LibsignalInst LibsignalSession
  HMAC HKDF CBC LibsignalAead SM SM.Construction CKA AEADScheme MACScheme WireAEAD FSAEAD
  CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.LibsignalSpqrV1 CryptoVerification.SignalSession
  CryptoVerification.E2E

/-! ## 1. Concrete `X25519Pt` & CLI wire-game codecs and primitive bundles -/

/-- Canonical `BitCodec` on `X25519Pt` via `x25519EncT` / `x25519DecT`. -/
@[reducible] instance instBitCodecX25519PtAbstract : BitCodec X25519Pt :=
  bitCodecPt x25519EncT x25519DecT

/-- Default `X25519Pt` point `0`. -/
@[reducible] instance instInhabitedX25519PtAbstract : Inhabited X25519Pt := ⟨0⟩

/-- Wire-byte multi-session CLI game spec (`KeyInd`, `startDR`, indexed wire-byte `SM`). -/
abbrev BhCliGA (S : Setup) (ℓ : ℕ) := bhGameSpec S ℓ (BitVec 512)

/-- Indexed wire-byte `SM` query/answer sigma codec (`⟨(i, q), r⟩` as `(i, ⟨q, r⟩)`). -/
@[reducible] instance instBitCodecCliDrSigmaAbstract (ℓ : ℕ) :
    BitCodec (Σ q : (cliGameDrSpec ℓ (BitVec 512)).Domain,
      (cliGameDrSpec ℓ (BitVec 512)).Range q) :=
  BitCodec.via
    (α := ℕ × (Σ q : (cliGameSmSpec ℓ (BitVec 512)).Domain, (cliGameSmSpec ℓ (BitVec 512)).Range q))
    (fun e => (e.1.1, ⟨e.1.2, e.2⟩))
    (fun p => ⟨(p.1, p.2.1), p.2.2⟩)

/-- Smallest permitted wire-bit bound `n` (`2 ^ 16`) for the CLI statement. -/
def cliWireMin : ℕ := 2 ^ 16

/-- Per-query adversary answer-bit budget on `BhCliGA S ℓ`:
* `.inl (.inl _)` (`KeyInd`): `2 ^ 17` (`2,048` words at `w = 64`),
* `.inl (.inr _)` (`startDR`): `512` (`8` words at `w = 64`),
* `.inr ⟨_, deliver | inject⟩`: `8 * ℓ + 1024 + 2 * (Nat.log 2 (qep + 1) + 1)` (`25` words at
  `ℓ = 64, qep = 1, w = 64`),
* `.inr ⟨_, transmit | chall⟩`: `18 * ℓ + 2 ^ 15` (`530` words at `ℓ = 64, w = 64` — exact
  tight bit cap covering both `wrapWhisperWire` `≤ 2 * ℓ + 832` bytes and `wrapPreKeyWire`
  `≤ 2 * ℓ + 2688` bytes, `1,979×` smaller than `2 ^ 26` and `7,915×` smaller than `2 ^ 28`),
* `.inr ⟨_, corr⟩`: `18 * ℓ + 2 ^ 26 + 2 ^ 23 + 64 * (Nat.log 2 (qep + 1) + 1)` (covers
  `e2eEncodeSessionRecord` protobuf output while actual `maxMessageKeys = 2000` CLI `BinState`
  records fit in `< 2 ^ 23` bits via `sessionCorrAnsBound`). -/
def cliGameAnsBudget (S : Setup) (ℓ qep : ℕ) : (BhCliGA S ℓ).Domain → ℕ
  | .inl (.inl _) => 2 ^ 17
  | .inl (.inr _) => 512
  | .inr ⟨_, .inl (.inl (.inl _))⟩ => 18 * ℓ + 2 ^ 15
  | .inr ⟨_, .inl (.inl (.inr _))⟩ | .inr ⟨_, .inl (.inr _)⟩ =>
      8 * ℓ + 1024 + 2 * (Nat.log 2 (qep + 1) + 1)
  | .inr ⟨_, .inr _⟩ => 18 * ℓ + 2 ^ 26 + 2 ^ 23 + 64 * (Nat.log 2 (qep + 1) + 1)

/-- Concrete Session primitive bundle (`realPEParams`, `x25519Dh`, `lam = 0`). -/
noncomputable def cliSessPrimsA (ℓ : ℕ) : SessPrimBundle ℓ X25519Pt :=
  ⟨realPEParams.C, realPEParams.Q.K, x25519Dh, x25519EncPt, x25519EncT, x25519DecT, 0⟩

/-- Concrete combined handshake + Session primitive bundle at `P`. -/
noncomputable def cliModelPrimsA (ℓ : ℕ) (P : Primitives) : ModelPrimBundle ℓ X25519Pt :=
  ⟨P, cliSessPrimsA ℓ⟩

/-! ## 2. Split-aware CLI adapter + composition budgets -/

/-- Split-aware step-cost budget of the CLI wire-to-model adapter (`min(uniform, split)`). -/
def cliAdapterStepCostMin (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart qDR : ℕ) : ℕ :=
  min (bhAdapterCostBudget S b qStart qDR ℓ) (bhAdapterCostBudgetByKind S b qStart qDR ℓ)

/-- Word-RAM time after running the CLI adapter on `A` (`T_A + adapter`, charging
`sessionIOBound ℓ qep n` plus `2 ^ 17 * c` for `MPrimGA` target answer I/O). -/
def cliTimeAdapted (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (T_A n : ℕ) : ℕ :=
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let qTot := b.q_total + qStart + qDR
  let c := cliAdapterStepCostMin S ℓ b qStart qDR
  let nIO := sessionIOBound ℓ qep n
  T_A + 4 * ramTime c qTot nIO + linkOverhead qTot nIO + 2 ^ 17 * c

/-- Intermediate `KeyInd` adversary time budget (`T_A + adapter + kindRed`). -/
def cliTimeKi (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (T_A n : ℕ) : ℕ :=
  modelTimeKi S ℓ qep b qStart qs (cliTimeAdapted S ℓ qep b qStart qs T_A n) n

/-- Session assumption adversary time budget (`T_A + adapter + prefixRed + Session hops`). -/
def cliTimeSess (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (T_A n : ℕ) : ℕ :=
  modelTimeSess S ℓ qep b qStart qs (cliTimeAdapted S ℓ qep b qStart qs T_A n) n

/-- Single split-aware data-memory addressability step ceiling dominating `cliTimeAdapted`,
`ModelSecureAbstract`, and `PqxdhKeyIndAbstractδ` at `b_ki` (`nIO_ki = n + 2 ^ 18`). -/
def cliAddrBudget (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (T_A n : ℕ) : ℕ :=
  modelAddrBudget S ℓ qep b qStart qs (cliTimeAdapted S ℓ qep b qStart qs T_A n) n

/-- Split-aware `MPrimGA` call cap for `adapter` + `kindRed`
(`cliAdapterStepCostMin + modelAdvKMPrimCap`). -/
def cliAdvKMPrimCap (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) : ℕ :=
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  cliAdapterStepCostMin S ℓ b qStart qDR + modelAdvKMPrimCap S ℓ qep b qStart qs

/-- Split-aware `MPrimGA` call cap for `adapter` + `prefixRed` + Session hops
(`cliAdapterStepCostMin + modelSessMPrimCap`). -/
def cliSessMPrimCap (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) : ℕ :=
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  cliAdapterStepCostMin S ℓ b qStart qDR + modelSessMPrimCap S ℓ qep b qStart qs

/-- Default flat-linked 2-stage (`adapter` + `kindRed`) CLI Clause-1 advice budget (`2 ^ 29` bits
= `64 MiB`, flat exponent `1` on `ramLinkFactor` via `FlatCliModelInstBank3`). -/
def cliAdviceBudget : ℕ := 2 ^ 29

/-- Default flat-linked 3-stage (`adapter` + `kindRed` + PQXDH) CLI Clause-2 primitive advice
budget (`2 ^ 31` bits = `256 MiB`, flat exponent `1` on `ramLinkFactor` via `FlatCliModelInst`),
kept separate from standalone `keyIndAdviceBudget = 2 ^ 27` (`16 MiB`). -/
def cliKeyIndPrimAdviceBudget : ℕ := 2 ^ 31

end CryptoVerification.E2E.Abstract
