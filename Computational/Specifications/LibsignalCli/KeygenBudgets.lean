/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Game.StatementPqKeygen
public import Computational.Specifications.Composition.AbstractInSec
public import Computational.Specifications.Pqxdh.Security.AbstractInSec
public import Computational.Specifications.Pqxdh.Bound
public import Computational.Specifications.Assumptions.KeyInd1KeyRo
public import Computational.Specifications.Assumptions.Kyber1024Correct
public import LibsignalBinary.Specifications.CryptoGames.DH.X25519Group
public import LibsignalBinary.Specifications.CryptoGames.KEM.Kyber1024KeyGen

/-!
# Concrete `keygen`-Backed CLI Mathematical Oracles, Codecs, & Budgets (Layer 2)

**Trusted: definitions used by the statement.** L4-decoupled Layer 2 definitions unfolded by the
clean `keygen`-backed Main Theorem (`Computational/Specifications/LibsignalCli/HeadlineKeygenClean.lean`)
and concrete `(t, ε) → (t', ε')` / refutation corollaries (`ConcreteProfiles.lean`).

Its import closure contains nothing from `ReductionDsl/`, `Proofs/`, `CliElf.lean`,
`CliBinaryPq.lean`, `PqDir.lean`, `PqDirNoMatch.lean`, `SmDir.lean`, `RecordCodecs/Proto.lean`,
`ElfNative.lean`, `StatementPq.lean`, `CliBudgets.lean`, or `HeadlineClean.lean`, preserving the
strict L4 decoupling of `libsignal_cli_pq_secure_elf_binary`.

Contains:
1. The two permanently non-runtime mathematical oracles `realMathOracles : MathPqxdhOracles`
   (`realPow8Keygen`, `realIsValidDhTripleKeygen`);
2. Concrete `X25519Pt` & CLI wire-game codecs (`BhKeygenCliGA`, `cliKeygenWireMin`,
   `cliKeygenGameAnsBudget`, local-only codec definitions to prevent duplicate-instance diamonds
   when imported alongside `CliBudgets.lean`) and primitive bundles (`cliKeygenSessPrimsA`,
   `cliKeygenModelPrimsA`);
3. Split-aware `keygen`-backed CLI adapter + composition step, addressability, and `MPrimGA`
   call-cap budgets (`cliKeygenAdapterStepCostMin`, `cliKeygenTimeAdapted`, `cliKeygenTimeKi`,
   `cliKeygenTimeSess`, `cliKeygenAddrBudget`, `cliKeygenAdvKMPrimCap`, `cliKeygenSessMPrimCap`).
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open OracleComp OracleSpec ENNReal

namespace CryptoVerification.E2E.Abstract

open MainSecurity (BitCodec bitCodecPt linkOverhead ramTime)
open SignalPqxdh (Primitives QueryBudget Setup isValidDhTripleRef montLiftEd)
open CryptoGames.RFC7748 (
  X25519Pt decodeU255 twistOrderL x25519DecT x25519Dh x25519EncPt x25519EncT x25519Ladder
)
open CryptoVerification.E2E (
  MathPqxdhOracles bhAdapterCostBudget bhAdapterCostBudgetByKind bhGameSpec cliGameDrSpec
  cliGameSmSpec modelPrimsWithKeygen ofU8 toU8
)
open CryptoVerification.SignalSession (realPEParams realPEParamsWithKeygen)

/-! ## 1. The two permanently non-runtime mathematical oracles (`MathPqxdhOracles`) -/

/-- Cofactor-clearing idempotent subgroup projection on Curve25519 (`gexp_div_8`): raises points on
`E(𝔽_p)` to `3 * edOrderL + 1` and points on the quadratic twist `E'(𝔽_p)` to `3 * twistOrderL + 1`,
mapping non-32-byte inputs to `0^32` (definitionally identical to `ElfNative.realPow8`). -/
def realPow8Keygen (pk : List UInt8) : List UInt8 :=
  if pk.length == 32 then
    let bs := ofU8 pk
    let exp :=
      match montLiftEd bs 0#8 with
      | some _ => 3 * VerifiedLibraries.Common.edOrderL + 1
      | none => 3 * twistOrderL + 1
    toU8 (VerifiedLibraries.Common.natToLeBytes 32
      (x25519Ladder exp (decodeU255 bs)))
  else
    List.replicate 32 0

/-- Concrete Curve25519 DDH-oracle predicate matching `SignalPqxdh.isValidDhTripleRef` over
`realPEParamsWithKeygen` and `realPow8Keygen` (definitionally identical to
`ElfNative.realIsValidDhTriple`). -/
noncomputable def realIsValidDhTripleKeygen (A B Z : List UInt8) : Bool :=
  let P := modelPrimsWithKeygen ⟨realPow8Keygen, fun _ _ _ => false⟩ realPEParamsWithKeygen
  @decide (isValidDhTripleRef P A B Z) (Classical.propDecidable _)

/-- The two permanently non-runtime mathematical oracles (`pow8`, `isValidDhTriple`) remaining once
`libsignal-cli keygen` executes `sigPkGen`, `sigSign`, `scalarMul`, `scalarAdd`, and `kemKeyGen`
in the ARM64 ELF binary. -/
noncomputable def realMathOracles : MathPqxdhOracles where
  pow8 := realPow8Keygen
  isValidDhTriple := realIsValidDhTripleKeygen

/-! ## 2. Concrete `X25519Pt` & CLI wire-game codecs and primitive bundles -/

/-- Canonical `BitCodec` on `X25519Pt` via `x25519EncT` / `x25519DecT` (local instance only,
preventing duplicate-instance diamonds when imported alongside `CliBudgets.lean`). -/
@[reducible] def cliKeygenBitCodecX25519Pt : BitCodec X25519Pt :=
  bitCodecPt x25519EncT x25519DecT

/-- Default `X25519Pt` point `0` (local instance only). -/
@[reducible] def cliKeygenInhabitedX25519Pt : Inhabited X25519Pt := ⟨0⟩

/-- Wire-byte multi-session CLI game spec (`KeyInd`, `startDR`, indexed wire-byte `SM`). -/
abbrev BhKeygenCliGA (S : Setup) (ℓ : ℕ) := bhGameSpec S ℓ (BitVec 512)

/-- Indexed wire-byte `SM` query/answer sigma codec (`⟨(i, q), r⟩` as `(i, ⟨q, r⟩)`), local instance
only so `CliBudgets.lean` and `KeygenBudgets.lean` compose cleanly in `Main.lean`. -/
@[reducible] def cliKeygenBitCodecDrSigma (ℓ : ℕ) :
    BitCodec (Σ q : (cliGameDrSpec ℓ (BitVec 512)).Domain,
      (cliGameDrSpec ℓ (BitVec 512)).Range q) :=
  BitCodec.via
    (α := ℕ × (Σ q : (cliGameSmSpec ℓ (BitVec 512)).Domain,
      (cliGameSmSpec ℓ (BitVec 512)).Range q))
    (fun e => (e.1.1, ⟨e.1.2, e.2⟩))
    (fun p => ⟨(p.1, p.2.1), p.2.2⟩)

attribute [local instance] cliKeygenBitCodecX25519Pt cliKeygenInhabitedX25519Pt
  cliKeygenBitCodecDrSigma

/-- Smallest permitted wire-bit bound `n` (`2 ^ 16`) for the `keygen`-backed CLI statement. -/
def cliKeygenWireMin : ℕ := 2 ^ 16

/-- Per-query adversary answer-bit budget on `BhKeygenCliGA S ℓ` (definitionally identical to
`cliGameAnsBudget S ℓ qep`, defined here so `KeygenBudgets` stays decoupled from `CliBudgets` and
`ElfNative`):
* `.inl (.inl _)` (`KeyInd`): `2 ^ 17`,
* `.inl (.inr _)` (`startDR`): `512`,
* `.inr ⟨_, deliver | inject⟩`: `8 * ℓ + 1024 + 2 * (Nat.log 2 (qep + 1) + 1)`,
* `.inr ⟨_, transmit | chall⟩`: `18 * ℓ + 2 ^ 15`,
* `.inr ⟨_, corr⟩`: `18 * ℓ + 2 ^ 26 + 2 ^ 23 + 64 * (Nat.log 2 (qep + 1) + 1)`. -/
def cliKeygenGameAnsBudget (S : Setup) (ℓ qep : ℕ) : (BhKeygenCliGA S ℓ).Domain → ℕ
  | .inl (.inl _) => 2 ^ 17
  | .inl (.inr _) => 512
  | .inr ⟨_, .inl (.inl (.inl _))⟩ => 18 * ℓ + 2 ^ 15
  | .inr ⟨_, .inl (.inl (.inr _))⟩ | .inr ⟨_, .inl (.inr _)⟩ =>
      8 * ℓ + 1024 + 2 * (Nat.log 2 (qep + 1) + 1)
  | .inr ⟨_, .inr _⟩ => 18 * ℓ + 2 ^ 26 + 2 ^ 23 + 64 * (Nat.log 2 (qep + 1) + 1)

/-- Concrete Session primitive bundle (`realPEParams`, `x25519Dh`, `lam = 0`). -/
noncomputable def cliKeygenSessPrimsA (ℓ : ℕ) : SessPrimBundle ℓ X25519Pt :=
  ⟨realPEParams.C, realPEParams.Q.K, x25519Dh, x25519EncPt, x25519EncT, x25519DecT, 0⟩

/-- Concrete combined handshake + Session primitive bundle at `P`. -/
noncomputable def cliKeygenModelPrimsA (ℓ : ℕ) (P : Primitives) :
    ModelPrimBundle ℓ X25519Pt :=
  ⟨P, cliKeygenSessPrimsA ℓ⟩

/-! ## 3. Split-aware `keygen`-backed CLI adapter + composition budgets -/

/-- Split-aware step-cost budget of the CLI wire-to-model adapter (`min(uniform, split)`). -/
def cliKeygenAdapterStepCostMin (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart qDR : ℕ) : ℕ :=
  min (bhAdapterCostBudget S b qStart qDR ℓ) (bhAdapterCostBudgetByKind S b qStart qDR ℓ)

/-- Word-RAM time after running the `keygen`-backed CLI adapter on `A`. -/
def cliKeygenTimeAdapted (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart : ℕ)
    (qs : ℕ → ℕ) (T_A n : ℕ) : ℕ :=
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let qTot := b.q_total + qStart + qDR
  let c := cliKeygenAdapterStepCostMin S ℓ b qStart qDR
  let nIO := sessionIOBound ℓ qep n
  T_A + 4 * ramTime c qTot nIO + linkOverhead qTot nIO + 2 ^ 17 * c

/-- Intermediate `KeyInd` adversary time budget (`T_A + adapter + kindRed`). -/
def cliKeygenTimeKi (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (T_A n : ℕ) : ℕ :=
  modelTimeKi S ℓ qep b qStart qs (cliKeygenTimeAdapted S ℓ qep b qStart qs T_A n) n

/-- Session assumption adversary time budget (`T_A + adapter + prefixRed + Session hops`). -/
def cliKeygenTimeSess (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (T_A n : ℕ) : ℕ :=
  modelTimeSess S ℓ qep b qStart qs (cliKeygenTimeAdapted S ℓ qep b qStart qs T_A n) n

/-- Single split-aware data-memory addressability step ceiling dominating `cliKeygenTimeAdapted`,
`ModelSecure`, and `PqxdhKeyIndSecure` at `b_ki`. -/
def cliKeygenAddrBudget (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart : ℕ)
    (qs : ℕ → ℕ) (T_A n : ℕ) : ℕ :=
  modelAddrBudget S ℓ qep b qStart qs (cliKeygenTimeAdapted S ℓ qep b qStart qs T_A n) n

/-- Split-aware `MPrimGA` call cap for `adapter` + `kindRed`
(`cliKeygenAdapterStepCostMin + modelAdvKMPrimCap`). -/
def cliKeygenAdvKMPrimCap (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart : ℕ)
    (qs : ℕ → ℕ) : ℕ :=
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  cliKeygenAdapterStepCostMin S ℓ b qStart qDR + modelAdvKMPrimCap S ℓ qep b qStart qs

/-- Split-aware `MPrimGA` call cap for `adapter` + `prefixRed` + Session hops
(`cliKeygenAdapterStepCostMin + modelSessMPrimCap`). -/
def cliKeygenSessMPrimCap (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart : ℕ)
    (qs : ℕ → ℕ) : ℕ :=
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  cliKeygenAdapterStepCostMin S ℓ b qStart qDR + modelSessMPrimCap S ℓ qep b qStart qs

end CryptoVerification.E2E.Abstract
