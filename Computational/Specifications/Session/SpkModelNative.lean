/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Session.SpkHop2Red

/-!
# Sampled session key and epoch-0 forgery term of the leaked-pre-key statement (DSL-free part)

**Trusted: definitions used by the statement.** Defines the sampled portion `SampledSessionKey` of
the initial session state when Bob's signed-pre-key coins `s` are fixed, `initKeysOfSampled`, and
the hop-2 epoch-0 chain forgery bound `epoch0ChainForgeryTerm`, without importing
`Reductions/ReductionDsl/`. See `Computational/docs/TRUSTED_BASE.md`.
-/

@[expose] public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal

namespace CryptoVerification.E2E

open CryptoGames CryptoGames.LibsignalSM Ratchet LibsignalInst LibsignalSession
  HMAC HKDF CBC LibsignalAead SM SM.Construction CKA AEADScheme MACScheme WireAEAD FSAEAD
  CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession

/-! ## Sampled key with fixed signed-pre-key coins -/

/-- Sampled portion of the initial session state: handshake `(rk, ck)`, Alice's initial ratchet
coins, and `pqr_key` (excluding Bob's fixed signed-pre-key coins `s`). -/
abbrev SampledSessionKey : Type := (LibsignalSession.RootKey × BitVec 256) × BitVec 256 × BitVec 256

/-- Initial session keys built from Bob's fixed signed-pre-key coins `s` and sampled key `k`. -/
def initKeysOfSampled (s : BitVec 256) (k : SampledSessionKey) : InitKeys :=
  ⟨k.1.1, k.1.2, s, k.2.1, k.2.2⟩

/-- Hop-2 MAC forgery bound for up to `q` adversarial injections on Alice's uniform epoch-0 chain
`ck0`: `q` times the supremum of the ideal wire-MAC acceptance probability over message counters
`c < 2 ^ 32` and serialized ciphertexts of length `< 2 ^ 32`. -/
noncomputable def epoch0ChainForgeryTerm (F : ShaState → List (BitVec 8) → ShaState) (q : ℕ) : ℝ≥0∞ :=
  q * ⨆ (c : ℕ) (_ : c < 2 ^ 32) (salt : Salt) (ids : SerializedIdentityKeys) (ser : List (BitVec 8))
    (_ : ser.length < 2 ^ 32) (tag : BitVec 64),
    𝒟[PRGScheme.prgIdealExperiment (LibsignalSim.wireMacVerifiesTest F c salt ids ser tag)] {true}

end CryptoVerification.E2E
