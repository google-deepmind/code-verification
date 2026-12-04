/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import LibsignalBinary.Specifications.LibsignalSpqr

/-!
# Pure SPQR model interface for libsignal's triple ratchet

**Trusted in part.** The theorems of `Computational/Theorems/` use the SPQR interface `SpqrModel`
and its fields `send`, `recv`, `sendPanics`, `recvPanics` (see `Computational/docs/TRUSTED_BASE.md`).
Everything else here is checked by Lean.
-/

@[expose] public section

namespace CryptoVerification.LibsignalTripleRatchet

open CryptoGames CryptoGames.HKDF CryptoGames.LibsignalSession

/-- The abstract SPQR (`spqr` 1.6.0) on serialized bytes: `send` / `recv` as in the session model's
`Spqr` interface (states and messages are byte strings, `PQC` = the tape), and `draws st tape` = the
number of tape bytes `spqr::send` consumes. -/
structure SpqrModel where
  send : List (BitVec 8) → List (BitVec 8) → Option (List (BitVec 8) × Salt × List (BitVec 8))
  draws : List (BitVec 8) → List (BitVec 8) → Nat
  recv : List (BitVec 8) → List (BitVec 8) → Except Bool (List (BitVec 8) × Salt)
  recvPanics : List (BitVec 8) → List (BitVec 8) → Bool
  sendPanics : List (BitVec 8) → List (BitVec 8) → Bool

/-- The session model's `Spqr` instance for `S` (`init` is not used by the triple-ratchet entry points). -/
def SpqrModel.spqr (S : SpqrModel) : Spqr (List (BitVec 8)) (List (BitVec 8)) :=
  ⟨fun _ _ => [], S.send, S.recv, S.sendPanics, S.recvPanics⟩

end CryptoVerification.LibsignalTripleRatchet
