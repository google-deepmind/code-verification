/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

/-!
# Shared UTF-8 and Byte-Encoding Utilities

**Trusted in part.** See `Computational/docs/TRUSTED_BASE.md`. Minimal leaf module defining canonical UTF-8
string-to-byte conversion (`textBytes` / `utf8`) shared across `LibsignalTripleRatchetRepr.lean`,
`SignalSession/SmDir.lean`, and `Symbolic/Specifications/Refinement/CliAddresses.lean` with zero
`CryptoGames` or Mathlib dependencies.
-/

@[expose] public section

set_option autoImplicit false

namespace CryptoVerification.Wire

/-- UTF-8 byte encoding of a string as a list of 8-bit bitvectors (`List (BitVec 8)`). -/
def utf8 (s : String) : List (BitVec 8) :=
  s.toUTF8.toList.map fun b => BitVec.ofNat 8 b.toNat

/-- Alias for `utf8`: UTF-8 bytes of a string literal. -/
abbrev textBytes (s : String) : List (BitVec 8) := utf8 s

end CryptoVerification.Wire
