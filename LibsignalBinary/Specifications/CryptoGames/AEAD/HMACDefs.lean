/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.AEAD.EtMDefs
public import LibsignalBinary.Specifications.Sha256

/-!
# HMAC-SHA256 truncated to 8 bytes

**Trusted: definitions used by the statement.** The theorems of `Computational/Theorems/` use the
definitions in this file, so they are part of what you must read to trust them. The theorems here
are checked by Lean. See `Computational/docs/TRUSTED_BASE.md`.

Specifies SHA-256 (`sha256Pad`, `sha256With`), RFC 2104 HMAC-SHA256 (`hmacWith`), and libsignal's
8-byte truncated MAC (`hmacSha256Trunc8`, `hmacScheme`) over an abstract 64-byte compression
function `F : ShaState → List (BitVec 8) → ShaState` (DEV-AEAD14).
-/

@[expose] public section

namespace CryptoGames
namespace HMAC

/-! ### SHA-256 and HMAC-SHA256 (re-exported from `LibsignalBinary.Specifications.Sha256`) -/

export ByteSpecs (ShaState sha256IV toBEBytes sha256Pad chunks64 sha256With hmacWith)

/-- HMAC-SHA256 truncated to its first 8 bytes (`SignalMessage::compute_mac`). -/
def hmacSha256Trunc8 (F : ShaState → List (BitVec 8) → ShaState) (k m : List (BitVec 8)) : List (BitVec 8) :=
  (hmacWith F k m).take 8

/-! ### As a `MACScheme` -/

/-- Pack up to 8 little-endian bytes into a 64-bit word. -/
def bytesToWord64LE (bs : List (BitVec 8)) : BitVec 64 :=
  bs.foldr (fun b acc => (acc <<< 8) ||| b.zeroExtend 64) 0

/-- Extract the 32 little-endian bytes of a 256-bit key. -/
def keyToBytes32 (k : BitVec 256) : List (BitVec 8) :=
  List.ofFn fun j : Fin 32 => k.extractLsb' (8 * j.val) 8

/-- HMAC-SHA256/8 with compression function `F` as a `MACScheme` on byte strings:
`tag k m = bytesToWord64LE (hmacSha256Trunc8 F (keyToBytes32 k) m)`.

**DEV-AEAD5 (formalization): HMAC-SHA256/8 is assumed a PRF.** The bound uses the PRF advantage
of `hmacScheme F` as an assumption. It is not derived from the compression function `F` (Bellare
2006 gives such a derivation). Effect: none (a named assumption). -/
def hmacScheme (F : ShaState → List (BitVec 8) → ShaState) :
    MACScheme (BitVec 256) (List (BitVec 8)) (BitVec 64) where
  tag k m := bytesToWord64LE (hmacSha256Trunc8 F (keyToBytes32 k) m)

end HMAC
end CryptoGames
