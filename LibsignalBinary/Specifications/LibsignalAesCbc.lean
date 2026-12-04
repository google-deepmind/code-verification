/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.AEAD.CBCDefs

/-!
# Little-endian byte encodings (`toLEBytes`, `blockToBytes`, `bytesToKey`)

**Trusted: definitions used by the statement.** The headline theorems use `toLEBytes`, `blockToBytes`, and
`bytesToKey` from this file (`toLEBytes` in the default library `Computational/Theorems/Lemmas.lean`,
and `blockToBytes` and `bytesToKey` in the binary headlines of `Computational/Theorems/Main.lean`
and `Symbolic/Theorems/{Refinement,Security}.lean`). See `Computational/docs/TRUSTED_BASE.md`.

This file defines the little-endian conversions between `BitVec`s (AES blocks and keys from
`LibsignalBinary/Specifications/CryptoGames/AEAD/CBCDefs.lean`) and byte lists, as AArch64 loads
and stores them.

Despite the file and namespace name, nothing here specifies AES-CBC itself: the FIPS 197 AES-256
block cipher is in `LibsignalBinary/Specifications/CryptoGames/AEAD/Aes256.lean`.

## Main definitions

* `toLEBytes`: the low `n` bytes of a `BitVec`, least significant first.
* `blockToBytes`: the 16 LE bytes of an AES `Block`.
* `bytesToKey`: the 256-bit `AesKey` whose LE bytes are the given list.
-/

@[expose] public section

namespace CryptoVerification
namespace LibsignalAesCbc

open CryptoGames CryptoGames.CBC

/-! ## Byte encodings (little-endian, as AArch64 loads and stores) -/

/-- The `n` LE bytes of `x`: byte `j` is bits `8j .. 8j+7`. -/
def toLEBytes (n : ℕ) {w : ℕ} (x : BitVec w) : List (BitVec 8) :=
  List.ofFn fun j : Fin n => x.extractLsb' (8 * j.val) 8

/-- The 16 LE bytes of a block (inverse of `bytesToBlock` on 16-byte lists). -/
abbrev blockToBytes (b : Block) : List (BitVec 8) := toLEBytes 16 b

/-- A 256-bit key from its 32 LE bytes. -/
def bytesToKey (bs : List (BitVec 8)) : AesKey :=
  bs.foldr (fun b acc => (acc <<< 8) ||| b.zeroExtend 256) 0

end LibsignalAesCbc
end CryptoVerification
