/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.AEAD.HMACDefs
public import LibsignalBinary.Specifications.CryptoGames.AEAD.CBCDefs

/-!
# Core Cryptographic Primitive Function Signatures and Bundle (`CryptoTypes`)

**Trusted: definitions used by the statement.** Minimal leaf module declaring the abstract
cryptographic function types (`CryptoGames.Ratchet.X25519Fn`,
`CryptoGames.LibsignalSession.ShaCompress`, `CryptoGames.LibsignalSession.PubKeyFn`) and the
primitive bundle `CryptoGames.LibsignalSession.Crypto` without pulling in the Double Ratchet
session state machine, `FSAEAD`, `SM`, `CKA`, or `VCVio`. See `Computational/docs/TRUSTED_BASE.md`.
-/

@[expose] public section

set_option autoImplicit false

namespace CryptoGames

namespace Ratchet

/-- Abstract X25519 function mapping 32 clamped scalar bytes and 32 u-coordinate bytes to 32
u-coordinate bytes (all LE). -/
abbrev X25519Fn := List.Vector (BitVec 8) 32 → List.Vector (BitVec 8) 32 → List.Vector (BitVec 8) 32

/-- `curve25519_dalek::scalar::clamp_integer` (v5.0.0): `k[0] &= 0xf8; k[31] &= 0x7f; k[31] |= 0x40`. -/
def clampScalar (k : List.Vector (BitVec 8) 32) : List.Vector (BitVec 8) 32 :=
  ((k.set 0 (k.get 0 &&& 0xf8#8)).set 31 ((k.get 31 &&& 0x7f#8) ||| 0x40#8))

end Ratchet

namespace LibsignalSession

open HMAC CBC

/-- The SHA-256 compression function (abstract `F`). -/
abbrev ShaCompress := ShaState → List (BitVec 8) → ShaState

/-- Public-key derivation on 32 secret bytes (`PrivateKey::derive_public_key_bytes`,
`core/curve/curve25519.rs:161–163`: `x25519_dalek::PublicKey::from(&StaticSecret)`, i.e.
`EdwardsPoint::mul_base_clamped(x).to_montgomery()`). -/
abbrev PubKeyFn := List.Vector (BitVec 8) 32 → List.Vector (BitVec 8) 32

/-- **The primitives** the session model is parameterized by (all abstract). -/
structure Crypto where
  /-- `F`: the SHA-256 compression function (HMAC, HKDF). -/
  F : ShaCompress
  /-- `E`: the AES-256 block encryption (CBC encryption). -/
  E : AesKey → Block → Block
  /-- `D`: the AES-256 block decryption (CBC decryption). -/
  D : AesKey → Block → Block
  /-- `X`: X25519 on 32-byte strings (`StaticSecret::diffie_hellman`; instantiated to RFC 7748
  `x25519Ref` in the closed CLI headlines `realCrypto`). -/
  X : Ratchet.X25519Fn
  /-- `pubKey`: X25519 public-key derivation (`PubKeyFn`). -/
  pubKey : PubKeyFn

end LibsignalSession

end CryptoGames
