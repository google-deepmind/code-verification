/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Concrete.ExternInterpretation

/-!
# Typed Cryptographic Primitives Interface (`Symbolic.Specifications.Concrete.CryptoPrimitives`)

**Checked by Lean.** Opt-in typed companion interface for
`Symbolic/Specifications/Concrete/ExternInterpretation.lean`; not imported by promoted headlines.

Replaces the stringly-typed `ExternInterpretation : String → List ByteString → Option ByteString`
dispatch with a named, arity-safe structure `CryptoPrimitives` (`x25519Agreement`,
`x25519PublicKey`, `x25519TorsionAdd`, `sha256Compress`, `aesCbcEncrypt`, `aesCbcDecrypt`,
`hmacSha256`) and typed algebraic law bundle `CryptoPrimitivesLaws P`.

Machine-checked bidirectional equivalence proofs
`CryptoPrimitivesLaws P ↔ ExternCryptoLawsHold P.toExternInterpretation` and
`CryptoPrimitivesLaws (ofExternInterpretation interp) ↔ ExternCryptoLawsHold interp` live in
`Symbolic/Proofs/SpecLemmas/MathSpec/CryptoPrimitives.lean`.
-/

set_option autoImplicit false

@[expose] public section

namespace DY.Libsignal.Refinement

open CryptoProofLib.Refinement (ByteString ExternInterpretation)

/-- Typed, arity-safe interface for the hooked cryptographic primitives called by the
`signal-session` binary (replacing raw string-and-list `ExternInterpretation` dispatch). -/
structure CryptoPrimitives where
  /-- X25519 Diffie–Hellman agreement `(secret, publicPoint) ↦ sharedSecret`. -/
  x25519Agreement : ByteString → ByteString → Option ByteString
  /-- X25519 public key derivation `secret ↦ publicPoint`. -/
  x25519PublicKey : ByteString → Option ByteString
  /-- Spec-only 8-torsion shift `(point, torsionIdx) ↦ shiftedPoint`. -/
  x25519TorsionAdd : ByteString → BitVec 8 → Option ByteString
  /-- Single-block SHA-256 compression `(state32, block64) ↦ state32'`. -/
  sha256Compress : ByteString → ByteString → Option ByteString
  /-- AES-256-CBC encryption with PKCS#7 padding `(plaintext, key, iv) ↦ ciphertext`. -/
  aesCbcEncrypt : ByteString → ByteString → ByteString → Option ByteString
  /-- AES-256-CBC decryption with strict PKCS#7 unpadding `(ciphertext, key, iv) ↦ Option plaintext`. -/
  aesCbcDecrypt : ByteString → ByteString → ByteString → Option ByteString
  /-- HMAC-SHA256 `(key, data) ↦ tag32`. -/
  hmacSha256 : ByteString → ByteString → Option ByteString
  /-- Fallback interpreter for any additional non-primitive binary symbols. -/
  fallback : ExternInterpretation := fun _ _ => none

namespace CryptoPrimitives

/-- Embed typed `CryptoPrimitives` into the stringly-typed `ExternInterpretation` interface. -/
def toExternInterpretation (P : CryptoPrimitives) : ExternInterpretation :=
  fun sym args =>
    if sym = x25519AgreementSymbol then
      match args with
      | [secret, point] => P.x25519Agreement secret point
      | _ => P.fallback sym args
    else if sym = x25519PublicKeySymbol then
      match args with
      | [secret] => P.x25519PublicKey secret
      | _ => P.fallback sym args
    else if sym = x25519TorsionSymbol then
      match args with
      | [point, [t]] => P.x25519TorsionAdd point t
      | _ => P.fallback sym args
    else if sym = sha256CompressSymbol then
      match args with
      | [st, blk] => P.sha256Compress st blk
      | _ => P.fallback sym args
    else if sym = aesCbcEncryptSymbol then
      match args with
      | [pt, key, iv] => P.aesCbcEncrypt pt key iv
      | _ => P.fallback sym args
    else if sym = aesCbcDecryptSymbol then
      match args with
      | [ct, key, iv] => P.aesCbcDecrypt ct key iv
      | _ => P.fallback sym args
    else if sym = DY.Libsignal.PQXDH.Refinement.libcruxHmacSymbol then
      match args with
      | [key, data] => P.hmacSha256 key data
      | _ => P.fallback sym args
    else
      P.fallback sym args

/-- Project any stringly-typed `ExternInterpretation` into a typed `CryptoPrimitives` view. -/
def ofExternInterpretation (interp : ExternInterpretation) : CryptoPrimitives where
  x25519Agreement secret point := interp x25519AgreementSymbol [secret, point]
  x25519PublicKey secret := interp x25519PublicKeySymbol [secret]
  x25519TorsionAdd point t := interp x25519TorsionSymbol [point, [t]]
  sha256Compress st blk := interp sha256CompressSymbol [st, blk]
  aesCbcEncrypt pt key iv := interp aesCbcEncryptSymbol [pt, key, iv]
  aesCbcDecrypt ct key iv := interp aesCbcDecryptSymbol [ct, key, iv]
  hmacSha256 key data := interp DY.Libsignal.PQXDH.Refinement.libcruxHmacSymbol [key, data]
  fallback := interp

/-- Typed 8-torsion shift matching `DY.Libsignal.Refinement.torsionShift`. -/
def torsionShift (P : CryptoPrimitives) (point : ByteString) (t : Fin 8) : ByteString :=
  if t = 0 ∨ point.length ≠ 32 then point
  else match P.x25519TorsionAdd point (BitVec.ofNat 8 t.val) with
    | some q => if q.length = 32 then q else point
    | none => point

end CryptoPrimitives

/-- Typed algebraic and output-length laws for `CryptoPrimitives` (arity-safe companion to
`ExternCryptoLawsHold`, free of raw symbol strings and `List ByteString` indexing). -/
structure CryptoPrimitivesLaws (P : CryptoPrimitives) : Prop where
  x25519_agreement_commutes : ∀ a b : ByteString,
    P.x25519Agreement a ((P.x25519PublicKey b).getD []) =
      P.x25519Agreement b ((P.x25519PublicKey a).getD [])
  x25519_agreement_length : ∀ secret point : ByteString,
    ((P.x25519Agreement secret point).getD []).length = 32
  x25519_public_key_length : ∀ secret : ByteString,
    ((P.x25519PublicKey secret).getD []).length = 32
  x25519_agreement_reads_u_coordinate : ∀ secret point point' : ByteString,
    point.length = 32 → point'.length = 32 →
    DY.X25519.uCoord (point.map BitVec.toNat) = DY.X25519.uCoord (point'.map BitVec.toNat) →
    P.x25519Agreement secret point = P.x25519Agreement secret point'
  x25519_agreement_torsion_invariant : ∀ (secret point : ByteString) (t : Fin 8),
    P.x25519Agreement secret (P.torsionShift point t) = P.x25519Agreement secret point
  x25519_agreement_zero_iff_low_order : ∀ secret point : ByteString,
    secret.length = 32 → point.length = 32 →
    ((P.x25519Agreement secret point).getD [] = List.replicate 32 0 ↔
      DY.X25519.isLowOrderKey (point.map BitVec.toNat) = true)
  x25519_public_key_not_low_order : ∀ secret : ByteString, secret.length = 32 →
    DY.X25519.isLowOrderKey (((P.x25519PublicKey secret).getD []).map BitVec.toNat) = false
  aes_cbc_decrypt_inverts_encrypt : ∀ plaintext key iv : ByteString,
    P.aesCbcDecrypt ((P.aesCbcEncrypt plaintext key iv).getD []) key iv = some plaintext
  aes_cbc_encrypt_of_decrypt : ∀ c k iv p : ByteString,
    k.length = 32 → iv.length = 16 →
    P.aesCbcDecrypt c k iv = some p →
    P.aesCbcEncrypt p k iv = some c
  hmac_tag_length : ∀ key data tag : ByteString,
    P.hmacSha256 key data = some tag → tag.length = 32

end DY.Libsignal.Refinement
