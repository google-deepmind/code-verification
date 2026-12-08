/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Concrete.CryptoPrimitives

/-!
# Equivalence Proofs for Typed `CryptoPrimitives` (`Symbolic.Proofs.SpecLemmas.MathSpec.CryptoPrimitives`)

Proves the exact bidirectional equivalence between the typed, arity-safe `CryptoPrimitivesLaws P`
and the stringly-typed `ExternCryptoLawsHold` predicate used by the symbolic refinement and
security headlines:
* `toExternInterpretation` evaluation lemmas for all 7 primitive symbols;
* `torsionShift_toExternInterpretation`: exact agreement of `torsionShift`;
* `cryptoPrimitivesLaws_iff_externCryptoLawsHold`:
  `CryptoPrimitivesLaws P ↔ ExternCryptoLawsHold P.toExternInterpretation`;
* `ofExternInterpretation_laws_iff`:
  `CryptoPrimitivesLaws (CryptoPrimitives.ofExternInterpretation interp) ↔ ExternCryptoLawsHold interp`.
-/

set_option autoImplicit false

public section

namespace Symbolic.Proofs.SpecLemmas.MathSpec.CryptoPrimitives

open CryptoProofLib.Refinement (ByteString ExternInterpretation)
open DY.Libsignal.Refinement (
  CryptoPrimitives CryptoPrimitivesLaws ExternCryptoLawsHold
  x25519AgreementSymbol x25519PublicKeySymbol x25519TorsionSymbol
  sha256CompressSymbol aesCbcEncryptSymbol aesCbcDecryptSymbol
  torsionShift
)
open DY.Libsignal.PQXDH.Refinement (libcruxHmacSymbol)

/-! ## 1. Symbol-Dispatch Lemmas for `toExternInterpretation` -/

@[simp] theorem toExternInterpretation_x25519Agreement (P : CryptoPrimitives)
    (secret point : ByteString) :
    P.toExternInterpretation x25519AgreementSymbol [secret, point] =
      P.x25519Agreement secret point := by
  simp [CryptoPrimitives.toExternInterpretation]

@[simp] theorem toExternInterpretation_x25519PublicKey (P : CryptoPrimitives)
    (secret : ByteString) :
    P.toExternInterpretation x25519PublicKeySymbol [secret] = P.x25519PublicKey secret := by
  simp [CryptoPrimitives.toExternInterpretation, x25519PublicKeySymbol, x25519AgreementSymbol]

@[simp] theorem toExternInterpretation_x25519Torsion (P : CryptoPrimitives)
    (point : ByteString) (t : BitVec 8) :
    P.toExternInterpretation x25519TorsionSymbol [point, [t]] = P.x25519TorsionAdd point t := by
  simp [CryptoPrimitives.toExternInterpretation, x25519TorsionSymbol, x25519PublicKeySymbol,
    x25519AgreementSymbol]

@[simp] theorem toExternInterpretation_sha256Compress (P : CryptoPrimitives)
    (st blk : ByteString) :
    P.toExternInterpretation sha256CompressSymbol [st, blk] = P.sha256Compress st blk := by
  simp [CryptoPrimitives.toExternInterpretation, sha256CompressSymbol, x25519TorsionSymbol,
    x25519PublicKeySymbol, x25519AgreementSymbol]

@[simp] theorem toExternInterpretation_aesCbcEncrypt (P : CryptoPrimitives)
    (pt key iv : ByteString) :
    P.toExternInterpretation aesCbcEncryptSymbol [pt, key, iv] = P.aesCbcEncrypt pt key iv := by
  simp [CryptoPrimitives.toExternInterpretation, aesCbcEncryptSymbol, sha256CompressSymbol,
    x25519TorsionSymbol, x25519PublicKeySymbol, x25519AgreementSymbol]

@[simp] theorem toExternInterpretation_aesCbcDecrypt (P : CryptoPrimitives)
    (ct key iv : ByteString) :
    P.toExternInterpretation aesCbcDecryptSymbol [ct, key, iv] = P.aesCbcDecrypt ct key iv := by
  simp [CryptoPrimitives.toExternInterpretation, aesCbcDecryptSymbol, aesCbcEncryptSymbol,
    sha256CompressSymbol, x25519TorsionSymbol, x25519PublicKeySymbol, x25519AgreementSymbol]

@[simp] theorem toExternInterpretation_hmacSha256 (P : CryptoPrimitives)
    (key data : ByteString) :
    P.toExternInterpretation libcruxHmacSymbol [key, data] = P.hmacSha256 key data := by
  simp [CryptoPrimitives.toExternInterpretation, libcruxHmacSymbol, aesCbcDecryptSymbol,
    aesCbcEncryptSymbol, sha256CompressSymbol, x25519TorsionSymbol, x25519PublicKeySymbol,
    x25519AgreementSymbol]

@[simp] theorem torsionShift_toExternInterpretation (P : CryptoPrimitives)
    (point : ByteString) (t : Fin 8) :
    torsionShift P.toExternInterpretation point t = P.torsionShift point t := by
  unfold torsionShift CryptoPrimitives.torsionShift
  rw [toExternInterpretation_x25519Torsion]
  by_cases h : t = 0 ∨ point.length ≠ 32
  · simp [h]
  · simp only [h, ↓reduceIte]
    cases P.x25519TorsionAdd point (BitVec.ofNat 8 t.val) with
    | none => rfl
    | some q => by_cases hq : q.length = 32 <;> simp [hq]

/-! ## 2. Exact Bidirectional Equivalence with `ExternCryptoLawsHold` -/

/-- `CryptoPrimitivesLaws P` holds if and only if `ExternCryptoLawsHold P.toExternInterpretation`. -/
theorem cryptoPrimitivesLaws_iff_externCryptoLawsHold (P : CryptoPrimitives) :
    CryptoPrimitivesLaws P ↔ ExternCryptoLawsHold P.toExternInterpretation := by
  constructor
  · intro h
    exact
      { x25519_agreement_commutes := by simpa using h.x25519_agreement_commutes
        x25519_agreement_length := by simpa using h.x25519_agreement_length
        x25519_public_key_length := by simpa using h.x25519_public_key_length
        x25519_agreement_reads_u_coordinate := by
          simpa using h.x25519_agreement_reads_u_coordinate
        x25519_agreement_torsion_invariant := by
          simpa using h.x25519_agreement_torsion_invariant
        x25519_agreement_zero_iff_low_order := by
          simpa using h.x25519_agreement_zero_iff_low_order
        x25519_public_key_not_low_order := by
          simpa using h.x25519_public_key_not_low_order
        aes_cbc_decrypt_inverts_encrypt := by
          simpa using h.aes_cbc_decrypt_inverts_encrypt
        aes_cbc_encrypt_of_decrypt := by
          simpa using h.aes_cbc_encrypt_of_decrypt
        hmac_tag_length := by simpa using h.hmac_tag_length }
  · intro h
    exact
      { x25519_agreement_commutes := by simpa using h.x25519_agreement_commutes
        x25519_agreement_length := by simpa using h.x25519_agreement_length
        x25519_public_key_length := by simpa using h.x25519_public_key_length
        x25519_agreement_reads_u_coordinate := by
          simpa using h.x25519_agreement_reads_u_coordinate
        x25519_agreement_torsion_invariant := by
          simpa using h.x25519_agreement_torsion_invariant
        x25519_agreement_zero_iff_low_order := by
          simpa using h.x25519_agreement_zero_iff_low_order
        x25519_public_key_not_low_order := by
          simpa using h.x25519_public_key_not_low_order
        aes_cbc_decrypt_inverts_encrypt := by
          simpa using h.aes_cbc_decrypt_inverts_encrypt
        aes_cbc_encrypt_of_decrypt := by
          simpa using h.aes_cbc_encrypt_of_decrypt
        hmac_tag_length := by simpa using h.hmac_tag_length }

/-- Round-trip projection: `ofExternInterpretation interp` satisfies `CryptoPrimitivesLaws` if and
only if `interp` satisfies `ExternCryptoLawsHold`. -/
theorem ofExternInterpretation_laws_iff (interp : ExternInterpretation) :
    CryptoPrimitivesLaws (CryptoPrimitives.ofExternInterpretation interp) ↔
      ExternCryptoLawsHold interp := by
  constructor
  · intro h
    exact
      { x25519_agreement_commutes := h.x25519_agreement_commutes
        x25519_agreement_length := h.x25519_agreement_length
        x25519_public_key_length := h.x25519_public_key_length
        x25519_agreement_reads_u_coordinate := h.x25519_agreement_reads_u_coordinate
        x25519_agreement_torsion_invariant := h.x25519_agreement_torsion_invariant
        x25519_agreement_zero_iff_low_order := h.x25519_agreement_zero_iff_low_order
        x25519_public_key_not_low_order := h.x25519_public_key_not_low_order
        aes_cbc_decrypt_inverts_encrypt := h.aes_cbc_decrypt_inverts_encrypt
        aes_cbc_encrypt_of_decrypt := h.aes_cbc_encrypt_of_decrypt
        hmac_tag_length := h.hmac_tag_length }
  · intro h
    exact
      { x25519_agreement_commutes := h.x25519_agreement_commutes
        x25519_agreement_length := h.x25519_agreement_length
        x25519_public_key_length := h.x25519_public_key_length
        x25519_agreement_reads_u_coordinate := h.x25519_agreement_reads_u_coordinate
        x25519_agreement_torsion_invariant := h.x25519_agreement_torsion_invariant
        x25519_agreement_zero_iff_low_order := h.x25519_agreement_zero_iff_low_order
        x25519_public_key_not_low_order := h.x25519_public_key_not_low_order
        aes_cbc_decrypt_inverts_encrypt := h.aes_cbc_decrypt_inverts_encrypt
        aes_cbc_encrypt_of_decrypt := h.aes_cbc_encrypt_of_decrypt
        hmac_tag_length := h.hmac_tag_length }

end Symbolic.Proofs.SpecLemmas.MathSpec.CryptoPrimitives
