/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.AEAD.Aes256
public import LibsignalBinary.Specifications.CryptoGames.DH.X25519
public import LibsignalBinary.Specifications.CryptoGames.Hash.Sha512
public import LibsignalBinary.Specifications.CryptoGames.KEM.Kyber1024KeyGen
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Specifications.CryptoGames.XEdDSA
public import LibsignalBinary.Specifications.LibsignalE2E.PqxdhModelLink
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Kdf

/-!
# Closed Cryptographic Primitive Parameter Bundles (`RealParams`)

**Trusted: definitions used by the statement.** Pure, ARM64-free definitions of the closed
cryptographic primitive bundles executed by the linked `libsignal-cli` ELF (`realCrypto`,
`realPqxdhPrims`, `realPEParams`, `realPEParamsWithKeygen`), split out of `CliElfRun.lean` so
purely cryptographic specification statements such as `Kyber1024Delta.lean` can reference
`realPEParams` without importing `Arm64.*`, `CliProcess`, or `CliBinaryPq`. See
`Computational/docs/TRUSTED_BASE.md`.
-/

set_option autoImplicit false

public section

namespace CryptoVerification.SignalSession

open CryptoGames.Ratchet (clampScalar)
open CryptoGames.LibsignalSession (Crypto)
open CryptoVerification.E2E (
  PEParams PEParamsWithKeygen PqxdhPrims u8Vec vecU8
)

/-- Closed `Crypto` primitives executed by the linked `libsignal-cli` ELF: FIPS 180-4 SHA-256
compression, FIPS 197 AES-256, and RFC 7748 X25519. -/
@[expose] def realCrypto : Crypto where
  F := CryptoVerification.LibsignalSpqrV1.sha256Compress
  E := CryptoGames.AES256.aes256Enc
  D := CryptoGames.AES256.aes256Dec
  X := CryptoGames.RFC7748.x25519Ref
  pubKey := CryptoGames.RFC7748.x25519PubFromSecretRef

/-- Closed `PqxdhPrims` primitives executed by the linked `libsignal-cli` ELF: FIPS 180-4 SHA-512
compression, `libcrux` Kyber-1024 (round 3), and FIPS 203 ML-KEM-768 incremental. -/
@[expose] noncomputable def realPqxdhPrims : PqxdhPrims where
  F512 := CryptoGames.SHA512.sha512CompressState
  encaps := CryptoGames.MLKEM.kyber1024EncapsVec
  decaps := CryptoGames.MLKEM.kyber1024DecapsVec
  K := CryptoGames.MLKEM.mlkem768Incremental

/-- Closed `PEParams` primitive bundle (`⟨realCrypto, realPqxdhPrims⟩`) executed by the linked
`libsignal-cli` ELF. -/
@[expose] noncomputable def realPEParams : PEParams := ⟨realCrypto, realPqxdhPrims⟩

/-- Closed `PEParamsWithKeygen` bundle including all 5 newly binary-reached `keygen` primitives
(`sigPkGen`, `realXeddsaSign`, `realScalarMul`, `realScalarAdd`, `kyber1024KemKeyGen`). -/
@[expose] noncomputable def realPEParamsWithKeygen : PEParamsWithKeygen where
  base := realPEParams
  sigPkGen := fun a =>
    vecU8 (CryptoGames.RFC7748.x25519PubFromSecretRef (clampScalar (u8Vec 32 a)))
  sigSign := CryptoGames.XEdDSA.realXeddsaSign
  scalarMul := CryptoGames.XEdDSA.realScalarMul
  scalarAdd := CryptoGames.XEdDSA.realScalarAdd
  kemKeyGen := CryptoGames.MLKEM.kyber1024KemKeyGen

end CryptoVerification.SignalSession
