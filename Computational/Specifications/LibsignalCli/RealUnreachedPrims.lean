/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.DH.X25519Group
public import LibsignalBinary.Specifications.CryptoGames.RealParams
public import LibsignalBinary.Specifications.CryptoGames.XEdDSA
public import LibsignalBinary.Specifications.LibsignalE2E.PqxdhModelLink

/-!
# Concrete Curve25519 / XEdDSA Unreached PQXDH Primitives (`RealUnreachedPrims`)

**Trusted: definitions used by the statement.** Pure, ARM64-free definitions of the concrete
Curve25519 / XEdDSA unreached PQXDH primitives (`realPow8`, `realScalarMul`, `realScalarAdd`,
`realUnreachedPrimsBase`, `realXeddsaSign`, `realIsValidDhTriple`, `realUnreachedPrims`), split out
of `ElfNative.lean` so purely cryptographic statements such as `Kyber1024Delta.lean` do not
transitively import `Arm64.*`, `CliBinaryPq.lean`, or `StatementPq*.lean`. See
`Computational/docs/TRUSTED_BASE.md`.
-/

@[expose] public section

set_option autoImplicit false

namespace CryptoVerification.E2E

open CryptoGames CryptoGames.RFC7748 CryptoVerification.SignalSession

/-- Cofactor-clearing idempotent subgroup projection on Curve25519 (`gexp_div_8`): raises points on
`E(𝔽_p)` to `3 * edOrderL + 1` (`≡ 0 mod 8`, `≡ 1 mod edOrderL`) and points on the quadratic twist
`E'(𝔽_p)` to `3 * twistOrderL + 1` (`≡ 0 mod 4`, `≡ 1 mod twistOrderL`), mapping non-32-byte inputs
to `0^32`. -/
def realPow8 (pk : List UInt8) : List UInt8 :=
  if pk.length == 32 then
    let bs := ofU8 pk
    let exp :=
      match SignalPqxdh.montLiftEd bs 0#8 with
      | some _ => 3 * VerifiedLibraries.Common.edOrderL + 1
      | none => 3 * twistOrderL + 1
    toU8 (VerifiedLibraries.Common.natToLeBytes 32
      (x25519Ladder exp (decodeU255 bs)))
  else
    List.replicate 32 0

/-- 32-byte little-endian Curve25519 scalar multiplication modulo `edOrderL`. -/
def realScalarMul (a b : List UInt8) : List UInt8 :=
  toU8 (VerifiedLibraries.Common.natToLeBytes 32
    ((VerifiedLibraries.Common.leBytesToNat (u8Vec 32 a).toList *
      VerifiedLibraries.Common.leBytesToNat (u8Vec 32 b).toList) %
      VerifiedLibraries.Common.edOrderL))

/-- 32-byte little-endian Curve25519 scalar addition modulo `edOrderL`. -/
def realScalarAdd (a b : List UInt8) : List UInt8 :=
  toU8 (VerifiedLibraries.Common.natToLeBytes 32
    ((VerifiedLibraries.Common.leBytesToNat (u8Vec 32 a).toList +
      VerifiedLibraries.Common.leBytesToNat (u8Vec 32 b).toList) %
      VerifiedLibraries.Common.edOrderL))

/-- Base `UnreachedPqxdhPrimitives` bundle fixing `sigPkGen`, `scalarMul`, `scalarAdd`, and `pow8`
to Curve25519, with placeholders for `sigSign` and `isValidDhTriple` populated in
`realUnreachedPrims`. -/
def realUnreachedPrimsBase (kemKeyGen : List UInt8 → List UInt8 × List UInt8) :
    UnreachedPqxdhPrimitives where
  sigPkGen := fun a => vecU8 (x25519PubFromSecretRef (Ratchet.clampScalar (u8Vec 32 a)))
  sigSign := fun _ _ _ => []
  scalarMul := realScalarMul
  scalarAdd := realScalarAdd
  kemKeyGen := kemKeyGen
  pow8 := realPow8
  isValidDhTriple := fun _ _ _ => false

/-- Concrete XEdDSA signing over `realPEParams` (re-exported from `CryptoGames.XEdDSA`,
definitionally equal to `xeddsaSignRef` over `realPEParams`). -/
abbrev realXeddsaSign (sk m rand : List UInt8) : List UInt8 :=
  CryptoGames.XEdDSA.realXeddsaSign sk m rand

/-- Concrete Curve25519 DDH-oracle predicate matching `SignalPqxdh.isValidDhTripleRef` over
`realPEParams` and `realPow8`. -/
noncomputable def realIsValidDhTriple (A B Z : List UInt8) : Bool :=
  let P := modelPrims (realUnreachedPrimsBase (fun _ => ([], []))) realPEParams
  @decide (SignalPqxdh.isValidDhTripleRef P A B Z) (Classical.propDecidable _)

/-- Concrete `UnreachedPqxdhPrimitives` at `realPEParams`: fixes all 6 Curve25519/XEdDSA fields
(`sigPkGen`, `sigSign`, `scalarMul`, `scalarAdd`, `pow8`, `isValidDhTriple`), leaving only
Kyber-1024 `kemKeyGen` parameterized. -/
noncomputable def realUnreachedPrims (kemKeyGen : List UInt8 → List UInt8 × List UInt8) :
    UnreachedPqxdhPrimitives :=
  { realUnreachedPrimsBase kemKeyGen with
    sigSign := realXeddsaSign
    isValidDhTriple := realIsValidDhTriple }

end CryptoVerification.E2E
