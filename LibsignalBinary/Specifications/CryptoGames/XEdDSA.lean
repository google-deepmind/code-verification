/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.AEAD.HMACDefs
public import LibsignalBinary.Specifications.CryptoGames.DH.X25519
public import LibsignalBinary.Specifications.CryptoGames.Hash.Sha512
public import LibsignalBinary.Specifications.SignalPqxdh.Model

/-!
# Concrete Curve25519 Scalar Arithmetic and XEdDSA Signing (`CryptoGames.XEdDSA`)

**Trusted: definitions used by the statement.** Factors the concrete Curve25519 scalar operations
(`realScalarMul`, `realScalarAdd`) and XEdDSA signing (`realXeddsaSign`, `realXeddsaSignVec`) out of
`Computational/Specifications/LibsignalCli/ElfNative.lean` into `LibsignalBinary` so both the
computational headlines (`Computational/`) and the symbolic headlines (`Symbolic/` `HEADLINE_ROOTS`,
respecting `check_symbolic_deps.py` Rules 1 and 4) share a single canonical definition without
importing `PqDir.lean`, `RecordCodecs/Proto.lean`, or `VCVio`.

Matches `libsignal-core/src/curve/curve25519.rs:66-117` bit-for-bit (non-negating `sign_bit` of
`[a]B` packed into bit 7 of byte 63) and is definitionally equal (`rfl`) to
`xeddsaSignRef (modelPrims (realUnreachedPrims kemKeyGen) realPEParams)`.

**Argument-order note:** `realXeddsaSign` and `realXeddsaSignVec` take `(sk, m, rand)` — private
key, message, 64-byte randomizer — matching `ElfNative.lean` and `SignalPqxdh.Primitives.sigSign`.
Symbolic `OpaqueSymbolSemantics.sign` (`Concretization.lean`) takes `(sk, nonce, msg)` and must
swap `(nonce, msg)` when binding to `realXeddsaSign`.
-/

set_option autoImplicit false

public section

namespace CryptoGames.XEdDSA

open CryptoGames.Ratchet (clampScalar)
open CryptoGames.HMAC (toBEBytes)
open CryptoGames.RFC7748 (x25519PubFromSecretRef)
open CryptoGames.SHA512 (sha512CompressState)
open VerifiedLibraries.Common (
  edAdd edBasepoint edNeg edOrderL edSmul edZero encodeEd leBytesToNat natToLeBytes
)

/-- Fit a `List UInt8` to an `n`-byte `BitVec 8` vector (zero-padded, matching
`CryptoVerification.E2E.u8Vec` definitionally). -/
@[expose] def u8Vec (n : Nat) (bs : List UInt8) : List.Vector (BitVec 8) n :=
  ⟨(bs.map UInt8.toBitVec ++ List.replicate n 0#8).take n, by simp⟩

/-- The `k`-th big-endian `w`-bit word of `bs` (matching `CryptoVerification.E2E.beWord`
definitionally). -/
@[expose] def beWord (w : Nat) (bs : List (BitVec 8)) (k : Nat) : BitVec w :=
  ((bs.drop (k * (w / 8))).take (w / 8)).foldl (fun acc b => (acc <<< 8) ||| b.zeroExtend w) 0

/-- A 64-byte SHA-512 chaining state as eight 64-bit big-endian words (matching
`CryptoVerification.E2E.sha512StateOf` definitionally). -/
@[expose] def sha512StateOf (bs : List UInt8) : List.Vector (BitVec 64) 8 :=
  List.Vector.ofFn fun i : Fin 8 => beWord 64 (bs.map UInt8.toBitVec) i.val

/-- A SHA-512 chaining state as its 64 big-endian bytes (matching
`CryptoVerification.E2E.sha512StateBytesBE` definitionally). -/
@[expose] def sha512StateBytesBE (h : List.Vector (BitVec 64) 8) : List UInt8 :=
  (h.toList.flatMap (toBEBytes 8)).map UInt8.ofBitVec

/-- 32-byte little-endian Curve25519 scalar multiplication modulo `edOrderL`. -/
@[expose] def realScalarMul (a b : List UInt8) : List UInt8 :=
  (natToLeBytes 32
    ((leBytesToNat (u8Vec 32 a).toList * leBytesToNat (u8Vec 32 b).toList) % edOrderL)).map
    UInt8.ofBitVec

/-- 32-byte little-endian Curve25519 scalar addition modulo `edOrderL`. -/
@[expose] def realScalarAdd (a b : List UInt8) : List UInt8 :=
  (natToLeBytes 32
    ((leBytesToNat (u8Vec 32 a).toList + leBytesToNat (u8Vec 32 b).toList) % edOrderL)).map
    UInt8.ofBitVec

/-- Minimal `SignalPqxdh.Primitives` record fixing the exact SHA-512, Ed25519, and Curve25519
fields consulted by `realXeddsaSign`, definitionally equal on those fields to
`blockLevelPrims (realUnreachedPrims kemKeyGen) realPEParams`. -/
@[expose] def realXeddsaPrimsBase : SignalPqxdh.Primitives where
  x25519 _ _ := []
  x25519Base a := (x25519PubFromSecretRef (clampScalar (u8Vec 32 a))).toList.map UInt8.ofBitVec
  isCanonical _ := false
  sigPkGen a := (x25519PubFromSecretRef (clampScalar (u8Vec 32 a))).toList.map UInt8.ofBitVec
  sigSign _ _ _ := []
  sigVerify _ _ _ := false
  sha512 _ := []
  scalarMul := realScalarMul
  scalarAdd := realScalarAdd
  scalarFromBytesModOrder b :=
    (natToLeBytes 32 (leBytesToNat (u8Vec 32 b).toList % edOrderL)).map UInt8.ofBitVec
  scalarFromWide b :=
    (natToLeBytes 32 (leBytesToNat (u8Vec 64 b).toList % edOrderL)).map UInt8.ofBitVec
  montToEd u s := SignalPqxdh.montLiftEd (u8Vec 32 u).toList s.toBitVec
  isTorsionFree P := edSmul edOrderL P == edZero
  edNeg := edNeg
  doubleScalarMulBasepoint h A s :=
    edAdd (edSmul (leBytesToNat (u8Vec 32 h).toList) A)
      (edSmul (leBytesToNat (u8Vec 32 s).toList) edBasepoint)
  compress P := (encodeEd P).map UInt8.ofBitVec
  kemKeyGen _ := ([], [])
  kemEncaps _ _ := none
  kemDecaps _ _ := none
  hkdfDerive96 _ := default
  rootCreateChain _ _ := ([], [])
  chainKdfSeed _ := []
  chainKdfNext _ := []
  spqrInitSend _ _ := some ([], none, [])
  spqrInitRecv _ _ := some ([], none)
  deriveMsgKeys _ _ := default
  aeadEnc _ _ _ := []
  aeadDec _ _ _ := none
  pow8 _ := []
  isValidDhTriple _ _ _ := false
  sha256Compress _ _ := []
  sha512Compress st blk := sha512StateBytesBE (sha512CompressState (sha512StateOf st) (blk.map UInt8.toBitVec))
  aesEncBlock _ _ := []
  aesDecBlock _ _ := []

/-- Concrete `SignalPqxdh.Primitives` with full `sha512Ref` populated for `realXeddsaSign`. -/
@[expose] def realXeddsaPrims : SignalPqxdh.Primitives :=
  { realXeddsaPrimsBase with sha512 := SignalPqxdh.sha512Ref realXeddsaPrimsBase }

/-- Concrete XEdDSA signing (`sk`, `m`, `rand` : `List UInt8`) over FIPS 180-4 SHA-512, Ed25519
basepoint multiplication and point compression, and Curve25519 scalar arithmetic mod `edOrderL`,
packing the Edwards sign bit of `[a]B` into bit 7 of byte 63 without negating `a`. -/
@[expose] def realXeddsaSign (sk m rand : List UInt8) : List UInt8 :=
  let P := realXeddsaPrims
  let zero32 : List UInt8 := List.replicate 32 0
  let edDummy := (P.montToEd (P.x25519Base zero32) 0).getD edZero
  let edBaseMul := fun x => P.doubleScalarMulBasepoint zero32 edDummy x
  let xeddsaPrefix : List UInt8 := [0xFE] ++ List.replicate 31 0xFF
  let keyData := SignalPqxdh.clampScalar25519 sk
  let a := P.scalarFromBytesModOrder keyData
  let capA := P.compress (edBaseMul a)
  let signBitByte : UInt8 := capA.getD 31 0 &&& 0x80
  let r := P.scalarFromWide
    (P.sha512 (xeddsaPrefix ++ keyData ++ m ++ SignalPqxdh.fitBytesRef 64 rand))
  let capR := P.compress (edBaseMul r)
  let h := P.scalarFromWide (P.sha512 (capR ++ capA ++ m))
  let s := P.scalarAdd (P.scalarMul h a) r
  capR ++ s.take 31 ++ [(s.getD 31 0 &&& 0x7F) ||| signBitByte]

/-- `BitVec 8` vector adapter for `realXeddsaSign` (`sk : Vector 32`, `m : List`, `rand : Vector 64`
→ `Vector 64`). -/
@[expose] def realXeddsaSignVec (sk : List.Vector (BitVec 8) 32) (m : List (BitVec 8))
    (rand : List.Vector (BitVec 8) 64) : List.Vector (BitVec 8) 64 :=
  u8Vec 64 (realXeddsaSign (sk.toList.map UInt8.ofBitVec) (m.map UInt8.ofBitVec)
    (rand.toList.map UInt8.ofBitVec))

end CryptoGames.XEdDSA
