/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.Curve25519
public import LibsignalBinary.Specifications.CryptoGames.Hash.Sha512

/-!
# Standalone Zero-Stub XEdDSA Specification (`MathSpec.XEdDSA`)

**Checked by Lean.** Opt-in standalone companion specification for
`LibsignalBinary/Specifications/CryptoGames/XEdDSA.lean`; not imported by promoted headlines.

Eliminates the 20-stub `SignalPqxdh.Primitives` construction and
`doubleScalarMulBasepoint zero32 edDummy x` indirection from `CryptoGames.XEdDSA` by factoring
XEdDSA signing directly over a minimal 4-field primitive interface (`XEdDSAPrims`: `sha512`,
`edBaseMul`, `compressPoint`, `scalarOrder`), instantiated directly with `Curve25519.edSmul`,
`Curve25519.encodeEd`, `Curve25519.edOrderL`, and FIPS 180-4 `CryptoGames.SHA512`.

Zero dependency on `SignalPqxdh.Model`, `X25519.lean`, or `LibsignalSession.lean`.
Machine-checked bit-for-bit equality proofs `xeddsaSignStandalone = CryptoGames.XEdDSA.realXeddsaSign`
and `xeddsaSignVecStandalone = CryptoGames.XEdDSA.realXeddsaSignVec` live in
`LibsignalBinary/Proofs/SpecLemmas/MathSpec/XEdDSA.lean`.
-/

set_option autoImplicit false

@[expose] public section

namespace CryptoVerification.MathSpec.XEdDSA

open CryptoGames.SHA512 (sha512CompressState sha512StateOf sha512StateBytesBE)
open VerifiedLibraries.Common (
  EdPoint edBasepoint edOrderL edSmul encodeEd leBytesToNat natToLeBytes
)

/-- Zero-pad or truncate a `List UInt8` to length `n`. -/
def fitBytes (n : Nat) (bs : List UInt8) : List UInt8 :=
  bs.take n ++ List.replicate (n - bs.length) 0

/-- RFC 7748 32-byte scalar clamping (`clamp_integer`). -/
def clampScalar32 (sk : List UInt8) : List UInt8 :=
  let s := fitBytes 32 sk
  (s.take 1).map (fun b => b &&& 0xF8) ++
    (s.drop 1).take 30 ++
    ((s.drop 31).take 1).map (fun b => (b &&& 0x7F) ||| 0x40)

/-- FIPS 180-4 §5.3.5 SHA-512 initial 64-byte state `H^(0)`. -/
def sha512InitState : List UInt8 :=
  [ 0x6a, 0x09, 0xe6, 0x67, 0xf3, 0xbc, 0xc9, 0x08,
    0xbb, 0x67, 0xae, 0x85, 0x84, 0xca, 0xa7, 0x3b,
    0x3c, 0x6e, 0xf3, 0x72, 0xfe, 0x94, 0xf8, 0x2b,
    0xa5, 0x4f, 0xf5, 0x3a, 0x5f, 0x1d, 0x36, 0xf1,
    0x51, 0x0e, 0x52, 0x7f, 0xad, 0xe6, 0x82, 0xd1,
    0x9b, 0x05, 0x68, 0x8c, 0x2b, 0x3e, 0x6c, 0x1f,
    0x1f, 0x83, 0xd9, 0xab, 0xfb, 0x41, 0xbd, 0x6b,
    0x5b, 0xe0, 0xcd, 0x19, 0x13, 0x7e, 0x21, 0x79 ]

/-- FIPS 180-4 §5.1.2 SHA-512 message padding to a multiple of 128 bytes. -/
def sha512Pad (msg : List UInt8) : List UInt8 :=
  let bitLen : UInt64 := msg.length.toUInt64 * 8
  let bitLenBE : List UInt8 :=
    List.replicate 8 (0 : UInt8) ++
      [ ((bitLen >>> 56) &&& 0xFF).toUInt8,
        ((bitLen >>> 48) &&& 0xFF).toUInt8,
        ((bitLen >>> 40) &&& 0xFF).toUInt8,
        ((bitLen >>> 32) &&& 0xFF).toUInt8,
        ((bitLen >>> 24) &&& 0xFF).toUInt8,
        ((bitLen >>> 16) &&& 0xFF).toUInt8,
        ((bitLen >>>  8) &&& 0xFF).toUInt8,
        ( bitLen         &&& 0xFF).toUInt8 ]
  let rem := (msg.length + 17) % 128
  let zeroPadLen := if rem == 0 then 0 else 128 - rem
  msg ++ [0x80] ++ List.replicate zeroPadLen 0 ++ bitLenBE

/-- Standalone FIPS 180-4 SHA-512 directly over `CryptoGames.SHA512.sha512CompressState`. -/
def sha512Bytes (msg : List UInt8) : List UInt8 :=
  let padded := sha512Pad msg
  let numBlocks := padded.length / 128
  let blocks := (List.range numBlocks).map fun i => (padded.drop (i * 128)).take 128
  let step (st blk : List UInt8) : List UInt8 :=
    fitBytes 64 (sha512StateBytesBE (sha512CompressState (sha512StateOf (fitBytes 64 st))
      (blk.map UInt8.toBitVec)))
  fitBytes 64 (blocks.foldl step sha512InitState)

/-- Minimal 4-field primitive interface required by XEdDSA signing (replacing the 33-field /
20-stub `SignalPqxdh.Primitives` construction). -/
structure XEdDSAPrims where
  /-- Cryptographic hash $H : \{0,1\}^* \to \{0,1\}^{512}$ (SHA-512). -/
  sha512 : List UInt8 → List UInt8
  /-- Ed25519 basepoint scalar multiplication $s \mapsto [s]B$. -/
  edBaseMul : Nat → EdPoint
  /-- Ed25519 32-byte point compression. -/
  compressPoint : EdPoint → List UInt8
  /-- Prime subgroup order $\ell = 2^{252} + 27742317777372353535851937790883648493$. -/
  scalarOrder : Nat

/-- Concrete Curve25519 + SHA-512 instantiation of `XEdDSAPrims` with zero stubs. -/
def realXEdDSAPrims : XEdDSAPrims where
  sha512 := sha512Bytes
  edBaseMul s := edSmul s edBasepoint
  compressPoint P := (encodeEd P).map UInt8.ofBitVec
  scalarOrder := edOrderL

/-- Decode `n` little-endian bytes (`List UInt8`, zero-padded) as a `Nat`. -/
def leBytesNat (n : Nat) (bs : List UInt8) : Nat :=
  leBytesToNat ((bs.map UInt8.toBitVec ++ List.replicate n 0#8).take n)

/-- Encode a `Nat` as 32 little-endian bytes (`List UInt8`). -/
def natToLeBytes32 (x : Nat) : List UInt8 :=
  (natToLeBytes 32 x).map UInt8.ofBitVec

/-- Standalone XEdDSA signing over `XEdDSAPrims` (matching `libsignal-core/src/curve/curve25519.rs`
bit-for-bit, packing the Edwards sign bit of `[a]B` into bit 7 of byte 63 without negating `a`). -/
def xeddsaSign (P : XEdDSAPrims) (sk m rand : List UInt8) : List UInt8 :=
  let prefixBytes : List UInt8 := [0xFE] ++ List.replicate 31 0xFF
  let keyData := clampScalar32 sk
  let a := leBytesNat 32 keyData % P.scalarOrder
  let capA := P.compressPoint (P.edBaseMul a)
  let signBitByte : UInt8 := capA.getD 31 0 &&& 0x80
  let r := leBytesNat 64 (P.sha512 (prefixBytes ++ keyData ++ m ++ fitBytes 64 rand)) % P.scalarOrder
  let capR := P.compressPoint (P.edBaseMul r)
  let h := leBytesNat 64 (P.sha512 (capR ++ capA ++ m)) % P.scalarOrder
  let s := natToLeBytes32 ((h * a + r) % P.scalarOrder)
  capR ++ s.take 31 ++ [(s.getD 31 0 &&& 0x7F) ||| signBitByte]

/-- Concrete standalone XEdDSA signing (`sk`, `m`, `rand` : `List UInt8`). -/
def xeddsaSignStandalone (sk m rand : List UInt8) : List UInt8 :=
  xeddsaSign realXEdDSAPrims sk m rand

/-- Concrete standalone `BitVec 8` vector adapter (`Vector 32 × List × Vector 64 → Vector 64`). -/
def xeddsaSignVecStandalone (sk : List.Vector (BitVec 8) 32) (m : List (BitVec 8))
    (rand : List.Vector (BitVec 8) 64) : List.Vector (BitVec 8) 64 :=
  let raw := xeddsaSignStandalone (sk.toList.map UInt8.ofBitVec) (m.map UInt8.ofBitVec)
    (rand.toList.map UInt8.ofBitVec)
  ⟨(raw.map UInt8.toBitVec ++ List.replicate 64 0#8).take 64, by simp⟩

end CryptoVerification.MathSpec.XEdDSA
