/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Lean.Elab.Term
public meta import Lean.Elab.Term.TermElabM
public meta import AsmCore.Surface.IncludeBytes

/-!
# Compile-Time SHA-256-Pinned File Elaborator `file_bytes%` (`AsmCore.Surface.FileBytes`)

- **Layer / Role**: `AsmCore` Trusted Surface Specification Support (`Role::Spec`, definitions and
  elaboration-time file loader only, 0 theorems).
- **Purpose & Key Exports**: Defines `elabFileBytes` and the `file_bytes% "path" sha256 "<hex>"`
  term elaborator in `namespace AsmCore.Process`, splicing the raw bytes of a binary file (after
  checking its SHA-256 digest) into a `List (BitVec 8)` term at elaboration time. Large files are
  packed into a balanced binary tree of 4 KiB little-endian `Nat` chunks decoded via `FileBytes.*`
  so `.olean` storage stays ~`1.07×` raw binary size and elaboration succeeds under default
  `maxRecDepth`.
-/

@[expose] public section

namespace AsmCore.Process

namespace FileBytes

/-- Unpack 8 little-endian bytes from `v : Nat` onto `tail`. -/
def unpack8 (v : Nat) (tail : List (BitVec 8)) : List (BitVec 8) :=
  BitVec.ofNat 8 v ::
  BitVec.ofNat 8 (Nat.div v 0x1_00) ::
  BitVec.ofNat 8 (Nat.div v 0x1_00_00) ::
  BitVec.ofNat 8 (Nat.div v 0x1_00_00_00) ::
  BitVec.ofNat 8 (Nat.div v 0x1_00_00_00_00) ::
  BitVec.ofNat 8 (Nat.div v 0x1_00_00_00_00_00) ::
  BitVec.ofNat 8 (Nat.div v 0x1_00_00_00_00_00_00) ::
  BitVec.ofNat 8 (Nat.div v 0x1_00_00_00_00_00_00_00) :: tail

/-- Split a `2 * n`-byte little-endian `Nat` (`base = 256 ^ n`) into low and high `n`-byte halves
    unpacked onto `tail`. -/
def unpackPair (f : Nat → List (BitVec 8) → List (BitVec 8)) (base : Nat)
    (v : Nat) (tail : List (BitVec 8)) : List (BitVec 8) :=
  f (Nat.mod v base) (f (Nat.div v base) tail)

def base8    : Nat := Nat.pow 256 8
def base16   : Nat := Nat.mul base8 base8
def base32   : Nat := Nat.mul base16 base16
def base64   : Nat := Nat.mul base32 base32
def base128  : Nat := Nat.mul base64 base64
def base256  : Nat := Nat.mul base128 base128
def base512  : Nat := Nat.mul base256 base256
def base1024 : Nat := Nat.mul base512 base512
def base2048 : Nat := Nat.mul base1024 base1024

def unpack16   : Nat → List (BitVec 8) → List (BitVec 8) := unpackPair unpack8    base8
def unpack32   : Nat → List (BitVec 8) → List (BitVec 8) := unpackPair unpack16   base16
def unpack64   : Nat → List (BitVec 8) → List (BitVec 8) := unpackPair unpack32   base32
def unpack128  : Nat → List (BitVec 8) → List (BitVec 8) := unpackPair unpack64   base64
def unpack256  : Nat → List (BitVec 8) → List (BitVec 8) := unpackPair unpack128  base128
def unpack512  : Nat → List (BitVec 8) → List (BitVec 8) := unpackPair unpack256  base256
def unpack1024 : Nat → List (BitVec 8) → List (BitVec 8) := unpackPair unpack512  base512
def unpack2048 : Nat → List (BitVec 8) → List (BitVec 8) := unpackPair unpack1024 base1024
def unpack4096 : Nat → List (BitVec 8) → List (BitVec 8) := unpackPair unpack2048 base2048

/-- Compose two byte-list builders (`a (b tail)`), keeping balanced-tree elaboration depth
    `O(log N)` without materializing intermediate lists. -/
def concat (a b : List (BitVec 8) → List (BitVec 8))
    (tail : List (BitVec 8)) : List (BitVec 8) :=
  a (b tail)

end FileBytes

meta section

open Lean Elab Term

namespace FileBytes

/-- Encode `bs[lo .. lo + len)` as a little-endian `Nat` using divide-and-conquer shifts
    (`O(len log len)`). -/
def encodeNatLE (bs : ByteArray) (lo len : Nat) : Nat :=
  if _ : len ≤ 8 then Id.run do
    let mut acc : Nat := 0
    for i in [0:len] do
      acc := (acc <<< 8) ||| (bs.get! (lo + len - 1 - i)).toNat
    return acc
  else
    let half := len / 2
    encodeNatLE bs lo half ||| (encodeNatLE bs (lo + half) (len - half) <<< (half * 8))
termination_by len

/-- Decoder constant for a power-of-two byte chunk size `8, 16, ..., 4096`. -/
def unpackFnName : Nat → Name
  | 4096 => ``unpack4096
  | 2048 => ``unpack2048
  | 1024 => ``unpack1024
  | 512  => ``unpack512
  | 256  => ``unpack256
  | 128  => ``unpack128
  | 64   => ``unpack64
  | 32   => ``unpack32
  | 16   => ``unpack16
  | _    => ``unpack8

/-- Encode `bs[lo .. lo + len)` (non-empty, `< 4096`, divisible by 8) as a chain of descending
    power-of-two chunks (`2048..8`). -/
def mkAlignedTail (bs : ByteArray) (lo len : Nat) : Expr := Id.run do
  let mut pos := lo
  let mut rem := len
  let mut acc? : Option Expr := none
  for step in [2048, 1024, 512, 256, 128, 64, 32, 16, 8] do
    if step ≤ rem then
      let leaf := mkApp (mkConst (unpackFnName step)) (mkNatLit (encodeNatLE bs pos step))
      acc? := some (match acc? with | none => leaf | some acc => mkApp2 (mkConst ``concat) acc leaf)
      pos := pos + step
      rem := rem - step
  return acc?.get!

/-- Encode `nChunks` 4 KiB chunks starting at `lo` plus `tailLen` (`< 4096`, divisible by 8)
    trailing bytes as a balanced binary tree. -/
def mkBalanced (bs : ByteArray) (lo nChunks tailLen : Nat) : Expr :=
  if _ : nChunks ≤ 1 then
    if nChunks == 0 then
      mkAlignedTail bs lo tailLen
    else
      let leaf := mkApp (mkConst ``unpack4096) (mkNatLit (encodeNatLE bs lo 4096))
      if tailLen == 0 then
        leaf
      else
        mkApp2 (mkConst ``concat) leaf (mkAlignedTail bs (lo + 4096) tailLen)
  else
    let left := nChunks / 2
    mkApp2 (mkConst ``concat)
      (mkBalanced bs lo left 0)
      (mkBalanced bs (lo + left * 4096) (nChunks - left) tailLen)
termination_by nChunks

/-- Build a compact `List (BitVec 8)` `Expr` for `bs` using balanced 4 KiB little-endian `Nat`
    chunks and at most 7 trailing literal `List.cons` bytes. -/
def toCompactListExpr (bs : ByteArray) : Expr :=
  let mainEnd := bs.size - (bs.size % 8)
  let tail := IncludeBytes.toListExpr (bs.extract mainEnd bs.size)
  if mainEnd == 0 then
    tail
  else
    mkApp (mkBalanced bs 0 (mainEnd / 4096) (mainEnd % 4096)) tail

/-- FIPS 180-4 SHA-256 round constants. -/
def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

@[inline] def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

@[inline] def readBE32 (bs : ByteArray) (off : Nat) : UInt32 :=
  ((bs.get! off).toUInt32 <<< 24) |||
  ((bs.get! (off + 1)).toUInt32 <<< 16) |||
  ((bs.get! (off + 2)).toUInt32 <<< 8) |||
  (bs.get! (off + 3)).toUInt32

def hexDigit (n : UInt32) : Char :=
  let v := (n &&& 0xf).toNat
  if v < 10 then Char.ofNat ('0'.toNat + v) else Char.ofNat ('a'.toNat + (v - 10))

def wordToHex8 (w : UInt32) : String :=
  String.ofList [
    hexDigit (w >>> 28), hexDigit (w >>> 24), hexDigit (w >>> 20), hexDigit (w >>> 16),
    hexDigit (w >>> 12), hexDigit (w >>> 8),  hexDigit (w >>> 4),  hexDigit w
  ]

/-- Pure-Lean FIPS 180-4 SHA-256 digest of `bs` as a 64-character lowercase hex string. -/
def sha256Hex (bs : ByteArray) : String := Id.run do
  let bitLen : UInt64 := bs.size.toUInt64 * 8
  let rem := (bs.size + 9) % 64
  let padZeros := if rem == 0 then 0 else 64 - rem
  let mut padded := ByteArray.emptyWithCapacity (bs.size + 1 + padZeros + 8)
  padded := padded ++ bs
  padded := padded.push 0x80
  for _ in [0:padZeros] do
    padded := padded.push 0
  for shift in #[56, 48, 40, 32, 24, 16, 8, 0] do
    padded := padded.push ((bitLen >>> shift.toUInt64).toUInt8)

  let mut h0 : UInt32 := 0x6a09e667
  let mut h1 : UInt32 := 0xbb67ae85
  let mut h2 : UInt32 := 0x3c6ef372
  let mut h3 : UInt32 := 0xa54ff53a
  let mut h4 : UInt32 := 0x510e527f
  let mut h5 : UInt32 := 0x9b05688c
  let mut h6 : UInt32 := 0x1f83d9ab
  let mut h7 : UInt32 := 0x5be0cd19

  let numBlocks := padded.size / 64
  let mut w : Array UInt32 := Array.replicate 64 0
  for blk in [0:numBlocks] do
    let base := blk * 64
    for i in [0:16] do
      w := w.set! i (readBE32 padded (base + i * 4))
    for i in [16:64] do
      let w15 := w[i - 15]!
      let w2 := w[i - 2]!
      let s0 := rotr32 w15 7 ^^^ rotr32 w15 18 ^^^ (w15 >>> 3)
      let s1 := rotr32 w2 17 ^^^ rotr32 w2 19 ^^^ (w2 >>> 10)
      w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)

    let mut a := h0
    let mut b := h1
    let mut c := h2
    let mut d := h3
    let mut e := h4
    let mut f := h5
    let mut g := h6
    let mut h := h7

    for i in [0:64] do
      let s1 := rotr32 e 6 ^^^ rotr32 e 11 ^^^ rotr32 e 25
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let temp1 := h + s1 + ch + sha256K[i]! + w[i]!
      let s0 := rotr32 a 2 ^^^ rotr32 a 13 ^^^ rotr32 a 22
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let temp2 := s0 + maj
      h := g
      g := f
      f := e
      e := d + temp1
      d := c
      c := b
      b := a
      a := temp1 + temp2

    h0 := h0 + a
    h1 := h1 + b
    h2 := h2 + c
    h3 := h3 + d
    h4 := h4 + e
    h5 := h5 + f
    h6 := h6 + g
    h7 := h7 + h

  return wordToHex8 h0 ++ wordToHex8 h1 ++ wordToHex8 h2 ++ wordToHex8 h3 ++
         wordToHex8 h4 ++ wordToHex8 h5 ++ wordToHex8 h6 ++ wordToHex8 h7

end FileBytes

/-- Elaborate a binary file at `filePath` (relative to the current Lean file) into a compact
    `List (BitVec 8)` term after verifying its lowercase hex SHA-256 digest `expectedSha256`
    in pure Lean (hermetic under Blaze/Forge without shelling out to `sha256sum`). -/
def elabFileBytes (filePath expectedSha256 : String) : TermElabM Expr := do
  let p : System.FilePath := filePath
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let resolved := if p.isAbsolute then p else dir / p
  let bs ← IO.FS.readBinFile resolved
  let actual := FileBytes.sha256Hex bs
  if actual != expectedSha256.toLower then
    throwError "file_bytes%: {resolved}: sha256 mismatch (expected {expectedSha256}, got {actual})"
  return FileBytes.toCompactListExpr bs

/-- `file_bytes% "path/to/file" sha256 "<64-char-hex>"`: splice the raw bytes of a file (verified
    against its SHA-256 digest) into a `List (BitVec 8)` term at elaboration time. -/
syntax (name := fileBytesLit) "file_bytes% " str ident str : term

@[term_elab fileBytesLit]
def elabFileBytesTerm : TermElab := fun stx _ => do
  match stx with
  | `(file_bytes% $p:str $kw:ident $h:str) =>
    if kw.getId != `sha256 then
      throwErrorAt kw "file_bytes%: expected 'sha256'"
    elabFileBytes p.getString h.getString
  | _ => throwUnsupportedSyntax

end

end AsmCore.Process
end
