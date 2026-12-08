/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalPqxdh.Model.Types

/-!
# PQXDH Reference Cryptographic Constructions

**Trusted: definitions used by the statement.** Part 2 of `SignalPqxdh/Model.lean`: `montLiftEd`, `xeddsaVerifyRef`, `isCanonicalRef`, `clampScalar25519`, and reference SHA-256/512, HMAC, HKDF, chain KDF, and AES-256-CBC-HMAC constructions.
-/

@[expose] public section

set_option autoImplicit false

namespace SignalPqxdh

/-- Birational lift from a 32-byte little-endian Montgomery `u`-coordinate (RFC 7748 §5 bit-255
    masked, reduced mod `p = 2^255 - 19`) and low sign bit `sign &&& 1` to the affine twisted
    Edwards curve (`y = (u - 1) / (u + 1) mod p`, rejecting `u = p - 1` where `u + 1 ≡ 0` and `u`
    on the quadratic twist (`u³ + 486662 u² + u` non-square, detected by `recoverXEven`)). Reducing
    `u ≥ p` mod `p` follows `libsignal` / `curve25519-dalek` (`MontgomeryPoint::to_edwards`), not
    Perrin's XEdDSA §2.5 (`PublicKey::is_canonical` checks `scalarIsInRange` separately). -/
def montLiftEd (uBytes : List (BitVec 8)) (sign : BitVec 8) :
    Option VerifiedLibraries.Common.EdPoint :=
  let u := (VerifiedLibraries.Common.leBytesToNat (uBytes.take 32) % (2 ^ 255)) %
    VerifiedLibraries.Common.p25519
  if u == VerifiedLibraries.Common.p25519 - 1 then none
  else
    let y := VerifiedLibraries.Common.fpMul (VerifiedLibraries.Common.fpSub u 1)
      (VerifiedLibraries.Common.fpInv (VerifiedLibraries.Common.fpAdd u 1))
    (VerifiedLibraries.Common.recoverXEven y).map fun xEven =>
      ⟨if (sign &&& 1#8) == 1#8 then VerifiedLibraries.Common.fpNeg xEven else xEven, y⟩

/-- Functional reference specification of Signal's XEdDSA signature verification
    (`curve25519::verify_signature_for_multipart_message`,
    `rust/core/src/curve/curve25519.rs:119-160`). The range check is on
    `sig[63] &&& 0x60` because the sign bit (bit 7) is extracted and cleared before
    `(s[31] & 0xE0) == 0` is tested. -/
def xeddsaVerifyRef (P : Primitives) (pk m sig : Bytes) : Bool :=
  if pk.length == 32 && sig.length == 64 && ((sig.getD 63 0 &&& 0x60) == 0) then
    let signBit : UInt8 := (sig.getD 63 0 &&& 0x80) >>> 7
    match P.montToEd pk signBit with
    | none => false
    | some edPk =>
      let capA := P.compress edPk
      let minusCapA := P.edNeg edPk
      let capR := sig.take 32
      let sRaw := sig.drop 32
      let sClamped := sRaw.take 31 ++ [sRaw.getD 31 0 &&& 0x7F]
      let h := P.scalarFromWide (P.sha512 (capR ++ capA ++ m))
      let sScalar := P.scalarFromBytesModOrder sClamped
      let capRCheck := P.compress (P.doubleScalarMulBasepoint h minusCapA sScalar)
      capRCheck == capR
  else
    false

/-- Constant-time little-endian range check `scalar_is_in_range` from
    `rust/core/src/curve.rs:176-186`:
    returns `true` iff bit 7 of byte 31 is `0` (`(pk.getD 31 0 &&& 0x80) == 0`) and the
    little-endian 255-bit integer `pk` is strictly less than `2^255 - 19`, i.e., not
    `pk[0] >= 0xED ∧ pk[1..31] == [0xFF; 30] ∧ (pk[31] & 0x7F) == 0x7F`. -/
def scalarIsInRange (pk : Bytes) : Bool :=
  ((pk.getD 31 0 &&& 0x80) == 0) &&
    !(pk.getD 0 0 >= 0xED &&
      (pk.drop 1).take 30 == List.replicate 30 0xFF &&
      (pk.getD 31 0 &&& 0x7F) == 0x7F)

/-- Functional reference specification of `<libsignal_core::curve::PublicKey>::is_canonical`
    (`rust/core/src/curve.rs:156-191`). -/
def isCanonicalRef (P : Primitives) (pk : Bytes) : Bool :=
  if pk.length == 32 && ((pk.getD 31 0 &&& 0x80) == 0) && scalarIsInRange pk then
    match P.montToEd pk 0 with
    | some edPt => P.isTorsionFree edPt
    | none => false
  else
    false

/-- Pad or truncate a `Bytes` list to `n` bytes (reference helper). -/
def fitBytesRef (n : Nat) (bs : Bytes) : Bytes :=
  bs.take n ++ List.replicate (n - bs.length) 0

@[simp]
theorem fitBytesRef_length (n : Nat) (bs : Bytes) : (fitBytesRef n bs).length = n := by
  simp [fitBytesRef]
  omega

/-- RFC 7748 32-byte scalar clamping (`x25519_dalek::StaticSecret::from` / `clamp_integer`):
    clears the low 3 bits of byte 0 (`&&& 0xF8`),
    clears bit 7 and sets bit 6 of byte 31 (`(b &&& 0x7F) ||| 0x40`), and preserves bytes 1..30. -/
def clampScalar25519 (sk : Bytes) : Bytes :=
  let s := fitBytesRef 32 sk
  (s.take 1).map (fun b => b &&& 0xF8) ++
    (s.drop 1).take 30 ++
    ((s.drop 31).take 1).map (fun b => (b &&& 0x7F) ||| 0x40)

/-- FIPS 180-4 §5.3.3 SHA-256 initial 32-byte chaining state (`H^(0)`). -/
def sha256InitState : Bytes :=
  [ 0x6a, 0x09, 0xe6, 0x67, 0xbb, 0x67, 0xae, 0x85,
    0x3c, 0x6e, 0xf3, 0x72, 0xa5, 0x4f, 0xf5, 0x3a,
    0x51, 0x0e, 0x52, 0x7f, 0x9b, 0x05, 0x68, 0x8c,
    0x1f, 0x83, 0xd9, 0xab, 0x5b, 0xe0, 0xcd, 0x19 ]

/-- FIPS 180-4 §5.3.5 SHA-512 initial 64-byte chaining state (`H^(0)`). -/
def sha512InitState : Bytes :=
  [ 0x6a, 0x09, 0xe6, 0x67, 0xf3, 0xbc, 0xc9, 0x08,
    0xbb, 0x67, 0xae, 0x85, 0x84, 0xca, 0xa7, 0x3b,
    0x3c, 0x6e, 0xf3, 0x72, 0xfe, 0x94, 0xf8, 0x2b,
    0xa5, 0x4f, 0xf5, 0x3a, 0x5f, 0x1d, 0x36, 0xf1,
    0x51, 0x0e, 0x52, 0x7f, 0xad, 0xe6, 0x82, 0xd1,
    0x9b, 0x05, 0x68, 0x8c, 0x2b, 0x3e, 0x6c, 0x1f,
    0x1f, 0x83, 0xd9, 0xab, 0xfb, 0x41, 0xbd, 0x6b,
    0x5b, 0xe0, 0xcd, 0x19, 0x13, 0x7e, 0x21, 0x79 ]

/-- Big-endian 64-bit bit-length encoding (`8 * byteLen`). -/
def encodeBitLen64BE (byteLen : Nat) : Bytes :=
  let bitLen : UInt64 := byteLen.toUInt64 * 8
  [ ((bitLen >>> 56) &&& 0xFF).toUInt8,
    ((bitLen >>> 48) &&& 0xFF).toUInt8,
    ((bitLen >>> 40) &&& 0xFF).toUInt8,
    ((bitLen >>> 32) &&& 0xFF).toUInt8,
    ((bitLen >>> 24) &&& 0xFF).toUInt8,
    ((bitLen >>> 16) &&& 0xFF).toUInt8,
    ((bitLen >>>  8) &&& 0xFF).toUInt8,
    ( bitLen         &&& 0xFF).toUInt8 ]

/-- Big-endian 128-bit bit-length encoding (`8 * byteLen`) for SHA-512. -/
def encodeBitLen128BE (byteLen : Nat) : Bytes :=
  List.replicate 8 0 ++ encodeBitLen64BE byteLen

/-- FIPS 180-4 §5.1.1 SHA-256 message padding to a multiple of 64 bytes. -/
def sha256Pad (msg : Bytes) : Bytes :=
  let rem := (msg.length + 9) % 64
  let zeroPadLen := if rem == 0 then 0 else 64 - rem
  msg ++ [0x80] ++ List.replicate zeroPadLen 0 ++ encodeBitLen64BE msg.length

/-- FIPS 180-4 §5.1.2 SHA-512 message padding to a multiple of 128 bytes. -/
def sha512Pad (msg : Bytes) : Bytes :=
  let rem := (msg.length + 17) % 128
  let zeroPadLen := if rem == 0 then 0 else 128 - rem
  msg ++ [0x80] ++ List.replicate zeroPadLen 0 ++ encodeBitLen128BE msg.length

/-- Splits `bs` into fixed-size chunks of `blockSize` bytes. -/
def chunkBlocks (blockSize : Nat) (bs : Bytes) : List Bytes :=
  let numBlocks := bs.length / blockSize
  (List.range numBlocks).map (fun i => (bs.drop (i * blockSize)).take blockSize)

/-- Single 64-byte block SHA-256 compression step (normalizing state to 32 bytes). -/
def sha256Step (P : Primitives) (state32 block64 : Bytes) : Bytes :=
  fitBytesRef 32 (P.sha256Compress (fitBytesRef 32 state32) block64)

/-- Single 128-byte block SHA-512 compression step (normalizing state to 64 bytes). -/
def sha512Step (P : Primitives) (state64 block128 : Bytes) : Bytes :=
  fitBytesRef 64 (P.sha512Compress (fitBytesRef 64 state64) block128)

/-- Merkle-Damgård SHA-256 reference construction over `P.sha256Compress` (`sha2::Sha256`). -/
def sha256Ref (P : Primitives) (msg : Bytes) : Bytes :=
  let blocks := chunkBlocks 64 (sha256Pad msg)
  fitBytesRef 32 (blocks.foldl (sha256Step P) sha256InitState)

/-- Merkle-Damgård SHA-512 reference construction over `P.sha512Compress` (`sha2::Sha512`). -/
def sha512Ref (P : Primitives) (msg : Bytes) : Bytes :=
  let blocks := chunkBlocks 128 (sha512Pad msg)
  fitBytesRef 64 (blocks.foldl (sha512Step P) sha512InitState)

/-- Bytewise XOR of two byte lists (`List.zipWith (· ^^^ ·)`). -/
def xorBytes (a b : Bytes) : Bytes :=
  List.zipWith (· ^^^ ·) a b

/-- RFC 2104 HMAC-SHA256 reference construction built from `sha256Ref P`. -/
def hmacSha256Ref (P : Primitives) (key msg : Bytes) : Bytes :=
  let key' := if key.length > 64 then sha256Ref P key else key
  let kPad := fitBytesRef 64 key'
  let ipad := xorBytes kPad (List.replicate 64 0x36)
  let opad := xorBytes kPad (List.replicate 64 0x5c)
  sha256Ref P (opad ++ sha256Ref P (ipad ++ msg))

/-- RFC 5869 `HKDF-Extract(salt?, ikm)` using `hmacSha256Ref P` (`hkdf::Hkdf::<Sha256>::new`). -/
def hkdfExtractRef (P : Primitives) (salt? : Option Bytes) (ikm : Bytes) : Bytes :=
  let salt := match salt? with
    | some s => s
    | none   => List.replicate 32 0
  hmacSha256Ref P salt ikm

/-- RFC 5869 `HKDF-Expand(prk, info, 96)` into three 32-byte blocks (`T(1), T(2), T(3)`). -/
def hkdfExpand96Ref (P : Primitives) (prk info : Bytes) : DRKey :=
  let t1 := hmacSha256Ref P prk (info ++ [0x01])
  let t2 := hmacSha256Ref P prk (t1 ++ info ++ [0x02])
  let t3 := hmacSha256Ref P prk (t2 ++ info ++ [0x03])
  { rootKey := t1, chainKey := t2, pqrKey := t3 }

/-- Reference PQXDH handshake KDF (`pqxdh.rs:70-92`):
    `HKDF-SHA256(salt = None, ikm = secrets).expand(INFO_PQXDH, 96)`. -/
def hkdfDerive96Ref (P : Primitives) (secrets : Bytes) : DRKey :=
  hkdfExpand96Ref P (hkdfExtractRef P none secrets) INFO_PQXDH

/-- Reference Epoch-1 Root KDF (`RootKey::create_chain`, `ratchet/keys.rs:199-218`):
    `HKDF-SHA256(salt = Some rk0, ikm = dhRatchet).expand(INFO_RATCHET, 64)`. -/
def rootCreateChainRef (P : Primitives) (rk dhRatchet : Bytes) : (Bytes × Bytes) :=
  let prk := hkdfExtractRef P (some rk) dhRatchet
  let t1  := hmacSha256Ref P prk (INFO_RATCHET ++ [0x01])
  let t2  := hmacSha256Ref P prk (t1 ++ INFO_RATCHET ++ [0x02])
  (t1, t2)

/-- Reference Epoch-1 Chain KDF seed (`ChainKey::message_keys`, `ratchet/keys.rs:172-182`):
    `HMAC-SHA256(key = ck, [0x01])`. -/
def chainKdfSeedRef (P : Primitives) (ck : Bytes) : Bytes :=
  hmacSha256Ref P ck [0x01]

/-- Reference Epoch-1 Chain KDF step (`ChainKey::next_chain_key`, `ratchet/keys.rs:165-170`):
    `HMAC-SHA256(key = ck, [0x02])`. -/
def chainKdfNextRef (P : Primitives) (ck : Bytes) : Bytes :=
  hmacSha256Ref P ck [0x02]

/-- Reference `MessageKeys::derive_keys` (`ratchet/keys.rs:100-118`):
    `HKDF-SHA256(salt = spqrSalt?, ikm = mkSeed).expand(INFO_MSG_KEYS, 80)` split `32 / 32 / 16`. -/
def deriveMsgKeysRef (P : Primitives) (mkSeed : Bytes) (spqrSalt? : Option Bytes) : MessageKeys :=
  let prk := hkdfExtractRef P spqrSalt? mkSeed
  let t1  := hmacSha256Ref P prk (INFO_MSG_KEYS ++ [0x01])
  let t2  := hmacSha256Ref P prk (t1 ++ INFO_MSG_KEYS ++ [0x02])
  let t3  := hmacSha256Ref P prk (t2 ++ INFO_MSG_KEYS ++ [0x03])
  { cipherKey := t1, macKey := t2, iv := t3.take 16 }

/-- PKCS#7 padding to a 16-byte block boundary (`block_padding::Pkcs7`, `crypto.rs:14-35`). -/
def pkcs7Pad16 (pt : Bytes) : Bytes :=
  let padM1 := 15 - (pt.length % 16)
  let padLen := padM1 + 1
  pt ++ List.replicate padLen padLen.toUInt8

/-- PKCS#7 unpadding on 16-byte blocks (`block_padding::Pkcs7`, `crypto.rs:37-61`). -/
def pkcs7Unpad16 (padded : Bytes) : Option Bytes :=
  match padded.reverse with
  | [] => none
  | padByte :: revRest =>
    let padLen := padByte.toNat
    if padLen >= 1 && padLen <= 16 && padded.length % 16 == 0 &&
       revRest.take (padLen - 1) == List.replicate (padLen - 1) padByte then
      some (revRest.drop (padLen - 1)).reverse
    else
      none

/-- Splits a byte list into 16-byte blocks. -/
def toBlocks16 (bs : Bytes) : List Bytes :=
  if bs.length >= 16 then
    bs.take 16 :: toBlocks16 (bs.drop 16)
  else
    []
termination_by bs.length
decreasing_by
  simp_wf
  omega

/-- Concatenates 16-byte blocks back into a flat byte list. -/
def fromBlocks16 (blks : List Bytes) : Bytes :=
  blks.foldr (· ++ ·) []

/-- Encrypts 16-byte blocks in AES-256-CBC mode using an AES block encryptor. -/
def cbcEncBlocksWith (aesEnc : Bytes → Bytes → Bytes) (key iv : Bytes) : List Bytes → List Bytes
  | [] => []
  | blk :: rest =>
    let ctBlk := fitBytesRef 16 (aesEnc (fitBytesRef 32 key) (xorBytes (fitBytesRef 16 blk) (fitBytesRef 16 iv)))
    ctBlk :: cbcEncBlocksWith aesEnc key ctBlk rest

/-- Decrypts 16-byte blocks in AES-256-CBC mode using an AES block decryptor. -/
def cbcDecBlocksWith (aesDec : Bytes → Bytes → Bytes) (key iv : Bytes) : List Bytes → List Bytes
  | [] => []
  | ctBlk :: rest =>
    let ptBlk := xorBytes (fitBytesRef 16 (aesDec (fitBytesRef 32 key) (fitBytesRef 16 ctBlk))) (fitBytesRef 16 iv)
    ptBlk :: cbcDecBlocksWith aesDec key (fitBytesRef 16 ctBlk) rest

/-- Encrypts 16-byte blocks in AES-256-CBC mode using `P.aesEncBlock`. -/
abbrev cbcEncBlocks (P : Primitives) (key iv : Bytes) (blks : List Bytes) : List Bytes :=
  cbcEncBlocksWith P.aesEncBlock key iv blks

/-- Decrypts 16-byte blocks in AES-256-CBC mode using `P.aesDecBlock`. -/
abbrev cbcDecBlocks (P : Primitives) (key iv : Bytes) (blks : List Bytes) : List Bytes :=
  cbcDecBlocksWith P.aesDecBlock key iv blks

/-- Reference AES-256-CBC encryption with PKCS#7 padding (`libsignal_protocol::crypto::aes_256_cbc_encrypt`,
    `crypto.rs:14-35`, backed by `P.aesEncBlock`). -/
def aes256CbcEncRef (P : Primitives) (key iv pt : Bytes) : Bytes :=
  fromBlocks16 (cbcEncBlocks P key iv (toBlocks16 (pkcs7Pad16 pt)))

/-- Reference AES-256-CBC decryption with PKCS#7 unpadding (`libsignal_protocol::crypto::aes_256_cbc_decrypt`,
    `crypto.rs:37-61`, backed by `P.aesDecBlock`). -/
def aes256CbcDecRef (P : Primitives) (key iv ct : Bytes) : Option Bytes :=
  if ct.length >= 16 && ct.length % 16 == 0 then
    pkcs7Unpad16 (fromBlocks16 (cbcDecBlocks P key iv (toBlocks16 ct)))
  else
    none

/-- Length of the part of `firstMsgAD` before `pq_ratchet` when the three EC keys have 32 bytes:
    `ser(ikA)` and `ser(ikB)` (33 each), `0x44` (1), `ratchet_key` (`0x0a 0x21` and 33 bytes),
    `counter` and `previous_counter` (`0x10 0x00 0x18 0x00`). `Model.acceptKeys` and `Model.accept`
    reject received EC keys of any other length. -/
def firstMsgHdrLen : Nat := 106

/-- HMAC input of the first-message AEAD: the prost-serialized `SignalMessage` that `compute_mac`
    authenticates (DEV-PQ31). The ciphertext, as the length-delimited field `ciphertext = 4`
    (`0x22 ‖ varint |ct| ‖ ct`), is placed after the first `firstMsgHdrLen` bytes of `ad`
    (`ser(ikA) ‖ ser(ikB) ‖ 0x44 ‖` fields 1-3) and before the rest of `ad` (field 5 if present). -/
def aeadMacInput (ad ct : Bytes) : Bytes :=
  ad.take firstMsgHdrLen ++ pbBytesField 4 ct ++ ad.drop firstMsgHdrLen

/-- Reference first-message AEAD encryption (`session_cipher.rs:125-175`, `protocol.rs:78-125`):
    AES-256-CBC-PKCS#7 ciphertext followed by the 8-byte truncated
    `HMAC-SHA256(macKey, aeadMacInput ad ct)` tag. -/
def aes256CbcHmacEncRef (P : Primitives) (mk : MessageKeys) (ad pt : Bytes) : Bytes :=
  let ct  := aes256CbcEncRef P mk.cipherKey mk.iv pt
  let mac := (hmacSha256Ref P mk.macKey (aeadMacInput ad ct)).take 8
  ct ++ mac

/-- Reference first-message AEAD decryption (`session_cipher.rs:290-360`, `protocol.rs:236-250`):
    verifies the 8-byte trailing `HMAC-SHA256(macKey, aeadMacInput ad ct)` tag and runs
    `aes256CbcDecRef`. -/
def aes256CbcHmacDecRef (P : Primitives) (mk : MessageKeys) (ad ctAndTag : Bytes) : Option Bytes :=
  if ctAndTag.length >= 24 then
    let ctLen := ctAndTag.length - 8
    let ct    := ctAndTag.take ctLen
    let tag   := ctAndTag.drop ctLen
    let expectedTag := (hmacSha256Ref P mk.macKey (aeadMacInput ad ct)).take 8
    if tag == expectedTag then
      aes256CbcDecRef P mk.cipherKey mk.iv ct
    else
      none
  else
    none

end SignalPqxdh
