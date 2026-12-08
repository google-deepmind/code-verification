/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.Curve25519

/-!
# PQXDH Protocol Types, Constants, `Primitives`, and Handshake Model

**Trusted: definitions used by the statement.** Part 1 of `SignalPqxdh/Model.lean`: `Bytes`, `DRKey`, `MessageKeys`, protocol constants, `Primitives`, handshake input/output records, and `Model.{initiateKeys,acceptKeys,initiate,accept}`.
-/

@[expose] public section

set_option autoImplicit false

namespace SignalPqxdh

/-- Byte string representation used across `SignalPqxdh`. -/
abbrev Bytes := List UInt8

/-- 96-byte PQXDH handshake output (`HandshakeKeys`, `pqxdh.rs:51-68`). -/
structure DRKey where
  rootKey  : Bytes -- 32 bytes (okm[0..32])
  chainKey : Bytes -- 32 bytes (okm[32..64])
  pqrKey   : Bytes -- 32 bytes (okm[64..96])
  deriving DecidableEq, Repr, Inhabited

/-- 80-byte per-message keys (`MessageKeys`, `ratchet/keys.rs:91-97`). -/
structure MessageKeys where
  cipherKey : Bytes -- 32 bytes (okm[0..32], AES-256-CBC key)
  macKey    : Bytes -- 32 bytes (okm[32..64], HMAC-SHA256 key)
  iv        : Bytes -- 16 bytes (okm[64..80], AES-256-CBC IV)
  deriving DecidableEq, Repr, Inhabited

/-- Key-type tag byte `0x05` of serialized Curve25519 (DJB) public keys in `libsignal-core`. -/
def TAG_EC_DJB     : UInt8 := 0x05
/-- Key-type tag byte `0x08` of serialized Kyber1024 public keys in `libsignal-protocol`. -/
def TAG_KYBER_1024 : UInt8 := 0x08

/-- 32-byte `0xFF` domain separator prefix for X25519 in X3DH/PQXDH (`pqxdh.rs:200, 337`). -/
def F_X25519 : Bytes := List.replicate 32 0xFF

/-- 46-byte ASCII HKDF info string (`pqxdh.rs:28-30, 74, 82`). -/
def INFO_PQXDH : Bytes :=
  "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024".toUTF8.toList

/-- 14-byte ASCII HKDF info string (`ratchet/keys.rs:207`). -/
def INFO_RATCHET : Bytes :=
  "WhisperRatchet".toUTF8.toList

/-- 18-byte ASCII HKDF info string (`ratchet/keys.rs:108`). -/
def INFO_MSG_KEYS : Bytes :=
  "WhisperMessageKeys".toUTF8.toList

/-- Serializes a 32-byte X25519 public key into 33 bytes: `0x05 ‖ pk`. -/
def encodeEC (pk : Bytes) : Bytes := TAG_EC_DJB :: pk

/-- Byte length of a Kyber1024 public key (`rust/protocol/src/kem.rs`). -/
def kyberPkLen : Nat := 1568

/-- Byte length of a Kyber1024 ciphertext (`rust/protocol/src/kem.rs`). -/
def kyberCtLen : Nat := 1568

/-- Serializes a `kyberPkLen`-byte Kyber1024 public key into 1569 bytes: `0x08 ‖ pk`. -/
def encodeKEM (pk : Bytes) : Bytes := TAG_KYBER_1024 :: pk

/-- The abstract cryptographic primitives that parameterize the `Model.*` protocol functions: one
    field per operation used by the handshake and the 5-step first-message key schedule, plus the
    block functions and curve arithmetic used by the reference constructions below. -/
structure Primitives where
  /-- RFC 7748 X25519 scalar multiplication `x25519(sk, pk)` (32B → 32B → 32B). -/
  x25519          : Bytes → Bytes → Bytes
  /-- RFC 7748 X25519 basepoint multiplication `x25519Base(sk)` (32B → 32B). -/
  x25519Base      : Bytes → Bytes
  /-- Canonical Curve25519 ephemeral public-key check (`PublicKey::is_canonical`, `pqxdh.rs:328`). -/
  isCanonical     : Bytes → Bool
  /-- XEdDSA public-key derivation `sigPkGen(sk32)` (equals `x25519Base` in real single-key setup). -/
  sigPkGen        : Bytes → Bytes
  /-- XEdDSA deterministic/randomized signing `sigSign(sk32, msg, rand64) = sig64`. -/
  sigSign         : Bytes → Bytes → Bytes → Bytes
  /-- XEdDSA signature verification `sigVerify(ikPk32, msg, sig64)`. -/
  sigVerify       : Bytes → Bytes → Bytes → Bool
  /-- SHA-512 hash / compression primitive (`sha2::sha512::compress512`, 64-byte digest). -/
  sha512          : Bytes → Bytes
  /-- Curve25519 scalar multiplication mod ℓ (`<Scalar as Mul>::mul`: 32B × 32B → 32B). -/
  scalarMul       : Bytes → Bytes → Bytes
  /-- Curve25519 scalar addition mod ℓ (`<Scalar as Add>::add`: 32B × 32B → 32B). -/
  scalarAdd       : Bytes → Bytes → Bytes
  /-- Curve25519 scalar reduction mod ℓ (`Scalar::from_bytes_mod_order`: 32B → 32B). -/
  scalarFromBytesModOrder : Bytes → Bytes
  /-- Curve25519 wide scalar reduction mod ℓ (`Scalar::from_bytes_mod_order_wide`: 64B → 32B). -/
  scalarFromWide  : Bytes → Bytes
  /-- Birational map from Montgomery u-coordinate (32B) and sign bit (`0` or `1`) to `EdPoint`
      (`MontgomeryPoint::to_edwards`: `32B → UInt8 → Option EdPoint`). -/
  montToEd        : Bytes → UInt8 → Option VerifiedLibraries.Common.EdPoint
  /-- Edwards point small-subgroup torsion check (`EdwardsPoint::is_torsion_free`: `EdPoint → Bool`). -/
  isTorsionFree   : VerifiedLibraries.Common.EdPoint → Bool
  /-- Edwards point negation (`<EdwardsPoint as Neg>::neg`: `EdPoint → EdPoint`). -/
  edNeg           : VerifiedLibraries.Common.EdPoint → VerifiedLibraries.Common.EdPoint
  /-- Edwards double-scalar basepoint multiplication `[h](-A) + [s]B`
      (`EdwardsPoint::vartime_double_scalar_mul_basepoint`: `32B × EdPoint × 32B → EdPoint`). -/
  doubleScalarMulBasepoint :
    Bytes → VerifiedLibraries.Common.EdPoint → Bytes → VerifiedLibraries.Common.EdPoint
  /-- Edwards point compression to 32-byte `CompressedEdwardsY`
      (`EdwardsPoint::compress`: `EdPoint → 32B`). -/
  compress        : VerifiedLibraries.Common.EdPoint → Bytes
  /-- Kyber1024 key generation from 64-byte seed `kemKeyGen(seed64) = (pk1568, sk3168)`. -/
  kemKeyGen       : Bytes → (Bytes × Bytes)
  /-- Kyber1024 deterministic encapsulation `kemEncaps(pqPk1568, coins32) = some (ss32, ct1568)`. -/
  kemEncaps       : Bytes → Bytes → Option (Bytes × Bytes)
  /-- Kyber1024 decapsulation `kemDecaps(pqSk3168, ct1568) = some ss32`. -/
  kemDecaps       : Bytes → Bytes → Option Bytes
  /-- PQXDH handshake KDF: `HKDF-SHA256(salt = None, ikm = secrets).expand(INFO_PQXDH, 96)`. -/
  hkdfDerive96    : Bytes → DRKey
  /-- Epoch-1 Root KDF (`RootKey::create_chain`, `ratchet/keys.rs:199-218`):
      `HKDF-SHA256(salt = Some rk0, ikm = dhRatchet, info = "WhisperRatchet", 64) = (rk1, ck1_0)`. -/
  rootCreateChain : Bytes → Bytes → (Bytes × Bytes)
  /-- Epoch-1 Chain KDF seed (`ChainKey::message_keys`, `ratchet/keys.rs:172-182`):
      `HMAC-SHA256(key = ck, [0x01])` (32B message-key seed `mk_seed`). -/
  chainKdfSeed    : Bytes → Bytes
  /-- Epoch-1 Chain KDF advance (`ChainKey::next_chain_key`, `ratchet/keys.rs:165-170`):
      `HMAC-SHA256(key = ck, [0x02])` (32B next chain key `ck1_1`). -/
  chainKdfNext    : Bytes → Bytes
  /-- SPQR initiator bootstrap + first-message step (`spqr::initial_state(A2B, pqr0)` + `spqr::send`):
      `spqrInitSend(pqr0, spqrCoins) = some (pqrStateA, spqrSalt?, pqRatchetMsg)`. -/
  spqrInitSend    : Bytes → Bytes → Option (Bytes × Option Bytes × Bytes)
  /-- SPQR recipient bootstrap + first-message step (`spqr::initial_state(B2A, pqr0)` + `spqr::recv`):
      `spqrInitRecv(pqr0, pqRatchetMsg) = some (pqrStateB, spqrSalt?)`. -/
  spqrInitRecv    : Bytes → Bytes → Option (Bytes × Option Bytes)
  /-- Message keys KDF (`MessageKeys::derive_keys`, `ratchet/keys.rs:100-118`):
      `HKDF-SHA256(salt = spqrSalt?, ikm = mkSeed, info = "WhisperMessageKeys", 80)` split 32/32/16. -/
  deriveMsgKeys   : Bytes → Option Bytes → MessageKeys
  /-- First-message AEAD encryption (`AES-256-CBC` + 8-byte truncated `HMAC-SHA256` over `ad`). -/
  aeadEnc         : MessageKeys → Bytes → Bytes → Bytes
  /-- First-message AEAD decryption (`AES-256-CBC` + 8-byte truncated `HMAC-SHA256` over `ad`). -/
  aeadDec         : MessageKeys → Bytes → Bytes → Option Bytes
  /-- Prime-order subgroup cofactor projection `pow8` (`gexp_div_8` in `PQXDH.m4.ocv:268`). -/
  pow8            : Bytes → Bytes
  /-- Decisional Diffie-Hellman predicate on `(X, Y, Z)` in the prime-order subgroup. -/
  isValidDhTriple : Bytes → Bytes → Bytes → Bool
  /-- SHA-256 64-byte compression block function (`sha2::sha256::compress256`: 32B × 64B → 32B). -/
  sha256Compress  : Bytes → Bytes → Bytes
  /-- SHA-512 128-byte compression block function
      (`sha2::sha512::compress512`: 64B × 128B → 64B). -/
  sha512Compress  : Bytes → Bytes → Bytes
  /-- AES-256 16-byte single-block encryption
      (`aes::soft::fixslice64::aes256_encrypt8`: 32B × 16B → 16B). -/
  aesEncBlock     : Bytes → Bytes → Bytes
  /-- AES-256 16-byte single-block decryption
      (`aes::soft::fixslice64::aes256_decrypt8`: 32B × 16B → 16B). -/
  aesDecBlock     : Bytes → Bytes → Bytes

/-- Assembles the 160-byte (no OPK) or 192-byte (with OPK) `secrets` buffer (`pqxdh.rs:202-231`). -/
def buildSecrets (dh1 dh2 dh3 : Bytes) (dh4? : Option Bytes) (ss : Bytes) : Bytes :=
  match dh4? with
  | none     => F_X25519 ++ dh1 ++ dh2 ++ dh3 ++ ss
  | some dh4 => F_X25519 ++ dh1 ++ dh2 ++ dh3 ++ dh4 ++ ss

/-- Protobuf base-128 varint (`prost::encoding::encode_varint`): 7 bits per byte, least significant
    group first, high bit set on every byte but the last. -/
def pbVarint (n : Nat) : Bytes :=
  go n n
where
  /-- Structural on the fuel `f` (so the kernel reduces it); `f = n` is always enough. -/
  go : Nat → Nat → Bytes
    | 0, n => [n.toUInt8]
    | f + 1, n => if n < 128 then [n.toUInt8] else (n % 128 + 128).toUInt8 :: go f (n / 128)

/-- Protobuf `bytes` field `tag` (wire type 2): key byte `8·tag + 2`, length varint, contents. -/
def pbBytesField (tag : Nat) (b : Bytes) : Bytes :=
  (8 * tag + 2).toUInt8 :: (pbVarint b.length ++ b)

/-- First-message associated data authenticated by the 8-byte MAC in `SignalMessage::compute_mac`
    (`protocol.rs:214-235`): `ser(ikA) ‖ ser(ikB)`, then the version byte `0x44` and the prost
    encoding of the inner `SignalMessage` header fields: `ratchet_key = 1` (`encodeEC ephAPk`),
    `counter = 2` and `previous_counter = 3` (both `0` for the first message) and, if non-empty,
    `pq_ratchet = 5`. The first `firstMsgHdrLen` bytes are the fields that precede the ciphertext;
    `aeadMacInput` inserts the ciphertext field (`ciphertext = 4`) there, so the MAC input has
    prost's tag order `1, 2, 3, 4, 5`. `addresses = 6` is omitted (DEV-PQ31). -/
def firstMsgAD (ikA ikB ephAPk pqRatchetMsg : Bytes) : Bytes :=
  encodeEC ikA ++ encodeEC ikB ++ [0x44] ++ pbBytesField 1 (encodeEC ephAPk) ++
    [0x10, 0x00, 0x18, 0x00] ++
    (if pqRatchetMsg.isEmpty then [] else pbBytesField 5 pqRatchetMsg)

/-- Bob's prekey bundle as received on the wire by Alice (`PreKeyBundle`).
    Only the single wire identity public key `ikB` (32B) exists on the wire. -/
structure PreKeyBundleInput where
  ikB      : Bytes                  -- 32B Bob wire identity public key (used for both sigVerify and DH2)
  spkId    : UInt32
  spkB     : Bytes                  -- 32B signed EC prekey public key
  spkSig   : Bytes                  -- 64B XEdDSA signature over `encodeEC spkB`
  opkB?    : Option (UInt32 × Bytes) -- optional (opkId, 32B one-time EC prekey public key)
  pqspkId  : UInt32
  pqspkB   : Bytes                  -- `kyberPkLen`-byte Kyber1024 public key
  pqspkSig : Bytes                  -- 64B XEdDSA signature over `encodeKEM pqspkB`
  deriving DecidableEq, Repr, Inhabited

/-- Handshake-only wire header output by `Model.initiateKeys` (also the header type used by the
    PQXDH games in `Computational/Specifications/Pqxdh/Game.lean`). -/
structure HandshakeHdr where
  ikAPk   : Bytes        -- 32B Alice wire identity public key
  ekAPk   : Bytes        -- 32B Alice ephemeral `base_key`
  spkId   : UInt32
  opkId?  : Option UInt32
  pqspkId : UInt32
  kemCt   : Bytes        -- `kyberCtLen`-byte `kyber_ciphertext`
  deriving DecidableEq, Repr, Inhabited

/-- Full first-message wire packet output by `Model.initiate` (`PreKeySignalMessage`). -/
structure PreKeyMsg where
  hdr          : HandshakeHdr
  ephAPk       : Bytes -- 32B Alice Epoch-1 sending ratchet public key (`SignalMessage.ratchet_key`)
  pqRatchetMsg : Bytes -- SPQR initial token (`SignalMessage.pq_ratchet`)
  aeadCt       : Bytes -- encrypted inner `SignalMessage` body + 8-byte MAC tag
  deriving DecidableEq, Repr, Inhabited

/-- Alice's inputs to handshake-only `Model.initiateKeys` (and full `Model.initiate`).
    Only Alice's single wire identity key `(ikASk, ikAPk)` is present. -/
structure InitiateKeysInput where
  ikASk       : Bytes -- 32B Alice identity secret scalar
  ikAPk       : Bytes -- 32B Alice wire identity public key
  ekASk       : Bytes -- 32B freshly sampled PQXDH ephemeral scalar (`base_key`)
  kemCoins    : Bytes -- 32B freshly sampled Kyber1024 encapsulation randomness
  trustedPeer : Bool  -- result of `is_trusted_identity` store hook
  bundle      : PreKeyBundleInput
  deriving DecidableEq, Repr, Inhabited

/-- Alice's inputs to full first-message `Model.initiate` (`process_prekey_bundle` + first send). -/
structure InitiateInput extends InitiateKeysInput where
  ephASk    : Bytes -- 32B freshly sampled Epoch-1 sending ratchet scalar (`ratchet.rs:77`)
  spqrCoins : Bytes -- 32B freshly sampled SPQR send randomness (`triple_ratchet.rs:97`)
  plaintext : Bytes -- initial message payload
  deriving DecidableEq, Repr, Inhabited

/-- Bob's inputs to handshake-only `Model.acceptKeys` (`<Pqxdh as Handshake>::accept`). -/
structure AcceptKeysInput where
  ikBSk       : Bytes        -- 32B Bob identity secret scalar
  ikBPk       : Bytes        -- 32B Bob wire identity public key
  spkBSk      : Bytes        -- 32B Bob signed EC prekey secret scalar
  spkBPk      : Bytes        -- 32B Bob signed EC prekey public key
  opkBSk?     : Option Bytes -- 32B Bob one-time EC prekey secret scalar (if `hdr.opkId? = some id`)
  pqspkBSk    : Bytes        -- 3168B Bob Kyber1024 secret key
  pqspkBPk    : Bytes        -- `kyberPkLen`-byte Bob Kyber1024 public key
  trustedPeer : Bool         -- result of `is_trusted_identity` store hook
  replayOk    : Bool         -- result of `mark_kyber_pre_key_used(pqspkId, spkId, ekAPk)`
  hdr         : HandshakeHdr
  deriving DecidableEq, Repr, Inhabited

/-- Bob's inputs to full first-message `Model.accept` (`process_prekey` + `message_decrypt_prekey`). -/
structure AcceptInput where
  keysInp : AcceptKeysInput
  msg     : PreKeyMsg
  deriving DecidableEq, Repr, Inhabited

/-- Check that an optional 32-byte X25519 shared secret (`dh4?`) is non-zero when present
    (`PrivateKey::calculate_agreement` in `rust/core/src/curve.rs`). -/
def dhOptNonZero (dh? : Option Bytes) : Bool :=
  match dh? with
  | none => true
  | some dh => dh != List.replicate 32 0

/-- Core PQXDH handshake initiation (`<Pqxdh as Handshake>::initiate` / `pqxdh_initiate`,
    `pqxdh.rs:97-205, 194-237`):
    verifies bundle signatures against the single wire key `bundle.ikB`, encapsulates against
    `pqspkB`, computes the 3 or 4 X25519 legs, and derives the 96-byte `DRKey`. -/
def Model.initiateKeys (P : Primitives) (inp : InitiateKeysInput) :
    Option (DRKey × HandshakeHdr) := do
  guard inp.trustedPeer
  -- 1. Verify XEdDSA signature on `SPK_B.serialize()` (`0x05 ‖ spkB`) under wire key `bundle.ikB`
  guard (P.sigVerify inp.bundle.ikB (encodeEC inp.bundle.spkB) inp.bundle.spkSig)
  -- 2. Verify XEdDSA signature on `PQSPK_B.serialize()` (`0x08 ‖ pqspkB`) under wire key `bundle.ikB`
  guard (P.sigVerify inp.bundle.ikB (encodeKEM inp.bundle.pqspkB) inp.bundle.pqspkSig)
  -- 3. Encapsulate against `PQSPK_B` (`pqxdh.rs:226-231`)
  let (ss, kemCt) ← P.kemEncaps inp.bundle.pqspkB inp.kemCoins
  -- 4. Ephemeral public key and 3 or 4 X25519 DH legs (`pqxdh.rs:198-224`);
  --    each `PrivateKey::calculate_agreement` (`rust/core/src/curve.rs`) rejects all-zero shared secrets.
  let ekAPk := P.x25519Base inp.ekASk
  let dh1   := P.x25519 inp.ikASk inp.bundle.spkB
  guard (dh1 != List.replicate 32 0)
  let dh2   := P.x25519 inp.ekASk inp.bundle.ikB
  guard (dh2 != List.replicate 32 0)
  let dh3   := P.x25519 inp.ekASk inp.bundle.spkB
  guard (dh3 != List.replicate 32 0)
  let dh4?  := inp.bundle.opkB?.map (fun (_, opkPk) => P.x25519 inp.ekASk opkPk)
  guard (dhOptNonZero dh4?)
  -- 5. Derive 96-byte `DRKey = (rootKey, chainKey, pqrKey)` (`pqxdh.rs:233-236`)
  let secrets := buildSecrets dh1 dh2 dh3 dh4? ss
  let drKey   := P.hkdfDerive96 secrets
  let hdr : HandshakeHdr := {
    ikAPk   := inp.ikAPk
    ekAPk   := ekAPk
    spkId   := inp.bundle.spkId
    opkId?  := inp.bundle.opkB?.map Prod.fst
    pqspkId := inp.bundle.pqspkId
    kemCt   := kemCt
  }
  some (drKey, hdr)

/-- Core PQXDH handshake acceptance (`<Pqxdh as Handshake>::accept` / `pqxdh_accept`,
    `pqxdh.rs:208-291, 326-376`, with `mark_kyber_pre_key_used` at `pqxdh.rs:246-254` and
    `storage/inmem.rs:247-265`):
    checks `is_canonical(ekAPk)`, computes 3 or 4 DH legs, decapsulates `kemCt`, and derives `DRKey`. -/
def Model.acceptKeys (P : Primitives) (inp : AcceptKeysInput) : Option DRKey := do
  guard inp.trustedPeer
  guard inp.replayOk
  -- 0. Wire EC public key 32-byte length checks (`curve.rs:95-115`)
  guard (inp.hdr.ikAPk.length == 32)
  guard (inp.hdr.ekAPk.length == 32)
  -- 1. Check `their_ephemeral_key.is_canonical()` first (`pqxdh.rs:328-333`)
  guard (P.isCanonical inp.hdr.ekAPk)
  -- 2. Compute 3 or 4 X25519 DH legs (`pqxdh.rs:339-366`);
  --    each `PrivateKey::calculate_agreement` (`rust/core/src/curve.rs`) rejects all-zero shared secrets.
  let dh1  := P.x25519 inp.spkBSk inp.hdr.ikAPk
  guard (dh1 != List.replicate 32 0)
  let dh2  := P.x25519 inp.ikBSk  inp.hdr.ekAPk
  guard (dh2 != List.replicate 32 0)
  let dh3  := P.x25519 inp.spkBSk inp.hdr.ekAPk
  guard (dh3 != List.replicate 32 0)
  let dh4? ← match inp.hdr.opkId?, inp.opkBSk? with
    | none,   none       => some none
    | some _, some opkSk => some (some (P.x25519 opkSk inp.hdr.ekAPk))
    | _,      _          => none
  guard (dhOptNonZero dh4?)
  -- 3. Check `Ciphertext` wire length (`rust/protocol/src/kem.rs`, which rejects any slice whose
  --    length differs from `kyberCtLen`) and decapsulate under `PQSPK_B.sk` (`pqxdh.rs:368-373`)
  guard (inp.hdr.kemCt.length == kyberCtLen)
  let ss ← P.kemDecaps inp.pqspkBSk inp.hdr.kemCt
  -- 4. Assemble `[0xFFu8; 32]` (`pqxdh.rs:337`) + DH legs + `ss` and derive 96-byte `DRKey` (`pqxdh.rs:374-376`)
  let secrets := buildSecrets dh1 dh2 dh3 dh4? ss
  some (P.hkdfDerive96 secrets)

/-- Faithful first-message initiation (5-step key schedule; `session.rs:200-285`,
    `ratchet.rs:67-112`, `triple_ratchet.rs:86-135`): runs `Model.initiateKeys` to obtain
    `drKey = (rk0, ck0, pqr0)`, then executes
    `rootCreateChain(rk0, DH(ephA, spkB)) → chainKdf → spqrInitSend → deriveMsgKeys → aeadEnc`. -/
def Model.initiate (P : Primitives) (inp : InitiateInput) :
    Option (DRKey × Bytes × Bytes × PreKeyMsg) := do
  let (drKey, hdr) ← Model.initiateKeys P inp.toInitiateKeysInput
  -- 6. Epoch-1 Root KDF: `root_key.create_chain(SPK_B.pk, eph_A¹.sk)` (`ratchet.rs:77-81`, `curve.rs`)
  let ephAPk    := P.x25519Base inp.ephASk
  let dhRatchet := P.x25519 inp.ephASk inp.bundle.spkB
  guard (dhRatchet != List.replicate 32 0)
  let (rk1, ck1_0) := P.rootCreateChain drKey.rootKey dhRatchet
  -- 7. Epoch-1 Chain KDF: `ChainKey::message_keys` & `next_chain_key` (`ratchet/keys.rs:165-182`)
  let mkSeed := P.chainKdfSeed ck1_0
  let ck1_1  := P.chainKdfNext ck1_0
  -- 8. SPQR initial state & first send (`ratchet.rs:83-89`, `triple_ratchet.rs:97`)
  let (_pqrStA, spqrSalt?, pqRatchetMsg) ← P.spqrInitSend drKey.pqrKey inp.spqrCoins
  -- 9. Derive 80B `MessageKeys` with `optional_salt = spqrSalt?` (`ratchet/keys.rs:100-118`)
  let deriveMessageKeys := P.deriveMsgKeys mkSeed spqrSalt?
  -- 10. Encrypt inner `SignalMessage` under `deriveMessageKeys` and `firstMsgAD`
  let ad     := firstMsgAD inp.ikAPk inp.bundle.ikB ephAPk pqRatchetMsg
  let aeadCt := P.aeadEnc deriveMessageKeys ad inp.plaintext
  let msg : PreKeyMsg := {
    hdr          := hdr
    ephAPk       := ephAPk
    pqRatchetMsg := pqRatchetMsg
    aeadCt       := aeadCt
  }
  some (drKey, rk1, ck1_1, msg)

/-- Faithful first-message acceptance (5-step key schedule; `session.rs:39-198`,
    `ratchet.rs:118-172`, `triple_ratchet.rs:215-298`, `session_management.rs:207-285`):
    runs `Model.acceptKeys` to obtain `drKey = (rk0, ck0, pqr0)`, then executes
    `rootCreateChain(rk0, DH(spkB, ephA)) → chainKdf → spqrInitRecv → deriveMsgKeys → aeadDec`. -/
def Model.accept (P : Primitives) (inp : AcceptInput) :
    Option (DRKey × Bytes × Bytes × Bytes) := do
  guard (inp.keysInp.hdr == inp.msg.hdr)
  let drKey ← Model.acceptKeys P inp.keysInp
  guard (inp.msg.ephAPk.length == 32)
  -- 5. Epoch-1 Root KDF receiving half-step: `create_chain(eph_A¹.pk, SPK_B.sk)` (`double_ratchet.rs:285`, `curve.rs`)
  let dhRatchet := P.x25519 inp.keysInp.spkBSk inp.msg.ephAPk
  guard (dhRatchet != List.replicate 32 0)
  let (rk1, ck1_0) := P.rootCreateChain drKey.rootKey dhRatchet
  -- 6. Epoch-1 Chain KDF: `ChainKey::message_keys` & `next_chain_key`
  let mkSeed := P.chainKdfSeed ck1_0
  let ck1_1  := P.chainKdfNext ck1_0
  -- 7. SPQR initial state & first receive (`ratchet.rs:146-152`, `triple_ratchet.rs:241-251`)
  let (_pqrStB, spqrSalt?) ← P.spqrInitRecv drKey.pqrKey inp.msg.pqRatchetMsg
  -- 8. Derive 80B `MessageKeys` with `optional_salt = spqrSalt?`
  let deriveMessageKeys := P.deriveMsgKeys mkSeed spqrSalt?
  -- 9. Verify 8-byte MAC and decrypt inner `SignalMessage`
  let ad := firstMsgAD inp.msg.hdr.ikAPk inp.keysInp.ikBPk inp.msg.ephAPk inp.msg.pqRatchetMsg
  let pt ← P.aeadDec deriveMessageKeys ad inp.msg.aeadCt
  some (drKey, rk1, ck1_1, pt)

end SignalPqxdh
