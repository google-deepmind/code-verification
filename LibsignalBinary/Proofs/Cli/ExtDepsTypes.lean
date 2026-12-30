/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Specifications.LibsignalTripleRatchetRepr
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Spec -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import

/-!
# CLI `Handshake` + `Ratchet` + `Main` Memory Layouts & Pure Models (`Cli.ExtDepsTypes`)

AArch64 memory ownership predicates (`rustc 1.98.1`, `aarch64-unknown-linux-gnu`) for
`PreKeySignalMessage` (`248` B), `CiphertextMessage` (`248` B), `PreKeyBundle` (`192` B),
`HandshakeKeys` (`100` B), `RecipientParameters` (`304` B), `poll_once` `Option<Result<_, SPE>>`
returns, `Dir` (`40` B), `Stores` (`320` B), and `Call` (`56` B), plus byte-identical (`rfl`)
parse/address definitions aligned with `Cli.ParseDefs` for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.ExtDepsTypes

open Arm64
open AtomSep (
  SepProp Dfrac emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
)
open AtomSep.ObjLink (LinkPlacement)
open CryptoGames.LibsignalSession (
  SignalProtocolError PublicKey PrivateKey IdentityKey KeyPair ChainKey SignalMessage
)
open CryptoGames.LibsignalSessionApi (KyberPayload PreKeySignalMessage)
open CryptoVerification.LibsignalTripleRatchetRepr (serviceIdParse)
open CryptoVerification.RecordCodecs (
  SignedPreKeyRecordStructure SignedPreKeyRecord KyberPreKeyRecord
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word speTagBaseWord
  RustBoxSliceOwn RustVecU8Own OptVecU8Own
  SignalProtocolErrorAnyOwn SignalProtocolErrorOwn
  PublicKeyAt IdentityKeyAt KeyPairAt IdentityKeyPairAt KemKeyPairOwn
  ChainKeyAt SignalMessageOwn
)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (AesHwStorageInv)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Cli.Spec (splitId splitSigned)
open LibsignalBinary.Generated.Cli (
  cst8Atom
  lanon_003f00a79e91920624d59726495b7b90_46Atom
  lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom
  lanon_003f00a79e91920624d59726495b7b90_53Atom
)

/-- Niche word `-3` (`0xffff_ffff_ffff_fffd#64`) representing `Option::None` (`Poll::Pending`) in
`Option<Result<(), SPE>>` and `Option<Result<Vec<u8>, SPE>>`. -/
@[expose] def optPendingNeg3Word : BitVec 64 := 0xfffffffffffffffd#64

/-! ## 1. Pure Formatting & Parsing Models (`rfl`-Aligned with `Cli.ParseDefs`) -/

/-- Pure model of `<kem::Key<Public>>::deserialize` (`cli` instance, `key_length = 1568`). -/
@[expose] def kemPublicKeyDecode (bs : List (BitVec 8)) :
    Except SignalProtocolError (List (BitVec 8)) :=
  match bs with
  | [] => .error .noKeyTypeIdentifier
  | b :: rest =>
    if b = 8#8 then
      if bs.length = 1569 then .ok rest
      else .error (.badKeyLength bs.length)
    else .error (.badKeyType b)

/-- Pure ASCII decimal encoding produced by `libsignal_cli::stores::decimal(n: u32) -> String`. -/
@[expose] def decimalBytes (n : Nat) : List (BitVec 8) :=
  if n ≤ 9 then
    [0x30#8 ||| BitVec.ofNat 8 n]
  else
    decimalBytes (n / 10) ++ [0x30#8 ||| BitVec.ofNat 8 (n % 10)]
termination_by n
decreasing_by omega

/-- Pure path concatenation `format!("{dir}/{name}")` (`stores::path`). -/
@[expose] def pathBytes (dir name : List (BitVec 8)) : List (BitVec 8) :=
  dir ++ [0x2f#8] ++ name

/-- Pure address formatting `format!("{}.{}", addr.name(), u8::from(addr.device_id()))`. -/
@[expose] def addressTextBytes (name : List (BitVec 8)) (devId : BitVec 8) : List (BitVec 8) :=
  name ++ [0x2e#8] ++ decimalBytes devId.toNat

/-- Accumulator loop of `u8::from_str_radix(digits, 10)` checking `acc < 256` at each step. -/
@[expose] def parseDecimalU8Digits : Nat → List (BitVec 8) → Option Nat
  | acc, [] => some acc
  | acc, b :: rest =>
    let d := b - 0x30#8
    if 9 < d.toNat then none
    else
      let acc' := acc * 10 + d.toNat
      if 256 ≤ acc' then none
      else parseDecimalU8Digits acc' rest

/-- Pure model of the `DeviceId` (`1..=127`) parser in `libsignal_cli::address`. -/
@[expose] def parseDeviceIdBytes (bs : List (BitVec 8)) : Option (BitVec 8) :=
  match bs with
  | [] => none
  | [0x2b#8] => none
  | [0x2d#8] => none
  | b0 :: rest =>
    let digits := if b0 = 0x2b#8 then rest else bs
    match digits with
    | [] => none
    | _ :: _ =>
      match parseDecimalU8Digits 0 digits with
      | none => none
      | some v => if 1 ≤ v ∧ v ≤ 127 then some (BitVec.ofNat 8 v) else none

/-- Pure model of `libsignal_cli::address(s: &str) -> Option<ProtocolAddress>`. -/
@[expose] def parseCliAddress
    (uuidParse : List (BitVec 8) → Option (List.Vector (BitVec 8) 16))
    (bs : List (BitVec 8)) : Option (List (BitVec 8) × BitVec 8) :=
  match VerifiedLibraries.RustStd.Pure.findLastByte bs 0x2e#8 with
  | none => none
  | some idx =>
    match serviceIdParse uuidParse (bs.take idx) with
    | none => none
    | some _ =>
      match parseDeviceIdBytes (bs.drop (idx + 1)) with
      | none => none
      | some devId => some (bs.take idx, devId)

/-! ## 2. `Parse` & `Stores` Record Layouts (`rfl`-Aligned with `Cli.ParseDefs`) -/

/-- Active 25-byte prefix of `ProtocolAddress` (`name @ +0..+24`, `device_id @ +24`). -/
@[expose] def CliAddressRef (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (nameBytes : List (BitVec 8)) (devId : BitVec 8) : SepProp :=
  ⌜ptr.toNat + 32 ≤ 2 ^ 64⌝ ∗
  RustVecU8Own block ptr dq nameBytes ∗
  ptsToU8 (ptr + 24#64) dq devId

/-- Full 32-byte `ProtocolAddress` ownership (`CliAddressRef` + 7-byte trailing padding). -/
@[expose] def CliAddressOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (nameBytes : List (BitVec 8)) (devId : BitVec 8) : SepProp :=
  ∃ₛ pad7 : List (BitVec 8),
    ⌜ptr.toNat + 32 ≤ 2 ^ 64 ∧ pad7.length = 7⌝ ∗
    RustVecU8Own block ptr dq nameBytes ∗
    ptsToU8 (ptr + 24#64) dq devId ∗
    ptsTo (ptr + 25#64) dq pad7

/-- 32-byte `Option<ProtocolAddress>` returned by `libsignal_cli::address`. -/
@[expose] def CliOptAddressOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (opt : Option (List (BitVec 8) × BitVec 8)) : SepProp :=
  match opt with
  | some (nameBytes, devId) => CliAddressOwn block ptr dq nameBytes devId
  | none =>
    ∃ₛ tail24 : List (BitVec 8),
      ⌜ptr.toNat + 32 ≤ 2 ^ 64 ∧ tail24.length = 24⌝ ∗
      ptsToU64 ptr dq vecNoneNicheWord ∗
      ptsTo (ptr + 8#64) dq tail24

/-- `88`-byte `SignedPreKeyRecordStructure` (`public_key @ +0`, `private_key @ +24`,
`signature @ +48`, `timestamp @ +72`, `id @ +80`, `4` B pad `+84..+88`). -/
@[expose] def SignedPreKeyRecordStructureOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (rec : SignedPreKeyRecordStructure) : SepProp :=
  ∃ₛ pad4 : List (BitVec 8),
    ⌜ptr.toNat + 88 ≤ 2 ^ 64 ∧ pad4.length = 4⌝ ∗
    RustVecU8Own block ptr dq rec.publicKey ∗
    RustVecU8Own block (ptr + 24#64) dq rec.privateKey ∗
    RustVecU8Own block (ptr + 48#64) dq rec.signature ∗
    ptsToU64 (ptr + 72#64) dq rec.timestamp ∗
    ptsToU32 (ptr + 80#64) dq rec.id ∗
    ptsTo (ptr + 84#64) dq pad4

/-- `88`-byte `Result<KyberPreKeyRecord, SignalProtocolError>`. -/
@[expose] def KyberPreKeyResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (dq : Dfrac)
    (res : Except SignalProtocolError KyberPreKeyRecord) : SepProp :=
  match res with
  | .ok rec => SignedPreKeyRecordStructureOwn block sretPtr dq rec.signedPreKey
  | .error err =>
    ∃ₛ tail32 : List (BitVec 8),
      ⌜sretPtr.toNat + 88 ≤ 2 ^ 64 ∧ tail32.length = 32⌝ ∗
      ptsToU64 sretPtr dq vecNoneNicheWord ∗
      SignalProtocolErrorOwn block (sretPtr + 8#64) dq err ∗
      ptsTo (sretPtr + 56#64) dq tail32

/-- `88`-byte `Result<SignedPreKeyRecord, SignalProtocolError>`. -/
@[expose] def SignedPreKeyResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (dq : Dfrac)
    (res : Except SignalProtocolError SignedPreKeyRecord) : SepProp :=
  match res with
  | .ok rec => SignedPreKeyRecordStructureOwn block sretPtr dq rec.signedPreKey
  | .error err =>
    ∃ₛ tail32 : List (BitVec 8),
      ⌜sretPtr.toNat + 88 ≤ 2 ^ 64 ∧ tail32.length = 32⌝ ∗
      ptsToU64 sretPtr dq vecNoneNicheWord ∗
      SignalProtocolErrorOwn block (sretPtr + 8#64) dq err ∗
      ptsTo (sretPtr + 56#64) dq tail32

/-- `48`-byte `Result<(u32, &[u8]), SignalProtocolError>` (`public::split_id`). -/
@[expose] def SplitIdResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr filePtr : BitVec 64) (fileBs : List (BitVec 8)) : SepProp :=
  match splitId fileBs with
  | some (id, rest) =>
    ∃ₛ pad4 tail16 : List (BitVec 8),
      ⌜sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ pad4.length = 4 ∧ tail16.length = 16⌝ ∗
      ptsToU64 sretPtr .full resultOkNeg2Word ∗
      ptsToU32 (sretPtr + 8#64) .full id ∗
      ptsTo (sretPtr + 12#64) .full pad4 ∗
      ptsToU64 (sretPtr + 16#64) .full (filePtr + 4#64) ∗
      ptsToU64 (sretPtr + 24#64) .full (BitVec.ofNat 64 rest.length) ∗
      ptsTo (sretPtr + 32#64) .full tail16
  | none =>
    SignalProtocolErrorAnyOwn block sretPtr .full

/-- `48`-byte `Result<(u32, &[u8], &[u8]), SignalProtocolError>` (`public::split_signed`). -/
@[expose] def SplitSignedResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr filePtr : BitVec 64) (fileBs : List (BitVec 8)) : SepProp :=
  match splitSigned fileBs with
  | some (id, keyBs, _sigBs) =>
    ∃ₛ pad4 : List (BitVec 8),
      ⌜sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ pad4.length = 4⌝ ∗
      ptsToU64 sretPtr .full resultOkNeg2Word ∗
      ptsToU64 (sretPtr + 8#64) .full (filePtr + 4#64) ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 keyBs.length) ∗
      ptsToU32 (sretPtr + 24#64) .full id ∗
      ptsTo (sretPtr + 28#64) .full pad4 ∗
      ptsToU64 (sretPtr + 32#64) .full (filePtr + 4#64 + BitVec.ofNat 64 keyBs.length) ∗
      ptsToU64 (sretPtr + 40#64) .full 64#64
  | none =>
    SignalProtocolErrorAnyOwn block sretPtr .full

/-! ## 3. `PreKeySignalMessage` (248B), `CiphertextMessage` (248B), & `PreKeyBundle` (192B) -/

/-- `8`-byte `Option<PreKeyId>` (`0#32` + `4` B tail when `None`; `1#32` at `+0`, `id` at `+4`). -/
@[expose] def OptPreKeyIdAt (ptr : BitVec 64) (dq : Dfrac) (opt : Option (BitVec 32)) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail4 : List (BitVec 8),
      ⌜ptr.toNat + 8 ≤ 2 ^ 64 ∧ tail4.length = 4⌝ ∗
      ptsToU32 ptr dq 0#32 ∗
      ptsTo (ptr + 4#64) dq tail4
  | some id =>
    ⌜ptr.toNat + 8 ≤ 2 ^ 64⌝ ∗
    ptsToU32 ptr dq 1#32 ∗
    ptsToU32 (ptr + 4#64) dq id

/-- `33`-byte `Option<PublicKey>` (`align 1`: `0#8` + `32` B tail when `None`; `1#8` at `+0`,
`PublicKeyAt (ptr + 1)` when `Some pk`). -/
@[expose] def OptPublicKeyAt (ptr : BitVec 64) (dq : Dfrac) (opt : Option PublicKey) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail32 : List (BitVec 8),
      ⌜ptr.toNat + 33 ≤ 2 ^ 64 ∧ tail32.length = 32⌝ ∗
      ptsToU8 ptr dq 0#8 ∗
      ptsTo (ptr + 1#64) dq tail32
  | some pk =>
    ⌜ptr.toNat + 33 ≤ 2 ^ 64⌝ ∗
    ptsToU8 ptr dq 1#8 ∗
    PublicKeyAt (ptr + 1#64) dq pk

/-- `65`-byte `Option<KeyPair>` (`align 1`: `0#8` + `64` B tail when `None`; `1#8` at `+0`,
`KeyPairAt (ptr + 1)` when `Some kp`). -/
@[expose] def OptKeyPairAt (ptr : BitVec 64) (dq : Dfrac) (opt : Option KeyPair) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail64 : List (BitVec 8),
      ⌜ptr.toNat + 65 ≤ 2 ^ 64 ∧ tail64.length = 64⌝ ∗
      ptsToU8 ptr dq 0#8 ∗
      ptsTo (ptr + 1#64) dq tail64
  | some kp =>
    ⌜ptr.toNat + 65 ≤ 2 ^ 64⌝ ∗
    ptsToU8 ptr dq 1#8 ∗
    KeyPairAt (ptr + 1#64) dq kp

/-- `24`-byte `Option<KyberPayload>` (`align 8`: `None` stores `0#64` at `+0x00` + `16` B tail;
`Some kp` stores `ciphertext: Box<[u8]>` at `+0x00..+0x10`, `pre_key_id: u32` at `+0x10..+0x14`,
and `4` B pad `+0x14..+0x18`). -/
@[expose] def OptKyberPayloadOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (opt : Option KyberPayload) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail16 : List (BitVec 8),
      ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ tail16.length = 16⌝ ∗
      ptsToU64 ptr dq 0#64 ∗
      ptsTo (ptr + 8#64) dq tail16
  | some kp =>
    ∃ₛ pad4 : List (BitVec 8),
      ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ pad4.length = 4⌝ ∗
      RustBoxSliceOwn block ptr dq kp.ciphertext ∗
      ptsToU32 (ptr + 16#64) dq kp.preKeyId ∗
      ptsTo (ptr + 20#64) dq pad4

/-- `248 = 0xf8`-byte `PreKeySignalMessage` (`align 8`):
`message: SignalMessage @ +0x00..+0x78`, `pre_key_id: Option<PreKeyId> @ +0x78..+0x80`,
`serialized: Box<[u8]> @ +0x80..+0x90`, `kyber_payload: Option<KyberPayload> @ +0x90..+0xa8`,
`base_key: PublicKey @ +0xa8..+0xc8`, `identity_key: IdentityKey @ +0xc8..+0xe8`,
`registration_id: u32 @ +0xe8..+0xec`, `signed_pre_key_id: u32 @ +0xec..+0xf0`,
`message_version: u8 @ +0xf0`, `7` B end-padding `+0xf1..+0xf8`. -/
@[expose] def PreKeySignalMessageOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8))) : SepProp :=
  ∃ₛ pad7 : List (BitVec 8),
    ⌜ptr.toNat + 248 ≤ 2 ^ 64 ∧ pad7.length = 7⌝ ∗
    SignalMessageOwn block ptr dq pm.message innerAddrs ∗
    OptPreKeyIdAt (ptr + 0x78#64) dq pm.preKeyId ∗
    RustBoxSliceOwn block (ptr + 0x80#64) dq pm.serialized ∗
    OptKyberPayloadOwn block (ptr + 0x90#64) dq pm.kyberPayload ∗
    PublicKeyAt (ptr + 0xa8#64) dq pm.baseKey ∗
    IdentityKeyAt (ptr + 0xc8#64) dq pm.identityKey ∗
    ptsToU32 (ptr + 0xe8#64) dq pm.registrationId ∗
    ptsToU32 (ptr + 0xec#64) dq pm.signedPreKeyId ∗
    ptsToU8 (ptr + 0xf0#64) dq pm.messageVersion ∗
    ptsTo (ptr + 0xf1#64) dq pad7

/-- `248`-byte `Result<PreKeySignalMessage, SignalProtocolError>` (`Err` stores `-1` at `+0x00`,
`SPE` at `+0x08..+0x38`, and `192` B tail at `+0x38..+0xf8`). -/
@[expose] def PreKeySignalMessageResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (dq : Dfrac)
    (res : Except SignalProtocolError (PreKeySignalMessage × Option (List (BitVec 8)))) : SepProp :=
  match res with
  | .ok (pm, innerAddrs) => PreKeySignalMessageOwn block sretPtr dq pm innerAddrs
  | .error err =>
    ∃ₛ tail192 : List (BitVec 8),
      ⌜sretPtr.toNat + 248 ≤ 2 ^ 64 ∧ tail192.length = 192⌝ ∗
      ptsToU64 sretPtr dq vecNoneNicheWord ∗
      SignalProtocolErrorOwn block (sretPtr + 8#64) dq err ∗
      ptsTo (sretPtr + 0x38#64) dq tail192

/-- `248`-byte `PreKeySignalMessage::try_from` output (`pksmParse`: `some pm` with `innerAddrs = pm.message.addresses`
vs `none` with `SignalProtocolErrorAnyOwn` at `+0x08..+0x38`, `rfl`-aligned with `Protocol.CodecsPksm1`). -/
@[expose] def PreKeySignalMessageOptOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (opt : Option PreKeySignalMessage) : SepProp :=
  match opt with
  | some pm => PreKeySignalMessageOwn block sretPtr .full pm pm.message.addresses
  | none =>
    ∃ₛ tail192 : List (BitVec 8),
      ⌜sretPtr.toNat + 248 ≤ 2 ^ 64 ∧ tail192.length = 192⌝ ∗
      ptsToU64 sretPtr .full vecNoneNicheWord ∗
      SignalProtocolErrorAnyOwn block (sretPtr + 8#64) .full ∗
      ptsTo (sretPtr + 0x38#64) .full tail192

/-- Modeled variants of `CiphertextMessage` produced by `message_encrypt`. -/
inductive CiphertextMessageVal where
  | signal (sm : SignalMessage) (addrs : Option (List (BitVec 8)))
  | preKey (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))

/-- `248 = 0xf8`-byte `CiphertextMessage` (`align 8`):
- `.signal`: `speTagBaseWord` (`0x8000_0000_0000_0000`) at `+0x00`, `SignalMessageOwn` (`120` B) at
  `+0x08..+0x80`, and `120` B tail at `+0x80..+0xf8`;
- `.preKey`: `PreKeySignalMessageOwn` (`248` B) at `+0x00..+0xf8` (`word0 = pq_ratchet.cap < 2^63`). -/
@[expose] def CiphertextMessageOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (cm : CiphertextMessageVal) : SepProp :=
  match cm with
  | .signal sm addrs =>
    ∃ₛ tail120 : List (BitVec 8),
      ⌜ptr.toNat + 248 ≤ 2 ^ 64 ∧ tail120.length = 120⌝ ∗
      ptsToU64 ptr dq speTagBaseWord ∗
      SignalMessageOwn block (ptr + 8#64) dq sm addrs ∗
      ptsTo (ptr + 0x80#64) dq tail120
  | .preKey pm innerAddrs =>
    PreKeySignalMessageOwn block ptr dq pm innerAddrs

/-- Field bundle for a `192`-byte `PreKeyBundle`. -/
structure PreKeyBundleData where
  registrationId : BitVec 32
  deviceId : BitVec 8
  preKeyId : Option (BitVec 32)
  preKeyPublic : Option PublicKey
  signedPreKeyId : BitVec 32
  signedPreKeyPublic : PublicKey
  signedPreKeySig : List (BitVec 8)
  kyberPreKeyId : BitVec 32
  kyberPreKeyPublicRaw : List (BitVec 8)
  kyberPreKeySig : List (BitVec 8)
  identityKey : IdentityKey

/-- `192 = 0xc0`-byte `PreKeyBundle` (`align 8`):
`ec_signed_pre_key @ +0x00..+0x40` (`sig @ +0x00`, `pk @ +0x18`, `id @ +0x38`, `4` B pad),
`kyber_pre_key @ +0x40..+0x70` (`sig @ +0x40`, `pk: Box<[u8]> @ +0x58`, `id @ +0x68`, `4` B pad),
`pre_key_id: Option<PreKeyId> @ +0x70..+0x78`, `identity_key @ +0x78..+0x98`,
`registration_id: u32 @ +0x98..+0x9c`, `pre_key_public: Option<PublicKey> @ +0x9c..+0xbd`,
`device_id: u8 @ +0xbd`, `2` B end-padding `+0xbe..+0xc0`. -/
@[expose] def PreKeyBundleOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (b : PreKeyBundleData) : SepProp :=
  ∃ₛ padSpk4 padKpk4 padEnd2 : List (BitVec 8),
    ⌜ptr.toNat + 192 ≤ 2 ^ 64 ∧
      padSpk4.length = 4 ∧ padKpk4.length = 4 ∧ padEnd2.length = 2⌝ ∗
    RustVecU8Own block ptr dq b.signedPreKeySig ∗
    PublicKeyAt (ptr + 0x18#64) dq b.signedPreKeyPublic ∗
    ptsToU32 (ptr + 0x38#64) dq b.signedPreKeyId ∗
    ptsTo (ptr + 0x3c#64) dq padSpk4 ∗
    RustVecU8Own block (ptr + 0x40#64) dq b.kyberPreKeySig ∗
    RustBoxSliceOwn block (ptr + 0x58#64) dq b.kyberPreKeyPublicRaw ∗
    ptsToU32 (ptr + 0x68#64) dq b.kyberPreKeyId ∗
    ptsTo (ptr + 0x6c#64) dq padKpk4 ∗
    OptPreKeyIdAt (ptr + 0x70#64) dq b.preKeyId ∗
    IdentityKeyAt (ptr + 0x78#64) dq b.identityKey ∗
    ptsToU32 (ptr + 0x98#64) dq b.registrationId ∗
    OptPublicKeyAt (ptr + 0x9c#64) dq b.preKeyPublic ∗
    ptsToU8 (ptr + 0xbd#64) dq b.deviceId ∗
    ptsTo (ptr + 0xbe#64) dq padEnd2

/-- `192`-byte `Result<PreKeyBundle, SignalProtocolError>` (`Ok` is `PreKeyBundleOwn`, `Err` stores
`-1` at `+0x00`, `SPE` at `+0x08..+0x38`, and `136` B tail at `+0x38..+0xc0`). -/
@[expose] def PreKeyBundleResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (opt : Option PreKeyBundleData) : SepProp :=
  match opt with
  | some b => PreKeyBundleOwn block sretPtr .full b
  | none =>
    ∃ₛ tail136 : List (BitVec 8),
      ⌜sretPtr.toNat + 192 ≤ 2 ^ 64 ∧ tail136.length = 136⌝ ∗
      ptsToU64 sretPtr .full vecNoneNicheWord ∗
      SignalProtocolErrorAnyOwn block (sretPtr + 8#64) .full ∗
      ptsTo (sretPtr + 0x38#64) .full tail136

/-! ## 4. `HandshakeKeys` (100B), `RecipientParameters` (304B), & `poll_once` Results -/

/-- `100 = 0x64`-byte `HandshakeKeys` (`align 4`: `root_key: [u8; 32] @ +0x00`,
`pqr_key: [u8; 32] @ +0x20`, `chain_key: ChainKey (36 B) @ +0x40..+0x64`). -/
@[expose] def HandshakeKeysAt (ptr : BitVec 64) (dq : Dfrac)
    (rootKey : List (BitVec 8)) (chainKey : ChainKey) (pqrKey : List (BitVec 8)) : SepProp :=
  ⌜ptr.toNat + 100 ≤ 2 ^ 64 ∧ rootKey.length = 32 ∧ pqrKey.length = 32⌝ ∗
  ptsTo ptr dq rootKey ∗
  ptsTo (ptr + 0x20#64) dq pqrKey ∗
  ChainKeyAt (ptr + 0x40#64) dq chainKey

/-- `304 = 0x130`-byte `pqxdh::RecipientParameters<'a>` (`align 8`:
`our_identity_key_pair @ +0x00`, `our_signed_pre_key_pair @ +0x40`, `their_identity_key @ +0x80`,
`their_ephemeral_key @ +0xa0`, `our_kyber_pre_key_pair @ +0xc0`,
`their_kyber_ciphertext: &Box<[u8]> @ +0xe0`, `our_one_time_pre_key_pair: Option<KeyPair> @ +0xe8`,
`self_session: bool @ +0x129`, `6` B end-padding `+0x12a..+0x130`). -/
@[expose] def RecipientParamsOwn (block : BitVec 64 → Nat → SepProp)
    (ptr ctBoxPtr : BitVec 64) (dq : Dfrac)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkPub kpkSec : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool) : SepProp :=
  ∃ₛ pad6 : List (BitVec 8),
    ⌜ptr.toNat + 304 ≤ 2 ^ 64 ∧ pad6.length = 6⌝ ∗
    IdentityKeyPairAt ptr dq ourIk ourIdSk ∗
    KeyPairAt (ptr + 0x40#64) dq ourSpkKp ∗
    IdentityKeyAt (ptr + 0x80#64) dq theirIk ∗
    PublicKeyAt (ptr + 0xa0#64) dq theirEk ∗
    KemKeyPairOwn block (ptr + 0xc0#64) dq kpkPub kpkSec ∗
    ptsToU64 (ptr + 0xe0#64) dq ctBoxPtr ∗
    OptKeyPairAt (ptr + 0xe8#64) dq ourOpkKp ∗
    ptsToU8 (ptr + 0x129#64) dq (if selfSess then 1#8 else 0#8) ∗
    ptsTo (ptr + 0x12a#64) dq pad6

/-- `48`-byte `Option<Result<(), SignalProtocolError>>` (`initiate` `sret` when `Poll::Ready` holds:
`Some(Ok(()))` has `-2` at `+0x00` + `40` B tail; `Some(Err(_))` is `SignalProtocolErrorAnyOwn`). -/
@[expose] def PollReadyUnitResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (ok : Bool) : SepProp :=
  if ok then
    ∃ₛ tail40 : List (BitVec 8),
      ⌜sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ tail40.length = 40⌝ ∗
      ptsToU64 sretPtr .full resultOkNeg2Word ∗
      ptsTo (sretPtr + 8#64) .full tail40
  else
    SignalProtocolErrorAnyOwn block sretPtr .full

/-- `48`-byte `Option<Result<Vec<u8>, SignalProtocolError>>` (`decrypt_prekey` / `decrypt_signal`
`sret` when `Poll::Ready` holds: `Some(Ok(pt))` has `-2` at `+0x00`, `RustVecU8Own` at `+0x08..+0x20`,
and `16` B tail at `+0x20..+0x30`; `Some(Err(_))` is `SignalProtocolErrorAnyOwn`). -/
@[expose] def PollReadyVecResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (optPt : Option (List (BitVec 8))) : SepProp :=
  match optPt with
  | some pt =>
    ∃ₛ tail16 : List (BitVec 8),
      ⌜sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ tail16.length = 16⌝ ∗
      ptsToU64 sretPtr .full resultOkNeg2Word ∗
      RustVecU8Own block (sretPtr + 8#64) .full pt ∗
      ptsTo (sretPtr + 32#64) .full tail16
  | none =>
    SignalProtocolErrorAnyOwn block sretPtr .full

/-- `248`-byte `Option<Result<CiphertextMessage, SignalProtocolError>>` (`encrypt` `sret` when
`Poll::Ready` holds: `Some(Ok(cm))` is `CiphertextMessageOwn`; `Some(Err(_))` stores `-1` at `+0x00`,
`SignalProtocolErrorAnyOwn` at `+0x08..+0x38`, and `192` B tail at `+0x38..+0xf8`). -/
@[expose] def PollReadyCiphertextResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (optCm : Option CiphertextMessageVal) : SepProp :=
  match optCm with
  | some cm => CiphertextMessageOwn block sretPtr .full cm
  | none =>
    ∃ₛ tail192 : List (BitVec 8),
      ⌜sretPtr.toNat + 248 ≤ 2 ^ 64 ∧ tail192.length = 192⌝ ∗
      ptsToU64 sretPtr .full vecNoneNicheWord ∗
      SignalProtocolErrorAnyOwn block (sretPtr + 8#64) .full ∗
      ptsTo (sretPtr + 0x38#64) .full tail192

/-! ## 5. `Dir` (40B), `Stores` (320B), `Call` (56B), & `run` Result (344B) -/

/-- Contiguous slice of `48`-byte `(String, Vec<u8>)` entries in `Dir.changed`. -/
@[expose] def DirEntrySliceOwn (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (dq : Dfrac) : List (List (BitVec 8) × List (BitVec 8)) → SepProp
  | [] => emp
  | (k, v) :: rest =>
    RustVecU8Own block basePtr dq k ∗
    RustVecU8Own block (basePtr + 24#64) dq v ∗
    DirEntrySliceOwn block (basePtr + 48#64) dq rest

/-- `40`-byte `stores::Dir` (`changed: Vec<(String, Vec<u8>)> @ +0x00..+0x18`,
`path: &'static str @ +0x18..+0x28`). -/
@[expose] def DirOwn (block : BitVec 64 → Nat → SepProp)
    (ptr pathPtr : BitVec 64) (pathLen : Nat) (dq : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8))) : SepProp :=
  ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
    ⌜ptr.toNat + 40 ≤ 2 ^ 64 ∧
      changed.length ≤ cap ∧ cap < 2 ^ 63 ∧ 48 * cap < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧
      bufPtr.toNat + 48 * cap ≤ 2 ^ 64⌝ ∗
    ptsToU64 ptr dq (BitVec.ofNat 64 cap) ∗
    ptsToU64 (ptr + 8#64) dq bufPtr ∗
    ptsToU64 (ptr + 16#64) dq (BitVec.ofNat 64 changed.length) ∗
    ptsToU64 (ptr + 24#64) dq pathPtr ∗
    ptsToU64 (ptr + 32#64) dq (BitVec.ofNat 64 pathLen) ∗
    (if cap = 0 then emp
     else DirEntrySliceOwn block bufPtr dq changed ∗
       (if dq = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * changed.length))
            (48 * (cap - changed.length)) ∗
          block bufPtr (48 * cap)
        else emp))

/-- In-memory `changed` lists of the 8 `Dir`s inside `Stores` (`320` B). -/
structure StoresState where
  identityOwn : List (List (BitVec 8) × List (BitVec 8)) := []
  identityPeers : List (List (BitVec 8) × List (BitVec 8)) := []
  signed : List (List (BitVec 8) × List (BitVec 8)) := []
  kyberOneTime : List (List (BitVec 8) × List (BitVec 8)) := []
  kyberLastResort : List (List (BitVec 8) × List (BitVec 8)) := []
  oneTime : List (List (BitVec 8) × List (BitVec 8)) := []
  sessions : List (List (BitVec 8) × List (BitVec 8)) := []
  pubDir : List (List (BitVec 8) × List (BitVec 8)) := []

/-- `320 = 0x140`-byte `stores::Stores` (`8` `DirOwn` fields at `+0, +40, ..., +280` carrying the
exact static `.rodata` path pointers initialized by `Stores::open()`). -/
@[expose] def StoresOwn (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (st : StoresState) : SepProp :=
  ⌜ptr.toNat + 320 ≤ 2 ^ 64⌝ ∗
  DirOwn block ptr 1#64 0 dq st.identityOwn ∗
  DirOwn block (ptr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 dq st.identityPeers ∗
  DirOwn block (ptr + 80#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dq st.signed ∗
  DirOwn block (ptr + 120#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dq st.kyberOneTime ∗
  DirOwn block (ptr + 160#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dq st.kyberLastResort ∗
  DirOwn block (ptr + 200#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 dq st.oneTime ∗
  DirOwn block (ptr + 240#64) (pl.atomAddr cst8Atom.id) 8 dq st.sessions ∗
  DirOwn block (ptr + 280#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 dq st.pubDir

/-- Parsed CLI `Call` variants (`Init`, `Send`, `Recv`, `Keygen`). -/
inductive CliCallVal where
  | keygen (meName : List (BitVec 8)) (meDev : BitVec 8) (n : BitVec 32)
  | init (peerName : List (BitVec 8)) (peerDev : BitVec 8) (bundleDir : List (BitVec 8))
  | send (peerName : List (BitVec 8)) (peerDev : BitVec 8)
  | recv (peerName : List (BitVec 8)) (peerDev : BitVec 8)

/-- `56 = 0x38`-byte `libsignal_cli::Call` (`align 8`, `rustc` niche tags:
`Keygen = 0x8000_0000_0000_0000`, `Init` untagged (`peer.name.cap < 2^63`),
`Send = 0x8000_0000_0000_0002`, `Recv = 0x8000_0000_0000_0003`). -/
@[expose] def CliCallOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (c : CliCallVal) : SepProp :=
  match c with
  | .init peerName peerDev bundleDir =>
    ⌜ptr.toNat + 56 ≤ 2 ^ 64⌝ ∗
    CliAddressOwn block ptr dq peerName peerDev ∗
    RustVecU8Own block (ptr + 32#64) dq bundleDir
  | .keygen meName meDev n =>
    ∃ₛ tail12 : List (BitVec 8),
      ⌜ptr.toNat + 56 ≤ 2 ^ 64 ∧ tail12.length = 12⌝ ∗
      ptsToU64 ptr dq speTagBaseWord ∗
      CliAddressOwn block (ptr + 8#64) dq meName meDev ∗
      ptsToU32 (ptr + 40#64) dq n ∗
      ptsTo (ptr + 44#64) dq tail12
  | .send peerName peerDev =>
    ∃ₛ tail16 : List (BitVec 8),
      ⌜ptr.toNat + 56 ≤ 2 ^ 64 ∧ tail16.length = 16⌝ ∗
      ptsToU64 ptr dq (speTagBaseWord + 2#64) ∗
      CliAddressOwn block (ptr + 8#64) dq peerName peerDev ∗
      ptsTo (ptr + 40#64) dq tail16
  | .recv peerName peerDev =>
    ∃ₛ tail16 : List (BitVec 8),
      ⌜ptr.toNat + 56 ≤ 2 ^ 64 ∧ tail16.length = 16⌝ ∗
      ptsToU64 ptr dq (speTagBaseWord + 3#64) ∗
      CliAddressOwn block (ptr + 8#64) dq peerName peerDev ∗
      ptsTo (ptr + 40#64) dq tail16

/-- `344 = 0x158`-byte `Result<(Stores, Vec<u8>), Rejected>` returned via `x0` by `libsignal_cli::run`:
`Ok(st, out)` stores `StoresOwn` (`320` B) at `+0x00..+0x140` and `RustVecU8Own` (`24` B) at
`+0x140..+0x158`; `Err(Rejected)` stores `vecNoneNicheWord` (`-1`) at `+0x00` and `336` B tail. -/
@[expose] def CliRunResultOwn (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (res : Option (StoresState × List (BitVec 8))) : SepProp :=
  match res with
  | some (st, out) =>
    ⌜sretPtr.toNat + 344 ≤ 2 ^ 64⌝ ∗
    StoresOwn pl block sretPtr .full st ∗
    RustVecU8Own block (sretPtr + 320#64) .full out
  | none =>
    ∃ₛ tail336 : List (BitVec 8),
      ⌜sretPtr.toNat + 344 ≤ 2 ^ 64 ∧ tail336.length = 336⌝ ∗
      ptsToU64 sretPtr .full vecNoneNicheWord ∗
      ptsTo (sretPtr + 8#64) .full tail336

/-- Combined CPU feature-detection static storage (`features_aes::STORAGE` +
`spqr::use_accelerated::STORAGE`) preserved across `libsignal-cli` execution. -/
@[expose] def CliHwStorageInv (pl : LinkPlacement) : SepProp :=
  AesHwStorageInv pl ∗ SpqrOnceStorageInv pl

end LibsignalBinary.Proofs.Cli.ExtDepsTypes
