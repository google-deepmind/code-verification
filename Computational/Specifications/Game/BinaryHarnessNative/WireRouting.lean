/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Session.ComposedNative
public import LibsignalBinary.Specifications.LibsignalE2E.PqxdhSessionModel
public import LibsignalBinary.Specifications.SignalSession.PksmParse
public import LibsignalBinary.Specifications.SignalSession.Run

/-!
# Composed CLI Game Tag-3 Wire Parser and Routing (DSL-Free)

**Trusted in part.** See `Computational/docs/TRUSTED_BASE.md`. Part 1 of `BinaryHarnessNative.lean`: canonical tag-3 `PreKeySignalMessage` wire parser, initiator random tape helpers, and tag-3 routing / injection filter.
-/

@[expose] public section

set_option autoImplicit false
open OracleComp OracleSpec MeasureTheory ENNReal

namespace CryptoVerification.E2E

open CryptoGames CryptoGames.LibsignalSM Ratchet LibsignalInst LibsignalSession
  CryptoGames.LibsignalSessionApi HMAC HKDF CBC LibsignalAead SM SM.Construction CKA AEADScheme
  MACScheme WireAEAD FSAEAD CryptoGames.Ratchet.LibsignalSim CryptoGames.FSAEAD.Thm5
  CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.LibsignalSpqrV1
open CryptoVerification.SignalSession (pkToE? pksmParse stdinCapBytes)

/-! ## Canonical tag-3 `PreKeySignalMessage` wire parser (`DEV-C18`) -/

/-- Decode one LEB128 varint, returning `(value, remainingBytes)`. -/
def bhReadProstVarint : List (BitVec 8) → Option (ℕ × List (BitVec 8))
  | [] => none
  | b :: rest =>
    if b.toNat < 128 then some (b.toNat, rest)
    else (bhReadProstVarint rest).map (fun (hi, rest') => (b.toNat - 128 + 128 * hi, rest'))

/-- Parse optional protobuf field 1 (`preKeyId`, tag `0x08#8`). -/
def bhParseOptPreKeyId : List (BitVec 8) → Option (Option UInt32 × List (BitVec 8))
  | [] => some (none, [])
  | b :: rest =>
    if b == 0x08#8 then (bhReadProstVarint rest).map (fun (n, r) => (some (UInt32.ofNat n), r))
    else some (none, b :: rest)

/-- Parse a required `uint32` varint field with tag byte `keyByte`. -/
def bhParseUint32Field (keyByte : BitVec 8) : List (BitVec 8) → Option (UInt32 × List (BitVec 8))
  | k :: rest =>
    if k == keyByte then (bhReadProstVarint rest).map (fun (n, r) => (UInt32.ofNat n, r)) else none
  | [] => none

/-- Parse a 33-byte DJB Curve25519 public-key field (type byte `0x05#8`) with tag `keyByte`. -/
def bhParseDjbKeyField (keyByte : BitVec 8) :
    List (BitVec 8) → Option (List (BitVec 8) × List (BitVec 8))
  | k :: 0x21#8 :: 0x05#8 :: rest =>
    if k == keyByte && decide (32 ≤ rest.length) then some (rest.take 32, rest.drop 32) else none
  | _ => none

/-- Parse length-delimited field 4 (`message`, tag `0x22#8`), returning `(inner, rest)`. -/
def bhParseInnerMsgFieldWithRest : List (BitVec 8) → Option (List (BitVec 8) × List (BitVec 8))
  | 0x22#8 :: rest =>
    (bhReadProstVarint rest).bind (fun (len, afterLen) =>
      if decide (len ≤ afterLen.length) then some (afterLen.take len, afterLen.drop len) else none)
  | _ => none

/-- Parse field 8 (`kyberCiphertext`, tag `0x42#8`, length `1569`, type byte `0x08#8`). -/
def bhParseKyberCtField : List (BitVec 8) → Option (List (BitVec 8))
  | 0x42#8 :: 0xa1#8 :: 0x0c#8 :: 0x08#8 :: rest =>
    if decide (1568 ≤ rest.length) then some (rest.take 1568) else none
  | _ => none

/-- Extract the PQXDH `HandshakeHdr` from `PreKeyMessageFields`. -/
def bhHdrOfPreKeyMsg (m : PreKeyMessageFields) : SignalPqxdh.HandshakeHdr :=
  { ikAPk := vecU8 m.idPub, ekAPk := vecU8 m.baseKey, spkId := u32 m.spkId,
    opkId? := m.opkId.map u32, pqspkId := u32 m.kpkId, kemCt := vecU8 m.kyberCt }

/-- Parse a tag-3 `PreKeySignalMessage` wire buffer without checking canonical re-encoding. -/
def bhDecodePreKeyMsgERaw : Bytes → Option PreKeyMessageFields
  | t :: v :: proto =>
    if t == wirePrekey && v == versionByte currentVersion then
      (bhParseOptPreKeyId proto).bind fun (opkId?, after1) =>
      (bhParseDjbKeyField 0x12#8 after1).bind fun (bkBytes, after2) =>
      (bhParseDjbKeyField 0x1a#8 after2).bind fun (idBytes, after3) =>
      (bhParseInnerMsgFieldWithRest after3).bind fun (inner, after4) =>
      (bhParseUint32Field 0x28#8 after4).bind fun (regId, after5) =>
      (bhParseUint32Field 0x30#8 after5).bind fun (spkId, after6) =>
      (bhParseUint32Field 0x38#8 after6).bind fun (pqspkId, after7) =>
      (bhParseKyberCtField after7).bind fun kemCtBytes =>
      if hbk : bkBytes.length = 32 then if hid : idBytes.length = 32 then
        if hct : kemCtBytes.length = 1568 then
          some { regId := regId.toBitVec, opkId := opkId?.map UInt32.toBitVec,
                 spkId := spkId.toBitVec, kpkId := pqspkId.toBitVec, kyberCt := ⟨kemCtBytes, hct⟩,
                 baseKey := ⟨bkBytes, hbk⟩, idPub := ⟨idBytes, hid⟩, inner := inner }
        else none
      else none else none
    else none
  | _ => none

/-- Parse a canonical tag-3 `PreKeySignalMessage` wire buffer (`wirePrekey :: m.bytes`). -/
def bhDecodePreKeyMsgE (c : Bytes) : Option PreKeyMessageFields :=
  match bhDecodePreKeyMsgERaw c with
  | some m => if c == wirePrekey :: m.bytes then some m else none | none => none

/-- Wrap a 32-byte PQXDH public key as a session `IdentityKey`. -/
def bhIdKeyOf (bs : SignalPqxdh.Bytes) : IdentityKey := ⟨⟨u8Vec 32 bs⟩⟩

/-! ## Initiator random tape and strict input builders (`DEV-PQ6`) -/

/-- Ephemeral X25519 secret scalar `ekASk` (bytes `0..32`) from a 160-byte initiator tape. -/
def tapeEkASk (t_init : List.Vector (BitVec 8) 160) : SignalPqxdh.Bytes :=
  toU8 (t_init.toList.take 32)

/-- 32-byte ML-KEM encapsulation seed (`t_init[32 + 4*i]` for `i < 32`) from a 160-byte initiator
tape. -/
def tapeKemCoins (t_init : List.Vector (BitVec 8) 160) : SignalPqxdh.Bytes :=
  vecU8 (List.Vector.ofFn fun i : Fin 32 => t_init.get ⟨32 + 4 * i.val, by omega⟩)

/-- Concatenate a 160-byte handshake tape and a 32-byte Double Ratchet tape (`DEV-PQ6`). -/
def appendInitiateTape (t_init : List.Vector (BitVec 8) 160)
    (t_dr : List.Vector (BitVec 8) 32) : List.Vector (BitVec 8) initiateTapeLen :=
  ⟨t_init.toList ++ t_dr.toList, by simp [initiateTapeLen]⟩

/-- Convert `bs` to an `n`-byte vector, returning `none` if `bs.length ≠ n`. -/
def fitU8VecStrict (n : ℕ) (bs : SignalPqxdh.Bytes) : Option (List.Vector (BitVec 8) n) :=
  let l := ofU8 bs; if h : l.length = n then some ⟨l, h⟩ else none

/-- Build `LocalIdentity` for principal `u`, failing unless `secIKA0` has 32 bytes. -/
def mkMeEStrict (u : ℕ) (secIKA0 : SignalPqxdh.Bytes) : Option LocalIdentity := do
  let idPriv ← fitU8VecStrict 32 secIKA0
  some { regId := BitVec.ofNat 32 u, idPriv := idPriv }

/-- Build `ResponderPreKeySecrets` for slot index `j`, failing on any key-length mismatch. -/
def mkKeysEStrict (j : ℕ) (bEntry : SignalPqxdh.SpkBundleEntry)
    (opk? : Option (ℕ × SignalPqxdh.Bytes)) : Option ResponderPreKeySecrets := do
  let spkPriv ← fitU8VecStrict 32 bEntry.spkSk
  let kpkPub ← fitU8VecStrict 1568 bEntry.pqspkPk
  let kpkSec ← fitU8VecStrict 3168 bEntry.pqspkSk
  let opkV ← match opk? with
    | none => some none
    | some (o, sk) => do let v ← fitU8VecStrict 32 sk; some (some (BitVec.ofNat 32 o, v))
  some { spkId := BitVec.ofNat 32 j, spkPriv := spkPriv, opk := opkV,
         kpkId := BitVec.ofNat 32 j, kpkPub := kpkPub, kpkSec := kpkSec }

/-- Build `PreKeyBundleFields` for registration ID `u`, failing on any key- or signature-length
mismatch. -/
def mkBundleEStrict (u : ℕ) (bnd : SignalPqxdh.PreKeyBundleInput) : Option PreKeyBundleFields := do
  let spkPub ← fitU8VecStrict 32 bnd.spkB
  let spkSig ← fitU8VecStrict 64 bnd.spkSig
  let kpkPub ← fitU8VecStrict 1568 bnd.pqspkB
  let kpkSig ← fitU8VecStrict 64 bnd.pqspkSig
  let idPub ← fitU8VecStrict 32 bnd.ikB
  let opkV ← match bnd.opkB? with
    | none => some none
    | some (id, pk) => do let v ← fitU8VecStrict 32 pk; some (some (BitVec.ofNat 32 id.toNat, v))
  some { regId := BitVec.ofNat 32 u, opk := opkV, spkId := BitVec.ofNat 32 bnd.spkId.toNat,
         spkPub := spkPub, spkSig := spkSig, kpkId := BitVec.ofNat 32 bnd.pqspkId.toNat,
         kpkPub := kpkPub, kpkSig := kpkSig, idPub := idPub }

/-! ## Tag-3 routing, in-transit alignment, and injection filter
(`DEV-C11`, `DEV-C18`, `DEV-C19`) -/

/-- Canonical `PreKeyMessageFields` expected from initiator `regIdA` with header `hdr` and payload
`inner` (`DEV-C11`). -/
def bhExpectedPreKeyMsg (regIdA : BitVec 32) (hdr : SignalPqxdh.HandshakeHdr) (inner : Bytes) :
    PreKeyMessageFields :=
  { regId := regIdA, opkId := hdr.opkId?.map (fun id => BitVec.ofNat 32 id.toNat),
    spkId := BitVec.ofNat 32 hdr.spkId.toNat, kpkId := BitVec.ofNat 32 hdr.pqspkId.toNat,
    kyberCt := u8Vec SignalPqxdh.kyberCtLen hdr.kemCt, baseKey := u8Vec 32 hdr.ekAPk,
    idPub := u8Vec 32 hdr.ikAPk, inner := inner }

/-- Extract the inner `SignalMessage` bytes from a canonical tag-3 or tag-2 wire message. -/
def bhWireInnerBytes (c : Bytes) : Option Bytes :=
  match bhDecodePreKeyMsgE c with
  | some m => some m.inner
  | none => match c with | t :: body => if t == wireWhisper then some body else none | [] => none

/-- Extract the inner `SignalMessage` bytes of a wire `c` partnered with `(regIdA, sessionHdr)`
(`DEV-C11`, `DEV-C18`, `DEV-C19`): requires a byte-exact canonical `PreKeySignalMessage` before
Bob's first accept, and either a header-matching `PreKeySignalMessage` or a tag-2 `SignalMessage`
thereafter. -/
def bhPartneredInnerBytes (bobAccepted : Bool) (regIdA : BitVec 32)
    (sessionHdr : SignalPqxdh.HandshakeHdr) (c : Bytes) : Option Bytes :=
  if !bobAccepted then
    match bhDecodePreKeyMsgE c with
    | some m =>
      if c == wirePrekey :: (bhExpectedPreKeyMsg regIdA sessionHdr m.inner).bytes then
        some m.inner
      else none
    | none => none
  else
    match bhDecodePreKeyMsgE c with
    | some m => if bhHdrOfPreKeyMsg m == sessionHdr then some m.inner else none
    | none => match c with | t :: body => if t == wireWhisper then some body else none | [] => none

/-- Rewrite the first Alice in-transit record with inner `SignalMessage` `inner` to outer wire
`c`. -/
def bhAlignTransList {Msg : Type} (inner c : Bytes) :
    List (SM.Record Msg Bytes) → List (SM.Record Msg Bytes)
  | [] => []
  | r :: rest =>
    if r.pos.sender == .A && bhWireInnerBytes r.ct == some inner then { r with ct := c } :: rest
    else r :: bhAlignTransList inner c rest

/-- Align `gs.trans` on post-accept `deliver-B(c)` so a re-wrapped pre-key wire matches Alice's
in-transit inner `SignalMessage` (`DEV-C11`, `DEV-C18`); pre-accept deliveries require byte-exact
outer-wire matching. -/
def bhAlignTransForBob {St Msg : Type} (bobAccepted : Bool) (regIdA : BitVec 32)
    (sessionHdr : SignalPqxdh.HandshakeHdr) (c : Bytes)
    (gs : SM.GameState St Msg Bytes) : SM.GameState St Msg Bytes :=
  if !bobAccepted then gs
  else
    match bhPartneredInnerBytes true regIdA sessionHdr c with
    | some inner => { gs with trans := bhAlignTransList inner c gs.trans }
    | none => gs

/-- Whether `c` is partnered with `(regIdA, sessionHdr)` and carries inner `SignalMessage` bytes
currently in transit from Alice. -/
def bhPartneredInTransitA {St Msg : Type} (bobAccepted : Bool) (regIdA : BitVec 32)
    (sessionHdr : SignalPqxdh.HandshakeHdr) (c : Bytes) (gs : SM.GameState St Msg Bytes) : Bool :=
  match bhPartneredInnerBytes bobAccepted regIdA sessionHdr c with
  | some inner =>
    gs.trans.any (fun r => r.pos.sender == .A && bhWireInnerBytes r.ct == some inner)
  | none => false

/-- Computable check that `3 ‖ body` is a malformed or untyped `PreKeySignalMessage` that clean
`libsignal-cli recv` deterministically rejects for Bob (`PksmRejectedAt`). -/
def pksmRejectedForBob (bobAccepted : Bool) (hdr : SignalPqxdh.HandshakeHdr)
    (body : List (BitVec 8)) : Bool :=
  match pksmParse body with
  | none => true
  | some pm =>
    (pkToE? pm).isNone &&
    (!bobAccepted || pm.messageVersion != 4#8 ||
      pm.baseKey.serialize != djbKey (u8Vec 32 hdr.ekAPk))

/-- Computable check that `c` is a non-canonical tag-3 wire `3 ‖ body`
(`bhDecodePreKeyMsgE c = none`) that clean `libsignal-cli recv` deterministically rejects for Bob
(`PksmRejectedAt`). -/
def bhMalformedPreKeyForBob (bobAccepted : Bool) (hdr : SignalPqxdh.HandshakeHdr)
    (c : Bytes) : Bool :=
  match bhDecodePreKeyMsgE c with
  | some _ => false
  | none =>
    match c with
    | t :: body => t == wirePrekey && pksmRejectedForBob bobAccepted hdr body
    | [] => false

/-- Ciphertext injection filter for the binary-harness SM game (`DEV-PQ10`, `DEV-CLI14`,
`DEV-CLI21`, `DEV-LS5`): requires `c.length ≤ stdinCapBytes`, `shortCiphertext c`, and either
(i) a canonical tag-3 wire with inner payload length `< 2 ^ 32 - 2048` and `ratchetKeyAdmissible`,
(ii) a tag-2 whisper wire with `ratchetKeyAdmissible`, or
(iii) a non-canonical tag-3 wire whose body fails `pksmParse` or yields `pkToE? = none`. -/
def bhInjOK {Pt : Type} (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (c : Bytes) : Bool :=
  decide (c.length ≤ stdinCapBytes) &&
  shortCiphertext c &&
  match bhDecodePreKeyMsgE c with
  | some m =>
    decide (m.inner.length + 2048 < 2 ^ 32) && ratchetKeyAdmissible protoSignalCodec decT encT m.inner
  | none =>
    match c with
    | t :: body =>
      if t == wireWhisper then ratchetKeyAdmissible protoSignalCodec decT encT body
      else if t == wirePrekey then
        match pksmParse body with
        | none => true
        | some pm => (pkToE? pm).isNone
      else false
    | [] => false

/-- `SM.ConfigR` of a binary-harness instance: `configRefuseEarlyBobCorr` with injection filter
`bhInjOK`. -/
def bhConfigSpkS {Pt : Type} (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    {Msg : Type} : SM.ConfigR BinState Msg Bytes :=
  { configRefuseEarlyBobCorr decT encT with injOK := bhInjOK decT encT }

end CryptoVerification.E2E
