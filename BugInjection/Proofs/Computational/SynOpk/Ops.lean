/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.SynOpk.SpqrRecvGt
public import LibsignalBinary.Proofs.Cli.MainBridge8 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.Ratchet.LibsignalWireRoundTrip -- proof-setup: allow-public-import
import Computational.Proofs.SignalWireRoundTrip
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Correctness.Crypto
import LibsignalBinary.Proofs.CryptoGames.AEAD.CBCProof.CBCDec
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip

/-!
# Shared Model Operations & Helpers for `Synthetic/Bug{04,06,07}` (`SynOpk.Ops`)

Defines:
- `spqrRecvGtDom`: zero-`SampleNTT` SPQR `Ordering::Greater` domain (`spqrV1Init` + `spqrGtMsg`).
- `synOpkProtocolOps`: `cliProtocolOps` with `allowSampleNttExcuse := False`,
  `allowSignalMsgVerifyMac := True`, and `spqrRecvTerminates := spqrRecvGtDom`.
- `mkSynOpkHops`: constructs a `CliHrmModelOps` with vacuous `init`/`send`/`recv-whisper`
  domains, custom `decPrekeyDom`/`decPrekeyEval`, and the exact default `.gib2` budgets.
- Reusable `SessionTargetReady`, `SignalMessage.tryFrom`, and AES-CBC round-trip helpers.
-/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.SynOpk.Ops

open Arm64 (FsPath FsEntry)
open CryptoGames.AES256 (aes256Dec)
open CryptoGames.CBC (blockToBytesLE bytesToBlock bytesToBlock_blockToBytesLE)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  IdentityKey PublicKey ShaCompress SignalMessage aesCbcDecrypt aesCbcEncrypt currentVersion
  rustLenBound
)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoGames.LibsignalSM.Proofs.Correctness (aesCbcDecrypt_aesCbcEncrypt tryFrom_new)
open CryptoVerification.LibsignalAesCbc (bytesToKey)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (signalRoundTripShort_proto)
open CryptoVerification.LibsignalSpqrV1 (spqrV1Init)
open CryptoVerification.SignalSession (realCrypto realPqxdhPrims)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip (aes256Dec_aes256Enc)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliHrmModelOps DirChanges HrmEval)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  SessionTargetReady handshakeProcessPrekeyEval
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (evalTryDecryptWithState)
open LibsignalBinary.Proofs.Cli.MainDeps (hrmStackMax)
open LibsignalBinary.Proofs.Cli.MainBridge5 (
  bytesToKey_keyToBytes32 prostKey_len_one prostVarint_eq_encodeVarint prostVarint_len_one
  varintAux_len_le
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (defaultHrmModelOps)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliProtocolOps cliStoresSpqrOps)
open BugInjection.Proofs.Computational.SynOpk.SpqrRecvGt (spqrGtMsg)

/-- Zero-`SampleNTT` SPQR `Ordering::Greater` termination domain (`spqrV1Init` + `spqrGtMsg`). -/
@[expose] def spqrRecvGtDom (stBs msgBs : List (BitVec 8)) : Prop :=
  (∃ dir k, stBs = spqrV1Init realCrypto.F realPqxdhPrims.K dir k) ∧ msgBs = spqrGtMsg

/-- `CliProtocolModelOps` for `Synthetic/Bug{04,06,07}`: disables `SampleNTT` excuses while
enabling `verify_mac` and restricting `spqr::recv` to `spqrRecvGtDom`. -/
@[expose] noncomputable def synOpkProtocolOps : CliProtocolModelOps :=
  { cliProtocolOps with
    allowSampleNttExcuse := False
    allowSignalMsgVerifyMac := True
    spqrRecvTerminates := spqrRecvGtDom }

theorem synOpkProtocolOps_promoteMatch :
    synOpkProtocolOps.promoteMatch = cliProtocolOps.promoteMatch := rfl

theorem synOpkProtocolOps_promoteMatchingBounded :
    synOpkProtocolOps.promoteMatchingBounded = cliProtocolOps.promoteMatchingBounded := rfl

theorem synOpkProtocolOps_bobEval :
    synOpkProtocolOps.bobEval = cliProtocolOps.bobEval := rfl

/-- O(1) polymorphic bridge: `evalTryDecryptWithState` does not depend on `allowSampleNttExcuse`,
`allowSignalMsgVerifyMac`, or `spqrRecvTerminates`. -/
theorem evalTryDecryptWithState_synOpk
    (F : ShaCompress) (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    (sd : ProtoSessionData) (sm : SignalMessage) (msgType : CryptoGames.LibsignalSession.MessageType)
    (rName : List (BitVec 8)) (rDev32 : BitVec 32)
    (lName : List (BitVec 8)) (lDev32 : BitVec 32)
    (tape : List (BitVec 8)) :
    evalTryDecryptWithState F K synOpkProtocolOps sd sm msgType rName rDev32 lName lDev32 tape =
    evalTryDecryptWithState F K cliProtocolOps sd sm msgType rName rDev32 lName lDev32 tape :=
  rfl

/-- O(1) polymorphic bridge: `handshakeProcessPrekeyEval` does not depend on `allowSampleNttExcuse`,
`allowSignalMsgVerifyMac`, or `spqrRecvTerminates`. -/
theorem handshakeProcessPrekeyEval_synOpk
    (entries : FsPath → Option FsEntry) (pm : PreKeySignalMessage) (rName lName : List (BitVec 8))
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk : DirChanges)
    (curr : Option ProtoSessionData) :
    handshakeProcessPrekeyEval synOpkProtocolOps entries pm rName lName
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk curr =
    handshakeProcessPrekeyEval cliProtocolOps entries pm rName lName
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk curr :=
  rfl

/-- Closed HRM stack bound for `synOpkProtocolOps` and `cliStoresSpqrOps`. -/
@[expose] noncomputable def synOpkHrmStack : Nat :=
  hrmStackMax synOpkProtocolOps cliStoresSpqrOps

/-- Builds a `CliHrmModelOps` with vacuous `init`/`send`/`recv-whisper` domains, custom
`decPrekeyDom`/`decPrekeyEval`, and the default `.gib2` heap/stack budgets. -/
@[expose] noncomputable def mkSynOpkHops
    (decPrekeyDom : (FsPath → Option FsEntry) → PreKeySignalMessage →
      List (BitVec 8) → BitVec 8 → List (BitVec 8) → BitVec 8 →
      DirChanges → DirChanges → DirChanges → DirChanges → DirChanges → DirChanges → DirChanges →
      List (BitVec 8) → Prop)
    (decPrekeyEval : (FsPath → Option FsEntry) → PreKeySignalMessage →
      List (BitVec 8) → BitVec 8 → List (BitVec 8) → BitVec 8 →
      DirChanges → DirChanges → DirChanges → DirChanges → DirChanges → DirChanges → DirChanges →
      List (BitVec 8) →
      HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges × DirChanges × DirChanges × DirChanges)) :
    CliHrmModelOps :=
  { defaultHrmModelOps synOpkProtocolOps cliStoresSpqrOps synOpkHrmStack with
    initDom := fun _ _ _ _ _ _ _ _ _ _ => False
    encDom := fun _ _ _ _ _ _ _ _ _ _ => False
    decSignalDom := fun _ _ _ _ _ _ _ _ _ _ => False
    decPrekeyDom := decPrekeyDom
    decPrekeyEval := decPrekeyEval }

/-- Transfers `SessionTargetReady` from `cliProtocolOps` to `synOpkProtocolOps` whenever
every extracted `TripleRatchet` state satisfies `spqrRecvGtDom`. -/
theorem sessionTargetReady_to_synOpk
    {sd : ProtoSessionData} {pm : PreKeySignalMessage}
    {rName : List (BitVec 8)} {rDev : BitVec 8}
    {lName : List (BitVec 8)} {lDev : BitVec 8}
    {tape : List (BitVec 8)}
    (h : SessionTargetReady realCrypto.F realPqxdhPrims.K cliProtocolOps sd pm rName rDev lName lDev tape)
    (hgt : ∀ selfS tr, cliProtocolOps.trExtract sd selfS = .ok tr →
      spqrRecvGtDom tr.pqrState pm.message.pqRatchet) :
    SessionTargetReady realCrypto.F realPqxdhPrims.K synOpkProtocolOps sd pm rName rDev lName lDev tape := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  have htb := h.2.2.2.2.1
  refine ⟨htb.1, htb.2.1, htb.2.2.1, htb.2.2.2.1, htb.2.2.2.2.1, htb.2.2.2.2.2.1,
    htb.2.2.2.2.2.2.1, htb.2.2.2.2.2.2.2.1, htb.2.2.2.2.2.2.2.2.1, fun selfS tr htr => ?_⟩
  have ht := htb.2.2.2.2.2.2.2.2.2 selfS tr htr
  exact ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1, ht.2.2.2.2.2.2.1,
    ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.1, Or.inr (hgt selfS tr htr),
    ht.2.2.2.2.2.2.2.2.2.2⟩

/-- Short version-4 `SignalMessage.new` round-trips through `SignalMessage.tryFrom`. -/
theorem signalMessage_tryFrom_new_short (F : ShaCompress) (macKey : BitVec 256)
    (addrs : Option (List (BitVec 8))) (rk : PublicKey) (cnt prevCnt : BitVec 32)
    (ctext : List (BitVec 8)) (sId rId : IdentityKey) (pq : List (BitVec 8))
    (hpq : pq.length < rustLenBound)
    (haddrs : ∀ a, addrs = some a → a.length < rustLenBound)
    (hct : ctext.length < rustLenBound) :
    SignalMessage.tryFrom protoSignalCodec
      (SignalMessage.new F protoSignalCodec currentVersion macKey addrs rk cnt prevCnt ctext sId rId pq).serialized =
      .ok (SignalMessage.new F protoSignalCodec currentVersion macKey addrs rk cnt prevCnt ctext sId rId pq) :=
  tryFrom_new F currentVersion macKey addrs rk cnt prevCnt ctext sId rId pq
    (signalRoundTripShort_proto ⟨currentVersion, rk, cnt, prevCnt, pq, addrs⟩ ctext ⟨rfl, hpq, haddrs, hct⟩)

/-- AES-256-CBC round-trip at `realCrypto` / `bytesToKey` / `bytesToBlock`. -/
theorem aesCbcDecrypt_real_encrypt (ck : BitVec 256) (iv : BitVec 128) (pt : List (BitVec 8)) :
    aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 ck)) (bytesToBlock (blockToBytesLE iv))
      (aesCbcEncrypt realCrypto.E ck iv pt) = some pt := by
  rw [bytesToKey_keyToBytes32, bytesToBlock_blockToBytesLE]
  exact aesCbcDecrypt_aesCbcEncrypt aes256Dec_aes256Enc ck iv pt

/-- Single-byte AES-CBC ciphertext is exactly one 16-byte block. -/
theorem aesCbcEncrypt_len_1
    (E : CryptoGames.CBC.AesKey → CryptoGames.CBC.Block → CryptoGames.CBC.Block)
    (key : CryptoGames.CBC.AesKey) (iv : CryptoGames.CBC.Block) (b : BitVec 8) :
    (aesCbcEncrypt E key iv [b]).length = 16 := by
  unfold aesCbcEncrypt
  set v := (CryptoGames.CBC.cbcPkcs7EncryptOnly E 1).enc (key, iv) ⟨[b], rfl⟩
  have hv : v.toList.length = 1 := v.2
  cases h : v.toList with
  | nil => rw [h] at hv; cases hv
  | cons blk rest =>
    rw [h] at hv
    cases rest with
    | nil => simp [CryptoGames.CBC.blockToBytesLE]
    | cons _ _ => simp at hv

/-- Tight byte-length bound on `wirePrekey :: m.bytes` for short inner `SignalMessage` payloads. -/
theorem preKeyMessageFields_bytes_length_le (m : CryptoVerification.E2E.PreKeyMessageFields)
    (hin : m.inner.length ≤ 1024) :
    (CryptoVerification.E2E.wirePrekey :: m.bytes).length ≤
      CryptoVerification.SignalSession.stdinCapBytes := by
  have hdjb (t : Nat) (ht : 8 * t + 2 < 128) (v : List.Vector (BitVec 8) 32) :
      (CryptoGames.LibsignalSessionApi.Prost.bytesField t
        (some (CryptoVerification.E2E.djbKey v))).length ≤ 53 := by
    unfold CryptoGames.LibsignalSessionApi.Prost.bytesField
    rw [List.length_append, List.length_append, prostKey_len_one ht,
      show (CryptoVerification.E2E.djbKey v).length = 33 by simp [CryptoVerification.E2E.djbKey],
      prostVarint_len_one (by omega)]
    omega
  have hu32 (t : Nat) (ht : 8 * t < 128) (o : Option (BitVec 32)) :
      (CryptoGames.LibsignalSessionApi.Prost.uint32Field t o).length ≤ 11 := by
    cases o with
    | none => simp [CryptoGames.LibsignalSessionApi.Prost.uint32Field]
    | some v =>
      unfold CryptoGames.LibsignalSessionApi.Prost.uint32Field
      rw [List.length_append, prostKey_len_one (by omega),
        prostVarint_eq_encodeVarint (by have := v.isLt; omega)]
      have := varintAux_len_le 10 (BitVec.ofNat 64 v.toNat)
      unfold CryptoVerification.LibsignalProtoCodec.encodeVarint
      omega
  have h1 := hu32 1 (by omega) m.opkId
  have h2 := hdjb 2 (by omega) m.baseKey
  have h3 := hdjb 3 (by omega) m.idPub
  have h4 : (CryptoGames.LibsignalSessionApi.Prost.bytesField 4 (some m.inner)).length ≤
      m.inner.length + 11 := by
    unfold CryptoGames.LibsignalSessionApi.Prost.bytesField
    rw [List.length_append, List.length_append, prostKey_len_one (by omega),
      prostVarint_eq_encodeVarint (by omega)]
    have := varintAux_len_le 10 (BitVec.ofNat 64 m.inner.length)
    unfold CryptoVerification.LibsignalProtoCodec.encodeVarint
    omega
  have h5 := hu32 5 (by omega) (some m.regId)
  have h6 := hu32 6 (by omega) (some m.spkId)
  have h7 := hu32 7 (by omega) (some m.kpkId)
  have h8 : (CryptoGames.LibsignalSessionApi.Prost.bytesField 8
      (some (CryptoVerification.E2E.kyberKey m.kyberCt))).length ≤ 1580 := by
    unfold CryptoGames.LibsignalSessionApi.Prost.bytesField
    rw [List.length_append, List.length_append, prostKey_len_one (by omega),
      show (CryptoVerification.E2E.kyberKey m.kyberCt).length = 1569 by
        rw [CryptoVerification.E2E.kyberKey, List.length_cons, List.Vector.toList_length],
      prostVarint_eq_encodeVarint (by decide),
      show (CryptoVerification.LibsignalProtoCodec.encodeVarint (BitVec.ofNat 64 1569)).length = 2
        from rfl]
    omega
  have hcap : CryptoVerification.SignalSession.stdinCapBytes = 1048576 := rfl
  unfold CryptoVerification.E2E.PreKeyMessageFields.bytes
    CryptoGames.LibsignalSessionApi.ProtoPreKeySignalMessage.encode
  dsimp only
  rw [List.length_cons, List.length_cons]
  repeat rw [List.length_append]
  omega

/-- Generic byte-length bound on `SignalMessage.new` for short ciphertexts, PQ ratchets, and
serialized addresses (avoids unfolding `sha256Compress` or `aes256Enc`). -/
theorem signalMessage_new_serialized_len_le {F : ShaCompress} {ver : BitVec 8} {macK : BitVec 256}
    {addrs : Option (List (BitVec 8))} {rk : PublicKey} {ctr pctr : BitVec 32}
    {ctext pqMsg : List (BitVec 8)} {sIk rIk : IdentityKey}
    (hct : ctext.length ≤ 64) (hpq : pqMsg.length ≤ 64)
    (haddr : ∀ a, addrs = some a → a.length ≤ 128) :
    (SignalMessage.new F protoSignalCodec ver macK addrs rk ctr pctr ctext sIk rIk pqMsg).serialized.length ≤
      512 := by
  have hbf (t : Nat) (o : Option (List (BitVec 8))) (m : Nat)
      (hkt : (CryptoVerification.LibsignalProtoCodec.encodeKey t .lengthDelimited).length = 1)
      (ho : ∀ v, o = some v → v.length ≤ m) :
      (CryptoVerification.LibsignalProtoCodec.encodeBytesField t o).length ≤ m + 11 := by
    cases o with
    | none => simp [CryptoVerification.LibsignalProtoCodec.encodeBytesField]
    | some v =>
      unfold CryptoVerification.LibsignalProtoCodec.encodeBytesField
        CryptoVerification.LibsignalProtoCodec.encodeVarint
      rw [List.length_append, List.length_append, hkt]
      have := varintAux_len_le 10 (BitVec.ofNat 64 v.length)
      have := ho v rfl
      omega
  have huf (t : Nat) (o : Option (BitVec 32))
      (hkt : (CryptoVerification.LibsignalProtoCodec.encodeKey t .varint).length = 1) :
      (CryptoVerification.LibsignalProtoCodec.encodeUint32Field t o).length ≤ 11 := by
    cases o with
    | none => simp [CryptoVerification.LibsignalProtoCodec.encodeUint32Field]
    | some v =>
      unfold CryptoVerification.LibsignalProtoCodec.encodeUint32Field
        CryptoVerification.LibsignalProtoCodec.encodeVarint
      rw [List.length_append, hkt]
      have := varintAux_len_le 10 (v.zeroExtend 64)
      omega
  unfold SignalMessage.new CryptoGames.LibsignalSession.computeMac
    CryptoGames.HMAC.hmacSha256Trunc8
  rw [List.length_append]
  have hmac_len := List.length_take_le 8
    (CryptoGames.HMAC.hmacWith F (keyToBytes32 macK)
      ((CryptoGames.LibsignalSession.macIds sIk rIk).toList ++
        CryptoGames.LibsignalSession.serializeContent protoSignalCodec ver rk ctr pctr ctext pqMsg addrs))
  have hsc : (CryptoGames.LibsignalSession.serializeContent protoSignalCodec ver rk ctr pctr
      ctext pqMsg addrs).length ≤ 400 := by
    unfold CryptoGames.LibsignalSession.serializeContent protoSignalCodec
    dsimp only
    rw [List.length_cons]
    simp only [CryptoVerification.LibsignalProtoCodec.encode, List.length_append]
    have := hbf 1 (some rk.serialize) 33 (by decide) (by rintro _ ⟨rfl⟩; simp [PublicKey.serialize])
    have := huf 2 (some ctr) (by decide)
    have := huf 3 (some pctr) (by decide)
    have := hbf 4 (some ctext) 64 (by decide) (by rintro _ ⟨rfl⟩; exact hct)
    have := hbf 5 (if pqMsg.isEmpty then none else some pqMsg) 64 (by decide)
      (by intro v hv; cases pqMsg.isEmpty <;> simp_all)
    have := hbf 6 addrs 128 (by decide) haddr
    omega
  omega

end BugInjection.Proofs.Computational.SynOpk.Ops
