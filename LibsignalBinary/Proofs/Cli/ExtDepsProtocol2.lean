/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout -- proof-setup: allow-public-import

/-!
# External `Protocol` Callee `AbiSpec`s — Part 2 (`Cli.ExtDepsProtocol2`)

Layout-independent (`pl : LinkPlacement`) AArch64 `AbiSpec` contracts for `SessionState` and
`SessionRecord` callees invoked by `Cli/Handshake*.lean` and `Cli/Ratchet*.lean` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.ExtDepsProtocol2

open Arm64
open Carbon (
  SepProp Dfrac AbiSpec ptsTo ptsToUninit
)
open CryptoGames.LibsignalSession (
  SignalProtocolError PublicKey IdentityKey KeyPair ChainKey
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own PublicKeyAt IdentityKeyAt KeyPairAt ChainKeyAt
  ProtoChainData ProtoPendingPreKeyData ProtoPendingKyberData ProtoSessionData
  SessionStructureOwn SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  decodeIdentityKey BoxSliceRegsOwn
  LocalIkResultOwn RemoteIkResultOwn PromoteMatchingResultOwn UnackItemsResultOwn
)

/-! ## 1. `SessionState` `AbiSpec`s -/

/-- Pure result of `SessionState::new(ver, our_ik, their_ik, rk, alice_base_key, pq_state)`. -/
@[expose] def protoSessionNew (ver : BitVec 8) (ourIk theirIk : IdentityKey)
    (rk : List (BitVec 8)) (aliceBaseKey : PublicKey) (pqState : List (BitVec 8)) :
    ProtoSessionData :=
  { localIdentityPublic := ourIk.serialize
    remoteIdentityPublic := theirIk.serialize
    rootKey := rk
    receiverChains := []
    aliceBaseKey := aliceBaseKey.serialize
    pqRatchetState := pqState
    senderChain := none
    pendingPreKey := none
    pendingKyberPreKey := none
    sessionVersion := ver.zeroExtend 32
    previousCounter := 0#32
    remoteRegistrationId := 0#32
    localRegistrationId := 0#32 }

/-- `SessionState::new(ver @ w0, ourIk @ x1, theirIk @ x2, rk @ x3, baseKey @ x4, pqVec @ x5, sret @ x8)`. -/
@[expose] def sessionStateNewSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr ourIkPtr theirIkPtr rkPtr baseKeyPtr pqVecPtr : BitVec 64)
    (dqOik dqTik dqRk dqBk : Dfrac)
    (ver : BitVec 8) (ourIk theirIk : IdentityKey) (rk : List (BitVec 8))
    (baseKey : PublicKey) (pqState : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0.truncate 8 = ver ∧
      rb.x1 = ourIkPtr ∧ rb.x2 = theirIkPtr ∧ rb.x3 = rkPtr ∧
      rb.x4 = baseKeyPtr ∧ rb.x5 = pqVecPtr ∧
      rk.length = 32 ∧ rkPtr.toNat + 32 ≤ 2 ^ 64 ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 344 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 344 ∗
    IdentityKeyAt ourIkPtr dqOik ourIk ∗
    IdentityKeyAt theirIkPtr dqTik theirIk ∗
    ptsTo rkPtr dqRk rk ∗
    PublicKeyAt baseKeyPtr dqBk baseKey ∗
    RustVecU8Own block pqVecPtr .full pqState ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      SessionStructureOwn block sretPtr .full
        (protoSessionNew ver ourIk theirIk rk baseKey pqState) ∗
      IdentityKeyAt ourIkPtr dqOik ourIk ∗
      IdentityKeyAt theirIkPtr dqTik theirIk ∗
      ptsTo rkPtr dqRk rk ∗
      PublicKeyAt baseKeyPtr dqBk baseKey ∗
      ptsToUninit pqVecPtr 24 ∗
      heap pa sa

@[simp] theorem sessionStateNewSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr ourIkPtr theirIkPtr rkPtr baseKeyPtr pqVecPtr : BitVec 64)
    (dqOik dqTik dqRk dqBk : Dfrac)
    (ver : BitVec 8) (ourIk theirIk : IdentityKey) (rk : List (BitVec 8))
    (baseKey : PublicKey) (pqState : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (sessionStateNewSpec heap block sretPtr ourIkPtr theirIkPtr rkPtr baseKeyPtr pqVecPtr
      dqOik dqTik dqRk dqBk ver ourIk theirIk rk baseKey pqState pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem sessionStateNewSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr ourIkPtr theirIkPtr rkPtr baseKeyPtr pqVecPtr : BitVec 64)
    (dqOik dqTik dqRk dqBk : Dfrac)
    (ver : BitVec 8) (ourIk theirIk : IdentityKey) (rk : List (BitVec 8))
    (baseKey : PublicKey) (pqState : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (sessionStateNewSpec heap block sretPtr ourIkPtr theirIkPtr rkPtr baseKeyPtr pqVecPtr
      dqOik dqTik dqRk dqBk ver ourIk theirIk rk baseKey pqState pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `SessionState::with_receiver_chain(selfPtr @ x0, theirEk @ x1, ck @ x2, sret @ x8 : 344 B)`. -/
@[expose] def sessionStateWithReceiverChainSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr theirEkPtr ckPtr : BitVec 64) (dqEk dqCk : Dfrac)
    (sd : ProtoSessionData) (theirEk : PublicKey) (ck : ChainKey)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = selfPtr ∧ rb.x1 = theirEkPtr ∧ rb.x2 = ckPtr ∧
      sd.receiverChains.length ≤ 5 ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 344 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 344 ∗
    SessionStructureOwn block selfPtr .full sd ∗
    PublicKeyAt theirEkPtr dqEk theirEk ∗
    ChainKeyAt ckPtr dqCk ck ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let newRc : ProtoChainData :=
      { senderRatchetKey := theirEk.serialize
        senderRatchetKeyPrivate := []
        messageKeys := []
        chainKey := some (.ofChainKey ck) }
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      SessionStructureOwn block sretPtr .full
        { sd with receiverChains := (sd.receiverChains ++ [newRc]).drop
                    ((sd.receiverChains.length + 1) - 5) } ∗
      ptsToUninit selfPtr 344 ∗
      PublicKeyAt theirEkPtr dqEk theirEk ∗
      ChainKeyAt ckPtr dqCk ck ∗
      heap pa sa

@[simp] theorem sessionStateWithReceiverChainSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr theirEkPtr ckPtr : BitVec 64) (dqEk dqCk : Dfrac)
    (sd : ProtoSessionData) (theirEk : PublicKey) (ck : ChainKey) (pa sa pn sln sn : Nat) :
    (sessionStateWithReceiverChainSpec heap block sretPtr selfPtr theirEkPtr ckPtr
      dqEk dqCk sd theirEk ck pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem sessionStateWithReceiverChainSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr theirEkPtr ckPtr : BitVec 64) (dqEk dqCk : Dfrac)
    (sd : ProtoSessionData) (theirEk : PublicKey) (ck : ChainKey) (pa sa pn sln sn : Nat) :
    (sessionStateWithReceiverChainSpec heap block sretPtr selfPtr theirEkPtr ckPtr
      dqEk dqCk sd theirEk ck pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `SessionState::with_sender_chain(selfPtr @ x0, ourKp @ x1, ck @ x2, sret @ x8 : 344 B)`. -/
@[expose] def sessionStateWithSenderChainSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr ourKpPtr ckPtr : BitVec 64) (dqKp dqCk : Dfrac)
    (sd : ProtoSessionData) (ourKp : KeyPair) (ck : ChainKey)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = selfPtr ∧ rb.x1 = ourKpPtr ∧ rb.x2 = ckPtr ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 344 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 344 ∗
    SessionStructureOwn block selfPtr .full sd ∗
    KeyPairAt ourKpPtr dqKp ourKp ∗
    ChainKeyAt ckPtr dqCk ck ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let newSc : ProtoChainData :=
      { senderRatchetKey := ourKp.publicKey.serialize
        senderRatchetKeyPrivate := ourKp.privateKey.bytes.toList
        messageKeys := []
        chainKey := some (.ofChainKey ck) }
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      SessionStructureOwn block sretPtr .full { sd with senderChain := some newSc } ∗
      ptsToUninit selfPtr 344 ∗
      KeyPairAt ourKpPtr dqKp ourKp ∗
      ChainKeyAt ckPtr dqCk ck ∗
      heap pa sa

@[simp] theorem sessionStateWithSenderChainSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr ourKpPtr ckPtr : BitVec 64) (dqKp dqCk : Dfrac)
    (sd : ProtoSessionData) (ourKp : KeyPair) (ck : ChainKey) (pa sa pn sln sn : Nat) :
    (sessionStateWithSenderChainSpec heap block sretPtr selfPtr ourKpPtr ckPtr
      dqKp dqCk sd ourKp ck pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem sessionStateWithSenderChainSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr ourKpPtr ckPtr : BitVec 64) (dqKp dqCk : Dfrac)
    (sd : ProtoSessionData) (ourKp : KeyPair) (ck : ChainKey) (pa sa pn sln sn : Nat) :
    (sessionStateWithSenderChainSpec heap block sretPtr selfPtr ourKpPtr ckPtr
      dqKp dqCk sd ourKp ck pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `SessionState::local_identity_key(selfPtr @ x0, sret @ x8 : 56 B)`. -/
@[expose] def sessionStateLocalIkSpec (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = selfPtr ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 56 ≤ 2 ^ 64 ∧
      sd.localIdentityPublic.length < 2 ^ 63⌝ ∗
    ptsToUninit sretPtr 56 ∗ SessionStructureOwn block selfPtr dq sd
  post := fun _ _ =>
    LocalIkResultOwn block sretPtr .full (decodeIdentityKey sd.localIdentityPublic) ∗
    SessionStructureOwn block selfPtr dq sd

@[simp] theorem sessionStateLocalIkSpec_frameX16 (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (sn : Nat) :
    (sessionStateLocalIkSpec block sretPtr selfPtr dq sd sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem sessionStateLocalIkSpec_frameX30 (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (sn : Nat) :
    (sessionStateLocalIkSpec block sretPtr selfPtr dq sd sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `SessionState::remote_identity_key(selfPtr @ x0, sret @ x8 : 56 B)`. -/
@[expose] def sessionStateRemoteIkSpec (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = selfPtr ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 56 ≤ 2 ^ 64 ∧
      sd.remoteIdentityPublic.length < 2 ^ 63⌝ ∗
    ptsToUninit sretPtr 56 ∗ SessionStructureOwn block selfPtr dq sd
  post := fun _ _ =>
    let res : Except SignalProtocolError (Option IdentityKey) :=
      if sd.remoteIdentityPublic.isEmpty then .ok none
      else (decodeIdentityKey sd.remoteIdentityPublic).map some
    RemoteIkResultOwn block sretPtr .full res ∗
    SessionStructureOwn block selfPtr dq sd

@[simp] theorem sessionStateRemoteIkSpec_frameX16 (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (sn : Nat) :
    (sessionStateRemoteIkSpec block sretPtr selfPtr dq sd sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem sessionStateRemoteIkSpec_frameX30 (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (sn : Nat) :
    (sessionStateRemoteIkSpec block sretPtr selfPtr dq sd sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `SessionState::set_unacknowledged_pre_key_message(self @ x0, opkTag @ w1, opkId @ w2,
spkId @ w3, baseKey @ x4, tvSec @ x5, tvNsec @ w6)`. -/
@[expose] def sessionStateSetUnackPreKeyMsgSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (selfPtr baseKeyPtr : BitVec 64) (dqBk : Dfrac)
    (sd : ProtoSessionData) (opkId : Option (BitVec 32)) (spkId : BitVec 32)
    (baseKey : PublicKey) (tvSec : BitVec 64) (tvNsec : BitVec 32)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧
      (match opkId with
       | none => rb.x1.truncate 32 = 0#32
       | some id => rb.x1.truncate 32 = 1#32 ∧ rb.x2.truncate 32 = id) ∧
      rb.x3.truncate 32 = spkId ∧ rb.x4 = baseKeyPtr ∧
      rb.x5 = tvSec ∧ rb.x6.truncate 32 = tvNsec ∧
      tvSec.toNat < 2 ^ 63 ∧ tvNsec.toNat < 1000000000 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    SessionStructureOwn block selfPtr .full sd ∗
    PublicKeyAt baseKeyPtr dqBk baseKey ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let ppk : ProtoPendingPreKeyData :=
      { baseKey := baseKey.serialize
        preKeyId := opkId
        timestamp := tvSec
        signedPreKeyId := spkId }
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      SessionStructureOwn block selfPtr .full { sd with pendingPreKey := some ppk } ∗
      PublicKeyAt baseKeyPtr dqBk baseKey ∗
      heap pa sa

@[simp] theorem sessionStateSetUnackPreKeyMsgSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr baseKeyPtr : BitVec 64) (dqBk : Dfrac)
    (sd : ProtoSessionData) (opkId : Option (BitVec 32)) (spkId : BitVec 32)
    (baseKey : PublicKey) (tvSec : BitVec 64) (tvNsec : BitVec 32) (pa sa pn sln sn : Nat) :
    (sessionStateSetUnackPreKeyMsgSpec heap block selfPtr baseKeyPtr dqBk sd opkId spkId
      baseKey tvSec tvNsec pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem sessionStateSetUnackPreKeyMsgSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr baseKeyPtr : BitVec 64) (dqBk : Dfrac)
    (sd : ProtoSessionData) (opkId : Option (BitVec 32)) (spkId : BitVec 32)
    (baseKey : PublicKey) (tvSec : BitVec 64) (tvNsec : BitVec 32) (pa sa pn sln sn : Nat) :
    (sessionStateSetUnackPreKeyMsgSpec heap block selfPtr baseKeyPtr dqBk sd opkId spkId
      baseKey tvSec tvNsec pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `SessionState::set_unacknowledged_kyber_pre_key_id`
(`rfl`-aligned with `Protocol.SessionMutators.setUnackKyberPreKeyIdSpec`). -/
@[expose] def setUnackKyberPreKeyIdSpec (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (sd : ProtoSessionData) (p : ProtoPendingKyberData)
    (preKeyId : BitVec 32) : AbiSpec :=
  { stackNeed := 0
    pre := fun rb =>
      ⌜rb.x0 = selfPtr ∧ rb.x1.truncate 32 = preKeyId ∧ sd.pendingKyberPreKey = some p⌝ ∗
      SessionStructureOwn block selfPtr .full sd
    post := fun _ _ =>
      SessionStructureOwn block selfPtr .full
        { sd with pendingKyberPreKey := some { p with preKeyId := preKeyId } } }

@[simp] theorem setUnackKyberPreKeyIdSpec_frameX16 (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (sd : ProtoSessionData) (p : ProtoPendingKyberData) (id : BitVec 32) :
    (setUnackKyberPreKeyIdSpec block selfPtr sd p id).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem setUnackKyberPreKeyIdSpec_frameX30 (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (sd : ProtoSessionData) (p : ProtoPendingKyberData) (id : BitVec 32) :
    (setUnackKyberPreKeyIdSpec block selfPtr sd p id).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `SessionState::set_kyber_ciphertext`
(`rfl`-aligned with `Protocol.SessionMutators.setKyberCiphertextSpec`). -/
@[expose] def setKyberCiphertextSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (sd : ProtoSessionData) (ct : List (BitVec 8))
    (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec :=
  { stackNeed := 48 + freeStackNeed
    pre := fun rb =>
      ⌜rb.x0 = selfPtr⌝ ∗
      SessionStructureOwn block selfPtr .full sd ∗
      BoxSliceRegsOwn block rb.x1 rb.x2 ct ∗
      heap physAvail slotsAvail
    post := fun _ _ =>
      SessionStructureOwn block selfPtr .full
        { sd with pendingKyberPreKey := some { ciphertext := ct, preKeyId := 0xffffffff#32 } } ∗
      heap physAvail slotsAvail }

@[simp] theorem setKyberCiphertextSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (sd : ProtoSessionData)
    (ct : List (BitVec 8)) (pa sa fn : Nat) :
    (setKyberCiphertextSpec heap block selfPtr sd ct pa sa fn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem setKyberCiphertextSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (sd : ProtoSessionData)
    (ct : List (BitVec 8)) (pa sa fn : Nat) :
    (setKyberCiphertextSpec heap block selfPtr sd ct pa sa fn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `SessionState::clear_unacknowledged_pre_key_message`
(`rfl`-aligned with `Protocol.SessionMutators.clearUnackPreKeyMsgSpec`). -/
@[expose] def clearUnackPreKeyMsgSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (sd : ProtoSessionData) (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec :=
  { stackNeed := 32 + freeStackNeed
    pre := fun rb =>
      ⌜rb.x0 = selfPtr⌝ ∗ SessionStructureOwn block selfPtr .full sd ∗ heap physAvail slotsAvail
    post := fun _ _ =>
      SessionStructureOwn block selfPtr .full
        { sd with pendingPreKey := none, pendingKyberPreKey := none } ∗
      heap physAvail slotsAvail }

@[simp] theorem clearUnackPreKeyMsgSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (sd : ProtoSessionData)
    (pa sa fn : Nat) :
    (clearUnackPreKeyMsgSpec heap block selfPtr sd pa sa fn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem clearUnackPreKeyMsgSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (sd : ProtoSessionData)
    (pa sa fn : Nat) :
    (clearUnackPreKeyMsgSpec heap block selfPtr sd pa sa fn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `SessionState::unacknowledged_pre_key_message_items(selfPtr @ x0, sret @ x8 : 88 B)`. -/
@[expose] def sessionStateUnackItemsSpec (block : BitVec 64 → Nat → SepProp)
    (unackEval : ProtoSessionData → Option (Option (Option (BitVec 32) × Option (BitVec 32) ×
      BitVec 64 × BitVec 32 × PublicKey × Option (List (BitVec 8)) × BitVec 32)))
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData)
    (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = selfPtr ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
      (∀ p, sd.pendingPreKey = some p → p.timestamp.toNat < 2 ^ 63)⌝ ∗
    ptsToUninit sretPtr 0x58 ∗ SessionStructureOwn block selfPtr dq sd
  post := fun _ _ =>
    (match unackEval sd with
     | none => UnackItemsResultOwn sretPtr none ∗ SessionStructureOwn block selfPtr dq sd
     | some none => UnackItemsResultOwn sretPtr (some none) ∗ SessionStructureOwn block selfPtr dq sd
     | some (some (opkId, kpkId, tvSec, tvNsec, bk, none, spkId)) =>
       UnackItemsResultOwn sretPtr
         (some (some ⟨opkId, kpkId, tvSec, tvNsec, bk, none, spkId⟩)) ∗
       SessionStructureOwn block selfPtr dq sd
     | some (some (opkId, kpkId, tvSec, tvNsec, bk, some ctBs, spkId)) =>
       ∃ₛ ctPtr : BitVec 64, ∃ₛ dqCt : Dfrac, ∃ₛ restore : SepProp,
         UnackItemsResultOwn sretPtr
           (some (some ⟨opkId, kpkId, tvSec, tvNsec, bk, some (ctPtr, ctBs), spkId⟩)) ∗
         ptsTo ctPtr dqCt ctBs ∗
         restore ∗
         ((ptsTo ctPtr dqCt ctBs ∗ restore) -∗ SessionStructureOwn block selfPtr dq sd))

@[simp] theorem sessionStateUnackItemsSpec_frameX16 (block : BitVec 64 → Nat → SepProp)
    (unackEval : ProtoSessionData → Option (Option (Option (BitVec 32) × Option (BitVec 32) ×
      BitVec 64 × BitVec 32 × PublicKey × Option (List (BitVec 8)) × BitVec 32)))
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (sn : Nat) :
    (sessionStateUnackItemsSpec block unackEval sretPtr selfPtr dq sd sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem sessionStateUnackItemsSpec_frameX30 (block : BitVec 64 → Nat → SepProp)
    (unackEval : ProtoSessionData → Option (Option (Option (BitVec 32) × Option (BitVec 32) ×
      BitVec 64 × BitVec 32 × PublicKey × Option (List (BitVec 8)) × BitVec 32)))
    (sretPtr selfPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (sn : Nat) :
    (sessionStateUnackItemsSpec block unackEval sretPtr selfPtr dq sd sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 2. `SessionRecord` `AbiSpec`s -/

/-- `SessionRecord::set_session_state`
(`rfl`-aligned with `Protocol.SessionMutators.setSessionStateRawSpec`). -/
@[expose] def setSessionStateRawSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (recPtr srcStatePtr : BitVec 64)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (newSd : ProtoSessionData)
    (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec :=
  { stackNeed := 160 + freeStackNeed
    pre := fun rb =>
      ⌜rb.x0 = recPtr ∧ rb.x1 = srcStatePtr⌝ ∗
      SessionRecordRawOwn block recPtr .full prev curr ∗
      SessionStructureOwn block srcStatePtr .full newSd ∗
      heap physAvail slotsAvail
    post := fun _ _ =>
      SessionRecordRawOwn block recPtr .full prev (some newSd) ∗
      ptsToUninit srcStatePtr 344 ∗
      heap physAvail slotsAvail }

@[simp] theorem setSessionStateRawSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (recPtr srcStatePtr : BitVec 64)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (newSd : ProtoSessionData)
    (pa sa fn : Nat) :
    (setSessionStateRawSpec heap block recPtr srcStatePtr prev curr newSd pa sa fn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem setSessionStateRawSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (recPtr srcStatePtr : BitVec 64)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (newSd : ProtoSessionData)
    (pa sa fn : Nat) :
    (setSessionStateRawSpec heap block recPtr srcStatePtr prev curr newSd pa sa fn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `SessionRecord::promote_state(recPtr @ x0, srcStatePtr @ x1)`: archives `curr` if `Some`
and installs `some newSd`. -/
@[expose] def sessionRecordPromoteStateSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (promotePrev : List (List (BitVec 8)) → Option ProtoSessionData → List (List (BitVec 8)))
    (archiveCurrBounded : Option ProtoSessionData → Prop)
    (recPtr srcStatePtr : BitVec 64)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (newSd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = recPtr ∧ rb.x1 = srcStatePtr ∧
      recPtr ≠ 0#64 ∧ recPtr.toNat % 8 = 0 ∧ archiveCurrBounded curr ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    SessionRecordRawOwn block recPtr .full prev curr ∗
    SessionStructureOwn block srcStatePtr .full newSd ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      SessionRecordRawOwn block recPtr .full (promotePrev prev curr) (some newSd) ∗
      ptsToUninit srcStatePtr 344 ∗
      heap pa sa

@[simp] theorem sessionRecordPromoteStateSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (promotePrev : List (List (BitVec 8)) → Option ProtoSessionData → List (List (BitVec 8)))
    (acb : Option ProtoSessionData → Prop)
    (recPtr srcStatePtr : BitVec 64) (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) (newSd : ProtoSessionData) (pa sa pn sln sn : Nat) :
    (sessionRecordPromoteStateSpec heap block promotePrev acb recPtr srcStatePtr prev curr newSd
      pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem sessionRecordPromoteStateSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (promotePrev : List (List (BitVec 8)) → Option ProtoSessionData → List (List (BitVec 8)))
    (acb : Option ProtoSessionData → Prop)
    (recPtr srcStatePtr : BitVec 64) (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) (newSd : ProtoSessionData) (pa sa pn sln sn : Nat) :
    (sessionRecordPromoteStateSpec heap block promotePrev acb recPtr srcStatePtr prev curr newSd
      pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `SessionRecord::promote_old_session(recPtr @ x0, idx @ x1, srcStatePtr @ x2)`. -/
@[expose] def sessionRecordPromoteOldSessionSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (promoteOld : List (List (BitVec 8)) → Option ProtoSessionData → Nat → List (List (BitVec 8)))
    (archiveCurrBounded : Option ProtoSessionData → Prop)
    (recPtr srcStatePtr : BitVec 64) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (idx : Nat) (newSd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = recPtr ∧ rb.x1 = BitVec.ofNat 64 idx ∧ rb.x2 = srcStatePtr ∧ idx < prev.length ∧
      recPtr ≠ 0#64 ∧ recPtr.toNat % 8 = 0 ∧ archiveCurrBounded curr ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    SessionRecordRawOwn block recPtr .full prev curr ∗
    SessionStructureOwn block srcStatePtr .full newSd ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      SessionRecordRawOwn block recPtr .full (promoteOld prev curr idx) (some newSd) ∗
      ptsToUninit srcStatePtr 344 ∗
      heap pa sa

@[simp] theorem sessionRecordPromoteOldSessionSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (promoteOld : List (List (BitVec 8)) → Option ProtoSessionData → Nat → List (List (BitVec 8)))
    (acb : Option ProtoSessionData → Prop)
    (recPtr srcStatePtr : BitVec 64) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (idx : Nat) (newSd : ProtoSessionData) (pa sa pn sln sn : Nat) :
    (sessionRecordPromoteOldSessionSpec heap block promoteOld acb recPtr srcStatePtr prev curr idx newSd
      pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem sessionRecordPromoteOldSessionSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (promoteOld : List (List (BitVec 8)) → Option ProtoSessionData → Nat → List (List (BitVec 8)))
    (acb : Option ProtoSessionData → Prop)
    (recPtr srcStatePtr : BitVec 64) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (idx : Nat) (newSd : ProtoSessionData) (pa sa pn sln sn : Nat) :
    (sessionRecordPromoteOldSessionSpec heap block promoteOld acb recPtr srcStatePtr prev curr idx newSd
      pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `SessionRecord::promote_matching_session(recPtr @ x0, ver @ w1, baseKey @ x2/x3, sret @ x8 : 16 B)`. -/
@[expose] def sessionRecordPromoteMatchingSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (promoteMatch : List (List (BitVec 8)) → Option ProtoSessionData → Nat → List (BitVec 8) →
      Option (Bool × List (List (BitVec 8)) × Option ProtoSessionData))
    (promoteMatchingBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop)
    (sretPtr recPtr bkPtr : BitVec 64) (dqBk : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (ver : Nat) (bkBs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = recPtr ∧ rb.x1 = BitVec.ofNat 64 ver ∧
      rb.x2 = bkPtr ∧ rb.x3 = BitVec.ofNat 64 bkBs.length ∧
      ver < 2 ^ 63 ∧ bkBs.length < 2 ^ 63 ∧
      recPtr ≠ 0#64 ∧ recPtr.toNat % 8 = 0 ∧ promoteMatchingBounded prev curr ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 16 ≤ 2 ^ 64 ∧
      bkPtr.toNat + bkBs.length ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 16 ∗
    SessionRecordRawOwn block recPtr .full prev curr ∗
    ptsTo bkPtr dqBk bkBs ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      (match promoteMatch prev curr ver bkBs with
       | some (matched, prev', curr') =>
         PromoteMatchingResultOwn sretPtr (some matched) ∗
         SessionRecordRawOwn block recPtr .full prev' curr'
       | none =>
         ∃ₛ prev' : List (List (BitVec 8)), ∃ₛ curr' : Option ProtoSessionData,
           PromoteMatchingResultOwn sretPtr none ∗
           SessionRecordRawOwn block recPtr .full prev' curr') ∗
      ptsTo bkPtr dqBk bkBs ∗
      heap pa sa

@[simp] theorem sessionRecordPromoteMatchingSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (promoteMatch : List (List (BitVec 8)) → Option ProtoSessionData → Nat → List (BitVec 8) →
      Option (Bool × List (List (BitVec 8)) × Option ProtoSessionData))
    (pmb : List (List (BitVec 8)) → Option ProtoSessionData → Prop)
    (sretPtr recPtr bkPtr : BitVec 64) (dqBk : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (ver : Nat) (bkBs : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (sessionRecordPromoteMatchingSpec heap block promoteMatch pmb sretPtr recPtr bkPtr dqBk
      prev curr ver bkBs pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem sessionRecordPromoteMatchingSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (promoteMatch : List (List (BitVec 8)) → Option ProtoSessionData → Nat → List (BitVec 8) →
      Option (Bool × List (List (BitVec 8)) × Option ProtoSessionData))
    (pmb : List (List (BitVec 8)) → Option ProtoSessionData → Prop)
    (sretPtr recPtr bkPtr : BitVec 64) (dqBk : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (ver : Nat) (bkBs : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (sessionRecordPromoteMatchingSpec heap block promoteMatch pmb sretPtr recPtr bkPtr dqBk
      prev curr ver bkBs pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

end LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
