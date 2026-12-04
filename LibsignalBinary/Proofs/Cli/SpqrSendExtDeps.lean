/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.HkdfSalt -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSignalMessage -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalTripleRatchetRepr -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.CbcDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.TightSize -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight -- proof-setup: allow-public-import

/-!
# Crypto/Protocol Callee Contracts, Entrypoint Specs, & `CliSpqrSendExtDeps` (`Cli.SpqrSendExtDeps`)

Defines external `Crypto` ML-KEM-768 incremental `AbiSpec`s, `Protocol` symmetric-ratchet &
`SignalMessage::new` `AbiSpec`s, `alloc::fmt` error formatting, the headline `spqrSendCoinsSpec`
and `otrEncryptCoinsSpec` `AbiSpec`s, and the `CliSpqrSendExtDeps` hypothesis bundle for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendExtDeps

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac AbiSpec AbiCallOk MachineRegs Reaches StackBelow emp ptsTo ptsToU8 ptsToU32 ptsToUninit regsOwn)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.AES256 (aes256Enc)
open CryptoGames.CBC (blockToBytesLE)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (Salt bytesToKey32)
open CryptoGames.MLKEM (Mlkem768FromSeedTerminates Mlkem768Encaps1Terminates)
open CryptoGames.Ratchet (chainHmac chainKeySeed)
open CryptoGames.LibsignalSession (ShaCompress PublicKey IdentityKey ChainKey MessageKeyGenerator MessageKeys SignalProtocolError SignalMessage OutgoingTripleRatchet aesCbcEncrypt)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalTripleRatchetRepr (UuidParser serviceIdParse addrBytes uuidTryParse)
open CryptoVerification.LibsignalSpqrV1 (Epoch Authenticator PolyEncoder PolyDecoder EncodingError Chunk Chain ChainPB VersionNegotiationPB EpochSecret Message Error V1State States spqrPolyApi spqrAuthApi spqrDeps spqrHkdfWith spqrV1 send sendPanicsPureB sendPanicsB MlKem)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own OptVecU8Own PublicKeyAt IdentityKeyAt ChainKeyAt ProtocolAddressOwn OutgoingTripleRatchetOwn SignalMessageResultOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Crypto.Spec (CryptoSampleNttPlacement)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (AesHwStorageInv featuresAesStorageSym)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDefs (aes256CbcEncryptSpec)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open CryptoVerification.SpqrV1Sync.SendTotal (EncWF BOkTight)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (spqrDecodeStateSym spqrChainFromVnSym spqrStatesFromPbSym spqrStatesIntoPbSym spqrHeaderSentSendEkChunkSym spqrAuthUpdateSym spqrAuthMacHdrSym spqrEkRecvCt1SampledSendCt1ChunkSym spqrCt1RecvSendEkChunkSym spqrMessageSerializeSym spqrCt2SampledSendCt2ChunkSym spqrChainFromPbSym spqrChainIntoPbSym spqrChainSendKeySym spqrChainAddEpochSym spqrHkdfToVecSym spqrErrorFmtSym spqrPolyEncoderNextChunkSym spqrPolyEncoderEncodeBytesSym mlkemFromSeedSym mlkemEncaps1Sym chainKeyMessageKeysSym chainKeyNextChainKeySym messageKeyGenGenerateKeysSym signalMessageNewSym aes256CbcEncryptSym allocFormatInnerSym)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrErrorOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (SendResultOwn SpqrSendSampleNttTerminates SampleNttStuckPost)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (TopStateTight)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (coinsTapePad spqrSendTapeAfter spqrDecodeStateSpec statesFromPbSpec statesIntoPbSpec polyEncoderNextChunkPtrSpec sendChunkSingleSpec sendChunkBraidSpec authUpdateCallSpec authMacHdrCallSpec polyEncoderEncodeBytesCallSpec hkdfToVecCallSpec chainFromPbSpec chainIntoPbSpec chainFromVnCallSpec chainAddEpochCallSpec chainSendKeyCallSpec messageSerializeCallSpec)

/-! ## 3. External `Crypto` ML-KEM-768 Incremental Callee Contracts -/

/-- `KeyPairCompressedBytes::from_seed(&seed @ x0, sret @ x8)` (`mlkemFromSeedSym`, `2400 = 0x960` B)
under `Mlkem768FromSeedTerminates seed`. -/
@[expose] def mlkemFromSeedCallSpec (K : MlKem)
    (seedPtr sretPtr : BitVec 64) (dqSeed : Dfrac)
    (seed : List.Vector (BitVec 8) 64) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = seedPtr ∧ rb.x8 = sretPtr ∧
      Mlkem768FromSeedTerminates seed ∧
      seedPtr.toNat + 64 ≤ 2 ^ 64 ∧
      sretPtr.toNat + 2400 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 2400 ∗
    ptsTo seedPtr dqSeed seed.toList
  post := fun _ _ =>
    ptsTo sretPtr .full (K.keyPair seed).toList ∗
    ptsTo seedPtr dqSeed seed.toList

@[simp] theorem mlkemFromSeedCallSpec_frameX16 (K : MlKem)
    (seedPtr sretPtr : BitVec 64) (dqSeed : Dfrac)
    (seed : List.Vector (BitVec 8) 64) (sn : Nat) :
    (mlkemFromSeedCallSpec K seedPtr sretPtr dqSeed seed sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem mlkemFromSeedCallSpec_frameX30 (K : MlKem)
    (seedPtr sretPtr : BitVec 64) (dqSeed : Dfrac)
    (seed : List.Vector (BitVec 8) 64) (sn : Nat) :
    (mlkemFromSeedCallSpec K seedPtr sretPtr dqSeed seed sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `961`-byte `Result<[u8; 960], Error>` output of `mlkem768::incremental::encapsulate1`:
`Ok(ct1)` stores `[0#8] ++ ct1.toList` (`961` B); `Err(_)` stores `[1#8]` + `960` B tail. -/
@[expose] def MlkemEncaps1OutOwn (sretPtr esPtr ssPtr : BitVec 64)
    (res : Option (List.Vector (BitVec 8) 960 × List.Vector (BitVec 8) 2080 ×
      List.Vector (BitVec 8) 32)) : SepProp :=
  match res with
  | some (ct1, es, ss) =>
    ptsToU8 sretPtr .full 0#8 ∗
    ptsTo (sretPtr + 1#64) .full ct1.toList ∗
    ptsTo esPtr .full es.toList ∗
    ptsTo ssPtr .full ss.toList
  | none =>
    ptsToU8 sretPtr .full 1#8 ∗
    ptsToUninit (sretPtr + 1#64) 960 ∗
    ptsToUninit esPtr 2080 ∗
    ptsToUninit ssPtr 32

/-- `mlkem768::incremental::encapsulate1(hdr @ x0/x1, rand @ x2, es @ x3/x4, ss @ x5/x6, sret @ x8)`
(`mlkemEncaps1Sym`) under `Mlkem768Encaps1Terminates hdr`. -/
@[expose] def mlkemEncaps1CallSpec (K : MlKem)
    (hdrPtr randPtr esPtr ssPtr sretPtr : BitVec 64) (dqHdr dqRand : Dfrac)
    (hdr : List (BitVec 8)) (rand : List.Vector (BitVec 8) 32) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = hdrPtr ∧ rb.x1 = BitVec.ofNat 64 hdr.length ∧
      rb.x2 = randPtr ∧
      rb.x3 = esPtr ∧ rb.x4 = 2080#64 ∧
      rb.x5 = ssPtr ∧ rb.x6 = 32#64 ∧
      rb.x8 = sretPtr ∧
      Mlkem768Encaps1Terminates hdr ∧
      hdr.length < 2 ^ 64 ∧ hdrPtr.toNat + hdr.length ≤ 2 ^ 64 ∧
      randPtr.toNat + 32 ≤ 2 ^ 64 ∧
      esPtr.toNat + 2080 ≤ 2 ^ 64 ∧
      ssPtr.toNat + 32 ≤ 2 ^ 64 ∧
      sretPtr.toNat + 961 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 961 ∗
    ptsToUninit esPtr 2080 ∗
    ptsToUninit ssPtr 32 ∗
    ptsTo hdrPtr dqHdr hdr ∗
    ptsTo randPtr dqRand rand.toList
  post := fun _ _ =>
    MlkemEncaps1OutOwn sretPtr esPtr ssPtr (K.encaps1 hdr rand) ∗
    ptsTo hdrPtr dqHdr hdr ∗
    ptsTo randPtr dqRand rand.toList

@[simp] theorem mlkemEncaps1CallSpec_frameX16 (K : MlKem)
    (hdrPtr randPtr esPtr ssPtr sretPtr : BitVec 64) (dqHdr dqRand : Dfrac)
    (hdr : List (BitVec 8)) (rand : List.Vector (BitVec 8) 32) (sn : Nat) :
    (mlkemEncaps1CallSpec K hdrPtr randPtr esPtr ssPtr sretPtr dqHdr dqRand hdr rand sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem mlkemEncaps1CallSpec_frameX30 (K : MlKem)
    (hdrPtr randPtr esPtr ssPtr sretPtr : BitVec 64) (dqHdr dqRand : Dfrac)
    (hdr : List (BitVec 8)) (rand : List.Vector (BitVec 8) 32) (sn : Nat) :
    (mlkemEncaps1CallSpec K hdrPtr randPtr esPtr ssPtr sretPtr dqHdr dqRand hdr rand sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 4. External `Protocol` & `alloc::fmt` Callee Contracts for `<OutgoingTripleRatchet>::encrypt` -/

/-- `88 = 0x58`-byte `MessageKeyGenerator::Compressed` (`tag = 1` at `+0x00`, `seed : Vec<u8>` at
`+0x08..+0x20`, `counter : u32` at `+0x20..+0x24`, `52` B tail at `+0x24..+0x58`). -/
@[expose] def MessageKeyGeneratorOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (g : MessageKeyGenerator) : SepProp :=
  ∃ₛ pad4 tail52 : List (BitVec 8),
    ⌜ptr.toNat % 8 = 0 ∧ ptr.toNat + 0x58 ≤ 2 ^ 64 ∧
      pad4.length = 4 ∧ tail52.length = 52⌝ ∗
    ptsToU32 ptr dq 1#32 ∗
    ptsTo (ptr + 4#64) dq pad4 ∗
    RustVecU8Own block (ptr + 8#64) dq g.seed ∗
    ptsToU32 (ptr + 0x20#64) dq g.counter ∗
    ptsTo (ptr + 0x24#64) dq tail52

/-- `84 = 0x54`-byte `MessageKeys` (`cipher_key` `32` B at `+0x00`, `mac_key` `32` B at `+0x20`,
`iv` `16` B at `+0x40`, `counter` `4` B at `+0x50`). -/
@[expose] def MessageKeysAt (ptr : BitVec 64) (dq : Dfrac) (mk : MessageKeys) : SepProp :=
  ⌜ptr.toNat + 0x54 ≤ 2 ^ 64⌝ ∗
  ptsTo ptr dq (keyToBytes32 mk.cipherKey) ∗
  ptsTo (ptr + 0x20#64) dq (keyToBytes32 mk.macKey) ∗
  ptsTo (ptr + 0x40#64) dq (blockToBytesLE mk.iv) ∗
  ptsToU32 (ptr + 0x50#64) dq mk.counter

/-- Pure `SignalMessage::serialize_addresses(sender, recipient)` over `uuidParse`. -/
@[expose] def serializeProtocolAddresses (uuidParse : UuidParser)
    (senderName : List (BitVec 8)) (senderDev : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev : BitVec 32) : Option (List (BitVec 8)) := do
  let s ← serviceIdParse uuidParse senderName
  let r ← serviceIdParse uuidParse recipientName
  return addrBytes s (senderDev.truncate 8) ++ addrBytes r (recipientDev.truncate 8)

/-- Canonical `addrOwn` instantiation for `Option<(&ProtocolAddress, &ProtocolAddress)>`:
`localAddrOptPtr = 0#64` (`None` → `serializedAddrs = none`), or `localAddrOptPtr ≠ 0#64` with
valid `ProtocolAddressOwn` at `localAddrOptPtr` and `remoteAddrPtr`. -/
@[expose] def OtrAddressesOwn (block : BitVec 64 → Nat → SepProp) (uuidParse : UuidParser)
    (localAddrOptPtr remoteAddrPtr : BitVec 64)
    (serializedAddrs : Option (List (BitVec 8))) : SepProp :=
  if localAddrOptPtr = 0#64 then
    ⌜serializedAddrs = none⌝
  else
    ∃ₛ dqL dqR : Dfrac, ∃ₛ lName rName : List (BitVec 8), ∃ₛ lDev rDev : BitVec 32,
      ⌜serializedAddrs = serializeProtocolAddresses uuidParse lName lDev rName rDev⌝ ∗
      ProtocolAddressOwn block localAddrOptPtr dqL lName lDev ∗
      ProtocolAddressOwn block remoteAddrPtr dqR rName rDev

/-- `ChainKey::message_keys(&self @ x0, sret @ x8)` (`chainKeyMessageKeysSym`). -/
@[expose] def chainKeyMessageKeysCallSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey)
    (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ckPtr ∧ rb.x8 = sretPtr ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
      mallocPhysCost 32 ≤ physAvail ∧ mallocSlotsCost 32 ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 0x58 ∗
    ChainKeyAt ckPtr dqCk ck ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - mallocPhysCost 32 ≤ physAfter ∧
        slotsAvail - mallocSlotsCost 32 ≤ slotsAfter⌝ ∗
      MessageKeyGeneratorOwn block sretPtr .full (ck.messageKeys F) ∗
      ChainKeyAt ckPtr dqCk ck ∗
      heap physAfter slotsAfter

@[simp] theorem chainKeyMessageKeysCallSpec_frameX16 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey) (pa sa sn : Nat) :
    (chainKeyMessageKeysCallSpec F heap block ckPtr sretPtr dqCk ck pa sa sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem chainKeyMessageKeysCallSpec_frameX30 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey) (pa sa sn : Nat) :
    (chainKeyMessageKeysCallSpec F heap block ckPtr sretPtr dqCk ck pa sa sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `MessageKeyGenerator::generate_keys(self @ x0, pqr_key @ x1, sret @ x8)`
(`messageKeyGenGenerateKeysSym`): consumes both `MessageKeyGenerator` and `Option<Vec<u8>>`. -/
@[expose] def messageKeyGenGenerateKeysCallSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (mkgPtr optKeyPtr sretPtr : BitVec 64) (mkg : MessageKeyGenerator) (salt : Salt)
    (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = mkgPtr ∧ rb.x1 = optKeyPtr ∧ rb.x8 = sretPtr ∧
      optKeyPtr.toNat % 8 = 0 ∧ optKeyPtr.toNat + 24 ≤ 2 ^ 64 ∧
      sretPtr.toNat + 0x54 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 0x54 ∗
    MessageKeyGeneratorOwn block mkgPtr .full mkg ∗
    OptVecU8Own block optKeyPtr .full (salt.map List.Vector.toList) ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail ≤ physAfter ∧ slotsAvail ≤ slotsAfter⌝ ∗
      MessageKeysAt sretPtr .full (mkg.generateKeys F salt) ∗
      ptsToUninit mkgPtr 0x58 ∗
      ptsToUninit optKeyPtr 24 ∗
      heap physAfter slotsAfter

@[simp] theorem messageKeyGenGenerateKeysCallSpec_frameX16 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (mkgPtr optKeyPtr sretPtr : BitVec 64) (mkg : MessageKeyGenerator) (salt : Salt)
    (pa sa sn : Nat) :
    (messageKeyGenGenerateKeysCallSpec F heap block mkgPtr optKeyPtr sretPtr mkg salt pa sa sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem messageKeyGenGenerateKeysCallSpec_frameX30 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (mkgPtr optKeyPtr sretPtr : BitVec 64) (mkg : MessageKeyGenerator) (salt : Salt)
    (pa sa sn : Nat) :
    (messageKeyGenGenerateKeysCallSpec F heap block mkgPtr optKeyPtr sretPtr mkg salt pa sa sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `ChainKey::next_chain_key(&self @ x0, sret @ x8)` (`chainKeyNextChainKeySym`) when
`ck.index ≠ BitVec.allOnes 32`. -/
@[expose] def chainKeyNextChainKeyCallSpec (F : ShaCompress) (heap : Nat → Nat → SepProp)
    (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey) (pa sa stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ckPtr ∧ rb.x8 = sretPtr ∧
      ck.index ≠ BitVec.allOnes 32 ∧
      sretPtr.toNat + 36 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 36 ∗
    ChainKeyAt ckPtr dqCk ck ∗
    heap pa sa
  post := fun _ _ =>
    ChainKeyAt sretPtr .full
      ⟨bytesToKey32 (chainHmac F ck.key chainKeySeed), ck.index + 1⟩ ∗
    ChainKeyAt ckPtr dqCk ck ∗
    heap pa sa

@[simp] theorem chainKeyNextChainKeyCallSpec_frameX16 (F : ShaCompress) (heap : Nat → Nat → SepProp)
    (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey) (pa sa sn : Nat) :
    (chainKeyNextChainKeyCallSpec F heap ckPtr sretPtr dqCk ck pa sa sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem chainKeyNextChainKeyCallSpec_frameX30 (F : ShaCompress) (heap : Nat → Nat → SepProp)
    (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey) (pa sa sn : Nat) :
    (chainKeyNextChainKeyCallSpec F heap ckPtr sretPtr dqCk ck pa sa sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `SignalMessage::new` (`signalMessageNewSym`): reads register arguments `x0..x8` and the `48`-byte
stack argument area `[rb.sp .. rb.sp + 0x30]` (`(ctPtr, ct.length)`, `(localIkPtr, remoteIkPtr)`,
`(pqMsgPtr, pqMsg.length)`). -/
@[expose] def signalMessageNewCallSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr
      sretPtr : BitVec 64)
    (dqMac dqSrk dqCt dqLik dqRik dqPq : Dfrac)
    (ver : BitVec 8) (macKey : BitVec 256)
    (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8)))
    (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8)) (localIk remoteIk : IdentityKey)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let stackArgsBytes :=
      leBytes64 ctPtr ++ leBytes64 (BitVec.ofNat 64 ct.length) ++
      leBytes64 localIkPtr ++ leBytes64 remoteIkPtr ++
      leBytes64 pqMsgPtr ++ leBytes64 (BitVec.ofNat 64 pqMsg.length)
    ⌜rb.x0 = ver.zeroExtend 64 ∧
      rb.x1 = macKeyPtr ∧ rb.x2 = 32#64 ∧
      rb.x3 = localAddrOptPtr ∧ rb.x4 = remoteAddrPtr ∧
      rb.x5 = srkPtr ∧
      rb.x6.truncate 32 = counter ∧ rb.x7.truncate 32 = prevCounter ∧
      rb.x8 = sretPtr ∧
      rb.sp.toNat + 0x30 ≤ 2 ^ 64 ∧
      macKeyPtr.toNat + 32 ≤ 2 ^ 64 ∧
      ctPtr.toNat + ct.length ≤ 2 ^ 64 ∧
      pqMsgPtr.toNat + pqMsg.length ≤ 2 ^ 64 ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 120 ≤ 2 ^ 64 ∧
      ct.length + pqMsg.length + 256 ≤ MAX_MALLOC_REQ ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 120 ∗
    ptsTo rb.sp .full stackArgsBytes ∗
    ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
    PublicKeyAt srkPtr dqSrk srk ∗
    ptsTo ctPtr dqCt ct ∗
    IdentityKeyAt localIkPtr dqLik localIk ∗
    IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
    ptsTo pqMsgPtr dqPq pqMsg ∗
    addrOwn ∗
    heap physAvail slotsAvail
  post := fun rb _ =>
    let stackArgsBytes :=
      leBytes64 ctPtr ++ leBytes64 (BitVec.ofNat 64 ct.length) ++
      leBytes64 localIkPtr ++ leBytes64 remoteIkPtr ++
      leBytes64 pqMsgPtr ++ leBytes64 (BitVec.ofNat 64 pqMsg.length)
    let sm := SignalMessage.new F protoSignalCodec ver macKey serializedAddrs srk
      counter prevCounter ct localIk remoteIk pqMsg
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      SignalMessageResultOwn block sretPtr .full (.ok (sm, serializedAddrs)) ∗
      ptsTo rb.sp .full stackArgsBytes ∗
      ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
      PublicKeyAt srkPtr dqSrk srk ∗
      ptsTo ctPtr dqCt ct ∗
      IdentityKeyAt localIkPtr dqLik localIk ∗
      IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
      ptsTo pqMsgPtr dqPq pqMsg ∗
      addrOwn ∗
      heap physAfter slotsAfter

@[simp] theorem signalMessageNewCallSpec_frameX16 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr
      sretPtr : BitVec 64)
    (dqMac dqSrk dqCt dqLik dqRik dqPq : Dfrac)
    (ver : BitVec 8) (macKey : BitVec 256)
    (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8)))
    (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8)) (localIk remoteIk : IdentityKey)
    (pa sa pn sln sn : Nat) :
    (signalMessageNewCallSpec F heap block macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr
      localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey
      addrOwn serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk
      pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem signalMessageNewCallSpec_frameX30 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr
      sretPtr : BitVec 64)
    (dqMac dqSrk dqCt dqLik dqRik dqPq : Dfrac)
    (ver : BitVec 8) (macKey : BitVec 256)
    (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8)))
    (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8)) (localIk remoteIk : IdentityKey)
    (pa sa pn sln sn : Nat) :
    (signalMessageNewCallSpec F heap block macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr
      localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey
      addrOwn serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk
      pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `alloc::fmt::format::format_inner(pieces @ x0, args @ x1, sret @ x8)` (`allocFormatInnerSym`)
invoked on `"post-quantum ratchet send error: {e}"` (`str1_1_off567Atom`) in
`<OutgoingTripleRatchet>::encrypt::<Coins>`. -/
@[expose] def allocFmtFormatInnerErrSpec (pl : LinkPlacement)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (piecesPtr argsPtr errPtr sretPtr : BitVec 64) (dqErr : Dfrac) (err : Error)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = piecesPtr ∧ rb.x1 = argsPtr ∧ rb.x8 = sretPtr ∧
      argsPtr.toNat % 8 = 0 ∧ argsPtr.toNat + 16 ≤ 2 ^ 64 ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗
    ptsTo argsPtr .full (leBytes64 errPtr ++ leBytes64 (pl.symAddr spqrErrorFmtSym)) ∗
    SpqrErrorOwn errPtr dqErr err ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ fmtBytes : List (BitVec 8), ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      RustVecU8Own block sretPtr .full fmtBytes ∗
      ptsTo argsPtr .full (leBytes64 errPtr ++ leBytes64 (pl.symAddr spqrErrorFmtSym)) ∗
      SpqrErrorOwn errPtr dqErr err ∗
      heap physAfter slotsAfter

@[simp] theorem allocFmtFormatInnerErrSpec_frameX16 (pl : LinkPlacement)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (piecesPtr argsPtr errPtr sretPtr : BitVec 64) (dqErr : Dfrac) (err : Error)
    (pa sa pn sln sn : Nat) :
    (allocFmtFormatInnerErrSpec pl heap block piecesPtr argsPtr errPtr sretPtr dqErr err
      pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem allocFmtFormatInnerErrSpec_frameX30 (pl : LinkPlacement)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (piecesPtr argsPtr errPtr sretPtr : BitVec 64) (dqErr : Dfrac) (err : Error)
    (pa sa pn sln sn : Nat) :
    (allocFmtFormatInnerErrSpec pl heap block piecesPtr argsPtr errPtr sretPtr dqErr err
      pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 5. Headline `spqr::send::<Coins>` & `<OutgoingTripleRatchet>::encrypt::<Coins>` Specs -/

/-- Updated `CoinsState` pointer after `spqr::send` consumes `tape.length - tape'.length` bytes. -/
@[expose] def spqrSendNextPtrAfter (F : ShaCompress) (K : MlKem) (nextPtr : BitVec 64)
    (stateBs tape : List (BitVec 8)) : BitVec 64 :=
  let tape' := spqrSendTapeAfter F K stateBs tape
  nextPtr + BitVec.ofNat 64 (tape.length - tape'.length)

/-- Headline `AbiSpec` for `spqr::send::<libsignal_cli_ratchet::Coins>` (`spqrSendCoinsAtom`,
Rust ABI: `sretPtr @ x0`, `stateHdrPtr @ x1`, `&mut Coins` ZST ignored). -/
@[expose] def spqrSendCoinsSpec (pl : LinkPlacement) (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac)
    (stateBs tape : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let padded := coinsTapePad tape
    ⌜rb.x0 = sretPtr ∧ rb.x1 = stateHdrPtr ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x48 ≤ 2 ^ 64 ∧
      stateHdrPtr.toNat % 8 = 0 ∧ stateHdrPtr.toNat + 24 ≤ 2 ^ 64 ∧
      stateBs.length ≤ 300000 ∧
      TopStateTight F K stateBs ∧
      SpqrSendSampleNttTerminates F stateBs padded ∧
      sendPanicsPureB (spqrDeps F K) (spqrHkdfWith F) stateBs padded = false ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 0x48 ∗
    RustVecU8Own block stateHdrPtr dqState stateBs ∗
    CoinsState pl dqTape nextPtr tape ∗
    SpqrOnceStorageInv pl ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let padded := coinsTapePad tape
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      SendResultOwn block sretPtr .full (send (spqrDeps F K) (spqrHkdfWith F) stateBs padded).1 ∗
      RustVecU8Own block stateHdrPtr dqState stateBs ∗
      CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr stateBs tape)
        (spqrSendTapeAfter F K stateBs tape) ∗
      SpqrOnceStorageInv pl ∗
      heap physAfter slotsAfter

@[simp] theorem spqrSendCoinsSpec_frameX16 (pl : LinkPlacement) (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac)
    (stateBs tape : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (spqrSendCoinsSpec pl F K heap block sretPtr stateHdrPtr nextPtr dqState dqTape stateBs tape
      pa sa pn sln sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem spqrSendCoinsSpec_frameX30 (pl : LinkPlacement) (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr stateHdrPtr nextPtr : BitVec 64) (dqState dqTape : Dfrac)
    (stateBs tape : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (spqrSendCoinsSpec pl F K heap block sretPtr stateHdrPtr nextPtr dqState dqTape stateBs tape
      pa sa pn sln sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Pure result of `<OutgoingTripleRatchet>::encrypt::<Coins>` aligned with
`OutgoingTripleRatchet.encrypt` (`LibsignalSession.lean:566–583`). -/
@[expose] def otrEncryptPure (F : ShaCompress) (K : MlKem)
    (otr : OutgoingTripleRatchet (List (BitVec 8)))
    (ptext : List (BitVec 8)) (serializedAddrs : Option (List (BitVec 8)))
    (paddedTape : List (BitVec 8)) :
    Except SignalProtocolError
      (SignalMessage × OutgoingTripleRatchet (List (BitVec 8))) :=
  match (spqrV1 F K).send otr.pqrState paddedTape with
  | Option.none => .error .invalidState
  | Option.some (newPqrState, pqrKey, pqrMsg) =>
    let mks := (otr.senderChainKey.messageKeys F).generateKeys F pqrKey
    let ctext := aesCbcEncrypt aes256Enc mks.cipherKey mks.iv ptext
    let sm := SignalMessage.new F protoSignalCodec otr.sessionVersion mks.macKey serializedAddrs
      otr.senderRatchetKey.publicKey otr.senderChainKey.index otr.previousCounter ctext
      otr.localIdentityKey otr.remoteIdentityKey pqrMsg
    let nextCk : ChainKey :=
      ⟨bytesToKey32 (chainHmac F otr.senderChainKey.key chainKeySeed),
       otr.senderChainKey.index + 1⟩
    .ok (sm, { otr with senderChainKey := nextCk, pqrState := newPqrState })

/-- Headline `AbiSpec` for `<OutgoingTripleRatchet>::encrypt::<libsignal_cli_ratchet::Coins>`
(`otrEncryptCoinsAtom`, Rust ABI: `sret @ x0`, `self @ x1`, `pt @ x2/x3`, `addrs @ x4/x5`). -/
@[expose] def otrEncryptCoinsSpec (pl : LinkPlacement) (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr ptPtr localAddrOptPtr remoteAddrPtr nextPtr : BitVec 64)
    (dqPt dqTape : Dfrac)
    (otr : OutgoingTripleRatchet (List (BitVec 8)))
    (ptext : List (BitVec 8))
    (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8)))
    (tape : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let padded := coinsTapePad tape
    ⌜rb.x0 = sretPtr ∧ rb.x1 = selfPtr ∧
      rb.x2 = ptPtr ∧ rb.x3 = BitVec.ofNat 64 ptext.length ∧
      rb.x4 = localAddrOptPtr ∧ rb.x5 = remoteAddrPtr ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 120 ≤ 2 ^ 64 ∧
      selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 200 ≤ 2 ^ 64 ∧
      ptPtr.toNat + ptext.length < 2 ^ 64 ∧
      ptext.length < 2 ^ 30 ∧
      otr.pqrState.length ≤ 300000 ∧
      TopStateTight F K otr.pqrState ∧
      otr.senderChainKey.index ≠ BitVec.allOnes 32 ∧
      SpqrSendSampleNttTerminates F otr.pqrState padded ∧
      sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState padded = false ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 120 ∗
    OutgoingTripleRatchetOwn block selfPtr .full otr ∗
    ptsTo ptPtr dqPt ptext ∗
    addrOwn ∗
    CoinsState pl dqTape nextPtr tape ∗
    (AesHwStorageInv pl ∗ SpqrOnceStorageInv pl) ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let padded := coinsTapePad tape
    ∃ₛ physAfter slotsAfter : Nat, ∃ₛ aesSt : BitVec 8,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter ∧
        (aesSt = 0xff#8 ∨ aesSt = 1#8)⌝ ∗
      (match otrEncryptPure F K otr ptext serializedAddrs padded with
       | .ok (sm, otr') =>
         SignalMessageResultOwn block sretPtr .full (.ok (sm, serializedAddrs)) ∗
         OutgoingTripleRatchetOwn block selfPtr .full otr'
       | .error err =>
         SignalMessageResultOwn block sretPtr .full (.error err) ∗
         OutgoingTripleRatchetOwn block selfPtr .full otr) ∗
      ptsTo ptPtr dqPt ptext ∗ addrOwn ∗
      CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr otr.pqrState tape)
        (spqrSendTapeAfter F K otr.pqrState tape) ∗
      ptsToU8 (pl.symAddr featuresAesStorageSym) .full aesSt ∗ SpqrOnceStorageInv pl ∗ heap physAfter slotsAfter

@[simp] theorem otrEncryptCoinsSpec_frameX16 (pl : LinkPlacement) (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr ptPtr localAddrOptPtr remoteAddrPtr nextPtr : BitVec 64)
    (dqPt dqTape : Dfrac) (otr : OutgoingTripleRatchet (List (BitVec 8)))
    (ptext : List (BitVec 8)) (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8)))
    (tape : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (otrEncryptCoinsSpec pl F K heap block sretPtr selfPtr ptPtr localAddrOptPtr remoteAddrPtr
      nextPtr dqPt dqTape otr ptext addrOwn serializedAddrs tape pa sa pn sln sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem otrEncryptCoinsSpec_frameX30 (pl : LinkPlacement) (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr ptPtr localAddrOptPtr remoteAddrPtr nextPtr : BitVec 64)
    (dqPt dqTape : Dfrac) (otr : OutgoingTripleRatchet (List (BitVec 8)))
    (ptext : List (BitVec 8)) (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8)))
    (tape : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (otrEncryptCoinsSpec pl F K heap block sretPtr selfPtr ptPtr localAddrOptPtr remoteAddrPtr
      nextPtr dqPt dqTape otr ptext addrOwn serializedAddrs tape pa sa pn sln sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 6. External Callee Contract Bundle (`CliSpqrSendExtDeps`) -/

/-- Uniform budget/stack configuration for external callees invoked by `spqr::send::<Coins>` and
`<OutgoingTripleRatchet>::encrypt::<Coins>`. -/
structure CliSpqrSendBudgets where
  decodeStatePhys : Nat → Nat
  decodeStateSlots : Nat → Nat
  encodeBytesPhys : Nat → Nat
  encodeBytesSlots : Nat → Nat
  chainAddEpochPhys : Nat → Nat
  chainAddEpochSlots : Nat → Nat
  signalMsgNewPhys : Nat → Nat → Nat
  signalMsgNewSlots : Nat → Nat → Nat
  (decodeStateStack statesFromPbPhys statesFromPbSlots statesFromPbStack : Nat)
  (statesIntoPbPhys statesIntoPbSlots statesIntoPbStack nextChunkPhys nextChunkSlots nextChunkStack : Nat)
  (authUpdatePhys authUpdateSlots authUpdateStack : Nat)
  (authMacHdrPhys authMacHdrSlots authMacHdrStack encodeBytesStack : Nat)
  (hkdfToVecPhys hkdfToVecSlots hkdfToVecStack : Nat)
  (chainFromVnPhys chainFromVnSlots chainFromVnStack chainAddEpochStack : Nat)
  (chainSendKeyPhys chainSendKeySlots chainSendKeyStack : Nat)
  (msgSerializePhys msgSerializeSlots msgSerializeStack : Nat)
  (mlkemFromSeedStack mlkemEncaps1Stack ckMessageKeysStack mkgGenerateKeysStack : Nat)
  (ckNextChainKeyStack aesInitStack signalMsgNewStack : Nat)
  (fmtInnerPhys fmtInnerSlots fmtInnerStack : Nat)

@[expose] def OtrValidAddrs (block : BitVec 64 → Nat → SepProp)
    (localAddrOptPtr remoteAddrPtr : BitVec 64)
    (serializedAddrs : Option (List (BitVec 8))) (addrOwn : SepProp) : Prop :=
  (localAddrOptPtr = 0#64 ∧ serializedAddrs = none ∧ addrOwn = emp) ∨
  (localAddrOptPtr ≠ 0#64 ∧
    ∃ (dqL dqR : Dfrac) (lName rName : List (BitVec 8)) (lDev rDev : BitVec 32),
      serializedAddrs = serializeProtocolAddresses uuidTryParse lName lDev rName rDev ∧
      addrOwn = (ProtocolAddressOwn block localAddrOptPtr dqL lName lDev ∗
        ProtocolAddressOwn block remoteAddrPtr dqR rName rDev))

@[expose] def NextChunkExtraPre (pl : LinkPlacement) (heap : Nat → Nat → SepProp)
    (B : CliSpqrSendBudgets) (pa sa : Nat) : SepProp :=
  ⌜B.nextChunkPhys ≤ pa ∧ B.nextChunkSlots ≤ sa⌝ ∗ SpqrOnceStorageInv pl ∗ heap pa sa

@[expose] def NextChunkExtraPost (pl : LinkPlacement) (heap : Nat → Nat → SepProp)
    (B : CliSpqrSendBudgets) (pa sa : Nat) : SepProp :=
  ∃ₛ pa' sa' : Nat, ⌜pa - B.nextChunkPhys ≤ pa' ∧ sa - B.nextChunkSlots ≤ sa'⌝ ∗
    SpqrOnceStorageInv pl ∗ heap pa' sa'

/-- External callee contract bundle parameterizing `Cli/SpqrSend*.lean` across `Runtime`, `Spqr`,
`Crypto`, and `Protocol` exports so all `SpqrSend*.lean` proofs compile standalone and compose
directly during whole-binary linking. -/
structure CliSpqrSendExtDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl)
    (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets) : Prop where
  runtime : RuntimeSatisfiesModule pl
  crypto_pl : CryptoSampleNttPlacement pl
  ctx_max_log : ctx ⊢ MaxLogOffCtx pl
  -- SPQR exports:
  decode_state_ok : ∀ (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat),
    bs.length ≤ 300000 → TopStateTight F K bs →
    AbiCallOk onExit (pl.symAddr spqrDecodeStateSym) ctx
      (spqrDecodeStateSpec m.Heap m.Block vecHdrPtr sretPtr dq bs pa sa
        (B.decodeStatePhys bs.length) (B.decodeStateSlots bs.length) B.decodeStateStack)
  states_from_pb_ok : ∀ (pbPtr sretPtr : BitVec 64) (pb : V1State) (pa sa : Nat),
    (∃ st0, BOkTight (F := F) st0 ∧ pb = st0.into_pb) →
    AbiCallOk onExit (pl.symAddr spqrStatesFromPbSym) ctx
      (statesFromPbSpec F m.Heap m.Block pbPtr sretPtr pb pa sa
        B.statesFromPbPhys B.statesFromPbSlots B.statesFromPbStack)
  states_into_pb_ok : ∀ (selfPtr sretPtr : BitVec 64) (st : States spqrPolyApi (spqrAuthApi F)) (pa sa : Nat),
    BOkTight st →
    AbiCallOk onExit (pl.symAddr spqrStatesIntoPbSym) ctx
      (statesIntoPbSpec m.Heap m.Block selfPtr sretPtr st pa sa
        B.statesIntoPbPhys B.statesIntoPbSlots B.statesIntoPbStack)
  poly_next_chunk_ok : ∀ (encPtr chunkPtr : BitVec 64) (enc enc' : PolyEncoder) (chunk : Chunk) (pa sa : Nat),
    (∃ len, len ≤ 1152 ∧ EncWF len enc) → PolyEncoder.nextChunk enc = .ok (enc', chunk) →
    AbiCallOk onExit (pl.symAddr spqrPolyEncoderNextChunkSym) ctx
      (polyEncoderNextChunkPtrSpec m.Block encPtr chunkPtr enc enc' chunk
        (NextChunkExtraPre pl m.Heap B pa sa) (NextChunkExtraPost pl m.Heap B pa sa) B.nextChunkStack)
  header_sent_send_ek_chunk_ok : ∀ (UcOwn : BitVec 64 → SepProp) (selfPtr sretPtr : BitVec 64)
      (enc enc' : PolyEncoder) (dec : PolyDecoder) (chunk : Chunk) (pa sa : Nat),
    SpqrSendReloc.Relocatable 0x50 UcOwn →
    (∃ len, len ≤ 1152 ∧ EncWF len enc) → PolyEncoder.nextChunk enc = .ok (enc', chunk) →
    AbiCallOk onExit (pl.symAddr spqrHeaderSentSendEkChunkSym) ctx
      (sendChunkBraidSpec m.Block 0x50 64 UcOwn selfPtr sretPtr enc enc' dec chunk
        (NextChunkExtraPre pl m.Heap B pa sa) (NextChunkExtraPost pl m.Heap B pa sa) B.nextChunkStack)
  ct1_recv_send_ek_chunk_ok : ∀ (TailOwn : BitVec 64 → SepProp) (selfPtr sretPtr : BitVec 64)
      (enc enc' : PolyEncoder) (chunk : Chunk) (pa sa : Nat),
    SpqrSendReloc.Relocatable 0x68 TailOwn →
    (∃ len, len ≤ 1152 ∧ EncWF len enc) → PolyEncoder.nextChunk enc = .ok (enc', chunk) →
    AbiCallOk onExit (pl.symAddr spqrCt1RecvSendEkChunkSym) ctx
      (sendChunkSingleSpec m.Block 0x68 64 TailOwn selfPtr sretPtr enc enc' chunk
        (NextChunkExtraPre pl m.Heap B pa sa) (NextChunkExtraPost pl m.Heap B pa sa) B.nextChunkStack)
  ek_recv_ct1_sampled_send_ct1_chunk_ok : ∀ (TailOwn : BitVec 64 → SepProp) (selfPtr sretPtr : BitVec 64)
      (enc enc' : PolyEncoder) (chunk : Chunk) (pa sa : Nat),
    SpqrSendReloc.Relocatable 0x80 TailOwn →
    (∃ len, len ≤ 1152 ∧ EncWF len enc) → PolyEncoder.nextChunk enc = .ok (enc', chunk) →
    AbiCallOk onExit (pl.symAddr spqrEkRecvCt1SampledSendCt1ChunkSym) ctx
      (sendChunkSingleSpec m.Block 0x80 64 TailOwn selfPtr sretPtr enc enc' chunk
        (NextChunkExtraPre pl m.Heap B pa sa) (NextChunkExtraPost pl m.Heap B pa sa) B.nextChunkStack)
  ct2_sampled_send_ct2_chunk_ok : ∀ (TailOwn : BitVec 64 → SepProp) (selfPtr sretPtr : BitVec 64)
      (enc enc' : PolyEncoder) (chunk : Chunk) (pa sa : Nat),
    SpqrSendReloc.Relocatable 0x38 TailOwn →
    (∃ len, len ≤ 1152 ∧ EncWF len enc) → PolyEncoder.nextChunk enc = .ok (enc', chunk) →
    AbiCallOk onExit (pl.symAddr spqrCt2SampledSendCt2ChunkSym) ctx
      (sendChunkSingleSpec m.Block 0x38 64 TailOwn selfPtr sretPtr enc enc' chunk
        (NextChunkExtraPre pl m.Heap B pa sa) (NextChunkExtraPost pl m.Heap B pa sa) B.nextChunkStack)
  auth_update_ok : ∀ (selfPtr kPtr : BitVec 64) (dqK : Dfrac) (auth : Authenticator) (ep : Epoch)
      (k : List (BitVec 8)) (pa sa : Nat),
    auth.rootKey.length = 32 → k.length = 32 →
    AbiCallOk onExit (pl.symAddr spqrAuthUpdateSym) ctx
      (authUpdateCallSpec F m.Heap m.Block selfPtr kPtr dqK auth ep k pa sa
        B.authUpdatePhys B.authUpdateSlots B.authUpdateStack)
  auth_mac_hdr_ok : ∀ (selfPtr hdrPtr sretPtr : BitVec 64) (dqSelf dqHdr : Dfrac)
      (auth : Authenticator) (ep : Epoch) (hdr mac : List (BitVec 8)) (pa sa : Nat),
    hdr.length = 64 →
    AbiCallOk onExit (pl.symAddr spqrAuthMacHdrSym) ctx
      (authMacHdrCallSpec F m.Heap m.Block selfPtr hdrPtr sretPtr dqSelf dqHdr auth ep hdr mac
        pa sa B.authMacHdrPhys B.authMacHdrSlots B.authMacHdrStack)
  poly_encode_bytes_ok : ∀ (sretPtr msgPtr : BitVec 64) (dqMsg : Dfrac) (msg : List (BitVec 8))
      (res : Except EncodingError PolyEncoder) (pa sa : Nat),
    AbiCallOk onExit (pl.symAddr spqrPolyEncoderEncodeBytesSym) ctx
      (polyEncoderEncodeBytesCallSpec m.Heap m.Block sretPtr msgPtr dqMsg msg res pa sa
        (B.encodeBytesPhys msg.length) (B.encodeBytesSlots msg.length) B.encodeBytesStack)
  hkdf_to_vec_ok : ∀ (saltPtr ikmPtr infoPtr sretPtr : BitVec 64) (dqSalt dqIkm dqInfo : Dfrac)
      (salt ikm info : List (BitVec 8)) (okmLen pa sa : Nat),
    okmLen ≤ 64 →
    AbiCallOk onExit (pl.symAddr spqrHkdfToVecSym) ctx
      (hkdfToVecCallSpec F m.Heap m.Block saltPtr ikmPtr infoPtr sretPtr dqSalt dqIkm dqInfo
        salt ikm info okmLen pa sa B.hkdfToVecPhys B.hkdfToVecSlots B.hkdfToVecStack)
  chain_from_pb_ok : ∀ (pbPtr sretPtr : BitVec 64) (pb : ChainPB) (pa sa : Nat),
    AbiCallOk onExit (pl.symAddr spqrChainFromPbSym) ctx
      (chainFromPbSpec m.Heap m.Block pbPtr sretPtr pb pa sa m.freeStackNeed)
  chain_into_pb_ok : ∀ (selfPtr sretPtr : BitVec 64) (ch : Chain) (pa sa : Nat),
    AbiCallOk onExit (pl.symAddr spqrChainIntoPbSym) ctx
      (chainIntoPbSpec m.Heap m.Block selfPtr sretPtr ch pa sa m.mallocStackNeed m.freeStackNeed)
  chain_from_vn_ok : ∀ (vnPtr sretPtr : BitVec 64) (dqVn : Dfrac) (vn : VersionNegotiationPB) (pa sa : Nat),
    AbiCallOk onExit (pl.symAddr spqrChainFromVnSym) ctx
      (chainFromVnCallSpec F m.Heap m.Block vnPtr sretPtr dqVn vn pa sa
        B.chainFromVnPhys B.chainFromVnSlots B.chainFromVnStack)
  chain_add_epoch_ok : ∀ (selfPtr esPtr : BitVec 64) (ch ch' : Chain) (es : EpochSecret) (pa sa : Nat),
    AbiCallOk onExit (pl.symAddr spqrChainAddEpochSym) ctx
      (chainAddEpochCallSpec F m.Heap m.Block selfPtr esPtr ch ch' es pa sa
        (B.chainAddEpochPhys ch.links.length) (B.chainAddEpochSlots ch.links.length) B.chainAddEpochStack)
  chain_send_key_ok : ∀ (selfPtr sretPtr : BitVec 64) (ch ch' : Chain) (ep : Epoch)
      (res : Except Error (BitVec 32 × List (BitVec 8))) (pa sa : Nat),
    AbiCallOk onExit (pl.symAddr spqrChainSendKeySym) ctx
      (chainSendKeyCallSpec F m.Heap m.Block selfPtr sretPtr ch ch' ep res pa sa
        B.chainSendKeyPhys B.chainSendKeySlots B.chainSendKeyStack)
  message_serialize_ok : ∀ (msgPtr sretPtr : BitVec 64) (dqMsg : Dfrac) (msg : Message spqrPolyApi)
      (index : BitVec 32) (pa sa : Nat),
    AbiCallOk onExit (pl.symAddr spqrMessageSerializeSym) ctx
      (messageSerializeCallSpec m.Heap m.Block msgPtr sretPtr dqMsg msg index pa sa
        B.msgSerializePhys B.msgSerializeSlots B.msgSerializeStack)
  -- Crypto ML-KEM-768 & AES-256-CBC exports:
  mlkem_from_seed_ok : ∀ (seedPtr sretPtr : BitVec 64) (dqSeed : Dfrac) (seed : List.Vector (BitVec 8) 64),
    AbiCallOk onExit (pl.symAddr mlkemFromSeedSym) ctx
      (mlkemFromSeedCallSpec K seedPtr sretPtr dqSeed seed B.mlkemFromSeedStack)
  mlkem_from_seed_stuck :
    ∀ (rb : MachineRegs) (seedPtr sretPtr : BitVec 64) (dqSeed : Dfrac)
      (seed : List.Vector (BitVec 8) 64) (cap : Nat),
      rb.sp.toNat % 16 = 0 → B.mlkemFromSeedStack ≤ cap →
      rb.x0 = seedPtr → rb.x8 = sretPtr → ¬ Mlkem768FromSeedTerminates seed →
      seedPtr.toNat + 64 ≤ 2 ^ 64 → sretPtr.toNat + 2400 ≤ 2 ^ 64 →
      Reaches onExit (pl.symAddr mlkemFromSeedSym)
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 2400 ∗ ptsTo seedPtr dqSeed seed.toList)
        (SampleNttStuckPost pl)
  mlkem_encaps1_ok : ∀ (hdrPtr randPtr esPtr ssPtr sretPtr : BitVec 64) (dqHdr dqRand : Dfrac)
      (hdr : List (BitVec 8)) (rand : List.Vector (BitVec 8) 32),
    AbiCallOk onExit (pl.symAddr mlkemEncaps1Sym) ctx
      (mlkemEncaps1CallSpec K hdrPtr randPtr esPtr ssPtr sretPtr dqHdr dqRand hdr rand B.mlkemEncaps1Stack)
  mlkem_encaps1_stuck :
    ∀ (rb : MachineRegs) (hdrPtr randPtr esPtr ssPtr sretPtr : BitVec 64)
      (dqHdr dqRand : Dfrac) (hdr : List (BitVec 8)) (rand : List.Vector (BitVec 8) 32) (cap : Nat),
      rb.sp.toNat % 16 = 0 → B.mlkemEncaps1Stack ≤ cap →
      rb.x0 = hdrPtr → rb.x1 = BitVec.ofNat 64 hdr.length → rb.x2 = randPtr →
      rb.x3 = esPtr → rb.x4 = 2080#64 → rb.x5 = ssPtr → rb.x6 = 32#64 → rb.x8 = sretPtr →
      ¬ Mlkem768Encaps1Terminates hdr → hdr.length < 2 ^ 64 →
      hdrPtr.toNat + hdr.length ≤ 2 ^ 64 → randPtr.toNat + 32 ≤ 2 ^ 64 →
      esPtr.toNat + 2080 ≤ 2 ^ 64 → ssPtr.toNat + 32 ≤ 2 ^ 64 → sretPtr.toNat + 961 ≤ 2 ^ 64 →
      Reaches onExit (pl.symAddr mlkemEncaps1Sym)
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 961 ∗
          ptsToUninit esPtr 2080 ∗ ptsToUninit ssPtr 32 ∗
          ptsTo hdrPtr dqHdr hdr ∗ ptsTo randPtr dqRand rand.toList)
        (SampleNttStuckPost pl)
  aes256_cbc_encrypt_ok : ∀ (sretPtr ptPtr keyPtr ivPtr : BitVec 64) (dqPt dqKey dqIv : Dfrac)
      (pt keyBytes ivBytes : List (BitVec 8)) (pa sa : Nat),
    AbiCallOk onExit (pl.symAddr aes256CbcEncryptSym) ctx
      (aes256CbcEncryptSpec pl m.Heap m.Block sretPtr ptPtr keyPtr ivPtr dqPt dqKey dqIv
        pt keyBytes ivBytes MAX_MALLOC_REQ pa sa m.mallocStackNeed B.aesInitStack)
  -- Protocol & format exports:
  ck_message_keys_ok : ∀ (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey) (pa sa : Nat),
    AbiCallOk onExit (pl.symAddr chainKeyMessageKeysSym) ctx
      (chainKeyMessageKeysCallSpec F m.Heap m.Block ckPtr sretPtr dqCk ck pa sa B.ckMessageKeysStack)
  mkg_generate_keys_ok : ∀ (mkgPtr optKeyPtr sretPtr : BitVec 64) (mkg : MessageKeyGenerator) (salt : Salt) (pa sa : Nat),
    AbiCallOk onExit (pl.symAddr messageKeyGenGenerateKeysSym) ctx
      (messageKeyGenGenerateKeysCallSpec F m.Heap m.Block mkgPtr optKeyPtr sretPtr mkg salt pa sa B.mkgGenerateKeysStack)
  ck_next_chain_key_ok : ∀ (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey) (pa sa : Nat),
    AbiCallOk onExit (pl.symAddr chainKeyNextChainKeySym) ctx
      (chainKeyNextChainKeyCallSpec F m.Heap ckPtr sretPtr dqCk ck pa sa B.ckNextChainKeyStack)
  signal_message_new_ok :
    ∀ (macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr : BitVec 64)
      (dqMac dqSrk dqCt dqLik dqRik dqPq : Dfrac) (ver : BitVec 8) (macKey : BitVec 256)
      (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8))) (srk : PublicKey)
      (counter prevCounter : BitVec 32) (ct pqMsg : List (BitVec 8)) (localIk remoteIk : IdentityKey) (pa sa : Nat),
      OtrValidAddrs m.Block localAddrOptPtr remoteAddrPtr serializedAddrs addrOwn →
      AbiCallOk onExit (pl.symAddr signalMessageNewSym) ctx
        (signalMessageNewCallSpec F m.Heap m.Block macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr
          ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq
          ver macKey addrOwn serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk
          pa sa (B.signalMsgNewPhys ct.length pqMsg.length)
          (B.signalMsgNewSlots ct.length pqMsg.length) B.signalMsgNewStack)
  fmt_inner_err_ok : ∀ (piecesPtr argsPtr errPtr sretPtr : BitVec 64) (dqErr : Dfrac) (err : Error) (pa sa : Nat),
    piecesPtr = pl.atomAddr LibsignalBinary.Generated.Cli.str1_1_off567Atom.id →
    (match err with | .invalidParams msg => msg.toUTF8.data.toList.length ≤ 1048576 | _ => True) →
    AbiCallOk onExit (pl.symAddr allocFormatInnerSym) ctx
      (allocFmtFormatInnerErrSpec pl m.Heap m.Block piecesPtr argsPtr errPtr sretPtr dqErr err
        pa sa B.fmtInnerPhys B.fmtInnerSlots B.fmtInnerStack)

end LibsignalBinary.Proofs.Cli.SpqrSendExtDeps
