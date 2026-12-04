/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 Chunked Receive Result Envelopes, `AbiSpec`s, & Contract Bundle (`ChunkedRecvDefs`)

Result ownership envelopes, canonical `AbiSpec` contracts for all 11 internal `send_ct` / `send_ek`
receive transitions, and `SpqrChunkedRecvContracts` for decoupled parallel `States::recv` arm proofs
in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp Dfrac
  ptsTo ptsToU64 ptsToUninit
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch Chunk PolyEncoder MlKem StatesResult spqrPolyApi spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (
  Ct1Sent Ct1SentEkReceived Ct2Sent
)
open CryptoVerification.LibsignalSpqrV1.Chunked.SendCt (
  NoHeaderReceivedRecvChunk Ct1AcknowledgedRecvChunk
)
open CryptoVerification.LibsignalSpqrV1.Chunked.SendEk (
  HeaderSentRecvChunk EkSentCt1ReceivedRecvChunk
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn ChunkOwn PolyEncoderOwn PolyDecoderOwn SpqrErrorOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  UnchunkedKeysUnsampledOwn UnchunkedHeaderSentOwn
  UnchunkedNoHeaderReceivedOwn UnchunkedHeaderReceivedOwn
  UnchunkedCt1SentOwn UnchunkedCt1SentEkReceivedOwn UnchunkedCt2SentOwn
  ChunkedHeaderSentOwn ChunkedCt1ReceivedOwn ChunkedEkSentCt1ReceivedOwn
  ChunkedEkReceivedCt1SampledOwn ChunkedCt2SampledOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (EpochSecretOwn)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  DecoderRecvWf LogFilterOff resultErrNicheWord
  ct2SampledRecvNextEpochAtom ekRecvCt1SampledRecvCt1AckAtom
  ct1SentRecvEkAtom ct1SentEkRecvSendCt2Atom sendCt2EncoderAtom
  noHdrRecvHdrChunkAtom ct1AckRecvEkChunkAtom
  keysSampledRecvCt1ChunkAtom headerSentRecvCt1ChunkAtom
  ct1RecvRecvCt2ChunkAtom ekSentCt1RecvRecvCt2ChunkAtom
)

/-! ## 4. Result Ownership Envelopes & Canonical `AbiSpec`s for All 11 `ChunkedRecv` Functions -/

/-- `0x80`-byte `Result<unchunked::Ct1SentEkReceived, spqr::Error>` (`Ct1Sent::recv_ek`). -/
@[expose] def Ct1SentRecvEkResOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (outPtr : BitVec 64) (dq : Dfrac)
    (res : StatesResult (Ct1SentEkReceived (spqrAuthApi F))) : SepProp :=
  match res with
  | .ok uc => UnchunkedCt1SentEkReceivedOwn block outPtr dq uc
  | .error (.err err) =>
    ∃ₛ tail : List (BitVec 8),
      ⌜outPtr.toNat + 0x80 ≤ 2 ^ 64 ∧ tail.length = 96⌝ ∗
      ptsToU64 outPtr dq vecNoneNicheWord ∗
      SpqrErrorOwn (outPtr + 8#64) dq err ∗
      ptsTo (outPtr + 0x20#64) dq tail
  | .error (.panic _) => ⌜False⌝

/-- `0x68`-byte `(Ct2Sent, Ciphertext2, Mac)` tuple (`Ct1SentEkReceived::send_ct2`). -/
@[expose] def SendCt2OutOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (outPtr : BitVec 64) (dq : Dfrac)
    (out : Ct2Sent (spqrAuthApi F) × List (BitVec 8) × List (BitVec 8)) : SepProp :=
  let (uc2, ct2, mac) := out
  ⌜outPtr.toNat + 0x68 ≤ 2 ^ 64⌝ ∗
  UnchunkedCt2SentOwn block outPtr dq uc2 ∗
  SpqrByteVecOwn block (outPtr + 0x38#64) dq ct2 ∗
  SpqrByteVecOwn block (outPtr + 0x50#64) dq mac

/-- `0x218`-byte `Result<Ct1AcknowledgedRecvChunk, spqr::Error>` (`Ct1Acknowledged::recv_ek_chunk`). -/
@[expose] def Ct1AckRecvEkResOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (outPtr : BitVec 64) (dq : Dfrac)
    (res : StatesResult (Ct1AcknowledgedRecvChunk spqrPolyApi (spqrAuthApi F))) : SepProp :=
  match res with
  | .ok (.stillReceiving s') =>
    ∃ₛ tail : List (BitVec 8),
      ⌜outPtr.toNat + 0x218 ≤ 2 ^ 64 ∧ tail.length = 8 ∧ DecoderRecvWf s'.receiving_ek⌝ ∗
      UnchunkedCt1SentOwn block outPtr dq s'.uc ∗
      PolyDecoderOwn block (outPtr + 0x80#64) dq s'.receiving_ek ∗
      ptsTo (outPtr + 0x210#64) dq tail
  | .ok (.done ct2s) =>
    ∃ₛ tail : List (BitVec 8),
      ⌜outPtr.toNat + 0x218 ≤ 2 ^ 64 ∧ tail.length = 72⌝ ∗
      ptsToU64 outPtr dq vecNoneNicheWord ∗
      ChunkedCt2SampledOwn block (outPtr + 8#64) dq ct2s ∗
      ptsTo (outPtr + 0x1d0#64) dq tail
  | .error (.err err) =>
    ∃ₛ tail : List (BitVec 8),
      ⌜outPtr.toNat + 0x218 ≤ 2 ^ 64 ∧ tail.length = 504⌝ ∗
      ptsToU64 outPtr dq resultErrNicheWord ∗
      SpqrErrorOwn (outPtr + 8#64) dq err ∗
      ptsTo (outPtr + 0x20#64) dq tail
  | .error (.panic _) => ⌜False⌝

/-- `0x1e0`-byte `Result<NoHeaderReceivedRecvChunk, spqr::Error>` (`NoHeaderReceived::recv_hdr_chunk`). -/
@[expose] def NoHdrRecvHdrResOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (outPtr : BitVec 64) (dq : Dfrac)
    (res : StatesResult (NoHeaderReceivedRecvChunk spqrPolyApi (spqrAuthApi F))) : SepProp :=
  match res with
  | .ok (.stillReceiving s') =>
    ∃ₛ tail : List (BitVec 8),
      ⌜outPtr.toNat + 0x1e0 ≤ 2 ^ 64 ∧ tail.length = 16 ∧ DecoderRecvWf s'.receiving_hdr⌝ ∗
      ptsToU64 outPtr dq vecNoneNicheWord ∗
      UnchunkedNoHeaderReceivedOwn block (outPtr + 8#64) dq s'.uc ∗
      PolyDecoderOwn block (outPtr + 0x40#64) dq s'.receiving_hdr ∗
      ptsTo (outPtr + 0x1d0#64) dq tail
  | .ok (.done hr) =>
    ⌜outPtr.toNat + 0x1e0 ≤ 2 ^ 64 ∧ DecoderRecvWf hr.receiving_ek⌝ ∗
    UnchunkedHeaderReceivedOwn block outPtr dq hr.uc ∗
    PolyDecoderOwn block (outPtr + 0x50#64) dq hr.receiving_ek
  | .error (.err err) =>
    ∃ₛ tail : List (BitVec 8),
      ⌜outPtr.toNat + 0x1e0 ≤ 2 ^ 64 ∧ tail.length = 448⌝ ∗
      ptsToU64 outPtr dq resultErrNicheWord ∗
      SpqrErrorOwn (outPtr + 8#64) dq err ∗
      ptsTo (outPtr + 0x20#64) dq tail
  | .error (.panic _) => ⌜False⌝

/-- `0x370`-byte `HeaderSentRecvChunk` (`HeaderSent::recv_ct1_chunk`). -/
@[expose] def HeaderSentRecvCt1OutOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (outPtr : BitVec 64) (dq : Dfrac)
    (res : HeaderSentRecvChunk spqrPolyApi (spqrAuthApi F)) : SepProp :=
  match res with
  | .stillReceiving hs =>
    ⌜DecoderRecvWf hs.receiving_ct1⌝ ∗
    ChunkedHeaderSentOwn block outPtr dq hs
  | .done ct1r =>
    ∃ₛ tail : List (BitVec 8),
      ⌜outPtr.toNat + 0x370 ≤ 2 ^ 64 ∧ tail.length = 368⌝ ∗
      ptsToU64 outPtr dq 2#64 ∗
      ChunkedCt1ReceivedOwn block (outPtr + 8#64) dq ct1r ∗
      ptsTo (outPtr + 0x200#64) dq tail

/-- `0x1f8`-byte `Result<EkSentCt1ReceivedRecvChunk, spqr::Error>` (`EkSentCt1Received::recv_ct2_chunk`). -/
@[expose] def EkSentCt1RecvCt2ResOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (outPtr : BitVec 64) (dq : Dfrac)
    (res : StatesResult (EkSentCt1ReceivedRecvChunk spqrPolyApi (spqrAuthApi F))) : SepProp :=
  match res with
  | .ok (.stillReceiving s') =>
    ⌜DecoderRecvWf s'.receiving_ct2⌝ ∗
    ChunkedEkSentCt1ReceivedOwn block outPtr dq s'
  | .ok (.done (nhr, sec)) =>
    ∃ₛ tail : List (BitVec 8),
      ⌜outPtr.toNat + 0x1f8 ≤ 2 ^ 64 ∧ tail.length = 8 ∧ DecoderRecvWf nhr.receiving_hdr⌝ ∗
      ptsToU64 outPtr dq vecNoneNicheWord ∗
      UnchunkedNoHeaderReceivedOwn block (outPtr + 8#64) dq nhr.uc ∗
      PolyDecoderOwn block (outPtr + 0x40#64) dq nhr.receiving_hdr ∗
      EpochSecretOwn block (outPtr + 0x1d0#64) dq sec ∗
      ptsTo (outPtr + 0x1f0#64) dq tail
  | .error (.err err) =>
    ∃ₛ tail : List (BitVec 8),
      ⌜outPtr.toNat + 0x1f8 ≤ 2 ^ 64 ∧ tail.length = 472⌝ ∗
      ptsToU64 outPtr dq resultErrNicheWord ∗
      SpqrErrorOwn (outPtr + 8#64) dq err ∗
      ptsTo (outPtr + 0x20#64) dq tail
  | .error (.panic _) => ⌜False⌝

/-- 1. `Ct2Sampled::recv_next_epoch(outPtr @ x0, selfPtr @ x1, nextEpoch @ x2)`. -/
@[expose] def ct2SampledRecvNextEpochSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr selfPtr : BitVec 64)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F))
    (nextEpoch : Epoch)
    (res : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled (spqrAuthApi F))
    (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = nextEpoch ∧
      self.recv_next_epoch nextEpoch = .ok res ∧
      outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x38 ≤ 2 ^ 64 ∧
      selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x1c8 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 0x38 ∗
    ChunkedCt2SampledOwn block selfPtr .full self ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter : Nat,
      ⌜physAvail ≤ physAfter⌝ ∗
      UnchunkedKeysUnsampledOwn block outPtr .full res.uc ∗
      ptsToUninit selfPtr 0x1c8 ∗
      heap physAfter slotsAvail

@[simp] theorem ct2SampledRecvNextEpochSpec_frameX16 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (outPtr selfPtr : BitVec 64)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F))
    (ep : Epoch)
    (res : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled (spqrAuthApi F))
    (pa sa sn : Nat) :
    (ct2SampledRecvNextEpochSpec F heap block outPtr selfPtr self ep res pa sa sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem ct2SampledRecvNextEpochSpec_frameX30 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (outPtr selfPtr : BitVec 64)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F))
    (ep : Epoch)
    (res : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled (spqrAuthApi F))
    (pa sa sn : Nat) :
    (ct2SampledRecvNextEpochSpec F heap block outPtr selfPtr self ep res pa sa sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- 2. `Ct1Sent::recv_ek(outPtr @ x0, selfPtr @ x1, epoch @ x2, ekVecPtr @ x3)`. -/
@[expose] def ct1SentRecvEkSpec (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr selfPtr ekVecPtr : BitVec 64)
    (self : Ct1Sent (spqrAuthApi F)) (epoch : Epoch) (ek : List (BitVec 8))
    (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = epoch ∧ rb.x3 = ekVecPtr ∧
      !(self.recv_ek K epoch ek).isPanic ∧
      outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x80 ≤ 2 ^ 64 ∧
      selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x80 ≤ 2 ^ 64 ∧
      ekVecPtr.toNat % 8 = 0 ∧ ekVecPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 0x80 ∗
    UnchunkedCt1SentOwn block selfPtr .full self ∗
    SpqrByteVecOwn block ekVecPtr .full ek ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter : Nat,
      ⌜physAvail ≤ physAfter⌝ ∗
      Ct1SentRecvEkResOwn block outPtr .full (self.recv_ek K epoch ek) ∗
      ptsToUninit selfPtr 0x80 ∗
      ptsToUninit ekVecPtr 24 ∗
      heap physAfter slotsAvail

@[simp] theorem ct1SentRecvEkSpec_frameX16 (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr selfPtr ekVecPtr : BitVec 64)
    (self : Ct1Sent (spqrAuthApi F)) (ep : Epoch) (ek : List (BitVec 8)) (pa sa sn : Nat) :
    (ct1SentRecvEkSpec F K heap block outPtr selfPtr ekVecPtr self ep ek pa sa sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem ct1SentRecvEkSpec_frameX30 (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr selfPtr ekVecPtr : BitVec 64)
    (self : Ct1Sent (spqrAuthApi F)) (ep : Epoch) (ek : List (BitVec 8)) (pa sa sn : Nat) :
    (ct1SentRecvEkSpec F K heap block outPtr selfPtr ekVecPtr self ep ek pa sa sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- 3. `Ct1SentEkReceived::send_ct2(outPtr @ x0, selfPtr @ x1)`. -/
@[expose] def ct1SentEkRecvSendCt2Spec (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr selfPtr : BitVec 64)
    (self : Ct1SentEkReceived (spqrAuthApi F))
    (res : Ct2Sent (spqrAuthApi F) × List (BitVec 8) × List (BitVec 8))
    (extraLog : SepProp)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧
      self.send_ct2 K = .ok res ∧
      outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x68 ≤ 2 ^ 64 ∧
      selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x80 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x68 ∗
    UnchunkedCt1SentEkReceivedOwn block selfPtr .full self ∗
    heap physAvail slotsAvail ∗
    extraLog
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      SendCt2OutOwn block outPtr .full res ∗
      ptsToUninit selfPtr 0x80 ∗
      heap physAfter slotsAfter ∗
      extraLog

@[simp] theorem ct1SentEkRecvSendCt2Spec_frameX16 (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr selfPtr : BitVec 64) (self : Ct1SentEkReceived (spqrAuthApi F))
    (res : Ct2Sent (spqrAuthApi F) × List (BitVec 8) × List (BitVec 8))
    (extraLog : SepProp) (pa sa pn sln sn : Nat) :
    (ct1SentEkRecvSendCt2Spec F K heap block outPtr selfPtr self res extraLog pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem ct1SentEkRecvSendCt2Spec_frameX30 (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr selfPtr : BitVec 64) (self : Ct1SentEkReceived (spqrAuthApi F))
    (res : Ct2Sent (spqrAuthApi F) × List (BitVec 8) × List (BitVec 8))
    (extraLog : SepProp) (pa sa pn sln sn : Nat) :
    (ct1SentEkRecvSendCt2Spec F K heap block outPtr selfPtr self res extraLog pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- 4. `send_ct2_encoder(outPtr @ x0, ct2Ptr @ x1, ct2Len @ x2, macPtr @ x3, macLen @ x4)`. -/
@[expose] def sendCt2EncoderSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr ct2Ptr macPtr : BitVec 64) (dqCt2 dqMac : Dfrac)
    (ct2 mac : List (BitVec 8)) (enc : PolyEncoder)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧
      rb.x1 = ct2Ptr ∧ rb.x2 = BitVec.ofNat 64 ct2.length ∧
      rb.x3 = macPtr ∧ rb.x4 = BitVec.ofNat 64 mac.length ∧
      CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.send_ct2_encoder spqrPolyApi ct2 mac = .ok enc ∧
      outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x190 ≤ 2 ^ 64 ∧
      ct2Ptr.toNat + ct2.length ≤ 2 ^ 64 ∧ macPtr.toNat + mac.length ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x190 ∗
    ptsTo ct2Ptr dqCt2 ct2 ∗
    ptsTo macPtr dqMac mac ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      PolyEncoderOwn block outPtr .full enc ∗
      ptsTo ct2Ptr dqCt2 ct2 ∗
      ptsTo macPtr dqMac mac ∗
      heap physAfter slotsAfter

@[simp] theorem sendCt2EncoderSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (outPtr ct2Ptr macPtr : BitVec 64) (dqCt2 dqMac : Dfrac)
    (ct2 mac : List (BitVec 8)) (enc : PolyEncoder) (pa sa pn sln sn : Nat) :
    (sendCt2EncoderSpec heap block outPtr ct2Ptr macPtr dqCt2 dqMac ct2 mac enc pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem sendCt2EncoderSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (outPtr ct2Ptr macPtr : BitVec 64) (dqCt2 dqMac : Dfrac)
    (ct2 mac : List (BitVec 8)) (enc : PolyEncoder) (pa sa pn sln sn : Nat) :
    (sendCt2EncoderSpec heap block outPtr ct2Ptr macPtr dqCt2 dqMac ct2 mac enc pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- 5. `EkReceivedCt1Sampled::recv_ct1_ack(outPtr @ x0, selfPtr @ x1, epoch @ x2)`. -/
@[expose] def ekRecvCt1SampledRecvCt1AckSpec (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr selfPtr : BitVec 64)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled
      spqrPolyApi (spqrAuthApi F))
    (epoch : Epoch)
    (res : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F))
    (extraLog : SepProp)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = epoch ∧
      self.recv_ct1_ack K epoch = .ok res ∧
      outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x1c8 ≤ 2 ^ 64 ∧
      selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x210 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x1c8 ∗
    ChunkedEkReceivedCt1SampledOwn block selfPtr .full self ∗
    heap physAvail slotsAvail ∗
    extraLog
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      ChunkedCt2SampledOwn block outPtr .full res ∗
      ptsToUninit selfPtr 0x210 ∗
      heap physAfter slotsAfter ∗
      extraLog

@[simp] theorem ekRecvCt1SampledRecvCt1AckSpec_frameX16 (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (outPtr selfPtr : BitVec 64)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled
      spqrPolyApi (spqrAuthApi F))
    (ep : Epoch)
    (res : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F))
    (extraLog : SepProp) (pa sa pn sln sn : Nat) :
    (ekRecvCt1SampledRecvCt1AckSpec F K heap block outPtr selfPtr self ep res extraLog pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem ekRecvCt1SampledRecvCt1AckSpec_frameX30 (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (outPtr selfPtr : BitVec 64)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled
      spqrPolyApi (spqrAuthApi F))
    (ep : Epoch)
    (res : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F))
    (extraLog : SepProp) (pa sa pn sln sn : Nat) :
    (ekRecvCt1SampledRecvCt1AckSpec F K heap block outPtr selfPtr self ep res extraLog pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- 6. `Ct1Acknowledged::recv_ek_chunk(outPtr @ x0, selfPtr @ x1, epoch @ x2, chunkPtr @ x3)`. -/
@[expose] def ct1AckRecvEkChunkSpec (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged
      spqrPolyApi (spqrAuthApi F))
    (epoch : Epoch) (chunk : Chunk) (extraLog : SepProp)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = epoch ∧ rb.x3 = chunkPtr ∧
      !(self.recv_ek_chunk K epoch chunk).isPanic ∧ DecoderRecvWf self.receiving_ek ∧
      outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x218 ≤ 2 ^ 64 ∧
      selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x210 ≤ 2 ^ 64 ∧
      chunkPtr.toNat + 34 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x218 ∗
    UnchunkedCt1SentOwn block selfPtr .full self.uc ∗
    PolyDecoderOwn block (selfPtr + 0x80#64) .full self.receiving_ek ∗
    ChunkOwn chunkPtr dqChunk chunk ∗
    heap physAvail slotsAvail ∗
    extraLog
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      Ct1AckRecvEkResOwn block outPtr .full (self.recv_ek_chunk K epoch chunk) ∗
      ptsToUninit selfPtr 0x210 ∗
      ChunkOwn chunkPtr dqChunk chunk ∗
      heap physAfter slotsAfter ∗
      extraLog

@[simp] theorem ct1AckRecvEkChunkSpec_frameX16 (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged
      spqrPolyApi (spqrAuthApi F))
    (ep : Epoch) (chunk : Chunk) (extraLog : SepProp) (pa sa pn sln sn : Nat) :
    (ct1AckRecvEkChunkSpec F K heap block outPtr selfPtr chunkPtr dqChunk self ep chunk extraLog pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem ct1AckRecvEkChunkSpec_frameX30 (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged
      spqrPolyApi (spqrAuthApi F))
    (ep : Epoch) (chunk : Chunk) (extraLog : SepProp) (pa sa pn sln sn : Nat) :
    (ct1AckRecvEkChunkSpec F K heap block outPtr selfPtr chunkPtr dqChunk self ep chunk extraLog pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- 7. `NoHeaderReceived::recv_hdr_chunk(outPtr @ x0, selfPtr @ x1, epoch @ x2, chunkPtr @ x3)`. -/
@[expose] def noHdrRecvHdrChunkSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived
      spqrPolyApi (spqrAuthApi F))
    (epoch : Epoch) (chunk : Chunk)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = epoch ∧ rb.x3 = chunkPtr ∧
      !(self.recv_hdr_chunk epoch chunk).isPanic ∧ DecoderRecvWf self.receiving_hdr ∧
      outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x1e0 ≤ 2 ^ 64 ∧
      selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x1c8 ≤ 2 ^ 64 ∧
      chunkPtr.toNat + 34 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x1e0 ∗
    UnchunkedNoHeaderReceivedOwn block selfPtr .full self.uc ∗
    PolyDecoderOwn block (selfPtr + 0x38#64) .full self.receiving_hdr ∗
    ChunkOwn chunkPtr dqChunk chunk ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      NoHdrRecvHdrResOwn block outPtr .full (self.recv_hdr_chunk epoch chunk) ∗
      ptsToUninit selfPtr 0x1c8 ∗
      ChunkOwn chunkPtr dqChunk chunk ∗
      heap physAfter slotsAfter

@[simp] theorem noHdrRecvHdrChunkSpec_frameX16 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived
      spqrPolyApi (spqrAuthApi F))
    (ep : Epoch) (chunk : Chunk) (pa sa pn sln sn : Nat) :
    (noHdrRecvHdrChunkSpec F heap block outPtr selfPtr chunkPtr dqChunk self ep chunk pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem noHdrRecvHdrChunkSpec_frameX30 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived
      spqrPolyApi (spqrAuthApi F))
    (ep : Epoch) (chunk : Chunk) (pa sa pn sln sn : Nat) :
    (noHdrRecvHdrChunkSpec F heap block outPtr selfPtr chunkPtr dqChunk self ep chunk pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- 8. `KeysSampled::recv_ct1_chunk(outPtr @ x0, selfPtr @ x1, epoch @ x2, chunkPtr @ x3)`. -/
@[expose] def keysSampledRecvCt1ChunkSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F))
    (epoch : Epoch) (chunk : Chunk)
    (res : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = epoch ∧ rb.x3 = chunkPtr ∧
      self.recv_ct1_chunk epoch chunk = .ok res ∧
      outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x370 ≤ 2 ^ 64 ∧
      selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x1f8 ≤ 2 ^ 64 ∧
      chunkPtr.toNat + 34 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x370 ∗
    PolyEncoderOwn block selfPtr .full self.sending_hdr ∗
    UnchunkedHeaderSentOwn block (selfPtr + 0x190#64) .full self.uc ∗
    ChunkOwn chunkPtr dqChunk chunk ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter ∧
        DecoderRecvWf res.receiving_ct1⌝ ∗
      ChunkedHeaderSentOwn block outPtr .full res ∗
      ptsToUninit selfPtr 0x1f8 ∗
      ChunkOwn chunkPtr dqChunk chunk ∗
      heap physAfter slotsAfter

@[simp] theorem keysSampledRecvCt1ChunkSpec_frameX16 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F))
    (ep : Epoch) (chunk : Chunk)
    (res : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (pa sa pn sln sn : Nat) :
    (keysSampledRecvCt1ChunkSpec F heap block outPtr selfPtr chunkPtr dqChunk self ep chunk res pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem keysSampledRecvCt1ChunkSpec_frameX30 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F))
    (ep : Epoch) (chunk : Chunk)
    (res : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (pa sa pn sln sn : Nat) :
    (keysSampledRecvCt1ChunkSpec F heap block outPtr selfPtr chunkPtr dqChunk self ep chunk res pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- 9. `HeaderSent::recv_ct1_chunk(outPtr @ x0, selfPtr @ x1, epoch @ x2, chunkPtr @ x3)`. -/
@[expose] def headerSentRecvCt1ChunkSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (epoch : Epoch) (chunk : Chunk)
    (res : HeaderSentRecvChunk spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = epoch ∧ rb.x3 = chunkPtr ∧
      self.recv_ct1_chunk epoch chunk = .ok res ∧ DecoderRecvWf self.receiving_ct1 ∧
      outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x370 ≤ 2 ^ 64 ∧
      selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x370 ≤ 2 ^ 64 ∧
      chunkPtr.toNat + 34 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x370 ∗
    ChunkedHeaderSentOwn block selfPtr .full self ∗
    ChunkOwn chunkPtr dqChunk chunk ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      HeaderSentRecvCt1OutOwn block outPtr .full res ∗
      ptsToUninit selfPtr 0x370 ∗
      ChunkOwn chunkPtr dqChunk chunk ∗
      heap physAfter slotsAfter

@[simp] theorem headerSentRecvCt1ChunkSpec_frameX16 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (ep : Epoch) (chunk : Chunk) (res : HeaderSentRecvChunk spqrPolyApi (spqrAuthApi F))
    (pa sa pn sln sn : Nat) :
    (headerSentRecvCt1ChunkSpec F heap block outPtr selfPtr chunkPtr dqChunk self ep chunk res pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem headerSentRecvCt1ChunkSpec_frameX30 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (ep : Epoch) (chunk : Chunk) (res : HeaderSentRecvChunk spqrPolyApi (spqrAuthApi F))
    (pa sa pn sln sn : Nat) :
    (headerSentRecvCt1ChunkSpec F heap block outPtr selfPtr chunkPtr dqChunk self ep chunk res pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- 10. `Ct1Received::recv_ct2_chunk(outPtr @ x0, selfPtr @ x1, epoch @ x2, chunkPtr @ x3)`. -/
@[expose] def ct1RecvRecvCt2ChunkSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received spqrPolyApi (spqrAuthApi F))
    (epoch : Epoch) (chunk : Chunk)
    (res : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
      spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = epoch ∧ rb.x3 = chunkPtr ∧
      self.recv_ct2_chunk epoch chunk = .ok res ∧
      outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x1f8 ≤ 2 ^ 64 ∧
      selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x1f8 ≤ 2 ^ 64 ∧
      chunkPtr.toNat + 34 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x1f8 ∗
    ChunkedCt1ReceivedOwn block selfPtr .full self ∗
    ChunkOwn chunkPtr dqChunk chunk ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter ∧
        DecoderRecvWf res.receiving_ct2⌝ ∗
      ChunkedEkSentCt1ReceivedOwn block outPtr .full res ∗
      ptsToUninit selfPtr 0x1f8 ∗
      ChunkOwn chunkPtr dqChunk chunk ∗
      heap physAfter slotsAfter

@[simp] theorem ct1RecvRecvCt2ChunkSpec_frameX16 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received spqrPolyApi (spqrAuthApi F))
    (ep : Epoch) (chunk : Chunk)
    (res : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
      spqrPolyApi (spqrAuthApi F))
    (pa sa pn sln sn : Nat) :
    (ct1RecvRecvCt2ChunkSpec F heap block outPtr selfPtr chunkPtr dqChunk self ep chunk res pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem ct1RecvRecvCt2ChunkSpec_frameX30 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received spqrPolyApi (spqrAuthApi F))
    (ep : Epoch) (chunk : Chunk)
    (res : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
      spqrPolyApi (spqrAuthApi F))
    (pa sa pn sln sn : Nat) :
    (ct1RecvRecvCt2ChunkSpec F heap block outPtr selfPtr chunkPtr dqChunk self ep chunk res pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- 11. `EkSentCt1Received::recv_ct2_chunk(outPtr @ x0, selfPtr @ x1, epoch @ x2, chunkPtr @ x3)`. -/
@[expose] def ekSentCt1RecvRecvCt2ChunkSpec (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
      spqrPolyApi (spqrAuthApi F))
    (epoch : Epoch) (chunk : Chunk)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = epoch ∧ rb.x3 = chunkPtr ∧
      !(self.recv_ct2_chunk K epoch chunk).isPanic ∧ DecoderRecvWf self.receiving_ct2 ∧
      (self.uc.auth.rootKey.length + 32 ≤ MAX_MALLOC_REQ ∨ physAvail ≤ MAX_MALLOC_REQ) ∧
      outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x1f8 ≤ 2 ^ 64 ∧
      selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x1f8 ≤ 2 ^ 64 ∧
      chunkPtr.toNat + 34 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x1f8 ∗
    ChunkedEkSentCt1ReceivedOwn block selfPtr .full self ∗
    ChunkOwn chunkPtr dqChunk chunk ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      EkSentCt1RecvCt2ResOwn block outPtr .full (self.recv_ct2_chunk K epoch chunk) ∗
      ptsToUninit selfPtr 0x1f8 ∗
      ChunkOwn chunkPtr dqChunk chunk ∗
      heap physAfter slotsAfter

@[simp] theorem ekSentCt1RecvRecvCt2ChunkSpec_frameX16 (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
      spqrPolyApi (spqrAuthApi F))
    (ep : Epoch) (chunk : Chunk) (pa sa pn sln sn : Nat) :
    (ekSentCt1RecvRecvCt2ChunkSpec F K heap block outPtr selfPtr chunkPtr dqChunk self ep chunk pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem ekSentCt1RecvRecvCt2ChunkSpec_frameX30 (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
      spqrPolyApi (spqrAuthApi F))
    (ep : Epoch) (chunk : Chunk) (pa sa pn sln sn : Nat) :
    (ekSentCt1RecvRecvCt2ChunkSpec F K heap block outPtr selfPtr chunkPtr dqChunk self ep chunk pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩


/-- Bundle of all 11 `ChunkedRecv` `AbiCallOk` contracts so `StatesRecvArm*` compiles in parallel
with `ChunkedRecv*`. -/
structure SpqrChunkedRecvContracts (F : ShaCompress) (K : MlKem)
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (m : MallocngIface onExit pl) where
  ct2NextSN : Nat
  ct1RecvEkSN : Nat
  sendCt2PN : Nat → Nat
  sendCt2SlN : Nat
  sendCt2SN : Nat
  sendCt2EncPN : Nat
  sendCt2EncSlN : Nat
  sendCt2EncSN : Nat
  ekRecvAckPN : Nat → Nat
  ekRecvAckSlN : Nat
  ekRecvAckSN : Nat
  ct1AckPN : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged
    spqrPolyApi (spqrAuthApi F) → Nat
  ct1AckSlN : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged
    spqrPolyApi (spqrAuthApi F) → Nat
  ct1AckSN : Nat
  noHdrPN : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived
    spqrPolyApi (spqrAuthApi F) → Nat
  noHdrSlN : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived
    spqrPolyApi (spqrAuthApi F) → Nat
  noHdrSN : Nat
  keysSampledPN : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled
    spqrPolyApi (spqrAuthApi F) → Nat
  keysSampledSlN : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled
    spqrPolyApi (spqrAuthApi F) → Nat
  keysSampledSN : Nat
  hdrSentPN : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent
    spqrPolyApi (spqrAuthApi F) → Nat
  hdrSentSlN : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent
    spqrPolyApi (spqrAuthApi F) → Nat
  hdrSentSN : Nat
  ct1RecvPN : Nat
  ct1RecvSlN : Nat
  ct1RecvSN : Nat
  ekSentCt1PN : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
    spqrPolyApi (spqrAuthApi F) → Nat
  ekSentCt1SlN : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
    spqrPolyApi (spqrAuthApi F) → Nat
  ekSentCt1SN : Nat
  ct2_next_ok : ∀ outPtr selfPtr self ep res pa sa,
    AbiCallOk onExit (pl.atomAddr ct2SampledRecvNextEpochAtom.id) ctx
      (ct2SampledRecvNextEpochSpec F m.Heap m.Block outPtr selfPtr self ep res pa sa ct2NextSN)
  ct1_recv_ek_ok : ∀ outPtr selfPtr ekVecPtr self ep ek pa sa,
    AbiCallOk onExit (pl.atomAddr ct1SentRecvEkAtom.id) ctx
      (ct1SentRecvEkSpec F K m.Heap m.Block outPtr selfPtr ekVecPtr self ep ek pa sa ct1RecvEkSN)
  send_ct2_ok : ∀ outPtr selfPtr self res dqLog logVal pa sa,
    AbiCallOk onExit (pl.atomAddr ct1SentEkRecvSendCt2Atom.id) ctx
      (ct1SentEkRecvSendCt2Spec F K m.Heap m.Block outPtr selfPtr self res
        (LogFilterOff pl dqLog logVal) pa sa (sendCt2PN self.ct1.length) sendCt2SlN sendCt2SN)
  send_ct2_enc_ok : ∀ outPtr ct2Ptr macPtr dqCt2 dqMac ct2 mac enc pa sa,
    ct2.length = 128 → mac.length = 32 →
    AbiCallOk onExit (pl.atomAddr sendCt2EncoderAtom.id) ctx
      (sendCt2EncoderSpec m.Heap m.Block outPtr ct2Ptr macPtr dqCt2 dqMac ct2 mac enc
        pa sa sendCt2EncPN sendCt2EncSlN sendCt2EncSN)
  ek_recv_ack_ok : ∀ outPtr selfPtr self ep res dqLog logVal pa sa,
    AbiCallOk onExit (pl.atomAddr ekRecvCt1SampledRecvCt1AckAtom.id) ctx
      (ekRecvCt1SampledRecvCt1AckSpec F K m.Heap m.Block outPtr selfPtr self ep res
        (LogFilterOff pl dqLog logVal) pa sa (ekRecvAckPN self.uc.ct1.length) ekRecvAckSlN ekRecvAckSN)
  ct1_ack_ok : ∀ outPtr selfPtr chunkPtr dqChunk self ep chunk dqLog logVal pa sa,
    AbiCallOk onExit (pl.atomAddr ct1AckRecvEkChunkAtom.id) ctx
      (ct1AckRecvEkChunkSpec F K m.Heap m.Block outPtr selfPtr chunkPtr dqChunk self ep chunk
        (LogFilterOff pl dqLog logVal) pa sa (ct1AckPN self) (ct1AckSlN self) ct1AckSN)
  no_hdr_ok : ∀ outPtr selfPtr chunkPtr dqChunk self ep chunk pa sa,
    AbiCallOk onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id) ctx
      (noHdrRecvHdrChunkSpec F m.Heap m.Block outPtr selfPtr chunkPtr dqChunk self ep chunk
        pa sa (noHdrPN self) (noHdrSlN self) noHdrSN)
  keys_sampled_ok : ∀ outPtr selfPtr chunkPtr dqChunk self ep chunk res pa sa,
    AbiCallOk onExit (pl.atomAddr keysSampledRecvCt1ChunkAtom.id) ctx
      (keysSampledRecvCt1ChunkSpec F m.Heap m.Block outPtr selfPtr chunkPtr dqChunk
        self ep chunk res pa sa (keysSampledPN self) (keysSampledSlN self) keysSampledSN)
  hdr_sent_ok : ∀ outPtr selfPtr chunkPtr dqChunk self ep chunk res pa sa,
    AbiCallOk onExit (pl.atomAddr headerSentRecvCt1ChunkAtom.id) ctx
      (headerSentRecvCt1ChunkSpec F m.Heap m.Block outPtr selfPtr chunkPtr dqChunk
        self ep chunk res pa sa (hdrSentPN self) (hdrSentSlN self) hdrSentSN)
  ct1_recv_ok : ∀ outPtr selfPtr chunkPtr dqChunk self ep chunk res pa sa,
    AbiCallOk onExit (pl.atomAddr ct1RecvRecvCt2ChunkAtom.id) ctx
      (ct1RecvRecvCt2ChunkSpec F m.Heap m.Block outPtr selfPtr chunkPtr dqChunk
        self ep chunk res pa sa ct1RecvPN ct1RecvSlN ct1RecvSN)
  ek_sent_ct1_ok : ∀ outPtr selfPtr chunkPtr dqChunk self ep chunk pa sa,
    AbiCallOk onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id) ctx
      (ekSentCt1RecvRecvCt2ChunkSpec F K m.Heap m.Block outPtr selfPtr chunkPtr dqChunk
        self ep chunk pa sa (ekSentCt1PN self) (ekSentCt1SlN self) ekSentCt1SN)

end LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs
