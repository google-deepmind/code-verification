/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model
public import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc4b1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpqrV1.Top.StateSizeBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5b
import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase
import LibsignalBinary.Proofs.SpqrV1Sync.Codec.PbState
import LibsignalBinary.Proofs.SpqrV1Sync.ChainSyncBase
import LibsignalBinary.Proofs.SpqrV1Sync.ErasureDefs
import LibsignalBinary.Proofs.SpqrV1Sync.TopInSync
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Defs
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.TightSize

/-!
# Per-Message Canonical `DeserHeap0` Costs & `TopStateTight` Budget (`Spqr.PoolAlloc4b`)

Part of [LibsignalBinary](../../../README.md).

Proves `topStateTight_canonical_and_budget`: every `TopStateTight F K bs` state is canonical
`PqRatchetState.encodeRaw s` (`bs ≠ []`, `bs.length ≤ 286196`, `spqrDecodeState bs = .ok s`) with
`pqStatePoolPhys s ≤ 3,500,000` (`3.5 MB`) and `pqStatePoolSlots6400 s ≤ 6400 * 512`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.PoolAlloc4b

open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Chain ChainEpoch ChainEpochPB ChainPB EpochDirectionPB MlKem
  PolyDecoder PolyEncoder PolynomialDecoder PolynomialEncoder PqRatchetState
  ProtoAuthenticator V1State VersionNegotiationPB pbToPqRatchetState
  protoPolyDecoderToPb protoPolyEncoderToPb spqrAuthApi spqrPolyApi
)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeState spqrDecodeState)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b (poolAllocSlots6400)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (
  spqrDecodeState_eq_map_decodeState_spqrDeps
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc4b1 (
  bytesFreshPoolPhys bytesFreshPoolPhys_le_linear bytesFreshPoolSlots6400
  bytesFreshPoolSlots6400_le_max repeatedBytesPoolPhys repeatedBytesPoolPhys_zero_le
  repeatedBytesPoolSlots6400 repeatedBytesPoolSlots6400_zero_le
)
open CryptoVerification.SpqrV1.Top.StateSize (
  optRaw rawChCt1Acknowledged rawChCt1Received rawChCt1Sampled rawChCt2Sampled
  rawChEkReceivedCt1Sampled rawChEkSentCt1Received rawChHeaderReceived rawChHeaderSent
  rawChKeysSampled rawChNoHeaderReceived rawInnerState rawPolyDec rawPolyEnc
  rawUcCt1Sent rawUcCt1SentEkReceived rawUcCt2Sent rawUcEkSent rawUcEkSentCt1Received
  rawUcHeaderReceived rawUcHeaderSent rawUcNoHeaderReceived rawV1State
)
open CryptoVerification.SpqrV1Sync.Codec (decodeState_spqrDeps_encodeState encodeState_eq_nil)
open CryptoVerification.SpqrV1Sync.ChainSync (ChainOk length_seedAt nextAt)
open CryptoVerification.SpqrV1Sync.Erasure (msgPoints)
open CryptoVerification.SpqrV1Sync.InSync (St)
open CryptoVerification.SpqrV1Sync.TopSync (SendPrevNil topPb vnOf)
open CryptoVerification.SpqrV1Sync.SendTotal (
  AuthOk BOkTight DecWF EncWF RecvSmallTight chainCur_le_phiB st_bSize_tight
)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (
  TopStateTight topStateTightW_length_le
)

/-! ## 1. Per-Message Canonical `DeserHeap0` Costs -/

@[expose] def vnPoolPhys (m : VersionNegotiationPB) : Nat :=
  bytesFreshPoolPhys m.authKey.length

@[expose] def vnPoolSlots6400 (m : VersionNegotiationPB) : Nat :=
  bytesFreshPoolSlots6400 m.authKey.length

@[expose] def epochDirPoolPhys (m : EpochDirectionPB) : Nat :=
  bytesFreshPoolPhys m.next.length + bytesFreshPoolPhys m.prev.length

@[expose] def epochDirPoolSlots6400 (m : EpochDirectionPB) : Nat :=
  bytesFreshPoolSlots6400 m.next.length + bytesFreshPoolSlots6400 m.prev.length

@[expose] def chainEpochPoolPhys (m : ChainEpochPB) : Nat :=
  optRaw epochDirPoolPhys m.send + optRaw epochDirPoolPhys m.recv

@[expose] def chainEpochPoolSlots6400 (m : ChainEpochPB) : Nat :=
  optRaw epochDirPoolSlots6400 m.send + optRaw epochDirPoolSlots6400 m.recv

@[expose] def chainLinksPoolPhys (links : List ChainEpochPB) : Nat :=
  (if links = [] then 0 else poolAllocPhys 448) + (links.map chainEpochPoolPhys).sum

@[expose] def chainLinksPoolSlots6400 (links : List ChainEpochPB) : Nat :=
  (if links = [] then 0 else poolAllocSlots6400 448) + (links.map chainEpochPoolSlots6400).sum

@[expose] def chainPoolPhys (m : ChainPB) : Nat :=
  chainLinksPoolPhys m.links + bytesFreshPoolPhys m.nextRoot.length

@[expose] def chainPoolSlots6400 (m : ChainPB) : Nat :=
  chainLinksPoolSlots6400 m.links + bytesFreshPoolSlots6400 m.nextRoot.length

@[expose] def authPoolPhys (m : ProtoAuthenticator) : Nat :=
  bytesFreshPoolPhys m.rootKey.length + bytesFreshPoolPhys m.macKey.length

@[expose] def authPoolSlots6400 (m : ProtoAuthenticator) : Nat :=
  bytesFreshPoolSlots6400 m.rootKey.length + bytesFreshPoolSlots6400 m.macKey.length

@[expose] def polyDecPoolPhys (m : PolynomialDecoder) : Nat :=
  repeatedBytesPoolPhys 0 m.pts

@[expose] def polyDecPoolSlots6400 (m : PolynomialDecoder) : Nat :=
  repeatedBytesPoolSlots6400 0 m.pts

@[expose] def polyEncPoolPhys (m : PolynomialEncoder) : Nat :=
  repeatedBytesPoolPhys 0 m.pts + repeatedBytesPoolPhys 0 m.polys

@[expose] def polyEncPoolSlots6400 (m : PolynomialEncoder) : Nat :=
  repeatedBytesPoolSlots6400 0 m.pts + repeatedBytesPoolSlots6400 0 m.polys

@[expose] def ucEkSentCt1RecvPoolPhys (m : V1State.Unchunked.EkSentCt1Received) : Nat :=
  optRaw authPoolPhys m.auth + bytesFreshPoolPhys m.dk.length + bytesFreshPoolPhys m.ct1.length

@[expose] def ucEkSentCt1RecvPoolSlots6400 (m : V1State.Unchunked.EkSentCt1Received) : Nat :=
  optRaw authPoolSlots6400 m.auth + bytesFreshPoolSlots6400 m.dk.length +
    bytesFreshPoolSlots6400 m.ct1.length

@[expose] def ucCt1SentPoolPhys (m : V1State.Unchunked.Ct1Sent) : Nat :=
  optRaw authPoolPhys m.auth + bytesFreshPoolPhys m.hdr.length +
    bytesFreshPoolPhys m.es.length + bytesFreshPoolPhys m.ct1.length

@[expose] def ucCt1SentPoolSlots6400 (m : V1State.Unchunked.Ct1Sent) : Nat :=
  optRaw authPoolSlots6400 m.auth + bytesFreshPoolSlots6400 m.hdr.length +
    bytesFreshPoolSlots6400 m.es.length + bytesFreshPoolSlots6400 m.ct1.length

@[expose] def innerStatePoolPhys : V1State.InnerState → Nat
  | .keysUnsampled v => optRaw (fun u => optRaw authPoolPhys u.auth) v.uc
  | .keysSampled v =>
    optRaw (fun u => optRaw authPoolPhys u.auth + bytesFreshPoolPhys u.ek.length +
      bytesFreshPoolPhys u.dk.length) v.uc + optRaw polyEncPoolPhys v.sendingHdr
  | .headerSent v =>
    optRaw (fun u => optRaw authPoolPhys u.auth + bytesFreshPoolPhys u.dk.length) v.uc +
      optRaw polyEncPoolPhys v.sendingEk + optRaw polyDecPoolPhys v.receivingCt1
  | .ct1Received v =>
    optRaw ucEkSentCt1RecvPoolPhys v.uc + optRaw polyEncPoolPhys v.sendingEk
  | .ekSentCt1Received v =>
    optRaw ucEkSentCt1RecvPoolPhys v.uc + optRaw polyDecPoolPhys v.receivingCt2
  | .noHeaderReceived v =>
    optRaw (fun u => optRaw authPoolPhys u.auth) v.uc + optRaw polyDecPoolPhys v.receivingHdr
  | .headerReceived v =>
    optRaw (fun u => optRaw authPoolPhys u.auth + bytesFreshPoolPhys u.hdr.length) v.uc +
      optRaw polyDecPoolPhys v.receivingEk
  | .ct1Sampled v =>
    optRaw ucCt1SentPoolPhys v.uc + optRaw polyEncPoolPhys v.sendingCt1 +
      optRaw polyDecPoolPhys v.receivingEk
  | .ekReceivedCt1Sampled v =>
    optRaw (fun u => optRaw authPoolPhys u.auth + bytesFreshPoolPhys u.es.length +
      bytesFreshPoolPhys u.ek.length + bytesFreshPoolPhys u.ct1.length) v.uc +
      optRaw polyEncPoolPhys v.sendingCt1
  | .ct1Acknowledged v =>
    optRaw ucCt1SentPoolPhys v.uc + optRaw polyDecPoolPhys v.receivingEk
  | .ct2Sampled v =>
    optRaw (fun u => optRaw authPoolPhys u.auth) v.uc + optRaw polyEncPoolPhys v.sendingCt2

@[expose] def innerStatePoolSlots6400 : V1State.InnerState → Nat
  | .keysUnsampled v => optRaw (fun u => optRaw authPoolSlots6400 u.auth) v.uc
  | .keysSampled v =>
    optRaw (fun u => optRaw authPoolSlots6400 u.auth + bytesFreshPoolSlots6400 u.ek.length +
      bytesFreshPoolSlots6400 u.dk.length) v.uc + optRaw polyEncPoolSlots6400 v.sendingHdr
  | .headerSent v =>
    optRaw (fun u => optRaw authPoolSlots6400 u.auth + bytesFreshPoolSlots6400 u.dk.length) v.uc +
      optRaw polyEncPoolSlots6400 v.sendingEk + optRaw polyDecPoolSlots6400 v.receivingCt1
  | .ct1Received v =>
    optRaw ucEkSentCt1RecvPoolSlots6400 v.uc + optRaw polyEncPoolSlots6400 v.sendingEk
  | .ekSentCt1Received v =>
    optRaw ucEkSentCt1RecvPoolSlots6400 v.uc + optRaw polyDecPoolSlots6400 v.receivingCt2
  | .noHeaderReceived v =>
    optRaw (fun u => optRaw authPoolSlots6400 u.auth) v.uc +
      optRaw polyDecPoolSlots6400 v.receivingHdr
  | .headerReceived v =>
    optRaw (fun u => optRaw authPoolSlots6400 u.auth +
      bytesFreshPoolSlots6400 u.hdr.length) v.uc + optRaw polyDecPoolSlots6400 v.receivingEk
  | .ct1Sampled v =>
    optRaw ucCt1SentPoolSlots6400 v.uc + optRaw polyEncPoolSlots6400 v.sendingCt1 +
      optRaw polyDecPoolSlots6400 v.receivingEk
  | .ekReceivedCt1Sampled v =>
    optRaw (fun u => optRaw authPoolSlots6400 u.auth + bytesFreshPoolSlots6400 u.es.length +
      bytesFreshPoolSlots6400 u.ek.length + bytesFreshPoolSlots6400 u.ct1.length) v.uc +
      optRaw polyEncPoolSlots6400 v.sendingCt1
  | .ct1Acknowledged v =>
    optRaw ucCt1SentPoolSlots6400 v.uc + optRaw polyDecPoolSlots6400 v.receivingEk
  | .ct2Sampled v =>
    optRaw (fun u => optRaw authPoolSlots6400 u.auth) v.uc +
      optRaw polyEncPoolSlots6400 v.sendingCt2

@[expose] def v1PoolPhys (m : V1State) : Nat :=
  optRaw innerStatePoolPhys m.innerState

@[expose] def v1PoolSlots6400 (m : V1State) : Nat :=
  optRaw innerStatePoolSlots6400 m.innerState

@[expose] def pqStatePoolPhys (m : PqRatchetState) : Nat :=
  optRaw vnPoolPhys m.versionNegotiation + optRaw chainPoolPhys m.chain +
    match m.inner with
    | none => 0
    | some (.v1 v) => v1PoolPhys v

@[expose] def pqStatePoolSlots6400 (m : PqRatchetState) : Nat :=
  optRaw vnPoolSlots6400 m.versionNegotiation + optRaw chainPoolSlots6400 m.chain +
    match m.inner with
    | none => 0
    | some (.v1 v) => v1PoolSlots6400 v

/-- Structural bounds on a canonical `InnerState` guaranteeing every `Vec<Vec<u8>>` has `≤ 16` slices. -/
@[expose] def InnerStateSlicesOk : V1State.InnerState → Prop
  | .keysUnsampled _ => True
  | .keysSampled v => ∀ e, v.sendingHdr = some e → e.pts.length ≤ 16 ∧ e.polys.length ≤ 16
  | .headerSent v =>
    (∀ e, v.sendingEk = some e → e.pts.length ≤ 16 ∧ e.polys.length ≤ 16) ∧
      (∀ d, v.receivingCt1 = some d → d.pts.length ≤ 16)
  | .ct1Received v => ∀ e, v.sendingEk = some e → e.pts.length ≤ 16 ∧ e.polys.length ≤ 16
  | .ekSentCt1Received v => ∀ d, v.receivingCt2 = some d → d.pts.length ≤ 16
  | .noHeaderReceived v => ∀ d, v.receivingHdr = some d → d.pts.length ≤ 16
  | .headerReceived v => ∀ d, v.receivingEk = some d → d.pts.length ≤ 16
  | .ct1Sampled v =>
    (∀ e, v.sendingCt1 = some e → e.pts.length ≤ 16 ∧ e.polys.length ≤ 16) ∧
      (∀ d, v.receivingEk = some d → d.pts.length ≤ 16)
  | .ekReceivedCt1Sampled v =>
    ∀ e, v.sendingCt1 = some e → e.pts.length ≤ 16 ∧ e.polys.length ≤ 16
  | .ct1Acknowledged v => ∀ d, v.receivingEk = some d → d.pts.length ≤ 16
  | .ct2Sampled v => ∀ e, v.sendingCt2 = some e → e.pts.length ≤ 16 ∧ e.polys.length ≤ 16

/-- Structural canonical invariants extracted from `TopStateTight F K bs`. -/
structure PqStateCanonicalOk (s : PqRatchetState) : Prop where
  chain_links_le : ∀ ch, s.chain = some ch → ch.links.length ≤ 4
  v1_some : ∃ v : V1State, ∃ is : V1State.InnerState,
    s.inner = some (.v1 v) ∧ v.innerState = some is ∧ InnerStateSlicesOk is

/-! ## 2. `BOkTight`, `ChainOk`, & `TopStateTight` Budget Bounds -/

private theorem authPool_bounds {F : ShaCompress} {a : CryptoVerification.LibsignalSpqrV1.Authenticator}
    (ha : AuthOk a) :
    let pb := (spqrAuthApi F).into_pb a
    authPoolPhys pb ≤ 1536 ∧ authPoolSlots6400 pb ≤ 1500 := by
  rcases ha with ⟨hr, hm⟩
  change bytesFreshPoolPhys a.rootKey.length + bytesFreshPoolPhys a.macKey.length ≤ 1536 ∧
    bytesFreshPoolSlots6400 a.rootKey.length + bytesFreshPoolSlots6400 a.macKey.length ≤ 1500
  rw [hr, hm]; decide

private theorem polyDec_bounds {n : Nat} {d : PolyDecoder} (hd : DecWF n d) :
    let pd := spqrPolyApi.decoder_into_pb d
    pd.pts.length ≤ 16 ∧
      polyDecPoolPhys pd ≤ 837120 + 4 * rawPolyDec pd ∧
      polyDecPoolSlots6400 pd ≤ 870950 := by
  rcases hd with ⟨_, hlen, _⟩
  have hp_len : (spqrPolyApi.decoder_into_pb d).pts.length = 16 := by
    simpa [spqrPolyApi, PolyDecoder.intoPb, protoPolyDecoderToPb] using hlen
  refine ⟨by omega, ?_, ?_⟩
  · have h1 := repeatedBytesPoolPhys_zero_le (spqrPolyApi.decoder_into_pb d).pts (by omega)
    unfold polyDecPoolPhys rawPolyDec
    dsimp only [CryptoVerification.LibsignalSpqrV1.Bytes] at h1 ⊢
    rw [hp_len] at h1; split at h1 <;> omega
  · have h2 := repeatedBytesPoolSlots6400_zero_le (spqrPolyApi.decoder_into_pb d).pts (by omega)
    unfold polyDecPoolSlots6400
    rw [hp_len] at h2; split at h2 <;> omega

private theorem polyEnc_bounds {len : Nat} {e : PolyEncoder} (he : EncWF len e) :
    let pe := spqrPolyApi.encoder_into_pb e
    (pe.pts.length ≤ 16 ∧ pe.polys.length ≤ 16) ∧
      polyEncPoolPhys pe ≤ 837120 + 4 * rawPolyEnc pe ∧
      polyEncPoolSlots6400 pe ≤ 870950 := by
  rcases he with ⟨msg, hinv, _⟩
  rcases hinv with hs | ⟨polys, hs, hplen, _⟩
  · have hpts : (spqrPolyApi.encoder_into_pb e).pts.length = 16 := by
      simp [spqrPolyApi, PolyEncoder.intoPb, protoPolyEncoderToPb, hs, msgPoints]
    have hpol : (spqrPolyApi.encoder_into_pb e).polys = [] := by
      simp [spqrPolyApi, PolyEncoder.intoPb, protoPolyEncoderToPb, hs]
    refine ⟨⟨by omega, by simp [hpol]⟩, ?_, ?_⟩
    · have h1 := repeatedBytesPoolPhys_zero_le (spqrPolyApi.encoder_into_pb e).pts (by omega)
      unfold polyEncPoolPhys rawPolyEnc
      dsimp only [CryptoVerification.LibsignalSpqrV1.Bytes] at h1 hpol ⊢
      rw [hpts] at h1; rw [hpol]
      simp only [repeatedBytesPoolPhys, List.map_nil, List.sum_nil, Nat.add_zero]
      split at h1 <;> omega
    · have h2 := repeatedBytesPoolSlots6400_zero_le (spqrPolyApi.encoder_into_pb e).pts (by omega)
      unfold polyEncPoolSlots6400
      rw [hpts] at h2; rw [hpol]
      simp only [repeatedBytesPoolSlots6400, Nat.add_zero]; split at h2 <;> omega
  · have hpts : (spqrPolyApi.encoder_into_pb e).pts = [] := by
      simp [spqrPolyApi, PolyEncoder.intoPb, protoPolyEncoderToPb, hs]
    have hpol : (spqrPolyApi.encoder_into_pb e).polys.length = 16 := by
      simpa [spqrPolyApi, PolyEncoder.intoPb, protoPolyEncoderToPb, hs] using hplen
    refine ⟨⟨by simp [hpts], by omega⟩, ?_, ?_⟩
    · have h1 := repeatedBytesPoolPhys_zero_le (spqrPolyApi.encoder_into_pb e).polys (by omega)
      unfold polyEncPoolPhys rawPolyEnc
      dsimp only [CryptoVerification.LibsignalSpqrV1.Bytes] at h1 hpts ⊢
      rw [hpol] at h1; rw [hpts]
      simp only [repeatedBytesPoolPhys, List.map_nil, List.sum_nil, Nat.zero_add]
      split at h1 <;> omega
    · have h2 := repeatedBytesPoolSlots6400_zero_le (spqrPolyApi.encoder_into_pb e).polys (by omega)
      unfold polyEncPoolSlots6400
      rw [hpol] at h2; rw [hpts]
      simp only [repeatedBytesPoolSlots6400, Nat.zero_add]; split at h2 <;> omega

private theorem v1State_bounds {F : ShaCompress} (st : St F) (hb : BOkTight st) :
    (∃ is, st.into_pb.innerState = some is ∧ InnerStateSlicesOk is) ∧
      v1PoolPhys st.into_pb ≤ 2010752 ∧
      v1PoolSlots6400 st.into_pb ≤ 1897000 := by
  have hraw := st_bSize_tight F st hb
  rcases hb with ⟨hbok, _⟩
  cases st with
  | keysUnsampled s =>
    obtain ⟨haP, haS⟩ := authPool_bounds hbok
    refine ⟨⟨_, rfl, trivial⟩, ?_, ?_⟩
    · simpa [CryptoVerification.LibsignalSpqrV1.States.into_pb,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.into_pb,
        CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.into_pb,
        v1PoolPhys, innerStatePoolPhys, optRaw] using Nat.le_trans haP (by omega)
    · simpa [CryptoVerification.LibsignalSpqrV1.States.into_pb,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.into_pb,
        CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.into_pb,
        v1PoolSlots6400, innerStatePoolSlots6400, optRaw] using Nat.le_trans haS (by omega)
  | keysSampled s =>
    rcases hbok with ⟨ha, _, he⟩
    obtain ⟨haP, haS⟩ := authPool_bounds ha; obtain ⟨heSl, heP, heS⟩ := polyEnc_bounds he
    have := bytesFreshPoolPhys_le_linear s.uc.ek.length
    have := bytesFreshPoolPhys_le_linear s.uc.dk.length
    have := bytesFreshPoolSlots6400_le_max s.uc.ek.length
    have := bytesFreshPoolSlots6400_le_max s.uc.dk.length
    refine ⟨⟨_, rfl, fun _ h => by cases h; exact heSl⟩, ?_, ?_⟩
    · simp only [CryptoVerification.LibsignalSpqrV1.States.into_pb,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.into_pb,
        CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.HeaderSent.into_pb,
        rawV1State, optRaw, rawInnerState, rawChKeysSampled, rawUcHeaderSent,
        v1PoolPhys, innerStatePoolPhys] at hraw ⊢
      omega
    · simp only [CryptoVerification.LibsignalSpqrV1.States.into_pb,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.into_pb,
        CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.HeaderSent.into_pb,
        v1PoolSlots6400, innerStatePoolSlots6400, optRaw]; omega
  | headerSent s =>
    rcases hbok with ⟨ha, _, he, hd⟩
    obtain ⟨haP, haS⟩ := authPool_bounds ha
    obtain ⟨heSl, heP, heS⟩ := polyEnc_bounds he; obtain ⟨hdSl, hdP, hdS⟩ := polyDec_bounds hd
    have := bytesFreshPoolPhys_le_linear s.uc.dk.length
    have := bytesFreshPoolSlots6400_le_max s.uc.dk.length
    refine ⟨⟨_, rfl, fun _ h => by cases h; exact heSl, fun _ h => by cases h; exact hdSl⟩, ?_, ?_⟩
    · simp only [CryptoVerification.LibsignalSpqrV1.States.into_pb,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.into_pb,
        CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSent.into_pb,
        rawV1State, optRaw, rawInnerState, rawChHeaderSent, rawUcEkSent,
        v1PoolPhys, innerStatePoolPhys] at hraw ⊢
      omega
    · simp only [CryptoVerification.LibsignalSpqrV1.States.into_pb,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.into_pb,
        CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSent.into_pb,
        v1PoolSlots6400, innerStatePoolSlots6400, optRaw]; omega
  | ct1Received s =>
    rcases hbok with ⟨ha, _, he⟩
    obtain ⟨haP, haS⟩ := authPool_bounds ha; obtain ⟨heSl, heP, heS⟩ := polyEnc_bounds he
    have := bytesFreshPoolPhys_le_linear s.uc.dk.length
    have := bytesFreshPoolPhys_le_linear s.uc.ct1.length
    have := bytesFreshPoolSlots6400_le_max s.uc.dk.length
    have := bytesFreshPoolSlots6400_le_max s.uc.ct1.length
    refine ⟨⟨_, rfl, fun _ h => by cases h; exact heSl⟩, ?_, ?_⟩
    · simp only [CryptoVerification.LibsignalSpqrV1.States.into_pb,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.into_pb,
        CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSentCt1Received.into_pb,
        rawV1State, optRaw, rawInnerState, rawChCt1Received, rawUcEkSentCt1Received,
        v1PoolPhys, innerStatePoolPhys, ucEkSentCt1RecvPoolPhys] at hraw ⊢; omega
    · simp only [CryptoVerification.LibsignalSpqrV1.States.into_pb,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.into_pb,
        CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSentCt1Received.into_pb,
        v1PoolSlots6400, innerStatePoolSlots6400, ucEkSentCt1RecvPoolSlots6400, optRaw]; omega
  | ekSentCt1Received s =>
    rcases hbok with ⟨ha, _, hd⟩
    obtain ⟨haP, haS⟩ := authPool_bounds ha; obtain ⟨hdSl, hdP, hdS⟩ := polyDec_bounds hd
    have := bytesFreshPoolPhys_le_linear s.uc.dk.length
    have := bytesFreshPoolPhys_le_linear s.uc.ct1.length
    have := bytesFreshPoolSlots6400_le_max s.uc.dk.length
    have := bytesFreshPoolSlots6400_le_max s.uc.ct1.length
    refine ⟨⟨_, rfl, fun _ h => by cases h; exact hdSl⟩, ?_, ?_⟩
    · simp only [CryptoVerification.LibsignalSpqrV1.States.into_pb,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.into_pb,
        CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSentCt1Received.into_pb,
        rawV1State, optRaw, rawInnerState, rawChEkSentCt1Received, rawUcEkSentCt1Received,
        v1PoolPhys, innerStatePoolPhys, ucEkSentCt1RecvPoolPhys] at hraw ⊢; omega
    · simp only [CryptoVerification.LibsignalSpqrV1.States.into_pb,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.into_pb,
        CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSentCt1Received.into_pb,
        v1PoolSlots6400, innerStatePoolSlots6400, ucEkSentCt1RecvPoolSlots6400, optRaw]; omega
  | noHeaderReceived s =>
    rcases hbok with ⟨ha, hd⟩
    obtain ⟨haP, haS⟩ := authPool_bounds ha; obtain ⟨hdSl, hdP, hdS⟩ := polyDec_bounds hd
    refine ⟨⟨_, rfl, fun _ h => by cases h; exact hdSl⟩, ?_, ?_⟩
    · simp only [CryptoVerification.LibsignalSpqrV1.States.into_pb,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.into_pb,
        CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.NoHeaderReceived.into_pb,
        rawV1State, optRaw, rawInnerState, rawChNoHeaderReceived, rawUcNoHeaderReceived,
        v1PoolPhys, innerStatePoolPhys] at hraw ⊢; omega
    · simp only [CryptoVerification.LibsignalSpqrV1.States.into_pb,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.into_pb,
        CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.NoHeaderReceived.into_pb,
        v1PoolSlots6400, innerStatePoolSlots6400, optRaw]; omega
  | headerReceived s =>
    rcases hbok with ⟨ha, _, hd⟩
    obtain ⟨haP, haS⟩ := authPool_bounds ha; obtain ⟨hdSl, hdP, hdS⟩ := polyDec_bounds hd
    have := bytesFreshPoolPhys_le_linear s.uc.hdr.length
    have := bytesFreshPoolSlots6400_le_max s.uc.hdr.length
    refine ⟨⟨_, rfl, fun _ h => by cases h; exact hdSl⟩, ?_, ?_⟩
    · simp only [CryptoVerification.LibsignalSpqrV1.States.into_pb,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.into_pb,
        CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.into_pb,
        rawV1State, optRaw, rawInnerState, rawChHeaderReceived, rawUcHeaderReceived,
        v1PoolPhys, innerStatePoolPhys] at hraw ⊢; omega
    · simp only [CryptoVerification.LibsignalSpqrV1.States.into_pb,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.into_pb,
        CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.into_pb,
        v1PoolSlots6400, innerStatePoolSlots6400, optRaw]; omega
  | ct1Sampled s =>
    rcases hbok with ⟨ha, _, he, hd⟩
    obtain ⟨haP, haS⟩ := authPool_bounds ha
    obtain ⟨heSl, heP, heS⟩ := polyEnc_bounds he; obtain ⟨hdSl, hdP, hdS⟩ := polyDec_bounds hd
    have := bytesFreshPoolPhys_le_linear s.uc.hdr.length
    have := bytesFreshPoolPhys_le_linear s.uc.es.length
    have := bytesFreshPoolPhys_le_linear s.uc.ct1.length
    have := bytesFreshPoolSlots6400_le_max s.uc.hdr.length
    have := bytesFreshPoolSlots6400_le_max s.uc.es.length
    have := bytesFreshPoolSlots6400_le_max s.uc.ct1.length
    refine ⟨⟨_, rfl, fun _ h => by cases h; exact heSl, fun _ h => by cases h; exact hdSl⟩, ?_, ?_⟩
    · simp only [CryptoVerification.LibsignalSpqrV1.States.into_pb,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.into_pb,
        CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1Sent.into_pb,
        rawV1State, optRaw, rawInnerState, rawChCt1Sampled, rawUcCt1Sent,
        v1PoolPhys, innerStatePoolPhys, ucCt1SentPoolPhys] at hraw ⊢; omega
    · simp only [CryptoVerification.LibsignalSpqrV1.States.into_pb,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.into_pb,
        CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1Sent.into_pb,
        v1PoolSlots6400, innerStatePoolSlots6400, ucCt1SentPoolSlots6400, optRaw]; omega
  | ekReceivedCt1Sampled s =>
    rcases hbok with ⟨ha, _, he⟩
    obtain ⟨haP, haS⟩ := authPool_bounds ha; obtain ⟨heSl, heP, heS⟩ := polyEnc_bounds he
    have := bytesFreshPoolPhys_le_linear s.uc.es.length
    have := bytesFreshPoolPhys_le_linear s.uc.ek.length
    have := bytesFreshPoolPhys_le_linear s.uc.ct1.length
    have := bytesFreshPoolSlots6400_le_max s.uc.es.length
    have := bytesFreshPoolSlots6400_le_max s.uc.ek.length
    have := bytesFreshPoolSlots6400_le_max s.uc.ct1.length
    refine ⟨⟨_, rfl, fun _ h => by cases h; exact heSl⟩, ?_, ?_⟩
    · simp only [CryptoVerification.LibsignalSpqrV1.States.into_pb,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.into_pb,
        CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived.into_pb,
        rawV1State, optRaw, rawInnerState, rawChEkReceivedCt1Sampled, rawUcCt1SentEkReceived,
        v1PoolPhys, innerStatePoolPhys] at hraw ⊢; omega
    · simp only [CryptoVerification.LibsignalSpqrV1.States.into_pb,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.into_pb,
        CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived.into_pb,
        v1PoolSlots6400, innerStatePoolSlots6400, optRaw]; omega
  | ct1Acknowledged s =>
    rcases hbok with ⟨ha, _, hd⟩
    obtain ⟨haP, haS⟩ := authPool_bounds ha; obtain ⟨hdSl, hdP, hdS⟩ := polyDec_bounds hd
    have := bytesFreshPoolPhys_le_linear s.uc.hdr.length
    have := bytesFreshPoolPhys_le_linear s.uc.es.length
    have := bytesFreshPoolPhys_le_linear s.uc.ct1.length
    have := bytesFreshPoolSlots6400_le_max s.uc.hdr.length
    have := bytesFreshPoolSlots6400_le_max s.uc.es.length
    have := bytesFreshPoolSlots6400_le_max s.uc.ct1.length
    refine ⟨⟨_, rfl, fun _ h => by cases h; exact hdSl⟩, ?_, ?_⟩
    · simp only [CryptoVerification.LibsignalSpqrV1.States.into_pb,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.into_pb,
        CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1Sent.into_pb,
        rawV1State, optRaw, rawInnerState, rawChCt1Acknowledged, rawUcCt1Sent,
        v1PoolPhys, innerStatePoolPhys, ucCt1SentPoolPhys] at hraw ⊢; omega
    · simp only [CryptoVerification.LibsignalSpqrV1.States.into_pb,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.into_pb,
        CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1Sent.into_pb,
        v1PoolSlots6400, innerStatePoolSlots6400, ucCt1SentPoolSlots6400, optRaw]; omega
  | ct2Sampled s =>
    rcases hbok with ⟨ha, he⟩
    obtain ⟨haP, haS⟩ := authPool_bounds ha; obtain ⟨heSl, heP, heS⟩ := polyEnc_bounds he
    refine ⟨⟨_, rfl, fun _ h => by cases h; exact heSl⟩, ?_, ?_⟩
    · simp only [CryptoVerification.LibsignalSpqrV1.States.into_pb,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.into_pb,
        CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct2Sent.into_pb,
        rawV1State, optRaw, rawInnerState, rawChCt2Sampled, rawUcCt2Sent,
        v1PoolPhys, innerStatePoolPhys] at hraw ⊢
      omega
    · simp only [CryptoVerification.LibsignalSpqrV1.States.into_pb,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.into_pb,
        CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct2Sent.into_pb,
        v1PoolSlots6400, innerStatePoolSlots6400, optRaw]; omega

private theorem nextAt_length_le_32 (F : ShaCompress) {seed : List (BitVec 8)}
    (hseed : seed.length ≤ 32) :
    ∀ n : Nat, (nextAt F seed n).length ≤ 32
  | 0 => hseed
  | n + 1 => by simp [nextAt]

private theorem list_sum_map_le_three {α : Type} (f : α → Nat) (bound : Nat) :
    ∀ (xs : List α), xs.length ≤ 3 → (∀ x ∈ xs, f x ≤ bound) → (xs.map f).sum ≤ 3 * bound
  | [], _, _ => by simp
  | [x0], _, hall => by have h0 := hall x0 (by simp); simp; omega
  | [x0, x1], _, hall => by
    have h0 := hall x0 (by simp); have h1 := hall x1 (by simp); simp; omega
  | [x0, x1, x2], _, hall => by
    have h0 := hall x0 (by simp); have h1 := hall x1 (by simp)
    have h2 := hall x2 (by simp); simp; omega
  | _ :: _ :: _ :: _ :: _, hlen, _ => by simp at hlen; omega

private theorem chainPool_bounds {F : ShaCompress} {authKey : List (BitVec 8)}
    {dir : CryptoVerification.LibsignalSpqrV1.Direction} {secret : Nat → List (BitVec 8)}
    {sendCtr : Nat → Nat} {recvSet : Nat → Finset Nat} {ch : Chain}
    (hok : ChainOk F authKey dir secret sendCtr recvSet ch)
    (hsp : SendPrevNil ch) (hsm : RecvSmallTight ch) (hlen_le : ch.links.length ≤ 3) :
    chainPoolPhys ch.intoPb ≤ 1129136 ∧ chainPoolSlots6400 ch.intoPb ≤ 184450 := by
  have hroot_len : ch.nextRoot.length ≤ 32 := by rw [hok.hroot]; exact List.length_take_le 32 _
  have hrP : bytesFreshPoolPhys ch.nextRoot.length ≤ 768 := by
    unfold bytesFreshPoolPhys; split <;> [omega; (split <;> omega)]
  have hrS : bytesFreshPoolSlots6400 ch.nextRoot.length ≤ 750 := by
    unfold bytesFreshPoolSlots6400; split <;> [omega; (split <;> [omega; omega])]
  let linkPb (l : ChainEpoch) : ChainEpochPB := { send := some l.send.intoPb, recv := some l.recv.intoPb }
  have hlink : ∀ l ∈ ch.links,
      chainEpochPoolPhys (linkPb l) ≤ 367632 ∧
        chainEpochPoolSlots6400 (linkPb l) ≤ 52700 := by
    intro l hmem
    obtain ⟨i, hi, hl_eq⟩ := List.getElem_of_mem hmem
    subst hl_eq
    have hsp_i : ch.links[i].send.prev.data = [] := hsp ch.links[i] hmem
    have hsm_i : ch.links[i].recv.prev.data.length ≤ 79236 := hsm ch.links[i] hmem
    let e := (ch.sendEpoch.toNat - 1) + i
    have he_lo : ch.sendEpoch.toNat - 1 ≤ e := by omega
    have he_hi : e ≤ ch.currentEpoch.toNat := by
      have := hok.hsend_le; have := hok.hlen; omega
    have hidx_eq : e - (ch.sendEpoch.toNat - 1) = i := by omega
    obtain ⟨lr, hlr_get, hlr_ok⟩ := hok.hrecvDir e he_lo he_hi
    rw [hidx_eq, List.getElem?_eq_getElem hi] at hlr_get; cases hlr_get
    have hrn : ch.links[i].recv.next.length ≤ 32 := by
      rw [hlr_ok.hnext]; exact nextAt_length_le_32 F (by rw [length_seedAt]) _
    have hsn : ch.links[i].send.next.length ≤ 32 := by
      by_cases hi0 : i = 0 ∧ 1 ≤ ch.sendEpoch.toNat
      · rcases hi0 with ⟨rfl, hse1⟩
        have h0 := hok.hsendOld ch.links[0] hse1 (List.getElem?_eq_getElem hi)
        simp [h0]
      · obtain ⟨ls, hls_get, hls_ok⟩ := hok.hsendDir e (by omega) he_hi
        rw [hidx_eq, List.getElem?_eq_getElem hi] at hls_get; cases hls_get
        rw [hls_ok.hnext]; exact nextAt_length_le_32 F (by rw [length_seedAt]) _
    have hsnP : bytesFreshPoolPhys ch.links[i].send.next.length ≤ 768 := by
      unfold bytesFreshPoolPhys; split <;> [omega; (split <;> omega)]
    have hsnS : bytesFreshPoolSlots6400 ch.links[i].send.next.length ≤ 750 := by
      unfold bytesFreshPoolSlots6400; split <;> [omega; (split <;> [omega; omega])]
    have hrnP : bytesFreshPoolPhys ch.links[i].recv.next.length ≤ 768 := by
      unfold bytesFreshPoolPhys; split <;> [omega; (split <;> omega)]
    have hrnS : bytesFreshPoolSlots6400 ch.links[i].recv.next.length ≤ 750 := by
      unfold bytesFreshPoolSlots6400; split <;> [omega; (split <;> [omega; omega])]
    have hrpP := bytesFreshPoolPhys_le_linear ch.links[i].recv.prev.data.length
    have hrpS := bytesFreshPoolSlots6400_le_max ch.links[i].recv.prev.data.length
    simp only [linkPb, CryptoVerification.LibsignalSpqrV1.ChainEpochDirection.intoPb,
      chainEpochPoolPhys, chainEpochPoolSlots6400, optRaw, epochDirPoolPhys,
      epochDirPoolSlots6400, hsp_i, List.length_nil]
    have h0P : bytesFreshPoolPhys 0 = 0 := rfl
    have h0S : bytesFreshPoolSlots6400 0 = 0 := rfl
    omega
  have hsumP := list_sum_map_le_three (fun l => chainEpochPoolPhys (linkPb l)) 367632
    ch.links hlen_le (fun l hm => (hlink l hm).1)
  have hsumS := list_sum_map_le_three (fun l => chainEpochPoolSlots6400 (linkPb l)) 52700
    ch.links hlen_le (fun l hm => (hlink l hm).2)
  have hgP : (if List.map linkPb ch.links = [] then 0 else poolAllocPhys 448) ≤ 25472 := by
    have : poolAllocPhys 448 = 25472 := by decide
    split <;> omega
  have hgS : (if List.map linkPb ch.links = [] then 0 else poolAllocSlots6400 448) ≤ 25600 := by
    have : poolAllocSlots6400 448 = 25600 := by decide
    split <;> omega
  dsimp only [Chain.intoPb, chainPoolPhys, chainPoolSlots6400, chainLinksPoolPhys,
    chainLinksPoolSlots6400, linkPb] at hsumP hsumS hgP hgS ⊢
  simp only [List.map_map, Function.comp_def]
  omega

/-- Extracts the canonical `PqRatchetState`, non-emptiness, `.ok` decode result, slice bounds, and
`3.5 MB / 512`-slot pool budget from `TopStateTight F K bs`. -/
theorem topStateTight_canonical_and_budget (F : ShaCompress) (K : MlKem) {bs : List (BitVec 8)}
    (htight : TopStateTight F K bs) :
    ∃ s : PqRatchetState,
      bs = PqRatchetState.encodeRaw s ∧
      bs ≠ [] ∧
      bs.length ≤ 286196 ∧
      spqrDecodeState bs = .ok s ∧
      PqStateCanonicalOk s ∧
      pqStatePoolPhys s ≤ 3500000 ∧
      pqStatePoolSlots6400 s ≤ 6400 * 512 := by
  rcases htight with ⟨w, hw⟩
  have hlen_le : bs.length ≤ 286196 := topStateTightW_length_le F K hw
  let s : PqRatchetState := pbToPqRatchetState (topPb w.st w.vn? w.ch?)
  have hbs_eq : bs = PqRatchetState.encodeRaw s := by rw [hw.htop.hbytes]; rfl
  obtain ⟨⟨is, his, hsl⟩, hvP, hvS⟩ := v1State_bounds w.st hw.hbok
  have hs_inner : s.inner = some (.v1 w.st.into_pb) := rfl
  have hbs_ne : bs ≠ [] := by
    rw [hbs_eq]; intro hnil
    have heq := encodeState_eq_nil s
      (by rw [show encodeState s = PqRatchetState.encodeRaw s from rfl, ← hbs_eq]; omega) hnil
    have : s.inner = none := by rw [heq]
    rw [hs_inner] at this; cases this
  have hdec : spqrDecodeState bs = .ok s := by
    rw [spqrDecodeState_eq_map_decodeState_spqrDeps F K bs, hw.htop.hbytes]
    have hd := decodeState_spqrDeps_encodeState F K (topPb w.st w.vn? w.ch?)
      (by rw [← CryptoVerification.SpqrV1Sync.TopSync.topBytes.eq_1, ← hw.htop.hbytes]; omega)
    rw [CryptoVerification.SpqrV1Sync.TopSync.topBytes.eq_1, hd]; rfl
  have hlinks_le3 : w.chE.links.length ≤ 3 := by
    have := chainCur_le_phiB w.st; have := hw.hphi; have := hw.htop.hcur
    have := hw.htop.hsendEp; have := hw.htop.hok.hlen; omega
  have hcan : PqStateCanonicalOk s := by
    refine ⟨fun ch hch => ?_, ⟨w.st.into_pb, is, rfl, his, hsl⟩⟩
    rcases hw.htop.hch with hsome | ⟨hnone, _⟩
    · simp only [s, topPb, pbToPqRatchetState, hsome, Option.map_some, Option.some.injEq] at hch
      subst hch; simpa [Chain.intoPb] using Nat.le_trans hlinks_le3 (by decide)
    · simp [s, topPb, pbToPqRatchetState, hnone] at hch
  have hvn_b : optRaw vnPoolPhys s.versionNegotiation ≤ 768 ∧
      optRaw vnPoolSlots6400 s.versionNegotiation ≤ 750 := by
    rcases hw.htop.hvn with hnone | hsome
    · simp [s, topPb, pbToPqRatchetState, hnone]
    · simp only [s, topPb, pbToPqRatchetState, hsome, optRaw, vnPoolPhys, vnPoolSlots6400,
        vnOf, hw.hauth]; decide
  have hch_b : optRaw chainPoolPhys s.chain ≤ 1129136 ∧
      optRaw chainPoolSlots6400 s.chain ≤ 184450 := by
    rcases hw.htop.hch with hsome | ⟨hnone, _⟩
    · simp only [s, topPb, pbToPqRatchetState, hsome, Option.map_some, optRaw]
      exact chainPool_bounds hw.htop.hok hw.htop.hsendPrev hw.hsmall hlinks_le3
    · simp [s, topPb, pbToPqRatchetState, hnone]
  refine ⟨s, hbs_eq, hbs_ne, hlen_le, hdec, hcan, ?_, ?_⟩
  · simp only [pqStatePoolPhys, hs_inner]; omega
  · simp only [pqStatePoolSlots6400, hs_inner]; omega

end LibsignalBinary.Proofs.Spqr.PoolAlloc4b
