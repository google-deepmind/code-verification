/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.TRREF.GrowthSend.Wire -- proof-setup: allow-public-import
public import Symbolic.Proofs.SpecLemmas.ProofHubsPure -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.SHARED.StateSizePure
import Symbolic.Proofs.Swarm.TRREF.GrowthOoo.Fold
import Symbolic.Proofs.Swarm.TRREF.GrowthRecvPure.Helpers3APure
import Symbolic.Proofs.Swarm.TRREF.GrowthRecvPure.Helpers3BPure

public section

set_option autoImplicit false

namespace Symbolic.Swarm.TRREF

open Symbolic.Swarm.CREF (SpqrOooBounded)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification
open CryptoVerification.LibsignalSpqrV1
open CryptoVerification.LibsignalTripleRatchet
open CryptoVerification.SpqrV1.ProtoRepr
open CryptoVerification.SpqrV1.Top.StateSize.SymP3
open Symbolic.Swarm.TRREF.SpqrSemOf
open Symbolic.Swarm.TRREF.GrowthRecv
open Symbolic.Swarm.TRREF.GrowthRecvPureB (pure_bind_except except_mapError_eq_ok_iff
  liftSpqrPanic_eq_ok statesResult_ofPanic_eq_ok expectEncodeBytes_raw_le_msg
  statesFromPb_raw_le_v1Weight spqrPolyApi_encoder_into_pb spqrPolyApi_encoder_into_pb'
  spqrPolyApi_decoder_into_pb spqrPolyApi_decoder_into_pb' spqrAuthApiWithMac_into_pb
  spqrAuthApiWithMac_into_pb' spqrAuthApiWithMac_from_pb)

attribute [local simp]
  States.into_pb Chunked.SendEk.KeysUnsampled.into_pb Chunked.SendEk.KeysSampled.into_pb
  Chunked.SendEk.HeaderSent.into_pb Chunked.SendEk.Ct1Received.into_pb
  Chunked.SendEk.EkSentCt1Received.into_pb Chunked.SendCt.NoHeaderReceived.into_pb
  Chunked.SendCt.HeaderReceived.into_pb Chunked.SendCt.Ct1Sampled.into_pb
  Chunked.SendCt.EkReceivedCt1Sampled.into_pb Chunked.SendCt.Ct1Acknowledged.into_pb
  Chunked.SendCt.Ct2Sampled.into_pb
  Unchunked.SendEk.KeysUnsampled.into_pb Unchunked.SendEk.HeaderSent.into_pb
  Unchunked.SendEk.EkSent.into_pb Unchunked.SendEk.EkSentCt1Received.into_pb
  Unchunked.SendCt.NoHeaderReceived.into_pb Unchunked.SendCt.HeaderReceived.into_pb
  Unchunked.SendCt.Ct1Sent.into_pb Unchunked.SendCt.Ct1SentEkReceived.into_pb
  Unchunked.SendCt.Ct2Sent.into_pb
  rawV1State rawInnerState rawChKeysUnsampled rawChKeysSampled
  rawChHeaderSent rawChCt1Received rawChEkSentCt1Received rawChNoHeaderReceived rawChHeaderReceived
  rawChCt1Sampled rawChEkReceivedCt1Sampled rawChCt1Acknowledged rawChCt2Sampled
  rawUcKeysUnsampled rawUcHeaderSent rawUcEkSent rawUcEkSentCt1Received
  rawUcNoHeaderReceived rawUcHeaderReceived rawUcCt1Sent rawUcCt1SentEkReceived rawUcCt2Sent
  Option.map optRaw_none optRaw_some Authenticator.rawAuth_intoPb_fromPb
  spqrPolyApi_encoder_into_pb spqrPolyApi_encoder_into_pb'
  spqrPolyApi_decoder_into_pb spqrPolyApi_decoder_into_pb'
  spqrAuthApiWithMac_into_pb spqrAuthApiWithMac_into_pb' spqrAuthApiWithMac_from_pb

private theorem poly_nextChunk_liftM_eq_ok {enc enc' : PolyEncoder} {chunk : Chunk}
    (h : (liftM (spqrPolyApi.next_chunk enc) :
      Except StatesPanic (spqrPolyApi.PolyEncoder × spqrPolyApi.Chunk)) = .ok (enc', chunk)) :
    enc.nextChunk = .ok (enc', chunk) := by
  unfold spqrPolyApi at h; dsimp only [liftM, monadLift, MonadLift.monadLift] at h
  exact except_mapError_eq_ok_iff.mp (liftSpqrPanic_eq_ok.mp h)

theorem macHdrWithMac_length_le {mac : HmacFn} {self : Authenticator} {ep : Epoch} {hdr macBytes : Bytes}
    (h : macHdrWithMac mac self ep hdr = .ok macBytes) : macBytes.length ≤ 32 := by
  unfold macHdrWithMac at h; dsimp only [] at h; split at h
  · cases hmac : mac self.macKey (Authenticator.hdrLabel ++ CryptoGames.HMAC.toBEBytes 8 ep ++ hdr) with
    | none => rw [hmac] at h; contradiction
    | some tag =>
      rw [hmac] at h; dsimp only [] at h; split at h
      · injection h with h; subst h; exact List.length_take_le 32 tag
      · contradiction
  · contradiction

private theorem states_send_raw_le {F : ShaCompress} {K : MlKem} {mac : HmacFn}
    {st0 : States spqrPolyApi (spqrAuthApiWithMac F mac)}
    {sOut : V1Send spqrPolyApi (spqrAuthApiWithMac F mac)} {coins tape' : Bytes}
    (hsend' : st0.send K coins = .ok (sOut, tape')) :
    rawV1State sOut.state.into_pb ≤ rawV1State st0.into_pb + 4500 := by
  rcases sOut with ⟨msg, key, st1⟩
  cases st0 with
  | keysUnsampled s =>
    unfold States.send at hsend'; dsimp only [] at hsend'
    rcases except_bind_eq_ok hsend' with ⟨⟨state', chunk, tape1⟩, hs1, hs2⟩
    rw [statesResult_ofPanic_eq_ok] at hs1; have hsinj := (Prod.mk.inj (Except.ok.inj hs2)).1
    have hst1_eq : st1 = .keysSampled state' := by injection hsinj with _ _ h; exact h.symm
    subst hst1_eq
    unfold Chunked.SendEk.KeysUnsampled.send_hdr_chunk Unchunked.SendEk.KeysUnsampled.send_header at hs1
    dsimp only [] at hs1; rcases except_bind_eq_ok hs1 with ⟨⟨uc1, toSend, macB, tape2⟩, huc1, hs1b⟩
    rcases except_bind_eq_ok huc1 with ⟨⟨keys, tape3⟩, hgen, huc2⟩
    rcases except_bind_eq_ok huc2 with ⟨mac', hmac', huc3⟩
    have huc3_inj := Prod.mk.inj (Except.ok.inj huc3)
    have huc1_eq := huc3_inj.1; have htoSend_eq : toSend = keys.hdr := (Prod.mk.inj huc3_inj.2).1.symm
    have hmacB_eq : macB = mac' := (Prod.mk.inj (Prod.mk.inj huc3_inj.2).2).1.symm
    subst huc1_eq htoSend_eq hmacB_eq
    rcases except_bind_eq_ok hs1b with ⟨enc0, henc0, hs1c⟩
    rcases except_bind_eq_ok hs1c with ⟨⟨enc1, chunk1⟩, hnext, hs1d⟩
    have hst_eq := (Prod.mk.inj (Except.ok.inj hs1d)).1; subst hst_eq
    rcases generate_lengths hgen with ⟨hek, hdk, hhdr⟩
    have hmac_len := macHdrWithMac_length_le (liftSpqrPanic_eq_ok.mp hmac')
    have henc0_le := expectEncodeBytes_raw_le_msg henc0; dsimp only [] at henc0_le; rw [List.length_append, hhdr] at henc0_le
    have hnext_le := PolyEncoder.nextChunk_raw_le _ (poly_nextChunk_liftM_eq_ok hnext)
    simp [hek, hdk]; omega
  | headerReceived s =>
    unfold States.send at hsend'; dsimp only [] at hsend'
    rcases except_bind_eq_ok hsend' with ⟨⟨state', chunk, sec, tape1⟩, hs1, hs2⟩
    rw [statesResult_ofPanic_eq_ok] at hs1; have hsinj := (Prod.mk.inj (Except.ok.inj hs2)).1
    have hst1_eq : st1 = .ct1Sampled state' := by injection hsinj with _ _ h; exact h.symm
    subst hst1_eq
    unfold Chunked.SendCt.HeaderReceived.send_ct1_chunk Unchunked.SendCt.HeaderReceived.send_ct1 at hs1
    dsimp only [] at hs1; rcases except_bind_eq_ok hs1 with ⟨⟨uc1, ct1, sec1, tape2⟩, huc1, hs1b⟩
    rcases except_bind_eq_ok huc1 with ⟨⟨⟨ct1', es, ss⟩, tape3⟩, henc1, huc2⟩
    rcases except_bind_eq_ok huc2 with ⟨secret, _, huc3⟩; rcases except_bind_eq_ok huc3 with ⟨auth, hauth, huc4⟩
    unfold spqrAuthApiWithMac at hauth; dsimp only [liftM, monadLift, MonadLift.monadLift, liftSpqrPanic] at hauth
    have hauth_eq := Except.ok.inj hauth; subst hauth_eq
    have huc_inj := Prod.mk.inj (Except.ok.inj huc4)
    have huc_eq := huc_inj.1; have hct1_eq := (Prod.mk.inj huc_inj.2).1; subst huc_eq hct1_eq
    rcases except_bind_eq_ok hs1b with ⟨enc0, henc0, hs1c⟩
    rcases except_bind_eq_ok hs1c with ⟨⟨enc1, chunk1⟩, hnext, hs1d⟩
    have hst_eq := (Prod.mk.inj (Except.ok.inj hs1d)).1; subst hst_eq
    rcases encaps1_lengths henc1 with ⟨hct1_len, hes_len, _⟩
    have hauth_le := Authenticator.update_rawAuth_le F s.uc.auth s.uc.epoch secret
    have henc0_le := expectEncodeBytes_raw_le_msg henc0; rw [hct1_len] at henc0_le
    have hnext_le := PolyEncoder.nextChunk_raw_le _ (poly_nextChunk_liftM_eq_ok hnext)
    simp [hct1_len, hes_len]; omega
  | ekSentCt1Received s | noHeaderReceived s | ct1Acknowledged s =>
    unfold States.send at hsend'; dsimp only [] at hsend'
    have hsinj := (Prod.mk.inj (Except.ok.inj hsend')).1; injection hsinj with _ _ hst1; subst hst1; dsimp only; omega
  | keysSampled s | headerSent s | ct1Received s | ct1Sampled s | ekReceivedCt1Sampled s | ct2Sampled s =>
    unfold States.send at hsend'; dsimp only [] at hsend'
    rcases except_bind_eq_ok hsend' with ⟨⟨state', chunk⟩, hs1, hs2⟩
    rw [statesResult_ofPanic_eq_ok] at hs1; have hsinj := (Prod.mk.inj (Except.ok.inj hs2)).1
    dsimp only [Chunked.SendEk.KeysSampled.send_hdr_chunk, Chunked.SendEk.HeaderSent.send_ek_chunk,
      Chunked.SendEk.Ct1Received.send_ek_chunk, Chunked.SendCt.Ct1Sampled.send_ct1_chunk,
      Chunked.SendCt.EkReceivedCt1Sampled.send_ct1_chunk, Chunked.SendCt.Ct2Sampled.send_ct2_chunk] at hs1
    rcases except_bind_eq_ok hs1 with ⟨⟨enc1, chunk1⟩, hnext, hs1b⟩
    have hst_eq := (Prod.mk.inj (Except.ok.inj hs1b)).1; subst hst_eq
    have hnext_le := PolyEncoder.nextChunk_raw_le _ (poly_nextChunk_liftM_eq_ok hnext)
    injection hsinj with _ _ hst1; subst hst1; simp; omega

theorem sendAfterStates_chainWeight_le (F : ShaCompress) (K : MlKem) (mac : HmacFn)
    (statePb : PqRatchetStatePB (spqrDepsWithMac F K mac).V1StatePB)
    (msg : (spqrDepsWithMac F K mac).MessageV1) (key : Option EpochSecret)
    (st1 : (spqrDepsWithMac F K mac).States) (out : Send)
    (h : sendAfterStates (spqrDepsWithMac F K mac) (spqrHkdfWith F) statePb msg key st1 = .ok out) :
    ∃ chainPb : Option ChainPB, optChainWeight chainPb ≤ optChainWeight statePb.chain + 576 ∧
      out.state = (spqrDepsWithMac F K mac).encodeState {
        inner := some ((spqrDepsWithMac F K mac).statesIntoPb st1)
        versionNegotiation := statePb.versionNegotiation, chain := chainPb } := by
  unfold sendAfterStates at h; simp only [pure_bind_except] at h
  have hchain? : ∃ chain? : Option Chain,
      (∀ c0, chain? = some c0 → chainWeight c0.intoPb ≤ optChainWeight statePb.chain + 206) ∧
      ((do
        let (index, msgKey, chainPb) ← match chain? with
          | none =>
            if key.isNone then pure (0#32, ([] : Bytes), (none : Option ChainPB))
            else Except.error (SpqrApiError.panic SpqrApiPanic.sendKeySomeWithoutChain)
          | some chain0 => do
            let chain1 ← match key with
              | some epochSecret => SpqrApiResult.ofChainPanic (chain0.addEpoch (spqrHkdfWith F) epochSecret)
              | none => pure chain0
            let epoch := (spqrDepsWithMac F K mac).msgEpoch msg
            if epoch == 0#64 then Except.error (SpqrApiError.panic SpqrApiPanic.sendEpochUnderflow)
            else do
              let (chain2, (idx, mk)) ← SpqrApiResult.ofChainResult (chain1.sendKey (spqrHkdfWith F) (epoch - 1#64))
              pure (idx, mk, some chain2.intoPb)
        let msgBytes := (spqrDepsWithMac F K mac).msgSerialize msg index
        match msgBytes with
        | [] => Except.error (SpqrApiError.panic SpqrApiPanic.sendMsgEmpty)
        | b0 :: _ =>
          if b0 != Version.v1.toU8 then Except.error (SpqrApiError.panic SpqrApiPanic.sendMsgBadVersion)
          else
            let newStateBytes := (spqrDepsWithMac F K mac).encodeState {
              inner := some ((spqrDepsWithMac F K mac).statesIntoPb st1),
              versionNegotiation := statePb.versionNegotiation, chain := chainPb }
            let outKey : MessageKey := if msgKey.isEmpty then none else some msgKey
            Except.ok ({ state := newStateBytes, msg := msgBytes, key := outKey } : Send)) :
        SpqrApiResult Send) = .ok out := by
    cases hch_opt : statePb.chain with
    | none =>
      rw [hch_opt] at h; dsimp only [] at h; cases hvn : statePb.versionNegotiation with
      | none => rw [hvn] at h; contradiction
      | some vn =>
        rw [hvn] at h; dsimp only [] at h; split at h
        · rcases except_bind_eq_ok h with ⟨c, hc, h1⟩; rw [SpqrApiResult.ofError_eq_ok] at hc
          unfold chainFromVersionNegotiation at hc
          cases hdir : Direction.fromI32? vn.direction with
          | none => rw [hdir] at hc; contradiction
          | some dir =>
            rw [hdir] at hc; cases hcp : vn.chainParams with
            | none => rw [hcp] at hc; contradiction
            | some cp =>
              rw [hcp] at hc; dsimp only [Bind.bind, Except.bind, pure, Except.pure] at hc
              have hnew := chain_new_weight_le hc
              refine ⟨some c, ?_, h1⟩; intro c0 hc0; have heq := Option.some.inj hc0; subst heq; omega
        · refine ⟨none, ?_, h⟩; intro _ hc; nomatch hc
    | some pb =>
      rw [hch_opt] at h; dsimp only [] at h; rcases except_bind_eq_ok h with ⟨c, hc, h1⟩
      rw [SpqrApiResult.ofError_eq_ok] at hc; have heq := chain_fromPb_weight_eq hc
      refine ⟨some c, ?_, h1⟩; intro c0 hc0; have hc_eq := Option.some.inj hc0; subst hc_eq
      simp only [optChainWeight, optWeight]; omega
  rcases hchain? with ⟨chain?, hch_le, h1⟩; simp only [pure_bind_except] at h1; cases chain? with
  | none =>
    dsimp only [] at h1; split at h1
    · split at h1 <;> [contradiction; skip]; split at h1 <;> [contradiction; skip]
      have hinj := Except.ok.inj h1; subst hinj; exact ⟨none, by simp [optChainWeight, optWeight], rfl⟩
    · dsimp only [Bind.bind, Except.bind] at h1; contradiction
  | some chain0 =>
    have hc0_le := hch_le chain0 rfl
    have htail : ∀ (chain1 : Chain), chainWeight chain1.intoPb ≤ optChainWeight statePb.chain + 412 →
        (if ((spqrDepsWithMac F K mac).msgEpoch msg == 0#64) = true then do
          let __x : BitVec 32 × Bytes × Option ChainPB ←
            Except.error (SpqrApiError.panic SpqrApiPanic.sendEpochUnderflow)
          match (spqrDepsWithMac F K mac).msgSerialize msg __x.1 with
          | [] => Except.error (SpqrApiError.panic SpqrApiPanic.sendMsgEmpty)
          | b0 :: _ =>
            if (b0 != Version.v1.toU8) = true then Except.error (SpqrApiError.panic SpqrApiPanic.sendMsgBadVersion)
            else Except.ok ({
              state := (spqrDepsWithMac F K mac).encodeState {
                inner := some ((spqrDepsWithMac F K mac).statesIntoPb st1),
                versionNegotiation := statePb.versionNegotiation, chain := __x.2.2 },
              msg := (spqrDepsWithMac F K mac).msgSerialize msg __x.1,
              key := if __x.2.1.isEmpty = true then none else some __x.2.1 } : Send)
        else do
          let __x ← SpqrApiResult.ofChainResult (chain1.sendKey (spqrHkdfWith F) ((spqrDepsWithMac F K mac).msgEpoch msg - 1#64))
          match (spqrDepsWithMac F K mac).msgSerialize msg __x.2.1 with
          | [] => Except.error (SpqrApiError.panic SpqrApiPanic.sendMsgEmpty)
          | b0 :: _ =>
            if (b0 != Version.v1.toU8) = true then Except.error (SpqrApiError.panic SpqrApiPanic.sendMsgBadVersion)
            else Except.ok ({
              state := (spqrDepsWithMac F K mac).encodeState {
                inner := some ((spqrDepsWithMac F K mac).statesIntoPb st1),
                versionNegotiation := statePb.versionNegotiation, chain := some __x.1.intoPb },
              msg := (spqrDepsWithMac F K mac).msgSerialize msg __x.2.1,
              key := if List.isEmpty __x.2.2 = true then none else some __x.2.2 } : Send)) = .ok out →
        ∃ chainPb : Option ChainPB, optChainWeight chainPb ≤ optChainWeight statePb.chain + 576 ∧
          out.state = (spqrDepsWithMac F K mac).encodeState {
            inner := some ((spqrDepsWithMac F K mac).statesIntoPb st1),
            versionNegotiation := statePb.versionNegotiation, chain := chainPb } := by
      intro chain1 hc1_le hstep2; split at hstep2
      · dsimp only [Bind.bind, Except.bind] at hstep2; contradiction
      · rcases except_bind_eq_ok hstep2 with ⟨⟨chain2, idx, mk⟩, hc2, h2⟩
        rw [SpqrApiResult.ofChainResult_eq_ok] at hc2; have hsend := chain_sendKey_weight_le hc2
        have hchainPb_le : optChainWeight (some chain2.intoPb) ≤ optChainWeight statePb.chain + 576 := by
          change chainWeight chain2.intoPb ≤ optChainWeight statePb.chain + 576; omega
        dsimp only [] at h2; split at h2 <;> [contradiction; skip]; split at h2 <;> [contradiction; skip]
        have hinj2 := Except.ok.inj h2; subst hinj2; exact ⟨some chain2.intoPb, hchainPb_le, rfl⟩
    cases key with
    | none => exact htail chain0 (by omega) h1
    | some es =>
      dsimp only [] at h1; rcases except_bind_eq_ok h1 with ⟨chain1, hc1, hstep2⟩
      rw [SpqrApiResult.ofChainPanic_eq_ok] at hc1; have hadd := chain_addEpoch_weight_le hc1
      exact htail chain1 (by omega) hstep2

theorem optChainPB_encodeOptMessage_length_le (opt : Option ChainPB) :
    (Proto.encodeOptMessage ChainPB.encodeRaw 2#32 opt).length ≤ optChainWeight opt + 176 := by
  cases opt with
  | none => simp [Proto.encodeOptMessage, optChainWeight, optWeight]
  | some c => have := chainPB_encodeOptMessage_length_le c; simp only [optChainWeight, optWeight]; omega

theorem spqr_sendAfterStates_length_le (F : ShaCompress) (K : MlKem) (mac : HmacFn) (st coins : Bytes)
    (statePb : PqRatchetStatePB (spqrDepsWithMac F K mac).V1StatePB) (pb : (spqrDepsWithMac F K mac).V1StatePB)
    (st0 st1 : (spqrDepsWithMac F K mac).States) (msg : (spqrDepsWithMac F K mac).MessageV1)
    (key : Option EpochSecret) (tape' : Bytes) (out : Send)
    (hdec : decodeState (spqrDepsWithMac F K mac) st = .ok statePb) (hinner : statePb.inner = some pb)
    (hfrom : (spqrDepsWithMac F K mac).statesFromPb pb = Except.ok st0)
    (hstep : (spqrDepsWithMac F K mac).statesSend st0 coins = (Except.ok (msg, key, st1), tape'))
    (hafter : sendAfterStates (spqrDepsWithMac F K mac) (spqrHkdfWith F) statePb msg key st1 = .ok out) :
    out.state.length ≤ st.length + 2^14 := by
  have hdec_w := Symbolic.Swarm.TRREF.decodeState_weight_le F K mac st statePb hdec
  rw [hinner] at hdec_w; dsimp only [] at hdec_w
  have hfrom_w : rawV1State st0.into_pb ≤ v1Weight pb + 4800 := statesFromPb_raw_le_v1Weight hfrom
  have hstep1 : ((spqrDepsWithMac F K mac).statesSend st0 coins).1 = .ok (msg, key, st1) := by rw [hstep]
  unfold spqrDepsWithMac at hstep1; dsimp only [] at hstep1
  cases hsend0 : st0.send K coins with
  | error se => rw [hsend0] at hstep1; cases se <;> contradiction
  | ok p =>
    rcases p with ⟨sOut, tape0⟩; rw [hsend0] at hstep1
    have hst1_eq : sOut.state = st1 := (Prod.mk.inj (Prod.mk.inj (Except.ok.inj hstep1)).2).2; subst hst1_eq
    have hsend_w := states_send_raw_le hsend0
    rcases sendAfterStates_chainWeight_le F K mac statePb msg key sOut.state out hafter with ⟨chainPb, hch_w, hout⟩
    rw [hout]
    change (PqRatchetState.encodeRaw {
      versionNegotiation := statePb.versionNegotiation
      chain := chainPb
      inner := some (.v1 sOut.state.into_pb)
    }).length ≤ st.length + 2^14
    unfold PqRatchetState.encodeRaw PqRatchetState.Inner.encode; dsimp only []
    rw [List.length_append, List.length_append]
    have hvn_enc := vnPB_encodeOptMessage_length_le statePb.versionNegotiation
    have hch_enc := optChainPB_encodeOptMessage_length_le chainPb
    have hv1_enc := encodeMessage_length_le V1State.encodeRaw 3#32 sOut.state.into_pb
    have hv1_raw := v1State_encodeRaw_length_le sOut.state.into_pb
    omega

theorem spqr_sendAfterStates_oooBounded (F : ShaCompress) (K : MlKem) (mac : HmacFn) (st : Bytes)
    (statePb : PqRatchetStatePB (spqrDepsWithMac F K mac).V1StatePB)
    (msg : (spqrDepsWithMac F K mac).MessageV1) (key : Option EpochSecret)
    (st1 : (spqrDepsWithMac F K mac).States) (out : Send) (hb : SpqrOooBounded st) (hlen : st.length < 2 ^ 32)
    (hdec : decodeState (spqrDepsWithMac F K mac) st = .ok statePb)
    (hsend : sendAfterStates (spqrDepsWithMac F K mac) (spqrHkdfWith F) statePb msg key st1 = .ok out)
    (hle : out.state.length ≤ st.length + 2^14) :
    SpqrOooBounded out.state :=
  GrowthOoo.spqr_sendAfterStates_oooBounded_fold F K mac st statePb msg key st1 out hb hdec hsend (by omega)

theorem spqr_send_growth (F : ShaCompress) (K : MlKem) (mac : HmacFn) (st coins st' k m : Bytes)
    (hb : SpqrOooBounded st) (hlen : st.length < 2 ^ 32) (h : spqrSendB F K mac st coins = some (st', k, m)) :
    SpqrOooBounded st' ∧ st'.length ≤ st.length + 2^14 := by
  unfold spqrSendB spqrV1WithMac toSpqrModel send at h
  cases hdec : decodeState (spqrDepsWithMac F K mac) st with
  | error _ => simp [hdec] at h
  | ok statePb =>
    cases hinner : statePb.inner with
    | none => simp [hdec, hinner, messageKeyToSalt?] at h; rcases h with ⟨rfl, _, _⟩; exact spqr_send_inner_none_growth st
    | some pb =>
      cases hfrom : (spqrDepsWithMac F K mac).statesFromPb pb with
      | error _ => simp [hdec, hinner, hfrom] at h
      | ok st0 =>
        cases hstep : (spqrDepsWithMac F K mac).statesSend st0 coins with
        | mk sendRes tape' =>
          cases sendRes with
          | error _ => simp [hdec, hinner, hfrom, hstep] at h
          | ok triple =>
            rcases triple with ⟨msg, key, st1⟩
            cases hafter : sendAfterStates (spqrDepsWithMac F K mac) (spqrHkdfWith F) statePb msg key st1 with
            | error _ => simp [hdec, hinner, hfrom, hstep, hafter] at h
            | ok out =>
              cases hsalt : messageKeyToSalt? out.key with
              | none => simp [hdec, hinner, hfrom, hstep, hafter, hsalt] at h
              | some salt =>
                simp [hdec, hinner, hfrom, hstep, hafter, hsalt] at h; rcases h with ⟨rfl, _, _⟩
                have hlen_le := spqr_sendAfterStates_length_le F K mac st coins statePb pb st0 st1 msg key tape' out
                  hdec hinner hfrom hstep hafter
                exact ⟨spqr_sendAfterStates_oooBounded F K mac st statePb msg key st1 out hb hlen hdec hafter hlen_le, hlen_le⟩

end Symbolic.Swarm.TRREF
