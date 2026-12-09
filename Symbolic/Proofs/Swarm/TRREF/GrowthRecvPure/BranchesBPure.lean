/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.TRREF.GrowthRecv.HelpersB -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.TRREF.GrowthRecvPure.Helpers3APure -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.TRREF.GrowthRecvPure.BranchesAPure
import Symbolic.Proofs.Swarm.TRREF.GrowthRecvPure.Helpers3BPure
public import Symbolic.Proofs.Swarm.TRREF.GrowthRecvB.Defs
public import Symbolic.Proofs.Swarm.SHARED.StateSizePure -- proof-setup: allow-public-import

/-!
# SPQR V1 Receive Growth Bounds: `headerReceived` and `ct1Sampled` States

Proves raw state growth under `States.recv` for `headerReceived` and `ct1Sampled` (as well as
`ekReceivedCt1Sampled`, `ct1Acknowledged`, and `ct2Sampled`).
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.TRREF.GrowthRecvPure

open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification
open CryptoVerification.LibsignalSpqrV1
open CryptoVerification.LibsignalTripleRatchet
open Symbolic.Swarm.TRREF.SpqrSemOf
open CryptoVerification.SpqrV1.Top.StateSize.SymP3
open Symbolic.Swarm.TRREF.GrowthRecvPureB
open BranchHelpers

theorem recv_headerReceived_raw_le {F : ShaCompress} {K : MlKem} {mac : HmacFn}
    {s0 : Chunked.SendCt.HeaderReceived spqrPolyApi (spqrAuthApiWithMac F mac)}
    {sckaMsg : Message spqrPolyApi}
    {recvOut : V1Recv spqrPolyApi (spqrAuthApiWithMac F mac)}
    (h : (States.headerReceived s0).recv K sckaMsg = .ok recvOut) :
    rawV1State recvOut.state.into_pb ≤ rawV1State (States.headerReceived s0).into_pb + 1200 := by
  unfold States.recv at h; dsimp only [] at h; split at h <;> [contradiction; skip]
  have hinj := Except.ok.inj h; subst hinj; simp

theorem recv_ct1Sampled_raw_le {F : ShaCompress} {K : MlKem} {mac : HmacFn}
    {s0 : Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApiWithMac F mac)}
    {sckaMsg : Message spqrPolyApi}
    {recvOut : V1Recv spqrPolyApi (spqrAuthApiWithMac F mac)}
    (h : (States.ct1Sampled s0).recv K sckaMsg = .ok recvOut) :
    rawV1State recvOut.state.into_pb ≤ rawV1State (States.ct1Sampled s0).into_pb + 1200 := by
  unfold States.recv at h; dsimp only [] at h; split at h <;> [contradiction; skip]
  split at h; · (have hinj := Except.ok.inj h; subst hinj; simp)
  split at h; · (have hinj := Except.ok.inj h; subst hinj; simp)
  rcases except_bind_eq_ok h with ⟨res, h1, h2⟩
  unfold Chunked.SendCt.Ct1Sampled.recv_ek_chunk at h1; dsimp only [] at h1
  rcases except_bind_eq_ok h1 with ⟨receivingEk, hadd_c, h1b⟩
  rcases except_bind_eq_ok h1b with ⟨decoded?, _, h1c⟩
  have hadd_le := PolyDecoder.addChunk_raw_le (poly_addChunk_ofPanic_eq_ok hadd_c)
  cases decoded? with
  | none =>
    dsimp only [] at h1c; split at h1c <;>
      (have hres := Except.ok.inj h1c; subst hres; have hinj := Except.ok.inj h2; subst hinj; simp; omega)
  | some decoded =>
    dsimp only [] at h1c; rcases except_bind_eq_ok h1c with ⟨uc, huc, h1d⟩
    unfold Unchunked.SendCt.Ct1Sent.recv_ek at huc; split at huc <;> [contradiction; skip]
    split at huc <;> [skip; contradiction]; rename_i hek_match; have huc_eq := Except.ok.inj huc; subst huc_eq
    have hek_len := ek_matches_header_length hek_match; split at h1d
    · rcases except_bind_eq_ok h1d with ⟨⟨uc2, ct2, macB⟩, hct2, h1e⟩
      rcases except_bind_eq_ok h1e with ⟨sendingCt2, henc2, h1f⟩; rw [statesResult_ofPanic_eq_ok] at hct2 henc2
      have hres := Except.ok.inj h1f; subst hres; have hinj := Except.ok.inj h2; subst hinj
      rcases send_ct2_encode_raw_le hct2 henc2 with ⟨rfl, henc2_le⟩
      simp; omega
    · have hres := Except.ok.inj h1d; subst hres; have hinj := Except.ok.inj h2; subst hinj
      simp [hek_len]; omega

theorem recv_ekReceivedCt1Sampled_raw_le {F : ShaCompress} {K : MlKem} {mac : HmacFn}
    {s0 : Chunked.SendCt.EkReceivedCt1Sampled spqrPolyApi (spqrAuthApiWithMac F mac)}
    {sckaMsg : Message spqrPolyApi}
    {recvOut : V1Recv spqrPolyApi (spqrAuthApiWithMac F mac)}
    (h : (States.ekReceivedCt1Sampled s0).recv K sckaMsg = .ok recvOut) :
    rawV1State recvOut.state.into_pb ≤ rawV1State (States.ekReceivedCt1Sampled s0).into_pb + 1200 := by
  unfold States.recv at h; dsimp only [] at h; split at h <;> [contradiction; skip]
  split at h; · (have hinj := Except.ok.inj h; subst hinj; simp)
  have hisAck : ∀ b : Bool, (if b = true then do
      let s' ← StatesResult.ofPanic (s0.recv_ct1_ack K sckaMsg.epoch)
      Except.ok ({ state := States.ct2Sampled s', key := none } : V1Recv spqrPolyApi (spqrAuthApiWithMac F mac))
    else Except.ok { state := States.ekReceivedCt1Sampled s0, key := none }) = .ok recvOut →
    rawV1State recvOut.state.into_pb ≤ rawV1State (States.ekReceivedCt1Sampled s0).into_pb + 1200 := by
    intro b hb_ack; cases b
    · have hinj := Except.ok.inj hb_ack; subst hinj; simp
    · simp only [ite_true] at hb_ack; rcases except_bind_eq_ok hb_ack with ⟨s', h1, h2⟩
      rw [statesResult_ofPanic_eq_ok] at h1; have hinj := Except.ok.inj h2; subst hinj
      unfold Chunked.SendCt.EkReceivedCt1Sampled.recv_ct1_ack at h1
      dsimp only [] at h1; split at h1 <;> [contradiction; skip]
      rcases except_bind_eq_ok h1 with ⟨⟨uc2, ct2, macB⟩, hct2, h1b⟩
      rcases except_bind_eq_ok h1b with ⟨sendingCt2, henc2, h1c⟩; have hs' := Except.ok.inj h1c; subst hs'
      rcases send_ct2_encode_raw_le hct2 henc2 with ⟨rfl, henc2_le⟩
      simp; omega
  exact hisAck _ h

theorem recv_ct1Acknowledged_raw_le {F : ShaCompress} {K : MlKem} {mac : HmacFn}
    {s0 : Chunked.SendCt.Ct1Acknowledged spqrPolyApi (spqrAuthApiWithMac F mac)}
    {sckaMsg : Message spqrPolyApi}
    {recvOut : V1Recv spqrPolyApi (spqrAuthApiWithMac F mac)}
    (h : (States.ct1Acknowledged s0).recv K sckaMsg = .ok recvOut) :
    rawV1State recvOut.state.into_pb ≤ rawV1State (States.ct1Acknowledged s0).into_pb + 1200 := by
  unfold States.recv at h; dsimp only [] at h; split at h <;> [contradiction; skip]
  split at h; · (have hinj := Except.ok.inj h; subst hinj; simp)
  split at h; · (have hinj := Except.ok.inj h; subst hinj; simp)
  rcases except_bind_eq_ok h with ⟨res, h1, h2⟩
  unfold Chunked.SendCt.Ct1Acknowledged.recv_ek_chunk at h1; dsimp only [] at h1
  rcases except_bind_eq_ok h1 with ⟨receivingEk, hadd_c, h1b⟩
  rcases except_bind_eq_ok h1b with ⟨decoded?, _, h1c⟩
  have hadd_le := PolyDecoder.addChunk_raw_le (poly_addChunk_ofPanic_eq_ok hadd_c)
  cases decoded? with
  | none =>
    have hres := Except.ok.inj h1c; subst hres; have hinj := Except.ok.inj h2; subst hinj; simp; omega
  | some decoded =>
    dsimp only [] at h1c; rcases except_bind_eq_ok h1c with ⟨uc, huc, h1d⟩
    rcases except_bind_eq_ok h1d with ⟨⟨uc2, ct2, macB⟩, hct2, h1e⟩
    rcases except_bind_eq_ok h1e with ⟨sendingCt2, henc2, h1f⟩; rw [statesResult_ofPanic_eq_ok] at hct2 henc2
    have hres := Except.ok.inj h1f; subst hres; have hinj := Except.ok.inj h2; subst hinj
    unfold Unchunked.SendCt.Ct1Sent.recv_ek at huc; split at huc <;> [contradiction; skip]
    split at huc <;> [skip; contradiction]; have huc_eq := Except.ok.inj huc; subst huc_eq
    rcases send_ct2_encode_raw_le hct2 henc2 with ⟨rfl, henc2_le⟩
    simp; omega

theorem recv_ct2Sampled_raw_le {F : ShaCompress} {K : MlKem} {mac : HmacFn}
    {s0 : Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApiWithMac F mac)}
    {sckaMsg : Message spqrPolyApi}
    {recvOut : V1Recv spqrPolyApi (spqrAuthApiWithMac F mac)}
    (h : (States.ct2Sampled s0).recv K sckaMsg = .ok recvOut) :
    rawV1State recvOut.state.into_pb ≤ rawV1State (States.ct2Sampled s0).into_pb + 1200 := by
  unfold States.recv at h; dsimp only [] at h; split at h
  · split at h <;> [skip; contradiction]; rcases except_bind_eq_ok h with ⟨s', h1, h2⟩
    rw [statesResult_ofPanic_eq_ok] at h1; have hinj := Except.ok.inj h2; subst hinj
    unfold Chunked.SendCt.Ct2Sampled.recv_next_epoch Unchunked.SendCt.Ct2Sent.recv_next_epoch at h1
    dsimp only [] at h1; rcases except_bind_eq_ok h1 with ⟨uc, huc, h1b⟩
    have hs' := Except.ok.inj h1b; subst hs'; split at huc <;> [contradiction; skip]; split at huc <;> [contradiction; skip]
    have huc_eq := Except.ok.inj huc; subst huc_eq; simp; omega
  · have hinj := Except.ok.inj h; subst hinj; simp

end Symbolic.Swarm.TRREF.GrowthRecvPure
