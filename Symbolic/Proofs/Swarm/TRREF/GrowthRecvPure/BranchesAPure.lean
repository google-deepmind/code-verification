/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.TRREF.GrowthRecv.HelpersB -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.TRREF.GrowthRecvB.Defs
import Symbolic.Proofs.Swarm.TRREF.GrowthOoo.State
import Symbolic.Proofs.Swarm.TRREF.GrowthRecvPure.Helpers3APure
import Symbolic.Proofs.Swarm.SHARED.StateSizePure

/-!
# SPQR V1 Receive Growth and OOO Bounds: Version-Greater Branch and V1 Helpers

Proves `≤ st.length + 2^17` byte-length growth and `SpqrOooBounded` preservation for the
`Ordering::Greater` branch of `Top.recv`, `SpqrOooBounded` preservation for the V1 branch, and
polynomial encoder/decoder weight bounds for V1 state decoding.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.TRREF.GrowthRecvPure

open Symbolic.Swarm.CREF (SpqrOooBounded)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification
open CryptoVerification.LibsignalSpqrV1
open CryptoVerification.LibsignalTripleRatchet
open Symbolic.Swarm.TRREF.SpqrSemOf
open CryptoVerification.SpqrV1.Top.StateSize.SymP3
open Symbolic.Swarm.TRREF.GrowthRecv
open Symbolic.Swarm.TRREF.GrowthRecvPureB (expectEncodeBytes_raw_le_msg liftSpqrPanic_eq_ok)

/-! ## `Ordering::Greater` Branch -/

/-- State byte-length growth bound (`≤ st.length + 2^17`) for the `Ordering::Greater` branch of
`Top.recv`. -/
theorem spqr_recv_greater_length_le (F : ShaCompress) (K : MlKem) (mac : HmacFn) (st : Bytes)
    (prenegotiatedStatePb : PqRatchetStatePB (spqrDepsWithMac F K mac).V1StatePB) (chain0 chain1 : Chain)
    (rawKey : Bytes) (idx : BitVec 32) (hb : SpqrOooBounded st)
    (hdec : decodeState (spqrDepsWithMac F K mac) st = .ok prenegotiatedStatePb)
    (hcf : chainFrom (spqrHkdfWith F) prenegotiatedStatePb.chain prenegotiatedStatePb.versionNegotiation = .ok chain0)
    (hrk : chain0.recvKey (spqrHkdfWith F) 0#64 idx = .ok (chain1, rawKey)) :
    ((spqrDepsWithMac F K mac).encodeState {
      chain := some chain1.intoPb
      versionNegotiation := prenegotiatedStatePb.versionNegotiation
      inner := prenegotiatedStatePb.inner
    }).length ≤ st.length + 2^17 := by
  have hd := decodeState_fullWeight_le F K mac st prenegotiatedStatePb hdec
  rcases statePbOooBounded_of_decodeState F K mac st prenegotiatedStatePb hb hdec with ⟨hc_ooo, hvn_ooo⟩
  rcases chainFrom_weight_and_ooo hc_ooo hvn_ooo hcf with ⟨hcf_w, hooo0⟩
  have hrk_w := chain_recvKey_weight_le hooo0 hrk
  change (PqRatchetState.encodeRaw (pbToPqRatchetState {
    chain := some chain1.intoPb
    versionNegotiation := prenegotiatedStatePb.versionNegotiation
    inner := prenegotiatedStatePb.inner
  })).length ≤ st.length + 2^17
  unfold PqRatchetState.encodeRaw pbToPqRatchetState
  simp only [List.length_append]
  have h1 := vnPB_encodeOptMessage_length_le prenegotiatedStatePb.versionNegotiation
  have h2 := chainPB_encodeOptMessage_length_le chain1.intoPb
  cases hinner : prenegotiatedStatePb.inner with
  | none =>
    simp only [hinner, Option.map, optWeight, List.length_nil] at hd ⊢; omega
  | some v =>
    rw [hinner] at hd
    dsimp only [Option.map, PqRatchetState.Inner.encode, optWeight] at hd ⊢
    have hm := encodeMessage_length_le V1State.encodeRaw 3#32 v
    have hv := v1State_encodeRaw_le_fullWeight v; omega

namespace BranchHelpers

theorem chain_recvKey_params_eq {hkdf : HkdfFn} {c1 c2 : Chain} {ep : Epoch} {idx : BitVec 32} {out : Bytes}
    (h : c1.recvKey hkdf ep idx = .ok (c2, out)) :
    c2.params = c1.params := by
  unfold Chain.recvKey at h; split at h
  · injection h with hp; rcases Prod.mk.inj hp with ⟨rfl, _⟩; rfl
  · rcases except_bind_eq_ok h with ⟨epochIndex, _, h⟩; dsimp only at h
    cases hget : c1.links[epochIndex]? with
    | none => simp [hget] at h
    | some link =>
      rw [hget] at h; dsimp only [Bind.bind, Except.bind] at h
      rcases except_bind_eq_ok h with ⟨⟨recv', out'⟩, _, h⟩
      rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩; rfl

end BranchHelpers
open BranchHelpers

/-- `SpqrOooBounded` preservation for the `Ordering::Greater` branch of `Top.recv`. -/
theorem spqr_recv_greater_oooBounded (F : ShaCompress) (K : MlKem) (mac : HmacFn) (st : Bytes)
    (prenegotiatedStatePb : PqRatchetStatePB (spqrDepsWithMac F K mac).V1StatePB) (chain0 chain1 : Chain)
    (rawKey : Bytes) (idx : BitVec 32) (hb : SpqrOooBounded st) (hlen : st.length < 2 ^ 32)
    (hdec : decodeState (spqrDepsWithMac F K mac) st = .ok prenegotiatedStatePb)
    (hcf : chainFrom (spqrHkdfWith F) prenegotiatedStatePb.chain prenegotiatedStatePb.versionNegotiation = .ok chain0)
    (hrk : chain0.recvKey (spqrHkdfWith F) 0#64 idx = .ok (chain1, rawKey)) :
    SpqrOooBounded ((spqrDepsWithMac F K mac).encodeState {
        chain := some chain1.intoPb
        versionNegotiation := prenegotiatedStatePb.versionNegotiation
        inner := prenegotiatedStatePb.inner
      }) := by
  have hle := spqr_recv_greater_length_le F K mac st prenegotiatedStatePb chain0 chain1 rawKey idx hb hdec hcf hrk
  have hout_len : ((spqrDepsWithMac F K mac).encodeState {
    chain := some chain1.intoPb
    versionNegotiation := prenegotiatedStatePb.versionNegotiation
    inner := prenegotiatedStatePb.inner
  }).length < 2 ^ 64 := by omega
  rcases statePbOooBounded_of_decodeState F K mac st prenegotiatedStatePb hb hdec with ⟨hc_ooo, hvn_ooo⟩
  rcases chainFrom_weight_and_ooo hc_ooo hvn_ooo hcf with ⟨_, hooo0⟩
  refine GrowthOoo.ooo_of_decodeState (m := pbToPqRatchetState {
    chain := some chain1.intoPb
    versionNegotiation := prenegotiatedStatePb.versionNegotiation
    inner := prenegotiatedStatePb.inner
  }) hout_len (fun ch hch p hp => ?_) hvn_ooo
  cases hch; cases hp
  rw [chain_recvKey_params_eq hrk]
  exact hooo0

/-! ## V1 Branch `SpqrOooBounded` Preservation -/

namespace BranchHelpers

theorem recvAddEpochOpt_weight_and_ooo {hkdf : HkdfFn} {c0 c1 : Chain} {key : Option EpochSecret}
    (hooo : c0.params.maxOooKeysOrDefault.toNat ≤ 2000) (hadd : recvAddEpochOpt hkdf c0 key = .ok c1) :
    chainWeight c1.intoPb ≤ chainWeight c0.intoPb + 206 ∧ c1.params.maxOooKeysOrDefault.toNat ≤ 2000 := by
  unfold recvAddEpochOpt at hadd
  cases key with
  | none => injection hadd with hc; subst hc; exact ⟨by omega, hooo⟩
  | some es =>
    dsimp only [SpqrApiResult.ofChainPanic] at hadd
    cases hae : c0.addEpoch hkdf es with
    | error _ => simp [hae] at hadd
    | ok c' =>
      rw [hae] at hadd; injection hadd with hc; subst hc
      have hw := chain_addEpoch_weight_le hae
      unfold Chain.addEpoch at hae
      split at hae; · contradiction
      · split at hae; · contradiction
        · injection hae with hc'; subst hc'; exact ⟨hw, hooo⟩

theorem v1_recv_chain2_ooo
    {F : ShaCompress} {K : MlKem} {mac : HmacFn} {st : Bytes}
    {prenegotiatedStatePb statePb : PqRatchetStatePB (spqrDepsWithMac F K mac).V1StatePB}
    {key : Option EpochSecret}
    {chain0 chain1 chain2 : Chain} {msgKeyEpoch : Epoch} {idx : BitVec 32} {msgKey : Bytes} (hb : SpqrOooBounded st)
    (hdec : decodeState (spqrDepsWithMac F K mac) st = .ok prenegotiatedStatePb)
    (hpre : PrenegotiatedStep F K mac prenegotiatedStatePb statePb)
    (hcf : chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation = .ok chain0)
    (hadd : recvAddEpochOpt (spqrHkdfWith F) chain0 key = .ok chain1)
    (hrk : chain1.recvKey (spqrHkdfWith F) msgKeyEpoch idx = .ok (chain2, msgKey)) :
    chain2.params.maxOooKeysOrDefault.toNat ≤ 2000 := by
  rcases statePbOooBounded_of_decodeState F K mac st prenegotiatedStatePb hb hdec with ⟨hc_ooo, hvn_ooo⟩
  have hpre_ooo : StatePbOooBounded statePb := by
    cases hpre with
    | equal => exact ⟨hc_ooo, hvn_ooo⟩
    | less vn v dir inner' chain' hvn _ _ hcf_less =>
      have hvn_ooo' : ∀ v0 ∈ (some vn : Option VersionNegotiationPB), ∀ p ∈ v0.chainParams, p.maxOooKeysOrDefault.toNat ≤ 2000 := by
        intro v0 hv0; rw [← hvn] at hv0; exact hvn_ooo v0 hv0
      rcases chainFrom_weight_and_ooo hc_ooo hvn_ooo' hcf_less with ⟨_, hooo'⟩
      refine ⟨?_, by intro v0 hv0; cases hv0⟩
      intro ch hch p hp
      simp only [Option.mem_def, Option.some.injEq] at hch; subst hch
      simp only [Chain.intoPb, Option.mem_def, Option.some.injEq] at hp; subst hp
      exact hooo'
  rcases hpre_ooo with ⟨hc_ooo1, hvn_ooo1⟩
  rcases chainFrom_weight_and_ooo hc_ooo1 hvn_ooo1 hcf with ⟨_, hooo0⟩
  rcases recvAddEpochOpt_weight_and_ooo hooo0 hadd with ⟨_, hooo1⟩
  rw [chain_recvKey_params_eq hrk]
  exact hooo1

end BranchHelpers
open BranchHelpers

/-- `SpqrOooBounded` preservation for the V1 branch of `Top.recv`. -/
theorem spqr_recv_v1_oooBounded (F : ShaCompress) (K : MlKem) (mac : HmacFn) (st : Bytes)
    (prenegotiatedStatePb statePb : PqRatchetStatePB (spqrDepsWithMac F K mac).V1StatePB)
    (st1 : (spqrDepsWithMac F K mac).States) (key : Option EpochSecret) (chain0 chain1 chain2 : Chain)
    (msgKeyEpoch : Epoch) (idx : BitVec 32) (msgKey : Bytes) (hb : SpqrOooBounded st)
    (hdec : decodeState (spqrDepsWithMac F K mac) st = .ok prenegotiatedStatePb)
    (hpre : PrenegotiatedStep F K mac prenegotiatedStatePb statePb)
    (hcf : chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation = .ok chain0)
    (hadd : recvAddEpochOpt (spqrHkdfWith F) chain0 key = .ok chain1)
    (hrk : chain1.recvKey (spqrHkdfWith F) msgKeyEpoch idx = .ok (chain2, msgKey))
    (hout_len : ((spqrDepsWithMac F K mac).encodeState {
      inner := some ((spqrDepsWithMac F K mac).statesIntoPb st1)
      versionNegotiation := none
      chain := some chain2.intoPb
    }).length < 2 ^ 64) :
    SpqrOooBounded ((spqrDepsWithMac F K mac).encodeState {
        inner := some ((spqrDepsWithMac F K mac).statesIntoPb st1)
        versionNegotiation := none
        chain := some chain2.intoPb
      }) := by
  have hc2 := v1_recv_chain2_ooo hb hdec hpre hcf hadd hrk
  refine GrowthOoo.ooo_of_decodeState (m := pbToPqRatchetState {
    inner := some ((spqrDepsWithMac F K mac).statesIntoPb st1)
    versionNegotiation := none
    chain := some chain2.intoPb
  }) hout_len (fun ch hch p hp => ?_) (fun v hv => by cases hv)
  cases hch; cases hp
  exact hc2

/-! ## `SendCt` Encoding Weight Bounds -/

namespace BranchHelpers

theorem encaps2_length {K : MlKem} {ek es ct2 : Bytes} (h : encaps2 K ek es = .ok ct2) : ct2.length = 128 := by
  unfold encaps2 at h
  rcases except_bind_eq_ok h with ⟨maybeFix, _, h⟩; dsimp only [] at h
  split at h <;> try contradiction
  injection h with h; subst h; exact List.Vector.toList_length _

theorem macCtWithMac_length_le {mac : HmacFn} {self : Authenticator} {ep : Epoch} {ct macBytes : Bytes}
    (h : macCtWithMac mac self ep ct = .ok macBytes) : macBytes.length ≤ 32 := by
  unfold macCtWithMac at h; dsimp only [] at h; split at h
  · cases hmac : mac self.macKey (Authenticator.ctLabel ++ CryptoGames.HMAC.toBEBytes 8 ep ++ ct) with
    | none => rw [hmac] at h; contradiction
    | some tag =>
      rw [hmac] at h; dsimp only [] at h; split at h
      · injection h with h; subst h; exact List.length_take_le 32 tag
      · contradiction
  · contradiction

theorem send_ct2_encode_raw_le {F : ShaCompress} {K : MlKem} {mac : HmacFn}
    {uc : Unchunked.SendCt.Ct1SentEkReceived (spqrAuthApiWithMac F mac)}
    {uc2 : Unchunked.SendCt.Ct2Sent (spqrAuthApiWithMac F mac)}
    {ct2 macB : Bytes} {sendingCt2 : PolyEncoder} (hct2 : uc.send_ct2 K = .ok (uc2, ct2, macB))
    (henc2 : expectEncodeBytes spqrPolyApi "v1/chunked/send_ct.rs:162" (ct2 ++ macB) = .ok sendingCt2) :
    uc2 = { epoch := uc.epoch, auth := uc.auth } ∧ rawPolyEnc (protoPolyEncoderToPb sendingCt2.intoPb) ≤ 512 := by
  unfold Unchunked.SendCt.Ct1SentEkReceived.send_ct2 at hct2; dsimp only [] at hct2
  rcases except_bind_eq_ok hct2 with ⟨ct2', hcap, hct2b⟩
  rcases except_bind_eq_ok hct2b with ⟨mac', hmac, hct2c⟩
  have hinj := Except.ok.inj hct2c
  have huc2 : uc2 = { epoch := uc.epoch, auth := uc.auth } := (Prod.mk.inj hinj).1.symm
  have hct2_eq : ct2 = ct2' := (Prod.mk.inj (Prod.mk.inj hinj).2).1.symm
  have hmac_eq : macB = mac' := (Prod.mk.inj (Prod.mk.inj hinj).2).2.symm
  subst huc2 hct2_eq hmac_eq
  have hlen1 := encaps2_length hcap
  have hlen2 : macB.length ≤ 32 := macCtWithMac_length_le (liftSpqrPanic_eq_ok.mp hmac)
  have henc := expectEncodeBytes_raw_le_msg henc2
  rw [List.length_append] at henc; exact ⟨rfl, by omega⟩

end BranchHelpers
open BranchHelpers

end Symbolic.Swarm.TRREF.GrowthRecvPure
