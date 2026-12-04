/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Top
public import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendChainPure -- proof-setup: allow-public-import
import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
import LibsignalBinary.Proofs.SpqrV1.Prost.MessageMerge.Append
import LibsignalBinary.Proofs.SpqrV1.Top.StateSizeBase
import LibsignalBinary.Proofs.SpqrV1.Top.StateSize
import LibsignalBinary.Proofs.SpqrV1.Top.StateSizeGrow
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Erasure
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.BraidCodec
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.TopSend
import LibsignalBinary.Proofs.SpqrV1Sync.ChainSync
import LibsignalBinary.Proofs.SpqrV1Sync.TopInSync
import LibsignalBinary.Proofs.Cli.SpqrSendPureBridge
import LibsignalBinary.Proofs.Cli.SpqrSendKemHelpers

/-!
# Pure Bounds, `SampleNTT` Stuckness, & Panic Paths for `SpqrSend` (`Cli.SpqrSendPanic`)
Proves `sendPanicsB_eq_sendPanicsPureB`, `K = 1` protobuf wire-decode bounds (`< 2 ^ 30` input states yield `112 * (ch0.links.length + 1) ≤ MAX_MALLOC_REQ` and `out.state.length < 2 ^ 31`),
uniform `sendChainPhysNeed` / `sendChainSlotsNeed` bounds, and pure `SampleNTT` stuckness and panic
case decompositions for [LibsignalBinary](../../../README.md).
-/
set_option autoImplicit false
public section
namespace LibsignalBinary.Proofs.Cli.SpqrSendPanic
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ MMAP_THRESHOLD mallocPhysCost mallocSlotsCost)
open CryptoGames.HMAC (toBEBytes)
open CryptoGames.MLKEM (Mlkem768FromSeedTerminates Mlkem768Encaps1Terminates)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Authenticator Bytes CIPHERTEXT1_SIZE Chain ChainEpoch ChainEpochDirection ChainEpochPB ChainPB ChainParamsPB ChainResult Chunk ENCAPSULATION_KEY_SIZE EpochDirectionPB EpochSecret HkdfFn KEY_GENERATION_SEED_SIZE Message MessageKey MlKem PolyDecoder PolyEncoder
  PolynomialDecoder PolynomialEncoder PqRatchetState PqRatchetStatePB ProtoAuthenticator SHARED_SECRET_SIZE Send SpqrApiDeps States V1Send V1State Version VersionNegotiationPB bytesToVector? chainFromVersionNegotiation decoderFromPbStateDecode
  encaps1 encoderFromPbStateDecode expectEncodeBytes generate hkdfToVec hkdfToVecUnchecked hkdfToVec_of_le liftSpqrPanic liftStatesResult messageKeyToSalt? pbToPqRatchetState pbToProtoPolyDecoder pbToProtoPolyEncoder pqRatchetStateToPb sckaKeyInfoPrefix send sendAfterStates sendPanicsB sendPanicsPureB spqrAuthApi spqrDecodeState
  spqrDeps spqrHkdfWith spqrPolyApi u64ToBeBytes)
open CryptoVerification.SpqrV1Sync.InSync (St)
open CryptoVerification.SpqrV1Sync.ChainSync (ChainOk chainOk_congr)
open CryptoVerification.SpqrV1Sync.TopSync (PartyTop chainCur chainCur_send_key chain_fromPb_intoPb decodeState_topBytes epoch_sub_one_le_chainCur send_facts topBytes topPb top_send vnOf)
open CryptoVerification.SpqrV1Sync.SendTotal (BOk EncWF Encaps1Total st_bCodec st_encNew st_encNext tsnd_send_addEpoch)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (TopStateTight sendKey_err_of_ge topStateTightW_length_le)
open CryptoVerification.LibsignalSpqrV1.Proto (DecodeErr RECURSION_LIMIT WireType checkWireType decodeKey decodeVarint decodeVarintAux encodeBytesField encodeBytesUncond encodeKey encodeMessage encodeOptMessage encodeState encodeUint32Field encodeVarint encodeVarintAux mergeBool
  mergeBytes mergeFieldsLoop mergeInt32 mergeMessage mergeOptMessage mergeRepeatedBytes mergeRepeatedMessage mergeUint32 mergeUint64 skipField takeExact)
open CryptoVerification.SpqrV1.Prost.MessageMerge (decodeVarint_length_lt takeExact_eq_take_drop)
open CryptoVerification.SpqrV1.Top.StateSize (Chain.addEpoch_wire_le Chain.fromPb_wire_eq Chain.sendKey_wire_le MergeFieldBound PolyDecoder.fromPb_pts_len PolyEncoder.fromPb_pts_polys_len States.from_pb_raw_le States.send_raw_le chainFromVersionNegotiation_wire_le chainWireCore
  encodeBytesField_length_le encodeInt32Field_length_le encodeOptChainParams_length_le encodeOpt_chain_le_chainWireCore encodeOptMessage_length_le encodeState_length_eq linkWireLen mergeFieldBound_ucCt1Sent mergeFieldBound_ucCt1SentEkReceived mergeFieldBound_ucKeysUnsampled
  mergeFieldBound_vn mergeFieldsLoop_raw_le mergeMessage_raw_le mergeOptMessage_raw_le optRaw pqInner_encode_length_le rawAuth rawChCt1Acknowledged rawChCt1Received rawChCt1Sampled rawChCt2Sampled rawChEkReceivedCt1Sampled rawChEkSentCt1Received rawChHeaderReceived
  rawChHeaderSent rawChKeysSampled rawChKeysUnsampled rawChNoHeaderReceived rawInnerState rawPolyDec rawPolyEnc rawPqInner rawUcCt1Sent rawUcCt1SentEkReceived rawUcCt2Sent rawUcEkSent rawUcEkSentCt1Received rawUcHeaderReceived rawUcHeaderSent rawUcKeysUnsampled
  rawUcNoHeaderReceived rawV1State rawVN skipField_length_le sum_map_length_add_const)
open LibsignalBinary.Proofs.Cli.Coins (coinsDraw coinsDraw_fst_length)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (SpqrSendSampleNttTerminates)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (coinsTapePad optAllocPhysCost optAllocSlotsCost)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (CliSpqrSendBudgets)
open LibsignalBinary.Proofs.Cli.SpqrSendKemHelpers (headerReceived_hdr_length)
open LibsignalBinary.Proofs.Cli.SpqrSendPureBridge (coinsDraw_coinsTapePad_64 decodeState_spqrDeps_eq encaps1_coinsTapePad_eq generate_coinsTapePad_eq)
open LibsignalBinary.Proofs.Cli.SpqrSendChainPure (Chain0Reached Chain1Reached addEpoch_ok_of_chain0 chainFromVn_links_len sendAfterChain0Cost sendAfterStates_chainFromPb_err sendAfterStates_chainFromVn_err sendAfterStates_missing_chain_vn sendAfterStates_vn_le_zero sendChainPhysNeed sendChainSlotsNeed sendKey_step_of_chain1)

/-! ## 1. `sendPanicsB = sendPanicsPureB` -/
private theorem except_bind_eq_ok {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {b : β} (h : (m >>= f) = Except.ok b) : ∃ a, m = Except.ok a ∧ f a = Except.ok b := by cases m <;> [contradiction; exact ⟨_, rfl, h⟩]
@[local simp] private theorem pure_bind_except {ε α β : Type} (x : α) (f : α → Except ε β) : (pure x >>= f) = f x := rfl
private theorem chain_sendKey_key_length (F : ShaCompress) (self : Chain) (epoch : BitVec 64) {chain' : Chain} {idx : BitVec 32} {mk : Bytes} (hok : self.sendKey (spqrHkdfWith F) epoch = .ok (chain', (idx, mk))) : mk.length = 32 := by
  dsimp only [Chain.sendKey] at hok; split at hok <;> [contradiction; skip]
  rcases except_bind_eq_ok hok with ⟨epochIndex0, _, hok⟩
  generalize (if self.sendEpoch != epoch then _ else (self, epochIndex0)) = p at hok; rcases p with ⟨self1, epochIndex⟩; dsimp only at hok; split at hok <;> [contradiction; skip]
  rename_i link _; rcases except_bind_eq_ok hok with ⟨⟨_, _, _⟩, hnk, hok⟩
  simp only [ChainResult.ofPanic_eq_ok] at hnk; dsimp only [ChainEpochDirection.nextKey] at hnk
  rcases except_bind_eq_ok hnk with ⟨⟨_, _, _⟩, hnki, hnk⟩
  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hnk hok
  rcases hnk with ⟨_, rfl, rfl⟩; rcases hok with ⟨_, rfl, rfl⟩
  exact ChainEpochDirection.nextKeyInternal_key_length F link.send.next link.send.ctr hnki
private theorem sendAfterStates_ok_cases {F : ShaCompress} {K : MlKem} {stPb : PqRatchetState} {sOut : V1Send spqrPolyApi (spqrAuthApi F)} {out : Send} (hok : sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb) sOut.msg sOut.key sOut.state = .ok out) :
    (out.key = none ∨ ∃ mk : Bytes, mk.length = 32 ∧ out.key = if mk.isEmpty then none else some mk) ∧ ∃ chainPb : Option ChainPB, optRaw chainWireCore chainPb ≤ optRaw chainWireCore stPb.chain + 1016 ∧ out.state = encodeState (pbToPqRatchetState { inner := some sOut.state.into_pb, versionNegotiation := stPb.versionNegotiation, chain := chainPb }) := by
  have hnp : ∀ p, sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (pqRatchetStateToPb stPb) sOut.msg sOut.key sOut.state ≠ .error (.panic p) := fun _ hp => by rw [hok] at hp; nomatch hp
  have hc0_go : ∀ ch0, Chain0Reached F stPb ch0 → chainWireCore ch0.intoPb ≤ optRaw chainWireCore stPb.chain + 294 → (out.key = none ∨ ∃ mk : Bytes, mk.length = 32 ∧ out.key = if mk.isEmpty then none else some mk) ∧ ∃ chainPb : Option ChainPB, optRaw chainWireCore chainPb ≤ optRaw chainWireCore stPb.chain + 1016 ∧ out.state = encodeState (pbToPqRatchetState { inner := some sOut.state.into_pb, versionNegotiation := stPb.versionNegotiation, chain := chainPb }) := by
    intro ch0 hc0 hcw0
    have hc1 : ∃ ch1, Chain1Reached F stPb sOut.key ch1 ∧ chainWireCore ch1.intoPb ≤ optRaw chainWireCore stPb.chain + 588 := by
      cases hkey : sOut.key with
      | none => exact ⟨ch0, ⟨ch0, hc0, rfl⟩, by omega⟩
      | some es => obtain ⟨ch1, hadd, _⟩ := addEpoch_ok_of_chain0 hc0 hkey hnp; have hw := (Chain.addEpoch_wire_le (spqrHkdfWith F) ch0 es hadd).1; exact ⟨ch1, ⟨ch0, hc0, hadd⟩, by omega⟩
    obtain ⟨ch1, hc1, hcw1⟩ := hc1; obtain ⟨_, ⟨_, _, herr⟩ | ⟨ch2, idx, mk, hsk, _, hout⟩⟩ := sendKey_step_of_chain1 (K := K) hc1 hnp
    · rw [hok] at herr; nomatch herr
    · rw [hok] at hout; injection hout with hout; subst hout; have hcw2 := (Chain.sendKey_wire_le (spqrHkdfWith F) ch1 _ hsk).1
      exact ⟨Or.inr ⟨mk, chain_sendKey_key_length F ch1 _ hsk, rfl⟩, some ch2.intoPb, by change chainWireCore ch2.intoPb ≤ _; omega, rfl⟩
  cases hch : stPb.chain with
  | some cPb =>
    rcases hfp : Chain.fromPb cPb with _ | ch0
    · rw [sendAfterStates_chainFromPb_err hch hfp] at hok; nomatch hok
    · have heq := (Chain.fromPb_wire_eq hfp).1; rw [← hch]; exact hc0_go ch0 (Or.inl ⟨cPb, hch, hfp⟩) (by simp only [hch, optRaw, heq]; omega)
  | none =>
    cases hvn : stPb.versionNegotiation with
    | none => rw [sendAfterStates_missing_chain_vn hch hvn] at hok; nomatch hok
    | some vn =>
      by_cases hgt : Version.v0.toI32.slt vn.minVersion = true
      · rcases hcv : chainFromVersionNegotiation (spqrHkdfWith F) vn with _ | ch0
        · rw [sendAfterStates_chainFromVn_err hch hvn hgt hcv] at hok; nomatch hok
        · have hle := (chainFromVersionNegotiation_wire_le (spqrHkdfWith F) vn hcv).1; rw [← hch, ← hvn]; exact hc0_go ch0 (Or.inr ⟨hch, vn, hvn, hgt, hcv⟩) (by simp only [hch, optRaw]; omega)
      · have hle : Version.v0.toI32.slt vn.minVersion = false := Bool.eq_false_iff.mpr hgt; obtain ⟨_, hout⟩ := sendAfterStates_vn_le_zero (K := K) hch hvn hle hnp
        rw [hok] at hout; injection hout with hout; subst hout; exact ⟨Or.inl rfl, none, by simp [optRaw], by simp [pbToPqRatchetState]⟩
/-- On `(spqrDeps F K)` and `spqrHkdfWith F`, `sendPanicsB` and `sendPanicsPureB` agree identically. -/
theorem sendPanicsB_eq_sendPanicsPureB (F : ShaCompress) (K : MlKem) (stateBs padded : List (BitVec 8)) : sendPanicsB (spqrDeps F K) (spqrHkdfWith F) stateBs padded = sendPanicsPureB (spqrDeps F K) (spqrHkdfWith F) stateBs padded := by
  unfold sendPanicsB sendPanicsPureB; cases h : (send (spqrDeps F K) (spqrHkdfWith F) stateBs padded).1 with
  | error e => cases e <;> rfl
  | ok out =>
    dsimp only; unfold send at h; rw [decodeState_spqrDeps_eq] at h; rcases hdec : spqrDecodeState stateBs with _ | stPb <;> [simp [hdec, Functor.map, Except.map] at h; skip]
    simp only [hdec, Functor.map, Except.map] at h; cases hin : stPb.inner with
    | none => simp [pqRatchetStateToPb, hin] at h; subst h; rfl
    | some inner =>
      cases inner with
      | v1 v1Pb =>
        have hin' : (pqRatchetStateToPb stPb).inner = some v1Pb := by simp [pqRatchetStateToPb, hin]
        simp only [hin'] at h; rcases hfpb : States.from_pb spqrPolyApi (spqrAuthApi F) v1Pb with e | st0
        · cases e <;> simp [spqrDeps, liftStatesResult, hfpb] at h
        · have hf : (spqrDeps F K).statesFromPb v1Pb = .ok st0 := by simp [spqrDeps, liftStatesResult, hfpb]
          simp only [hf] at h; rcases hst : st0.send K padded with se | ⟨sOut, _⟩
          · cases se <;> simp [spqrDeps, hst] at h
          · have hs : ((spqrDeps F K).statesSend st0 padded).1 = .ok (sOut.msg, sOut.key, sOut.state) := by simp [spqrDeps, hst]
            simp only [hs] at h; rcases (sendAfterStates_ok_cases (stPb := stPb) h).1 with hnone | ⟨mk, h32, hmk⟩
            · rw [hnone]; rfl
            · rw [hmk]; by_cases hemp : mk.isEmpty <;> simp [hemp, messageKeyToSalt?, h32]

/-! ## 2. `K = 1` Wire-Decode Size Bounds (`hch_max`, `hout_len`, & Uniform Chain Budgets) -/
private theorem encodeVarintAux_pos (fuel : Nat) (v : BitVec 64) : 1 ≤ (encodeVarintAux fuel v).length := by cases fuel with | zero => simp [encodeVarintAux] | succ _ => unfold encodeVarintAux; split <;> simp
private theorem encodeVarintAux_le : ∀ (k fuel : Nat) (v : BitVec 64), 1 ≤ k → k ≤ fuel → v.toNat < 2 ^ (7 * k) → (encodeVarintAux fuel v).length ≤ k
  | 0, _, _, hk1, _, _ => by omega
  | _ + 1, 0, _, _, hkf, _ => by omega
  | k + 1, fuel + 1, v, _, hkf, hv =>
    by
    unfold encodeVarintAux; by_cases hlt : v < 0x80#64
    · simp [hlt]
    · simp only [hlt, ↓reduceIte, List.length_cons]
      have hk1 : 1 ≤ k := by
        have hv_ge : 128 ≤ v.toNat := by change ¬ (v.toNat < 128) at hlt; omega
        by_cases hk0 : k = 0 <;> [subst hk0; skip] <;> omega
      have hshift : (v >>> 7).toNat < 2 ^ (7 * k) := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ (7 * (k + 1)) = 128 * 2 ^ (7 * k) := by rw [Nat.mul_add, Nat.pow_add]; omega
        rw [hpow] at hv; omega
      have ih := encodeVarintAux_le k fuel (v >>> 7) hk1 (by omega) hshift; omega
private theorem encodeVarintAux_lt_pow : ∀ (fuel : Nat) (v : BitVec 64), v.toNat < 2 ^ (7 * (fuel + 1)) → v.toNat < 2 ^ (7 * (encodeVarintAux fuel v).length)
  | 0, v, hv => by simpa [encodeVarintAux] using hv
  | fuel + 1, v, hv =>
    by
    unfold encodeVarintAux; by_cases hlt : v < 0x80#64
    · simp only [hlt, ↓reduceIte, List.length_singleton]; change v.toNat < 128 at hlt; omega
    · simp only [hlt, ↓reduceIte, List.length_cons]
      have hshift : (v >>> 7).toNat < 2 ^ (7 * (fuel + 1)) := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ (7 * (fuel + 1 + 1)) = 128 * 2 ^ (7 * (fuel + 1)) := by rw [Nat.mul_add, Nat.pow_add]; omega
        rw [hpow] at hv; omega
      have ih := encodeVarintAux_lt_pow fuel (v >>> 7) hshift; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at ih
      have hpow2 : 2 ^ (7 * ((encodeVarintAux fuel (v >>> 7)).length + 1)) = 128 * 2 ^ (7 * (encodeVarintAux fuel (v >>> 7)).length) := by rw [Nat.mul_add, Nat.pow_add]; omega
      rw [hpow2]; omega
private theorem encodeVarint_mono {w v : BitVec 64} (hle : w.toNat ≤ v.toNat) : (encodeVarint w).length ≤ (encodeVarint v).length := encodeVarintAux_le _ 10 w (encodeVarintAux_pos 10 v) (encodeVarintAux_le 10 10 v (by omega) (Nat.le_refl _) (by have h := v.isLt; omega)) (Nat.lt_of_le_of_lt hle (encodeVarintAux_lt_pow 10 v (by have h := v.isLt; omega)))
private theorem encodeVarint_add_le (a b : Nat) : (encodeVarint (BitVec.ofNat 64 (a + b))).length ≤ (encodeVarint (BitVec.ofNat 64 a)).length + (encodeVarint (BitVec.ofNat 64 b)).length := by
  unfold encodeVarint; set p := (encodeVarintAux 10 (BitVec.ofNat 64 a)).length; set q := (encodeVarintAux 10 (BitVec.ofNat 64 b)).length; have hp1 : 1 ≤ p := encodeVarintAux_pos 10 _; have hq1 : 1 ≤ q := encodeVarintAux_pos 10 _
  by_cases hpq10 : 10 ≤ p + q
  · have := encodeVarintAux_le 10 10 (BitVec.ofNat 64 (a + b)) (by omega) (Nat.le_refl _)
      (by have h := (BitVec.ofNat 64 (a + b)).isLt; omega)
    omega
  · have ha_lt : (BitVec.ofNat 64 a).toNat < 2 ^ (7 * p) :=
      encodeVarintAux_lt_pow 10 (BitVec.ofNat 64 a) (by have h := (BitVec.ofNat 64 a).isLt; omega)
    have hb_lt : (BitVec.ofNat 64 b).toNat < 2 ^ (7 * q) := encodeVarintAux_lt_pow 10 (BitVec.ofNat 64 b) (by have h := (BitVec.ofNat 64 b).isLt; omega); have hp2 : 2 ^ 7 ≤ 2 ^ (7 * p) := Nat.pow_le_pow_right (by omega) (by omega); have hq2 : 2 ^ 7 ≤ 2 ^ (7 * q) := Nat.pow_le_pow_right (by omega) (by omega)
    have hmod : (BitVec.ofNat 64 (a + b)).toNat ≤ (BitVec.ofNat 64 a).toNat + (BitVec.ofNat 64 b).toNat := by simp only [BitVec.toNat_ofNat]; rw [Nat.add_mod]; exact Nat.mod_le _ _
    refine encodeVarintAux_le (p + q) 10 _ (by omega) (by omega) ?_
    rw [Nat.mul_add, Nat.pow_add]
    have h1 : 2 * 2 ^ (7 * p) ≤ 2 ^ (7 * p) * 2 ^ (7 * q) := by rw [Nat.mul_comm (2 ^ (7 * p))]; exact Nat.mul_le_mul_right _ (by omega)
    have h2 : 2 * 2 ^ (7 * q) ≤ 2 ^ (7 * p) * 2 ^ (7 * q) := Nat.mul_le_mul_right _ (by omega); omega
private theorem decodeVarintAux_lt_pow : ∀ (fuel idx : Nat) (acc : BitVec 64) (bs rest : Bytes) (v : BitVec 64), idx + fuel = 10 → acc.toNat < 2 ^ (7 * idx) → decodeVarintAux fuel idx acc bs = .ok (v, rest) → rest.length < bs.length ∧ bs.length - rest.length ≤ fuel ∧ v.toNat < 2 ^ (7 * (idx + (bs.length - rest.length)))
  | 0, _, _, _, _, _, _, _, h => nomatch h
  | fuel + 1, idx, acc, bs, rest, v, hsum, hacc, h =>
    by
    unfold decodeVarintAux at h; cases bs with
    | nil => nomatch h
    | cons b tl =>
      dsimp only at h; by_cases hi9 : idx == 9
      · simp only [hi9, ↓reduceIte] at h; split at h <;> [nomatch h; skip]
        injection h with hp; injection hp with hv hr; subst hv hr
        have hidx : idx = 9 := beq_iff_eq.mp hi9; subst hidx; have hv_lt := (acc ||| ((b &&& 0x7f#8).zeroExtend 64 <<< 63)).isLt; exact ⟨by simp, by simp, by simp only [List.length_cons, Nat.add_sub_cancel_left]; omega⟩
      · simp only [hi9, Bool.false_eq_true, ↓reduceIte] at h
        have hb7 : ((b &&& 0x7f#8).zeroExtend 64 <<< (idx * 7)).toNat < 2 ^ (7 * (idx + 1)) := by
          have hand : (b &&& 0x7f#8).toNat < 128 := by have := @Nat.and_le_right b.toNat 127; rw [BitVec.toNat_and]; change b.toNat &&& 127 < 128; omega
          rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth_of_le (by omega), Nat.shiftLeft_eq]; have hmod := Nat.mod_le ((b &&& 0x7f#8).toNat * 2 ^ (idx * 7)) (2 ^ 64); have hmul := Nat.mul_lt_mul_of_pos_right hand (Nat.two_pow_pos (idx * 7))
          have hpow : 2 ^ (7 * (idx + 1)) = 128 * 2 ^ (idx * 7) := by rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm 7 idx, Nat.mul_comm (2 ^ (idx * 7))]
          omega
        have hor : (acc ||| ((b &&& 0x7f#8).zeroExtend 64 <<< (idx * 7))).toNat < 2 ^ (7 * (idx + 1)) := by rw [BitVec.toNat_or]; exact Nat.or_lt_two_pow (Nat.lt_of_lt_of_le hacc (Nat.pow_le_pow_right (by omega) (by omega))) hb7
        split at h
        · injection h with hp; injection hp with hv hr; subst hv hr
          simp only [List.length_cons, Nat.add_sub_cancel_left]; exact ⟨by omega, by omega, hor⟩
        · obtain ⟨hlt, hle, hv⟩ := decodeVarintAux_lt_pow fuel (idx + 1) _ tl rest v (by omega) hor h
          refine ⟨by simp; omega, by simp; omega, ?_⟩
          have heq : idx + ((tl.length + 1) - rest.length) = idx + 1 + (tl.length - rest.length) := by omega
          simpa only [List.length_cons, heq] using hv
private theorem decodeVarint_encodeVarint_le {bs rest : Bytes} {v w : BitVec 64} (h : decodeVarint bs = .ok (v, rest)) (hw : w.toNat ≤ v.toNat) : 1 ≤ bs.length - rest.length ∧ (encodeVarint w).length ≤ bs.length - rest.length := by obtain ⟨hlt, hle, hv⟩ := decodeVarintAux_lt_pow 10 0 0#64 bs rest v rfl (by decide) h; rw [Nat.zero_add] at hv; exact ⟨by omega, encodeVarintAux_le (bs.length - rest.length) 10 w (by omega) hle (Nat.lt_of_le_of_lt hw hv)⟩
private theorem mergeBytes_len_le {wt : WireType} {rest v rest' : Bytes} (h : mergeBytes wt rest = .ok (v, rest')) : rest'.length ≤ rest.length ∧ v.length ≤ rest.length - rest'.length := by
  unfold mergeBytes checkWireType at h; split at h <;> [nomatch h; skip]; simp only [Bind.bind, Except.bind] at h
  rcases hdv : decodeVarint rest with _ | ⟨len, r0⟩ <;> [simp [hdv] at h; skip]
  have hlt := decodeVarint_length_lt hdv; simp only [hdv, takeExact_eq_take_drop] at h; split at h <;> [skip; nomatch h]
  rename_i hle; injection h with hp; injection hp with hv hr; subst hv hr
  simp only [List.length_take_of_le hle, List.length_drop]; omega
private def epochDirEncLen (m : EpochDirectionPB) : Nat := (EpochDirectionPB.encodeRaw m).length
private theorem mergeBytes_field_enc_le {tag : BitVec 32} (hk : (encodeKey tag .lengthDelimited).length = 1) {wt : WireType} {rest v rest' : Bytes} (h : mergeBytes wt rest = .ok (v, rest')) : rest'.length ≤ rest.length ∧ (encodeBytesField tag v).length ≤ rest.length - rest'.length + 1 := by
  unfold mergeBytes checkWireType at h; split at h <;> [nomatch h; skip]; simp only [Bind.bind, Except.bind] at h
  rcases hdv : decodeVarint rest with _ | ⟨len, r0⟩ <;> [simp [hdv] at h; skip]
  simp only [hdv, takeExact_eq_take_drop] at h; split at h <;> [skip; nomatch h]
  rename_i hle_r0; injection h with hp; injection hp with hv hr; subst hv hr
  obtain ⟨_, hve⟩ := decodeVarint_encodeVarint_le hdv (w := BitVec.ofNat 64 (r0.take len.toNat).length) (by rw [List.length_take_of_le hle_r0, BitVec.toNat_ofNat]; exact Nat.mod_le _ _); simp only [List.length_drop, List.length_take_of_le hle_r0] at hve ⊢; refine ⟨by omega, ?_⟩
  unfold encodeBytesField encodeBytesUncond; split <;> [simp; (simp only [List.length_append, List.length_take_of_le hle_r0, hk]; omega)]
private theorem mfb_epochDirEncLen : MergeFieldBound EpochDirectionPB.mergeField epochDirEncLen 1 := by
  intro m tag wt rest depth m' rest' h; unfold EpochDirectionPB.mergeField at h; split_ifs at h
  · unfold mergeUint32 checkWireType at h; split at h <;> [nomatch h; skip]; simp only [Bind.bind, Except.bind] at h
    rcases hdv : decodeVarint rest with _ | ⟨v, r'⟩ <;> [simp [hdv] at h; skip]
    simp only [hdv, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    obtain ⟨_, hve⟩ := decodeVarint_encodeVarint_le hdv (w := (v.truncate 32).zeroExtend 64) (by simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]; exact Nat.le_trans (Nat.mod_le _ _) (Nat.mod_le _ _))
    refine ⟨by omega, ?_⟩; simp only [epochDirEncLen, EpochDirectionPB.encodeRaw, List.length_append]
    have hf1 : (encodeUint32Field 1#32 (v.truncate 32)).length ≤ rest.length - r'.length + 1 := by unfold encodeUint32Field; split <;> [simp; (rw [List.length_append]; change 1 + _ ≤ _; omega)]
    omega
  · simp only [Bind.bind, Except.bind] at h; rcases hmb : mergeBytes wt rest with _ | ⟨v, r'⟩ <;> [simp [hmb] at h; skip]
    simp only [hmb, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    obtain ⟨hle, hf⟩ := mergeBytes_field_enc_le (tag := 2#32) rfl hmb; exact ⟨hle, by simp only [epochDirEncLen, EpochDirectionPB.encodeRaw, List.length_append]; omega⟩
  · simp only [Bind.bind, Except.bind] at h; rcases hmb : mergeBytes wt rest with _ | ⟨v, r'⟩ <;> [simp [hmb] at h; skip]
    simp only [hmb, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    obtain ⟨hle, hf⟩ := mergeBytes_field_enc_le (tag := 3#32) rfl hmb; exact ⟨hle, by simp only [epochDirEncLen, EpochDirectionPB.encodeRaw, List.length_append]; omega⟩
  · simp only [Bind.bind, Except.bind] at h; rcases hsk : skipField wt tag rest depth with _ | r' <;> [simp [hsk] at h; skip]
    simp only [hsk, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨skipField_length_le hsk, by omega⟩
private theorem mergeOptEpochDir_enc_le (tag : BitVec 32) (hk1 : (encodeKey tag .lengthDelimited).length = 1) {wt : WireType} {old : Option EpochDirectionPB} {rest rest' : Bytes} {depth : Nat} {opt' : Option EpochDirectionPB} (hbnd : (encodeOptMessage EpochDirectionPB.encodeRaw tag old).length + rest.length < 2 ^ 64)
    (h : mergeOptMessage EpochDirectionPB.mergeField wt old rest depth = .ok (opt', rest')) : rest'.length ≤ rest.length ∧ (encodeOptMessage EpochDirectionPB.encodeRaw tag opt').length ≤ (encodeOptMessage EpochDirectionPB.encodeRaw tag old).length + (rest.length - rest'.length + 1) := by
  unfold mergeOptMessage mergeMessage checkWireType at h; split at h <;> [nomatch h; skip]
  cases depth with
  | zero => nomatch h
  | succ depth' =>
    simp only [Bind.bind, Except.bind] at h
    rcases hdv : decodeVarint rest with _ | ⟨len, r0⟩ <;> [simp [hdv] at h; skip]; simp only [hdv] at h
    rcases hte : takeExact len.toNat r0 with _ | ⟨sub, after⟩ <;> [simp [hte] at h; skip]; simp only [hte] at h
    rcases hloop : mergeFieldsLoop EpochDirectionPB.mergeField sub.length (old.getD default) sub depth' with _ | s1 <;> [simp [hloop] at h; skip]
    simp only [hloop, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    rw [takeExact_eq_take_drop] at hte; split at hte <;> [skip; nomatch hte]
    rename_i hle_r0; injection hte with hp; injection hp with hsub hafter; subst hsub hafter
    have hraw := mergeFieldsLoop_raw_le mfb_epochDirEncLen (r0.take len.toNat).length (old.getD default) (r0.take len.toNat) depth' s1 hloop; simp only [List.length_take_of_le hle_r0, Nat.one_mul] at hraw; obtain ⟨hpos, hve_len⟩ := decodeVarint_encodeVarint_le hdv (w := BitVec.ofNat 64 len.toNat) (by rw [BitVec.toNat_ofNat]; exact Nat.mod_le _ _)
    simp only [List.length_drop]; refine ⟨by omega, ?_⟩; cases old with
    | none => have hdef : epochDirEncLen default = 0 := rfl; rw [Option.getD_none, hdef, Nat.zero_add] at hraw; obtain ⟨_, hve_s1⟩ := decodeVarint_encodeVarint_le hdv (w := BitVec.ofNat 64 (epochDirEncLen s1)) (by rw [BitVec.toNat_ofNat]; exact Nat.le_trans (Nat.mod_le _ _) hraw); simp only [encodeOptMessage, encodeMessage, List.length_append, hk1]; change 1 + (encodeVarint (BitVec.ofNat 64 (epochDirEncLen s1))).length + epochDirEncLen s1 ≤ _; omega
    | some prev =>
      rw [Option.getD_some] at hraw; simp only [encodeOptMessage, encodeMessage, List.length_append, hk1] at hbnd ⊢; change 1 + _ + epochDirEncLen prev + rest.length < 2 ^ 64 at hbnd
      have hsum64 : epochDirEncLen prev + len.toNat < 2 ^ 64 := by omega
      have hve_s1 := Nat.le_trans (encodeVarint_mono (w := BitVec.ofNat 64 (epochDirEncLen s1)) (v := BitVec.ofNat 64 (epochDirEncLen prev + len.toNat)) (by rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hsum64]; exact hraw)) (encodeVarint_add_le (epochDirEncLen prev) len.toNat); change 1 + (encodeVarint (BitVec.ofNat 64 (epochDirEncLen s1))).length + epochDirEncLen s1 ≤ (1 + (encodeVarint (BitVec.ofNat 64 (epochDirEncLen prev))).length + epochDirEncLen prev) + _; omega
private theorem chainEpoch_loop_enc_le : ∀ (fuel : Nat) (m m' : ChainEpochPB) (bs : Bytes) (depth : Nat), (ChainEpochPB.encodeRaw m).length + bs.length < 2 ^ 64 → mergeFieldsLoop ChainEpochPB.mergeField fuel m bs depth = .ok m' → (ChainEpochPB.encodeRaw m').length ≤ (ChainEpochPB.encodeRaw m).length + bs.length
  | 0, m, m', bs, _, _, h => by cases bs <;> [skip; nomatch h]; simp only [mergeFieldsLoop, Except.ok.injEq] at h; subst h; simp
  | fuel + 1, m, m', bs, depth, hbnd, h =>
    by
    cases bs with
    | nil => simp only [mergeFieldsLoop, Except.ok.injEq] at h; subst h; simp
    | cons b tl =>
      simp only [mergeFieldsLoop] at h; rcases hdk : decodeKey (b :: tl) with _ | ⟨⟨tag, wt⟩, rest⟩ <;> [simp [hdk, Bind.bind, Except.bind] at h; skip]
      have hlt1 : rest.length < (b :: tl).length := by
        unfold decodeKey at hdk; simp only [Bind.bind, Except.bind] at hdk; rcases hdv : decodeVarint (b :: tl) with _ | ⟨k, r⟩ <;> [simp [hdv] at hdk; skip]
        simp only [hdv] at hdk; split at hdk <;> [nomatch hdk; skip]
        cases hw : WireType.ofU64? (k &&& 7#64) with
        | none => simp [hw] at hdk
        | some _ =>
          simp only [hw] at hdk; split at hdk <;> [nomatch hdk; skip]
          simp only [Except.ok.injEq, Prod.mk.injEq] at hdk; rcases hdk with ⟨_, rfl⟩; exact decodeVarint_length_lt hdv
      simp only [hdk, Bind.bind, Except.bind] at h; rcases hmf : ChainEpochPB.mergeField m tag wt rest depth with _ | ⟨m1, rest'⟩ <;> [simp [hmf] at h; skip]
      simp only [hmf] at h
      have hstep : rest'.length ≤ rest.length ∧ (ChainEpochPB.encodeRaw m1).length ≤ (ChainEpochPB.encodeRaw m).length + (rest.length - rest'.length + 1) := by
        unfold ChainEpochPB.mergeField at hmf; split_ifs at hmf
        · simp only [Bind.bind, Except.bind] at hmf; rcases hm1 : mergeOptMessage EpochDirectionPB.mergeField wt m.send rest depth with _ | ⟨v, r'⟩ <;> [simp [hm1] at hmf; skip]
          simp only [hm1, Except.ok.injEq, Prod.mk.injEq] at hmf; rcases hmf with ⟨rfl, rfl⟩
          simp only [ChainEpochPB.encodeRaw, List.length_append] at hbnd ⊢; obtain ⟨hle, hv⟩ := mergeOptEpochDir_enc_le 1#32 rfl (by omega) hm1; exact ⟨hle, by omega⟩
        · simp only [Bind.bind, Except.bind] at hmf; rcases hm2 : mergeOptMessage EpochDirectionPB.mergeField wt m.recv rest depth with _ | ⟨v, r'⟩ <;> [simp [hm2] at hmf; skip]
          simp only [hm2, Except.ok.injEq, Prod.mk.injEq] at hmf; rcases hmf with ⟨rfl, rfl⟩
          simp only [ChainEpochPB.encodeRaw, List.length_append] at hbnd ⊢; obtain ⟨hle, hv⟩ := mergeOptEpochDir_enc_le 2#32 rfl (by omega) hm2; exact ⟨hle, by omega⟩
        · simp only [Bind.bind, Except.bind] at hmf; rcases hsk : skipField wt tag rest depth with _ | r' <;> [simp [hsk] at hmf; skip]
          simp only [hsk, Except.ok.injEq, Prod.mk.injEq] at hmf; rcases hmf with ⟨rfl, rfl⟩; exact ⟨skipField_length_le hsk, by omega⟩
      have ih := chainEpoch_loop_enc_le fuel m1 m' rest' depth (by omega) h; omega
@[local simp, reducible] private def unOk {S : Type} (s : S) : Except DecodeErr (S × Bytes) → S
  | .ok (s', _) => s' | .error _ => s
private theorem branch_ite {S : Type} {R : Prop} {c : Bool} [Decidable (c = true)] {a b : Except DecodeErr (S × Bytes)} {x : S × Bytes} (h : (if c then a else b) = .ok x) (ha : a = .ok x → R) (hb : b = .ok x → R) : R := by split at h <;> [exact ha h; exact hb h]
private theorem bind_pair_ok {S α : Type} {e : Except DecodeErr (α × Bytes)} {k : α × Bytes → Except DecodeErr (S × Bytes)} {s s' : S} {rest' : Bytes} (h : Bind.bind e k = .ok (s', rest')) (hk : ∀ v bs', k (v, bs') = .ok (unOk s (k (v, bs')), bs')) : ∃ v, e = .ok (v, rest') ∧ s' = unOk s (k (v, rest')) := by
  rcases he : e with _ | ⟨v, bs'⟩ <;> [simp [he, Bind.bind, Except.bind] at h; skip]
  simp only [he, Bind.bind, Except.bind] at h; rw [hk v bs'] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨v, rfl, rfl⟩
private theorem br_varint {S α : Type} {rawS : S → Nat} {K : Nat} {s s' : S} {f : BitVec 64 → α} {k : α × Bytes → Except DecodeErr (S × Bytes)} {wt : WireType} {rest rest' : Bytes} (h : Bind.bind (do checkWireType .varint wt; let (v, bs') ← decodeVarint rest; Except.ok (f v, bs')) k = .ok (s', rest')) (hg : ∀ v, rawS (unOk s (k (v, rest'))) = rawS s)
    (hk : ∀ v bs', k (v, bs') = .ok (unOk s (k (v, bs')), bs') := by intro _ _; rfl) :
    rest'.length ≤ rest.length ∧ rawS s' ≤ rawS s + K * (rest.length - rest'.length + 1) := by
  obtain ⟨v, he, rfl⟩ := bind_pair_ok h hk; rw [hg]; refine ⟨?_, Nat.le_add_right _ _⟩
  unfold checkWireType at he; split at he <;> [nomatch he; skip]
  rcases hdv : decodeVarint rest with _ | _ <;> simp [hdv, Bind.bind, Except.bind] at he
  rcases he with ⟨_, rfl⟩; exact Nat.le_of_lt (decodeVarint_length_lt hdv)
private theorem br_u32 {S : Type} {rawS : S → Nat} {K : Nat} {s s' : S} {k : BitVec 32 × Bytes → Except DecodeErr (S × Bytes)} {wt : WireType} {rest rest' : Bytes} (h : Bind.bind (mergeUint32 wt rest) k = .ok (s', rest')) (hg : ∀ v, rawS (unOk s (k (v, rest'))) = rawS s) (hk : ∀ v bs', k (v, bs') = .ok (unOk s (k (v, bs')), bs') := by intro _ _; rfl) : rest'.length ≤ rest.length ∧ rawS s' ≤ rawS s + K * (rest.length - rest'.length + 1) := br_varint h hg hk
private theorem br_i32 {S : Type} {rawS : S → Nat} {K : Nat} {s s' : S} {k : BitVec 32 × Bytes → Except DecodeErr (S × Bytes)} {wt : WireType} {rest rest' : Bytes} (h : Bind.bind (mergeInt32 wt rest) k = .ok (s', rest')) (hg : ∀ v, rawS (unOk s (k (v, rest'))) = rawS s) (hk : ∀ v bs', k (v, bs') = .ok (unOk s (k (v, bs')), bs') := by intro _ _; rfl) : rest'.length ≤ rest.length ∧ rawS s' ≤ rawS s + K * (rest.length - rest'.length + 1) := br_varint h hg hk
private theorem br_u64 {S : Type} {rawS : S → Nat} {K : Nat} {s s' : S} {k : BitVec 64 × Bytes → Except DecodeErr (S × Bytes)} {wt : WireType} {rest rest' : Bytes} (h : Bind.bind (mergeUint64 wt rest) k = .ok (s', rest')) (hg : ∀ v, rawS (unOk s (k (v, rest'))) = rawS s) (hk : ∀ v bs', k (v, bs') = .ok (unOk s (k (v, bs')), bs') := by intro _ _; rfl) : rest'.length ≤ rest.length ∧ rawS s' ≤ rawS s + K * (rest.length - rest'.length + 1) := by
  obtain ⟨v, he, rfl⟩ := bind_pair_ok h hk; rw [hg]; refine ⟨?_, Nat.le_add_right _ _⟩; unfold mergeUint64 checkWireType at he; split at he <;> [nomatch he; exact Nat.le_of_lt (decodeVarint_length_lt he)]
private theorem br_bool {S : Type} {rawS : S → Nat} {K : Nat} {s s' : S} {k : Bool × Bytes → Except DecodeErr (S × Bytes)} {wt : WireType} {rest rest' : Bytes} (h : Bind.bind (mergeBool wt rest) k = .ok (s', rest')) (hg : ∀ v, rawS (unOk s (k (v, rest'))) = rawS s) (hk : ∀ v bs', k (v, bs') = .ok (unOk s (k (v, bs')), bs') := by intro _ _; rfl) : rest'.length ≤ rest.length ∧ rawS s' ≤ rawS s + K * (rest.length - rest'.length + 1) := br_varint (f := (· != 0#64)) h hg hk
private theorem br_skip {S : Type} {rawS : S → Nat} {K : Nat} {s s' : S} {wt : WireType} {tag : BitVec 32} {rest rest' : Bytes} {depth : Nat} (h : Bind.bind (skipField wt tag rest depth) (fun bs' => Except.ok (s, bs')) = .ok (s', rest')) : rest'.length ≤ rest.length ∧ rawS s' ≤ rawS s + K * (rest.length - rest'.length + 1) := by
  rcases he : skipField wt tag rest depth with _ | bs' <;> simp [he, Bind.bind, Except.bind] at h
  rcases h with ⟨rfl, rfl⟩; exact ⟨skipField_length_le he, Nat.le_add_right _ _⟩
private theorem br_bytes {S : Type} {rawS : S → Nat} {s s' : S} {k : Bytes × Bytes → Except DecodeErr (S × Bytes)} {wt : WireType} {rest rest' : Bytes} (h : Bind.bind (mergeBytes wt rest) k = .ok (s', rest')) (hg : ∀ v, rawS (unOk s (k (v, rest'))) ≤ rawS s + v.length) (hk : ∀ v bs', k (v, bs') = .ok (unOk s (k (v, bs')), bs') := by intro _ _; rfl) :
    rest'.length ≤ rest.length ∧ rawS s' ≤ rawS s + 1 * (rest.length - rest'.length + 1) := by
  obtain ⟨v, he, rfl⟩ := bind_pair_ok h hk; obtain ⟨hle, hv⟩ := mergeBytes_len_le he; have hgv := hg v; exact ⟨hle, by omega⟩
private theorem br_repBytes {S : Type} {rawS : S → Nat} {s s' : S} {old : List Bytes} {k : List Bytes × Bytes → Except DecodeErr (S × Bytes)} {wt : WireType} {rest rest' : Bytes} (h : Bind.bind (mergeRepeatedBytes wt old rest) k = .ok (s', rest')) (hg : ∀ v, (old.map List.length).sum + rawS (unOk s (k (v, rest'))) ≤ rawS s + (v.map List.length).sum)
    (hk : ∀ v bs', k (v, bs') = .ok (unOk s (k (v, bs')), bs') := by intro _ _; rfl) :
    rest'.length ≤ rest.length ∧ rawS s' ≤ rawS s + 1 * (rest.length - rest'.length + 1) := by
  obtain ⟨v, he, rfl⟩ := bind_pair_ok h hk; unfold mergeRepeatedBytes at he
  rcases hmb : mergeBytes wt rest with _ | ⟨b, r'⟩ <;> simp [hmb, Bind.bind, Except.bind] at he
  rcases he with ⟨rfl, rfl⟩; obtain ⟨hle, hb⟩ := mergeBytes_len_le hmb; have hgv := hg (old ++ [b])
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hgv; exact ⟨hle, by omega⟩
private theorem br_optMsg {S Sub : Type} [Inhabited Sub] {mergeSub : Sub → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (Sub × Bytes)} {rawSub : Sub → Nat} {Ksub : Nat} {rawS : S → Nat} {s s' : S} {old : Option Sub} {k : Option Sub × Bytes → Except DecodeErr (S × Bytes)} {wt : WireType} {rest rest' : Bytes} {depth : Nat}
    (h : Bind.bind (mergeOptMessage mergeSub wt old rest depth) k = .ok (s', rest')) (hb : MergeFieldBound mergeSub rawSub Ksub) (hdef : rawSub default = 0) (hK : Ksub ≤ 1) (hg : ∀ v, optRaw rawSub old + rawS (unOk s (k (v, rest'))) ≤ rawS s + optRaw rawSub v) (hk : ∀ v bs', k (v, bs') = .ok (unOk s (k (v, bs')), bs') := by intro _ _; rfl) :
    rest'.length ≤ rest.length ∧ rawS s' ≤ rawS s + 1 * (rest.length - rest'.length + 1) := by
  obtain ⟨v, he, rfl⟩ := bind_pair_ok h hk; obtain ⟨hle, hv⟩ := mergeOptMessage_raw_le hb hdef he; have hgv := hg v; have hmul : Ksub * (rest.length - rest'.length) ≤ 1 * (rest.length - rest'.length + 1) := Nat.le_trans (Nat.mul_le_mul_right _ hK) (by omega); exact ⟨hle, by omega⟩
private theorem br_oneofMsg {S Sub : Type} {mergeSub : Sub → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (Sub × Bytes)} {rawSub : Sub → Nat} {rawS : S → Nat} {s s' : S} {prev : Sub} {k : Sub × Bytes → Except DecodeErr (S × Bytes)} {wt : WireType} {rest rest' : Bytes} {depth : Nat} (h : Bind.bind (mergeMessage mergeSub wt prev rest depth) k = .ok (s', rest'))
    (hb : MergeFieldBound mergeSub rawSub 1) (hprev : rawSub prev ≤ rawS s) (hg : ∀ v, rawS (unOk s (k (v, rest'))) = rawSub v) (hk : ∀ v bs', k (v, bs') = .ok (unOk s (k (v, bs')), bs') := by intro _ _; rfl) :
    rest'.length ≤ rest.length ∧ rawS s' ≤ rawS s + 1 * (rest.length - rest'.length + 1) := by
  obtain ⟨v, he, rfl⟩ := bind_pair_ok h hk; obtain ⟨hle, hv⟩ := mergeMessage_raw_le hb he; rw [hg]; exact ⟨hle, by omega⟩
private def rawChainParams (_ : ChainParamsPB) : Nat := 0
private theorem mfb_chainParams0 : MergeFieldBound ChainParamsPB.mergeField rawChainParams 0 := by intro s tag wt rest depth s' rest' h; unfold ChainParamsPB.mergeField at h; exact branch_ite h (fun h => br_u32 h (fun _ => rfl)) (fun h => branch_ite h (fun h => br_u32 h (fun _ => rfl)) br_skip)
private theorem mfb_chainWireCore : MergeFieldBound ChainPB.mergeField chainWireCore 1 := by
  intro m tag wt rest depth m' rest' h; unfold ChainPB.mergeField at h
  refine branch_ite h (fun h => br_i32 h (fun _ => rfl)) (fun h => branch_ite h (fun h => br_u64 h (fun _ => rfl)) (fun h => branch_ite h (fun h => ?_) (fun h => branch_ite h (fun h => br_bytes h (fun v => by simp [chainWireCore])) (fun h => branch_ite h (fun h => br_u64 h (fun _ => rfl)) (fun h => branch_ite h (fun h => br_optMsg h mfb_chainParams0 rfl (by omega)
        (fun v => by cases m.params <;> cases v <;> simp [optRaw, rawChainParams, chainWireCore]))
      br_skip)))))
  obtain ⟨v, he, rfl⟩ := bind_pair_ok (s := m) h (fun _ _ => rfl); unfold mergeRepeatedMessage mergeMessage checkWireType at he; split at he <;> [nomatch he; skip]
  cases depth with
  | zero => nomatch he
  | succ depth' =>
    simp only [Bind.bind, Except.bind] at he
    rcases hdv : decodeVarint rest with _ | ⟨len, r0⟩ <;> [simp [hdv] at he; skip]; simp only [hdv] at he
    rcases hte : takeExact len.toNat r0 with _ | ⟨sub, after⟩ <;> [simp [hte] at he; skip]; simp only [hte] at he
    rcases hloop : mergeFieldsLoop ChainEpochPB.mergeField sub.length default sub depth' with _ | ep <;> [simp [hloop] at he; skip]
    simp only [hloop, Except.ok.injEq, Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl⟩
    rw [takeExact_eq_take_drop] at hte; split at hte <;> [skip; nomatch hte]
    rename_i hle_r0; injection hte with hp; injection hp with hsub hafter; subst hsub hafter
    have hdef : (ChainEpochPB.encodeRaw default).length = 0 := rfl; have hep_le := chainEpoch_loop_enc_le (r0.take len.toNat).length default ep (r0.take len.toNat) depth' (by rw [hdef, Nat.zero_add, List.length_take_of_le hle_r0]; exact len.isLt) hloop; rw [hdef, Nat.zero_add, List.length_take_of_le hle_r0] at hep_le
    obtain ⟨_, hve_ep⟩ := decodeVarint_encodeVarint_le hdv (w := BitVec.ofNat 64 (ChainEpochPB.encodeRaw ep).length) (by rw [BitVec.toNat_ofNat]; exact Nat.le_trans (Nat.mod_le _ _) hep_le); simp only [List.length_drop, chainWireCore, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have hlink : linkWireLen ep = 1 + (encodeVarint (BitVec.ofNat 64 (ChainEpochPB.encodeRaw ep).length)).length + (ChainEpochPB.encodeRaw ep).length := by unfold linkWireLen encodeMessage; have hk3 : (encodeKey 3#32 .lengthDelimited).length = 1 := rfl; simp only [List.length_append, hk3]
    exact ⟨by omega, by omega⟩
private def boPolyEnc (pe : PolynomialEncoder) : Nat := (pe.pts.map List.length).sum + (pe.polys.map List.length).sum
private def boPolyDec (pd : PolynomialDecoder) : Nat := (pd.pts.map List.length).sum
private def boInner : V1State.InnerState → Nat
  | .keysUnsampled v => rawChKeysUnsampled v
  | .keysSampled v => optRaw rawUcHeaderSent v.uc + optRaw boPolyEnc v.sendingHdr
  | .headerSent v => optRaw rawUcEkSent v.uc + optRaw boPolyEnc v.sendingEk + optRaw boPolyDec v.receivingCt1
  | .ct1Received v => optRaw rawUcEkSentCt1Received v.uc + optRaw boPolyEnc v.sendingEk
  | .ekSentCt1Received v => optRaw rawUcEkSentCt1Received v.uc + optRaw boPolyDec v.receivingCt2
  | .noHeaderReceived v => optRaw rawUcNoHeaderReceived v.uc + optRaw boPolyDec v.receivingHdr
  | .headerReceived v => optRaw rawUcHeaderReceived v.uc + optRaw boPolyDec v.receivingEk
  | .ct1Sampled v => optRaw rawUcCt1Sent v.uc + optRaw boPolyEnc v.sendingCt1 + optRaw boPolyDec v.receivingEk
  | .ekReceivedCt1Sampled v => optRaw rawUcCt1SentEkReceived v.uc + optRaw boPolyEnc v.sendingCt1
  | .ct1Acknowledged v => optRaw rawUcCt1Sent v.uc + optRaw boPolyDec v.receivingEk
  | .ct2Sampled v => optRaw rawUcCt2Sent v.uc + optRaw boPolyEnc v.sendingCt2
private def boV1 (m : V1State) : Nat := optRaw boInner m.innerState
private def boPqInner : PqRatchetState.Inner → Nat | .v1 v => boV1 v
private def boPqState (st : PqRatchetState) : Nat := optRaw rawVN st.versionNegotiation + optRaw chainWireCore st.chain + optRaw boPqInner st.inner
private theorem mfb_auth1 : MergeFieldBound ProtoAuthenticator.mergeField rawAuth 1 := by intro s tag wt rest depth s' rest' h; unfold ProtoAuthenticator.mergeField at h; exact branch_ite h (fun h => br_bytes h (fun v => by simp [rawAuth]; omega)) (fun h => branch_ite h (fun h => br_bytes h (fun v => by simp [rawAuth])) br_skip)
private theorem mfb_boPolyEnc : MergeFieldBound PolynomialEncoder.mergeField boPolyEnc 1 := by intro s tag wt rest depth s' rest' h; unfold PolynomialEncoder.mergeField at h; exact branch_ite h (fun h => br_u32 h (fun _ => rfl)) (fun h => branch_ite h (fun h => br_repBytes h (fun v => by simp [boPolyEnc]; omega)) (fun h => branch_ite h (fun h => br_repBytes h (fun v => by simp [boPolyEnc]; omega)) br_skip))
private theorem mfb_boPolyDec : MergeFieldBound PolynomialDecoder.mergeField boPolyDec 1 := by intro s tag wt rest depth s' rest' h; unfold PolynomialDecoder.mergeField at h; exact branch_ite h (fun h => br_u32 h (fun _ => rfl)) (fun h => branch_ite h (fun h => br_u32 h (fun _ => rfl)) (fun h => branch_ite h (fun h => br_repBytes h (fun v => by simp [boPolyDec])) (fun h => branch_ite h (fun h => br_bool h (fun _ => rfl)) br_skip)))
private theorem mfb_ucHS1 : MergeFieldBound V1State.Unchunked.HeaderSent.mergeField rawUcHeaderSent 1 := by
  intro s tag wt rest depth s' rest' h; unfold V1State.Unchunked.HeaderSent.mergeField at h; exact branch_ite h (fun h => br_u64 h (fun _ => rfl)) (fun h => branch_ite h (fun h => br_optMsg h mfb_auth1 rfl (by omega) (fun v => by simp [rawUcHeaderSent]; omega)) (fun h => branch_ite h (fun h => br_bytes h (fun v => by simp [rawUcHeaderSent]; omega)) (fun h => branch_ite h (fun h => br_bytes h (fun v => by simp [rawUcHeaderSent])) br_skip)))
private theorem mfb_ucES1 : MergeFieldBound V1State.Unchunked.EkSent.mergeField rawUcEkSent 1 := by intro s tag wt rest depth s' rest' h; unfold V1State.Unchunked.EkSent.mergeField at h; exact branch_ite h (fun h => br_u64 h (fun _ => rfl)) (fun h => branch_ite h (fun h => br_optMsg h mfb_auth1 rfl (by omega) (fun v => by simp [rawUcEkSent]; omega)) (fun h => branch_ite h (fun h => br_bytes h (fun v => by simp [rawUcEkSent])) br_skip))
private theorem mfb_ucESCR1 : MergeFieldBound V1State.Unchunked.EkSentCt1Received.mergeField rawUcEkSentCt1Received 1 := by
  intro s tag wt rest depth s' rest' h; unfold V1State.Unchunked.EkSentCt1Received.mergeField at h; exact branch_ite h (fun h => br_u64 h (fun _ => rfl)) (fun h => branch_ite h (fun h => br_optMsg h mfb_auth1 rfl (by omega) (fun v => by simp [rawUcEkSentCt1Received]; omega)) (fun h => branch_ite h (fun h => br_bytes h (fun v => by simp [rawUcEkSentCt1Received]; omega)) (fun h => branch_ite h (fun h => br_bytes h (fun v => by simp [rawUcEkSentCt1Received])) br_skip)))
private theorem mfb_ucNHR1 : MergeFieldBound V1State.Unchunked.NoHeaderReceived.mergeField rawUcNoHeaderReceived 1 := by intro s tag wt rest depth s' rest' h; unfold V1State.Unchunked.NoHeaderReceived.mergeField at h; exact branch_ite h (fun h => br_u64 h (fun _ => rfl)) (fun h => branch_ite h (fun h => br_optMsg h mfb_auth1 rfl (by omega) (fun v => by simp [rawUcNoHeaderReceived])) br_skip)
private theorem mfb_ucHR1 : MergeFieldBound V1State.Unchunked.HeaderReceived.mergeField rawUcHeaderReceived 1 := by intro s tag wt rest depth s' rest' h; unfold V1State.Unchunked.HeaderReceived.mergeField at h; exact branch_ite h (fun h => br_u64 h (fun _ => rfl)) (fun h => branch_ite h (fun h => br_optMsg h mfb_auth1 rfl (by omega) (fun v => by simp [rawUcHeaderReceived]; omega)) (fun h => branch_ite h (fun h => br_bytes h (fun v => by simp [rawUcHeaderReceived])) br_skip))
private theorem mfb_ucC2S1 : MergeFieldBound V1State.Unchunked.Ct2Sent.mergeField rawUcCt2Sent 1 := by intro s tag wt rest depth s' rest' h; unfold V1State.Unchunked.Ct2Sent.mergeField at h; exact branch_ite h (fun h => br_u64 h (fun _ => rfl)) (fun h => branch_ite h (fun h => br_optMsg h mfb_auth1 rfl (by omega) (fun v => by simp [rawUcCt2Sent])) br_skip)
private def boChKS (v : V1State.Chunked.KeysSampled) : Nat := boInner (.keysSampled v)
private def boChHS (v : V1State.Chunked.HeaderSent) : Nat := boInner (.headerSent v)
private def boChCR (v : V1State.Chunked.Ct1Received) : Nat := boInner (.ct1Received v)
private def boChESCR (v : V1State.Chunked.EkSentCt1Received) : Nat := boInner (.ekSentCt1Received v)
private def boChNHR (v : V1State.Chunked.NoHeaderReceived) : Nat := boInner (.noHeaderReceived v)
private def boChHR (v : V1State.Chunked.HeaderReceived) : Nat := boInner (.headerReceived v)
private def boChCS (v : V1State.Chunked.Ct1Sampled) : Nat := boInner (.ct1Sampled v)
private def boChERCS (v : V1State.Chunked.EkReceivedCt1Sampled) : Nat := boInner (.ekReceivedCt1Sampled v)
private def boChCA (v : V1State.Chunked.Ct1Acknowledged) : Nat := boInner (.ct1Acknowledged v)
private def boChC2S (v : V1State.Chunked.Ct2Sampled) : Nat := boInner (.ct2Sampled v)
private theorem mfb_boInner : MergeFieldBound V1State.InnerState.merge (optRaw boInner) 1 := by
  have hKU : MergeFieldBound V1State.Chunked.KeysUnsampled.mergeField rawChKeysUnsampled 1 := by intro s tag wt rest depth s' rest' h; unfold V1State.Chunked.KeysUnsampled.mergeField at h; exact branch_ite h (fun h => br_optMsg h mergeFieldBound_ucKeysUnsampled rfl (by omega) (fun _ => by simp [rawChKeysUnsampled])) br_skip
  have hKS : MergeFieldBound V1State.Chunked.KeysSampled.mergeField boChKS 1 := by intro s tag wt rest depth s' rest' h; unfold V1State.Chunked.KeysSampled.mergeField at h; exact branch_ite h (fun h => br_optMsg h mfb_ucHS1 rfl (by omega) (fun _ => by simp [boChKS, boInner]; omega)) (fun h => branch_ite h (fun h => br_optMsg h mfb_boPolyEnc rfl (by omega) (fun _ => by simp [boChKS, boInner]; omega)) br_skip)
  have hHS : MergeFieldBound V1State.Chunked.HeaderSent.mergeField boChHS 1 := by
    intro s tag wt rest depth s' rest' h; unfold V1State.Chunked.HeaderSent.mergeField at h; exact branch_ite h (fun h => br_optMsg h mfb_ucES1 rfl (by omega) (fun _ => by simp [boChHS, boInner]; omega)) (fun h => branch_ite h (fun h => br_optMsg h mfb_boPolyEnc rfl (by omega) (fun _ => by simp [boChHS, boInner]; omega)) (fun h => branch_ite h (fun h => br_optMsg h mfb_boPolyDec rfl (by omega) (fun _ => by simp [boChHS, boInner]; omega)) br_skip))
  have hCR : MergeFieldBound V1State.Chunked.Ct1Received.mergeField boChCR 1 := by intro s tag wt rest depth s' rest' h; unfold V1State.Chunked.Ct1Received.mergeField at h; exact branch_ite h (fun h => br_optMsg h mfb_ucESCR1 rfl (by omega) (fun _ => by simp [boChCR, boInner]; omega)) (fun h => branch_ite h (fun h => br_optMsg h mfb_boPolyEnc rfl (by omega) (fun _ => by simp [boChCR, boInner]; omega)) br_skip)
  have hESCR : MergeFieldBound V1State.Chunked.EkSentCt1Received.mergeField boChESCR 1 := by intro s tag wt rest depth s' rest' h; unfold V1State.Chunked.EkSentCt1Received.mergeField at h; exact branch_ite h (fun h => br_optMsg h mfb_ucESCR1 rfl (by omega) (fun _ => by simp [boChESCR, boInner]; omega)) (fun h => branch_ite h (fun h => br_optMsg h mfb_boPolyDec rfl (by omega) (fun _ => by simp [boChESCR, boInner]; omega)) br_skip)
  have hNHR : MergeFieldBound V1State.Chunked.NoHeaderReceived.mergeField boChNHR 1 := by intro s tag wt rest depth s' rest' h; unfold V1State.Chunked.NoHeaderReceived.mergeField at h; exact branch_ite h (fun h => br_optMsg h mfb_ucNHR1 rfl (by omega) (fun _ => by simp [boChNHR, boInner]; omega)) (fun h => branch_ite h (fun h => br_optMsg h mfb_boPolyDec rfl (by omega) (fun _ => by simp [boChNHR, boInner]; omega)) br_skip)
  have hHR : MergeFieldBound V1State.Chunked.HeaderReceived.mergeField boChHR 1 := by intro s tag wt rest depth s' rest' h; unfold V1State.Chunked.HeaderReceived.mergeField at h; exact branch_ite h (fun h => br_optMsg h mfb_ucHR1 rfl (by omega) (fun _ => by simp [boChHR, boInner]; omega)) (fun h => branch_ite h (fun h => br_optMsg h mfb_boPolyDec rfl (by omega) (fun _ => by simp [boChHR, boInner]; omega)) br_skip)
  have hCS : MergeFieldBound V1State.Chunked.Ct1Sampled.mergeField boChCS 1 := by
    intro s tag wt rest depth s' rest' h; unfold V1State.Chunked.Ct1Sampled.mergeField at h; exact branch_ite h (fun h => br_optMsg h mergeFieldBound_ucCt1Sent rfl (by omega) (fun _ => by simp [boChCS, boInner]; omega)) (fun h => branch_ite h (fun h => br_optMsg h mfb_boPolyEnc rfl (by omega) (fun _ => by simp [boChCS, boInner]; omega)) (fun h => branch_ite h (fun h => br_optMsg h mfb_boPolyDec rfl (by omega) (fun _ => by simp [boChCS, boInner]; omega)) br_skip))
  have hERCS : MergeFieldBound V1State.Chunked.EkReceivedCt1Sampled.mergeField boChERCS 1 := by intro s tag wt rest depth s' rest' h; unfold V1State.Chunked.EkReceivedCt1Sampled.mergeField at h; exact branch_ite h (fun h => br_optMsg h mergeFieldBound_ucCt1SentEkReceived rfl (by omega) (fun _ => by simp [boChERCS, boInner]; omega)) (fun h => branch_ite h (fun h => br_optMsg h mfb_boPolyEnc rfl (by omega) (fun _ => by simp [boChERCS, boInner]; omega)) br_skip)
  have hCA : MergeFieldBound V1State.Chunked.Ct1Acknowledged.mergeField boChCA 1 := by intro s tag wt rest depth s' rest' h; unfold V1State.Chunked.Ct1Acknowledged.mergeField at h; exact branch_ite h (fun h => br_optMsg h mergeFieldBound_ucCt1Sent rfl (by omega) (fun _ => by simp [boChCA, boInner]; omega)) (fun h => branch_ite h (fun h => br_optMsg h mfb_boPolyDec rfl (by omega) (fun _ => by simp [boChCA, boInner]; omega)) br_skip)
  have hC2S : MergeFieldBound V1State.Chunked.Ct2Sampled.mergeField boChC2S 1 := by intro s tag wt rest depth s' rest' h; unfold V1State.Chunked.Ct2Sampled.mergeField at h; exact branch_ite h (fun h => br_optMsg h mfb_ucC2S1 rfl (by omega) (fun _ => by simp [boChC2S, boInner]; omega)) (fun h => branch_ite h (fun h => br_optMsg h mfb_boPolyEnc rfl (by omega) (fun _ => by simp [boChC2S, boInner]; omega)) br_skip)
  intro s tag wt rest depth s' rest' h; unfold V1State.InnerState.merge at h
  exact branch_ite h (fun h => br_oneofMsg h hKU (by cases s with | none => rfl | some is => cases is <;> first | exact Nat.le_refl _ | exact Nat.zero_le _) (fun _ => rfl)) (fun h => branch_ite h (fun h => br_oneofMsg h hKS (by cases s with | none => rfl | some is => cases is <;> first | exact Nat.le_refl _ | exact Nat.zero_le _) (fun _ => rfl))
    (fun h => branch_ite h (fun h => br_oneofMsg h hHS (by cases s with | none => rfl | some is => cases is <;> first | exact Nat.le_refl _ | exact Nat.zero_le _) (fun _ => rfl)) (fun h => branch_ite h (fun h => br_oneofMsg h hCR (by cases s with | none => rfl | some is => cases is <;> first | exact Nat.le_refl _ | exact Nat.zero_le _) (fun _ => rfl))
    (fun h => branch_ite h (fun h => br_oneofMsg h hESCR (by cases s with | none => rfl | some is => cases is <;> first | exact Nat.le_refl _ | exact Nat.zero_le _) (fun _ => rfl)) (fun h => branch_ite h (fun h => br_oneofMsg h hNHR (by cases s with | none => rfl | some is => cases is <;> first | exact Nat.le_refl _ | exact Nat.zero_le _) (fun _ => rfl))
    (fun h => branch_ite h (fun h => br_oneofMsg h hHR (by cases s with | none => rfl | some is => cases is <;> first | exact Nat.le_refl _ | exact Nat.zero_le _) (fun _ => rfl)) (fun h => branch_ite h (fun h => br_oneofMsg h hCS (by cases s with | none => rfl | some is => cases is <;> first | exact Nat.le_refl _ | exact Nat.zero_le _) (fun _ => rfl))
    (fun h => branch_ite h (fun h => br_oneofMsg h hERCS (by cases s with | none => rfl | some is => cases is <;> first | exact Nat.le_refl _ | exact Nat.zero_le _) (fun _ => rfl)) (fun h => branch_ite h (fun h => br_oneofMsg h hCA (by cases s with | none => rfl | some is => cases is <;> first | exact Nat.le_refl _ | exact Nat.zero_le _) (fun _ => rfl))
    (fun h => branch_ite h (fun h => br_oneofMsg h hC2S (by cases s with | none => rfl | some is => cases is <;> first | exact Nat.le_refl _ | exact Nat.zero_le _) (fun _ => rfl)) br_skip))))))))))
private theorem mfb_boPqState : MergeFieldBound PqRatchetState.mergeField boPqState 1 := by
  have hmV1 : MergeFieldBound V1State.mergeField boV1 1 := by
    intro s tag wt rest depth s' rest' h; unfold V1State.mergeField at h
    refine branch_ite h (fun h => ?_) br_skip
    obtain ⟨is', he, rfl⟩ := bind_pair_ok (s := s) h (fun _ _ => rfl); exact mfb_boInner s.innerState tag wt rest depth is' rest' he
  have hmPqI : MergeFieldBound PqRatchetState.Inner.merge (optRaw boPqInner) 1 := by intro s tag wt rest depth s' rest' h; unfold PqRatchetState.Inner.merge at h; exact branch_ite h (fun h => br_oneofMsg h hmV1 (by cases s with | none => rfl | some is => cases is; exact Nat.le_refl _) (fun _ => rfl)) br_skip
  intro s tag wt rest depth s' rest' h; unfold PqRatchetState.mergeField at h
  refine branch_ite h (fun h => br_optMsg h mergeFieldBound_vn rfl (by omega) (fun v => by simp [boPqState]; omega)) (fun h => branch_ite h (fun h => br_optMsg h mfb_chainWireCore rfl (by omega) (fun v => by simp [boPqState]; omega)) (fun h => branch_ite h (fun h => ?_) br_skip))
  obtain ⟨v, he, rfl⟩ := bind_pair_ok (s := s) h (fun _ _ => rfl); obtain ⟨hle, hv⟩ := hmPqI s.inner tag wt rest depth v rest' he; exact ⟨hle, by simp only [boPqState]; omega⟩
private theorem spqrDecodeState_boPqState_le {bs : Bytes} {st : PqRatchetState} (h : spqrDecodeState bs = .ok st) : boPqState st ≤ bs.length := by
  unfold spqrDecodeState CryptoVerification.LibsignalSpqrV1.Proto.spqrDecodeState at h; split at h
  · injection h with h; subst h; simp [boPqState, optRaw]
  · rcases hdec : PqRatchetState.decode bs with _ | st' <;> simp [hdec] at h
    subst h; have hraw := mergeFieldsLoop_raw_le mfb_boPqState bs.length default bs RECURSION_LIMIT st' hdec; have hdef : boPqState default = 0 := rfl; omega
private theorem encFromPb_raw_le_bo {pb? : Option PolynomialEncoder} {enc : PolyEncoder} (h : encoderFromPbStateDecode spqrPolyApi pb? = .ok enc) : optRaw rawPolyEnc pb? = optRaw boPolyEnc pb? + 352 := by
  unfold encoderFromPbStateDecode spqrPolyApi at h; cases pb? with
  | none => contradiction
  | some pb =>
    dsimp only at h; rcases except_bind_eq_ok h with ⟨res, h1, _⟩
    have h1' : PolyEncoder.fromPb (pbToProtoPolyEncoder pb) = .ok res := by cases hr : PolyEncoder.fromPb (pbToProtoPolyEncoder pb) <;> simp [hr, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic, Except.mapError] at h1; exact h1 ▸ rfl
    cases res <;> [contradiction; skip]; have hlen := PolyEncoder.fromPb_pts_polys_len h1'
    simp only [optRaw, rawPolyEnc, boPolyEnc, sum_map_length_add_const]; omega
private theorem decFromPb_raw_le_bo {pb? : Option PolynomialDecoder} {dec : PolyDecoder} (h : decoderFromPbStateDecode spqrPolyApi pb? = .ok dec) : optRaw rawPolyDec pb? = optRaw boPolyDec pb? + 352 := by
  unfold decoderFromPbStateDecode spqrPolyApi at h; cases pb? with
  | none => contradiction
  | some pb =>
    dsimp only at h; rcases except_bind_eq_ok h with ⟨res, h1, _⟩
    have h1' : PolyDecoder.fromPb (pbToProtoPolyDecoder pb) = .ok res := by cases hr : PolyDecoder.fromPb (pbToProtoPolyDecoder pb) <;> simp [hr, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic, Except.mapError] at h1; exact h1 ▸ rfl
    cases res <;> [contradiction; skip]; have hlen := PolyDecoder.fromPb_pts_len h1'
    simp only [optRaw, rawPolyDec, boPolyDec, sum_map_length_add_const]; omega
private theorem from_pb_rawV1_le_boV1 {F : ShaCompress} {pb : V1State} {st : States spqrPolyApi (spqrAuthApi F)} (h : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok st) : rawV1State pb ≤ boV1 pb + 704 := by
  unfold States.from_pb at h; cases hin : pb.innerState with
  | none => rw [hin] at h; contradiction
  | some is =>
    rw [hin] at h; unfold rawV1State boV1; rw [hin]; dsimp only [optRaw] at h ⊢
    cases is with
    | keysUnsampled _ => exact Nat.le_add_right _ _
    | keysSampled s =>
      dsimp only [Functor.map, Except.map] at h; split at h <;> try contradiction
      rename_i v hv; unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.from_pb at hv; cases huc : s.uc <;> rw [huc] at hv <;> [contradiction; dsimp only [Bind.bind, Except.bind] at hv]
      rcases except_bind_eq_ok hv with ⟨_, _, hv2⟩; rcases except_bind_eq_ok hv2 with ⟨_, he, _⟩
      have h1 := encFromPb_raw_le_bo he; dsimp only [rawInnerState, boInner, rawChKeysSampled]; omega
    | headerSent s =>
      dsimp only [Functor.map, Except.map] at h; split at h <;> try contradiction
      rename_i v hv; unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.from_pb at hv
      cases hrec : s.receivingCt1 with
      | none => rw [hrec] at hv; dsimp only [Bind.bind, Except.bind] at hv; cases huc : s.uc <;> rw [huc] at hv <;> [contradiction; (dsimp only [Bind.bind, Except.bind] at hv; rcases except_bind_eq_ok hv with ⟨_, _, hv2⟩; rcases except_bind_eq_ok hv2 with ⟨_, _, hv3⟩; contradiction)]
      | some d0 =>
        rw [hrec] at hv; dsimp only [] at hv; split at hv <;> [contradiction; skip]; cases huc : s.uc <;> rw [huc] at hv <;> [contradiction; dsimp only [Bind.bind, Except.bind] at hv]
        rcases except_bind_eq_ok hv with ⟨_, _, hv2⟩; rcases except_bind_eq_ok hv2 with ⟨_, he, hv3⟩; rcases except_bind_eq_ok hv3 with ⟨_, hd, _⟩
        have h1 := encFromPb_raw_le_bo he; have h2 := decFromPb_raw_le_bo (hrec.symm ▸ hd); dsimp only [rawInnerState, boInner, rawChHeaderSent]; omega
    | ct1Received s =>
      dsimp only [Functor.map, Except.map] at h; split at h <;> try contradiction
      rename_i v hv; unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.from_pb at hv; cases huc : s.uc <;> rw [huc] at hv <;> [contradiction; dsimp only [Bind.bind, Except.bind] at hv]
      rcases except_bind_eq_ok hv with ⟨_, _, hv2⟩; rcases except_bind_eq_ok hv2 with ⟨_, he, _⟩
      have h1 := encFromPb_raw_le_bo he; dsimp only [rawInnerState, boInner, rawChCt1Received]; omega
    | ekSentCt1Received s =>
      dsimp only [Functor.map, Except.map] at h; split at h <;> try contradiction
      rename_i v hv; unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.from_pb at hv; cases hrec : s.receivingCt2 with
      | none => rw [hrec] at hv; dsimp only [] at hv; cases huc : s.uc <;> rw [huc] at hv <;> [contradiction; (dsimp only [Bind.bind, Except.bind] at hv; rcases except_bind_eq_ok hv with ⟨_, _, hv2⟩; contradiction)]
      | some _ =>
        rw [hrec] at hv; dsimp only [] at hv; split at hv <;> [contradiction; skip]; cases huc : s.uc <;> rw [huc] at hv <;> [contradiction; dsimp only [Bind.bind, Except.bind] at hv]
        rcases except_bind_eq_ok hv with ⟨_, _, hv2⟩; rcases except_bind_eq_ok hv2 with ⟨_, hd, _⟩; have h2 := decFromPb_raw_le_bo (hrec.symm ▸ hd); dsimp only [rawInnerState, boInner, rawChEkSentCt1Received]; omega
    | noHeaderReceived s =>
      dsimp only [Functor.map, Except.map] at h; split at h <;> try contradiction
      rename_i v hv; unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.from_pb at hv; cases hrec : s.receivingHdr with
      | none => rw [hrec] at hv; dsimp only [] at hv; cases huc : s.uc <;> rw [huc] at hv <;> [contradiction; (dsimp only [Bind.bind, Except.bind] at hv; rcases except_bind_eq_ok hv with ⟨_, _, hv2⟩; contradiction)]
      | some _ =>
        rw [hrec] at hv; dsimp only [] at hv; split at hv <;> [contradiction; skip]; cases huc : s.uc <;> rw [huc] at hv <;> [contradiction; dsimp only [Bind.bind, Except.bind] at hv]
        rcases except_bind_eq_ok hv with ⟨_, _, hv2⟩; rcases except_bind_eq_ok hv2 with ⟨_, hd, _⟩; have h2 := decFromPb_raw_le_bo (hrec.symm ▸ hd); dsimp only [rawInnerState, boInner, rawChNoHeaderReceived]; omega
    | headerReceived s =>
      dsimp only [Functor.map, Except.map] at h; split at h <;> try contradiction
      rename_i v hv; unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.from_pb at hv; cases hrec : s.receivingEk with
      | none => rw [hrec] at hv; dsimp only [] at hv; cases huc : s.uc <;> rw [huc] at hv <;> [contradiction; (dsimp only [Bind.bind, Except.bind] at hv; rcases except_bind_eq_ok hv with ⟨_, _, hv2⟩; contradiction)]
      | some _ =>
        rw [hrec] at hv; dsimp only [] at hv; split at hv <;> [contradiction; skip]; cases huc : s.uc <;> rw [huc] at hv <;> [contradiction; dsimp only [Bind.bind, Except.bind] at hv]
        rcases except_bind_eq_ok hv with ⟨_, _, hv2⟩; rcases except_bind_eq_ok hv2 with ⟨_, hd, _⟩; have h2 := decFromPb_raw_le_bo (hrec.symm ▸ hd); dsimp only [rawInnerState, boInner, rawChHeaderReceived]; omega
    | ct1Sampled s =>
      dsimp only [Functor.map, Except.map] at h; split at h <;> try contradiction
      rename_i v hv; unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.from_pb at hv; cases hrec : s.receivingEk with
      | none => rw [hrec] at hv; dsimp only [] at hv; cases huc : s.uc <;> rw [huc] at hv <;> [contradiction; (dsimp only [Bind.bind, Except.bind] at hv; rcases except_bind_eq_ok hv with ⟨_, _, hv2⟩; rcases except_bind_eq_ok hv2 with ⟨_, _, hv3⟩; contradiction)]
      | some _ =>
        rw [hrec] at hv; dsimp only [] at hv; split at hv <;> [contradiction; skip]; cases huc : s.uc <;> rw [huc] at hv <;> [contradiction; dsimp only [Bind.bind, Except.bind] at hv]
        rcases except_bind_eq_ok hv with ⟨_, _, hv2⟩; rcases except_bind_eq_ok hv2 with ⟨_, he, hv3⟩; rcases except_bind_eq_ok hv3 with ⟨_, hd, _⟩
        have h1 := encFromPb_raw_le_bo he; have h2 := decFromPb_raw_le_bo (hrec.symm ▸ hd); dsimp only [rawInnerState, boInner, rawChCt1Sampled]; omega
    | ekReceivedCt1Sampled s =>
      dsimp only [Functor.map, Except.map] at h; split at h <;> try contradiction
      rename_i v hv; unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.from_pb at hv; cases huc : s.uc <;> rw [huc] at hv <;> [contradiction; dsimp only [Bind.bind, Except.bind] at hv]
      rcases except_bind_eq_ok hv with ⟨_, _, hv2⟩; rcases except_bind_eq_ok hv2 with ⟨_, he, _⟩
      have h1 := encFromPb_raw_le_bo he; dsimp only [rawInnerState, boInner, rawChEkReceivedCt1Sampled]; omega
    | ct1Acknowledged s =>
      dsimp only [Functor.map, Except.map] at h; split at h <;> try contradiction
      rename_i v hv; unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.from_pb at hv; cases hrec : s.receivingEk with
      | none => rw [hrec] at hv; dsimp only [] at hv; cases huc : s.uc <;> rw [huc] at hv <;> [contradiction; (dsimp only [Bind.bind, Except.bind] at hv; rcases except_bind_eq_ok hv with ⟨_, _, hv2⟩; contradiction)]
      | some _ =>
        rw [hrec] at hv; dsimp only [] at hv; split at hv <;> [contradiction; skip]; cases huc : s.uc <;> rw [huc] at hv <;> [contradiction; dsimp only [Bind.bind, Except.bind] at hv]
        rcases except_bind_eq_ok hv with ⟨_, _, hv2⟩; rcases except_bind_eq_ok hv2 with ⟨_, hd, _⟩; have h2 := decFromPb_raw_le_bo (hrec.symm ▸ hd); dsimp only [rawInnerState, boInner, rawChCt1Acknowledged]; omega
    | ct2Sampled s =>
      dsimp only [Functor.map, Except.map] at h; split at h <;> try contradiction
      rename_i v hv; unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.from_pb at hv; cases huc : s.uc <;> rw [huc] at hv <;> [contradiction; dsimp only [Bind.bind, Except.bind] at hv]
      rcases except_bind_eq_ok hv with ⟨_, _, hv2⟩; rcases except_bind_eq_ok hv2 with ⟨_, he, _⟩
      have h1 := encFromPb_raw_le_bo he; dsimp only [rawInnerState, boInner, rawChCt2Sampled]; omega
private theorem six_mul_links_le_intoPb (c : Chain) : 6 * c.links.length ≤ chainWireCore c.intoPb := by
  simp only [Chain.intoPb, chainWireCore]
  suffices ∀ ls : List ChainEpoch, 6 * ls.length ≤ ((ls.map fun l => ({ send := some l.send.intoPb, recv := some l.recv.intoPb } : ChainEpochPB)).map linkWireLen).sum by
    have := this c.links; omega
  intro ls; induction ls with
  | nil => simp
  | cons l ls ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have h1 : 6 ≤ linkWireLen { send := some l.send.intoPb, recv := some l.recv.intoPb } := by
      dsimp only [linkWireLen, ChainEpochPB.encodeRaw, encodeOptMessage, encodeMessage, encodeVarint]; have hk3 : (encodeKey 3#32 .lengthDelimited).length = 1 := rfl; have hk1 : (encodeKey 1#32 .lengthDelimited).length = 1 := rfl; have hk2 : (encodeKey 2#32 .lengthDelimited).length = 1 := rfl; simp only [List.length_append, hk3, hk1, hk2]
      have hv0 := encodeVarintAux_pos 10 (BitVec.ofNat 64 ((1 + (encodeVarintAux 10 (BitVec.ofNat 64 (EpochDirectionPB.encodeRaw l.send.intoPb).length)).length + (EpochDirectionPB.encodeRaw l.send.intoPb).length) + (1 + (encodeVarintAux 10 (BitVec.ofNat 64 (EpochDirectionPB.encodeRaw l.recv.intoPb).length)).length + (EpochDirectionPB.encodeRaw l.recv.intoPb).length)))
      have hv1 := encodeVarintAux_pos 10 (BitVec.ofNat 64 (EpochDirectionPB.encodeRaw l.send.intoPb).length); have hv2 := encodeVarintAux_pos 10 (BitVec.ofNat 64 (EpochDirectionPB.encodeRaw l.recv.intoPb).length); omega
    omega
/-- Any decoded `Chain` in a `≤ 300000`-byte state has `≤ 300000` links and satisfies `112 * (ch0.links.length + 1) ≤ MAX_MALLOC_REQ`. -/
theorem spqrDecodeState_chain_max_malloc {stateBs : Bytes} {stPb : PqRatchetState} (hlen : stateBs.length ≤ 300000) (hdec : spqrDecodeState stateBs = .ok stPb) (cPb : ChainPB) (ch0 : Chain) (hch : stPb.chain = some cPb) (hfpb : Chain.fromPb cPb = .ok ch0) : ch0.links.length ≤ 300000 ∧ 112 * (ch0.links.length + 1) ≤ MAX_MALLOC_REQ := by
  have hbo := spqrDecodeState_boPqState_le hdec
  have hcw : chainWireCore cPb ≤ stateBs.length := by simp only [boPqState, hch, optRaw] at hbo; omega
  have hweq := (Chain.fromPb_wire_eq hfpb).1; have h6 := six_mul_links_le_intoPb ch0; unfold MAX_MALLOC_REQ; omega
/-- If `stateBs.length ≤ 300000` and `(send (spqrDeps F K) (spqrHkdfWith F) stateBs padded).1 = .ok out`, then `out.state.length ≤ 1360000`. -/
theorem spqrSend_fst_ok_state_le_1360000 {F : ShaCompress} {K : MlKem} {stateBs padded : Bytes} {out : Send} (hlen : stateBs.length ≤ 300000) (hok : (send (spqrDeps F K) (spqrHkdfWith F) stateBs padded).1 = .ok out) : out.state.length ≤ 1360000 := by
  unfold send at hok; rw [decodeState_spqrDeps_eq] at hok; rcases hdec : spqrDecodeState stateBs with _ | stPb <;> [simp [hdec, Functor.map, Except.map] at hok; skip]
  simp only [hdec, Functor.map, Except.map] at hok; have hbo := spqrDecodeState_boPqState_le hdec
  cases hin : stPb.inner with
  | none =>
    have hin' : (pqRatchetStateToPb stPb).inner = none := by simp [pqRatchetStateToPb, hin]
    simp only [hin', Except.ok.injEq] at hok; subst hok; exact Nat.zero_le _
  | some inner =>
    cases inner with
    | v1 v1Pb =>
      have hin' : (pqRatchetStateToPb stPb).inner = some v1Pb := by simp [pqRatchetStateToPb, hin]
      simp only [hin'] at hok; unfold spqrDeps liftStatesResult at hok; dsimp only at hok
      rcases hfpb : States.from_pb spqrPolyApi (spqrAuthApi F) v1Pb with e | st0
      · rw [hfpb] at hok; cases e <;> contradiction
      · simp only [hfpb] at hok
        rcases hst_send : st0.send K padded with se | ⟨sOut, _⟩
        · rw [hst_send] at hok; cases se <;> contradiction
        · simp only [hst_send] at hok; have hv1_bo := from_pb_rawV1_le_boV1 hfpb; obtain ⟨hst0_raw, hst0_pts⟩ := States.from_pb_raw_le hfpb; have hst1_raw := (States.send_raw_le hst0_pts hst_send).1; obtain ⟨chainPb, hch_le, hout_eq⟩ := (sendAfterStates_ok_cases (stPb := stPb) hok).2; rw [hout_eq, encodeState_length_eq]
          have hvn_raw : ∀ m, (VersionNegotiationPB.encodeRaw m).length ≤ rawVN m + 132 := fun m => by
            unfold VersionNegotiationPB.encodeRaw rawVN; simp only [List.length_append]; have h1 := encodeBytesField_length_le 1#32 m.authKey; have h2 := encodeInt32Field_length_le 2#32 m.direction; have h3 := encodeInt32Field_length_le 3#32 m.minVersion; have h4 := encodeOptChainParams_length_le 4#32 m.chainParams; omega
          have hvn_up := encodeOptMessage_length_le VersionNegotiationPB.encodeRaw rawVN 132 hvn_raw 1#32 stPb.versionNegotiation; have hch_up := encodeOpt_chain_le_chainWireCore chainPb; have hin_up := pqInner_encode_length_le (.v1 sOut.state.into_pb); unfold boPqState at hbo; rw [show optRaw boPqInner stPb.inner = boV1 v1Pb by simp [hin, optRaw, boPqInner]] at hbo; simp only [pbToPqRatchetState, Option.map, rawPqInner] at hin_up ⊢; omega
/-- Worst-case physical-page cost for `Chain::into_pb` on `≤ 300000`-byte states (`≤ 5700000` B). -/
@[expose] def spqrChainIntoPbMaxPhys : Nat := 5718016
private theorem optAllocPhys_le_max {n : Nat} (hn : n ≤ 5700000) : optAllocPhysCost n ≤ spqrChainIntoPbMaxPhys := by
  unfold spqrChainIntoPbMaxPhys optAllocPhysCost; split <;> [exact Nat.zero_le _; skip]
  unfold mallocPhysCost; split
  · simp only [Nat.min_def]; split <;> omega
  · unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
private theorem optAllocSlots_le_max (n : Nat) : optAllocSlotsCost n ≤ 32 := by unfold optAllocSlotsCost; split <;> [exact Nat.zero_le _; (unfold mallocSlotsCost; split <;> omega)]
/-- Uniform upper bound on `sendChainPhysNeed` across all `≤ 300000`-byte states. -/
theorem sendChainPhysNeed_le_uniform {F : ShaCompress} (B : CliSpqrSendBudgets) {encodePhysNeed addEpochMaxPhys : Nat} {stateBs : Bytes} {stPb : PqRatchetState} (sOut : V1Send spqrPolyApi (spqrAuthApi F)) (hlen : stateBs.length ≤ 300000) (hdec : spqrDecodeState stateBs = .ok stPb) (hadd_max : ∀ n, n ≤ 300000 → B.chainAddEpochPhys n ≤ addEpochMaxPhys) :
    sendChainPhysNeed F B encodePhysNeed stPb sOut ≤ B.chainFromVnPhys + addEpochMaxPhys + B.chainSendKeyPhys + spqrChainIntoPbMaxPhys + B.msgSerializePhys + B.statesIntoPbPhys + encodePhysNeed := by
  have hbo := spqrDecodeState_boPqState_le hdec
  have hhelper : ∀ (ch0 : Chain), ch0.links.length ≤ 300000 → chainWireCore ch0.intoPb ≤ 301000 → sendAfterChain0Cost F B.chainAddEpochPhys B.chainSendKeyPhys optAllocPhysCost (B.msgSerializePhys + B.statesIntoPbPhys + encodePhysNeed) sOut ch0 ≤ addEpochMaxPhys + B.chainSendKeyPhys + spqrChainIntoPbMaxPhys + B.msgSerializePhys + B.statesIntoPbPhys + encodePhysNeed := by
    intro ch0 hlen0 hcw0; unfold sendAfterChain0Cost; dsimp only
    cases sOut.key with
    | none =>
      dsimp only; split <;> [omega; skip]; rename_i ch2 _ hsk
      have hcw2 := (Chain.sendKey_wire_le (spqrHkdfWith F) ch0 _ hsk).1; have h6 := six_mul_links_le_intoPb ch2; have hopt := optAllocPhys_le_max (n := 112 * ch2.links.length) (by omega); omega
    | some es =>
      dsimp only; have ha := hadd_max ch0.links.length hlen0
      rcases hadd : Chain.addEpoch (spqrHkdfWith F) ch0 es with _ | ch1
      · dsimp only [Except.toOption]; omega
      · dsimp only [Except.toOption]; have hw := (Chain.addEpoch_wire_le (spqrHkdfWith F) ch0 es hadd).1
        split <;> [omega; skip]; rename_i ch2 _ hsk
        have hcw2 := (Chain.sendKey_wire_le (spqrHkdfWith F) ch1 _ hsk).1; have h6 := six_mul_links_le_intoPb ch2; have hopt := optAllocPhys_le_max (n := 112 * ch2.links.length) (by omega); omega
  unfold sendChainPhysNeed; dsimp only; cases hch : stPb.chain with
  | some cPb =>
    dsimp only; split <;> [omega; skip]; rename_i ch0 hfpb
    obtain ⟨hl0, _⟩ := spqrDecodeState_chain_max_malloc hlen hdec cPb ch0 hch hfpb; have hweq := (Chain.fromPb_wire_eq hfpb).1
    have hcw : chainWireCore cPb ≤ stateBs.length := by simp only [boPqState, hch, optRaw] at hbo; omega
    have hh := hhelper ch0 hl0 (by omega); omega
  | none =>
    dsimp only; cases stPb.versionNegotiation with
    | none => dsimp only; omega
    | some vn =>
      dsimp only; split <;> [skip; omega]; split <;> [omega; skip]; rename_i ch0 hvn
      have hl1 := chainFromVn_links_len hvn; have hcw := (chainFromVersionNegotiation_wire_le (spqrHkdfWith F) vn hvn).1; have hh := hhelper ch0 (by omega) (by omega); omega
/-- Uniform upper bound on `sendChainSlotsNeed` across all `≤ 300000`-byte states. -/
theorem sendChainSlotsNeed_le_uniform {F : ShaCompress} (B : CliSpqrSendBudgets) {encodeSlotsNeed addEpochMaxSlots : Nat} {stateBs : Bytes} {stPb : PqRatchetState} (sOut : V1Send spqrPolyApi (spqrAuthApi F)) (hlen : stateBs.length ≤ 300000) (hdec : spqrDecodeState stateBs = .ok stPb) (hadd_max : ∀ n, n ≤ 300000 → B.chainAddEpochSlots n ≤ addEpochMaxSlots) :
    sendChainSlotsNeed F B encodeSlotsNeed stPb sOut ≤ B.chainFromVnSlots + addEpochMaxSlots + B.chainSendKeySlots + 32 + B.msgSerializeSlots + B.statesIntoPbSlots + encodeSlotsNeed := by
  have hhelper : ∀ (ch0 : Chain), ch0.links.length ≤ 300000 → sendAfterChain0Cost F B.chainAddEpochSlots B.chainSendKeySlots optAllocSlotsCost (B.msgSerializeSlots + B.statesIntoPbSlots + encodeSlotsNeed) sOut ch0 ≤ addEpochMaxSlots + B.chainSendKeySlots + 32 + B.msgSerializeSlots + B.statesIntoPbSlots + encodeSlotsNeed := by
    intro ch0 hlen0; unfold sendAfterChain0Cost; dsimp only
    cases sOut.key with
    | none => dsimp only; split <;> [omega; (rename_i ch2 _ _; have hopt := optAllocSlots_le_max (112 * ch2.links.length); omega)]
    | some es =>
      dsimp only; have ha := hadd_max ch0.links.length hlen0
      rcases hadd : Chain.addEpoch (spqrHkdfWith F) ch0 es with _ | ch1
      · dsimp only [Except.toOption]; omega
      · dsimp only [Except.toOption]; split <;> [omega; (rename_i ch2 _ _; have hopt := optAllocSlots_le_max (112 * ch2.links.length); omega)]
  unfold sendChainSlotsNeed; dsimp only; cases hch : stPb.chain with
  | some cPb =>
    dsimp only; split <;> [omega; skip]; rename_i ch0 hfpb
    obtain ⟨hl0, _⟩ := spqrDecodeState_chain_max_malloc hlen hdec cPb ch0 hch hfpb; have hh := hhelper ch0 hl0; omega
  | none =>
    dsimp only; cases stPb.versionNegotiation with
    | none => dsimp only; omega
    | some vn =>
      dsimp only; split <;> [skip; omega]; split <;> [omega; skip]; rename_i ch0 hvn
      have hl1 := chainFromVn_links_len hvn; have hh := hhelper ch0 (by omega); omega

/-! ## 3. Pure `SampleNTT` Stuckness & Panic Decompositions -/
/-- Classical extraction of the exact diverging `SampleNTT` arm (`KeysUnsampled` vs `HeaderReceived`). -/
theorem spqrSend_not_terminates_cases {F : ShaCompress} {stateBs tape : Bytes} (hdiv : ¬ SpqrSendSampleNttTerminates F stateBs (coinsTapePad tape)) : ∃ (stPb : PqRatchetState) (v1Pb : V1State), spqrDecodeState stateBs = .ok stPb ∧ stPb.inner = some (.v1 v1Pb) ∧ ((∃ s, States.from_pb spqrPolyApi (spqrAuthApi F) v1Pb = .ok (.keysUnsampled s) ∧
          ¬ Mlkem768FromSeedTerminates ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩) ∨ (∃ s, States.from_pb spqrPolyApi (spqrAuthApi F) v1Pb = .ok (.headerReceived s) ∧ s.uc.hdr.length = 64 ∧ ¬ Mlkem768Encaps1Terminates s.uc.hdr)) := by
  unfold SpqrSendSampleNttTerminates at hdiv; rw [Classical.not_forall] at hdiv; obtain ⟨stPb, hdiv⟩ := hdiv; rw [Classical.not_forall] at hdiv; obtain ⟨v1Pb, hdiv⟩ := hdiv; rw [Classical.not_forall] at hdiv; obtain ⟨st0, hdiv⟩ := hdiv; rw [Classical.not_imp] at hdiv; obtain ⟨hdec, hdiv⟩ := hdiv; rw [Classical.not_imp] at hdiv; obtain ⟨hinner, hdiv⟩ := hdiv; rw [Classical.not_imp] at hdiv; obtain ⟨hfpb, hdiv⟩ := hdiv
  refine ⟨stPb, v1Pb, hdec, hinner, ?_⟩; rw [not_and_or] at hdiv; rcases hdiv with hku | hhr
  · rw [Classical.not_forall] at hku; obtain ⟨s, hku⟩ := hku; rw [Classical.not_imp] at hku; obtain ⟨hst0, hnt⟩ := hku; subst hst0; have heq : (⟨(coinsDraw (coinsTapePad tape) 64).1, coinsDraw_fst_length (coinsTapePad tape) 64⟩ : List.Vector (BitVec 8) 64) = ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩ := Subtype.ext (coinsDraw_coinsTapePad_64 tape); rw [heq] at hnt; exact Or.inl ⟨s, hfpb, hnt⟩
  · rw [Classical.not_forall] at hhr; obtain ⟨s, hhr⟩ := hhr; rw [Classical.not_imp] at hhr; obtain ⟨hst0, hnt⟩ := hhr; subst hst0; exact Or.inr ⟨s, hfpb, headerReceived_hdr_length hfpb, hnt⟩
/-- `States::KeysUnsampled::send` NEVER panics on `< 2 ^ 30`-byte states (`macKey.length < 2 ^ 30`). -/
theorem keysUnsampled_send_ok_of_lt {F : ShaCompress} {K : MlKem} {stateBs tape : Bytes} {stPb : PqRatchetState} {v1Pb : V1State} {s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled (spqrAuthApi F)} (hlen : stateBs.length < 2 ^ 30) (hdec : spqrDecodeState stateBs = .ok stPb) (hinner : stPb.inner = some (.v1 v1Pb))
    (hfpb : States.from_pb spqrPolyApi (spqrAuthApi F) v1Pb = .ok (.keysUnsampled s)) :
    let seed : List.Vector (BitVec 8) 64 := ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩
    ∃ (mac : Bytes) (enc0 enc1 : PolyEncoder) (chunk : Chunk), s.uc.auth.macHdr F s.uc.epoch (K.fromSeed seed).1.toList = .ok mac ∧ mac.length = 32 ∧ PolyEncoder.encodeBytes ((K.fromSeed seed).1.toList ++ mac) = .ok (.ok enc0) ∧ PolyEncoder.nextChunk enc0 = .ok (enc1, chunk) ∧
      let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F) :=
        { uc := { epoch := s.uc.epoch, auth := s.uc.auth,
                  ek := (K.fromSeed seed).2.1.toList, dk := (K.fromSeed seed).2.2.toList },
          sending_hdr := enc1 }
      (States.keysUnsampled s).send K (coinsTapePad tape) = .ok ({ state := .keysSampled s', msg := { epoch := s.uc.epoch, payload := .hdr chunk }, key := none }, (coinsTapePad tape).drop 64) := by
  intro seed; have hbo := spqrDecodeState_boPqState_le hdec
  have hmac_lt : s.uc.auth.macKey.length < 2 ^ 32 := by
    unfold States.from_pb at hfpb; cases hin : v1Pb.innerState with
    | none => rw [hin] at hfpb; contradiction
    | some is =>
      rw [hin] at hfpb; cases is with
      | keysUnsampled ch =>
        dsimp only [Functor.map, Except.map, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.from_pb, Bind.bind, Except.bind] at hfpb; rcases huc : ch.uc with _ | u <;> [simp [huc] at hfpb; skip]
        simp only [huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.from_pb] at hfpb; rcases ha : u.auth with _ | a <;> [simp [ha] at hfpb; skip]
        simp only [ha, Except.ok.injEq, States.keysUnsampled.injEq] at hfpb; subst hfpb; simp only [boPqState, hinner, optRaw, boPqInner, boV1, hin, boInner, rawChKeysUnsampled, huc, rawUcKeysUnsampled, ha, rawAuth] at hbo; change a.macKey.length < 2 ^ 32; omega
      | _ => dsimp only [Functor.map, Except.map] at hfpb; split at hfpb <;> nomatch hfpb
  have hdata_lt : (Authenticator.hdrLabel ++ toBEBytes 8 s.uc.epoch ++ (K.fromSeed seed).1.toList).length < 2 ^ 32 := by
    have hl1 : Authenticator.hdrLabel.length = 33 := rfl
    have hl2 : (toBEBytes 8 s.uc.epoch).length = 8 := by simp [toBEBytes]
    simp only [List.length_append, hl1, hl2, List.Vector.toList_length]; omega
  have hmac_ok := Authenticator.macHdr_of_lt F s.uc.auth s.uc.epoch (K.fromSeed seed).1.toList hmac_lt hdata_lt; set mac := s.uc.auth.macHdrUnchecked F s.uc.epoch (K.fromSeed seed).1.toList; have hmac_len : mac.length = 32 := Authenticator.length_macHdrUnchecked F s.uc.auth s.uc.epoch _
  have hmsg_len : ((K.fromSeed seed).1.toList ++ mac).length = 96 := by simp [List.Vector.toList_length, hmac_len]
  obtain ⟨enc0, henc0, hwf0⟩ := st_encNew ((K.fromSeed seed).1.toList ++ mac) (by omega) (by omega); obtain ⟨enc1, chunk, hnc1, _⟩ := st_encNext 96 enc0 (hmsg_len ▸ hwf0) (by omega)
  refine ⟨mac, enc0, enc1, chunk, hmac_ok, hmac_len, henc0, hnc1, ?_⟩
  dsimp only [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.send_hdr_chunk, CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.send_header, spqrAuthApi, spqrPolyApi, expectEncodeBytes, liftSpqrPanic, liftM, MonadLiftT.monadLift, MonadLift.monadLift, Except.mapError, Bind.bind, Except.bind, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic]; rw [generate_coinsTapePad_eq K tape]; dsimp only; rw [hmac_ok]; dsimp only; rw [henc0]; dsimp only; rw [hnc1]; rfl
/-- `States::HeaderReceived::send` succeeds whenever `K.encaps1 s.uc.hdr rand = some (ct1V, esV, ssV)`. -/
theorem headerReceived_send_ok_of_encaps1_some {F : ShaCompress} {K : MlKem} {tape : Bytes} {s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived spqrPolyApi (spqrAuthApi F)} {ct1V : List.Vector (BitVec 8) 960} {esV : List.Vector (BitVec 8) 2080} {ssV : List.Vector (BitVec 8) 32}
    (hkem : K.encaps1 s.uc.hdr ⟨(coinsDraw tape 32).1, coinsDraw_fst_length tape 32⟩ = some (ct1V, esV, ssV)) :
    let secret := spqrHkdfWith F (List.replicate 32 0#8) ssV.toList
      (sckaKeyInfoPrefix ++ u64ToBeBytes s.uc.epoch) 32
    let auth' := s.uc.auth.update F s.uc.epoch secret
    ∃ (enc0 enc1 : PolyEncoder) (chunk : Chunk), secret.length = 32 ∧ PolyEncoder.encodeBytes ct1V.toList = .ok (.ok enc0) ∧ PolyEncoder.nextChunk enc0 = .ok (enc1, chunk) ∧
      let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F) :=
        { uc := { epoch := s.uc.epoch, auth := auth', hdr := s.uc.hdr, es := esV.toList, ct1 := ct1V.toList },
          sending_ct1 := enc1, receiving_ek := s.receiving_ek }
      (States.headerReceived s).send K (coinsTapePad tape) =
        .ok ({ state := .ct1Sampled s', msg := { epoch := s.uc.epoch, payload := .ct1 chunk },
               key := some { epoch := s.uc.epoch, secret := secret } },
             (coinsTapePad tape).drop 32) := by
  intro secret auth'; have hsec_len : secret.length = 32 := CryptoVerification.LibsignalSpqrV1.length_spqrHkdfWith F _ _ _ 32; have hct_len : ct1V.toList.length = 960 := List.Vector.toList_length _; obtain ⟨enc0, henc0, hwf0⟩ := st_encNew ct1V.toList (by omega) (by omega); obtain ⟨enc1, chunk, hnc1, _⟩ := st_encNext 960 enc0 (hct_len ▸ hwf0) (by omega)
  refine ⟨enc0, enc1, chunk, hsec_len, henc0, hnc1, ?_⟩
  dsimp only [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.send_ct1_chunk, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.send_ct1, spqrAuthApi, spqrPolyApi, expectEncodeBytes, hkdfToVec, liftSpqrPanic, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Except.mapError, Bind.bind, Except.bind, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic]
  rw [encaps1_coinsTapePad_eq K s.uc.hdr tape, hkem]; dsimp only; rw [CryptoVerification.LibsignalSpqrV1.hkdfToSlice_of_le F _ _ _ (by decide)]; dsimp only; rw [henc0]; dsimp only; rw [hnc1]; rfl
private theorem braid_send_ok (F : ShaCompress) (K : MlKem) (hK : Encaps1Total K)
    (st : St F) (tape : Bytes) (hbok : BOk st) (htape : 64 ≤ tape.length) : ∃ v tape', st.send K tape = .ok (v, tape') := by
  have hnc_ok {len : Nat} {e} (hwf : EncWF len e) (hle : len ≤ 2 ^ 20) : ∃ e' c, spqrPolyApi.next_chunk e = .ok (e', c) :=
    let ⟨e', c, hnc, _⟩ := st_encNext len e hwf hle; ⟨e', c, by simp [spqrPolyApi, hnc, Except.mapError]⟩
  have hexp_ok (site : String) {msg : Bytes} (hev : msg.length % 2 = 0) (hle : msg.length ≤ 2 ^ 20) :
      ∃ e, expectEncodeBytes spqrPolyApi site msg = .ok e ∧ EncWF msg.length e :=
    let ⟨e, henc, hwf⟩ := st_encNew msg hev hle
    ⟨e, by simp [expectEncodeBytes, spqrPolyApi, henc, Except.mapError, Bind.bind, Except.bind, liftM, monadLift, MonadLift.monadLift, liftSpqrPanic], hwf⟩
  cases st with
  | ekSentCt1Received _ | noHeaderReceived _ | ct1Acknowledged _ => exact ⟨_, _, rfl⟩
  | keysSampled _ => obtain ⟨_, _, hnc⟩ := hnc_ok hbok.2.2 (by decide); dsimp only [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.send_hdr_chunk]; rw [hnc]; exact ⟨_, _, rfl⟩
  | headerSent _ => obtain ⟨_, _, hnc⟩ := hnc_ok hbok.2.2.1 (by decide); dsimp only [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.send_ek_chunk]; rw [hnc]; exact ⟨_, _, rfl⟩
  | ct1Received _ => obtain ⟨_, _, hnc⟩ := hnc_ok hbok.2.2 (by decide); dsimp only [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.send_ek_chunk]; rw [hnc]; exact ⟨_, _, rfl⟩
  | ct1Sampled _ => obtain ⟨_, _, hnc⟩ := hnc_ok hbok.2.2.1 (by decide); dsimp only [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.send_ct1_chunk]; rw [hnc]; exact ⟨_, _, rfl⟩
  | ekReceivedCt1Sampled _ => obtain ⟨_, _, hnc⟩ := hnc_ok hbok.2.2 (by decide); dsimp only [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.send_ct1_chunk]; rw [hnc]; exact ⟨_, _, rfl⟩
  | ct2Sampled _ => obtain ⟨_, _, hnc⟩ := hnc_ok hbok.2 (by decide); dsimp only [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.send_ct2_chunk]; rw [hnc]; exact ⟨_, _, rfl⟩
  | keysUnsampled s =>
    have htake64 : (tape.take KEY_GENERATION_SEED_SIZE).length = KEY_GENERATION_SEED_SIZE := by simp [KEY_GENERATION_SEED_SIZE]; omega
    let seed : List.Vector (BitVec 8) KEY_GENERATION_SEED_SIZE := ⟨tape.take KEY_GENERATION_SEED_SIZE, htake64⟩; let ktr := K.fromSeed seed
    have hgen : generate K tape = .ok ({ ek := ktr.2.1.toList, dk := ktr.2.2.toList, hdr := ktr.1.toList }, tape.drop KEY_GENERATION_SEED_SIZE) := by simp [generate, bytesToVector?, htake64, seed, ktr]
    have hhdr64 : ktr.1.toList.length = 64 := ktr.1.2
    have hmac : (spqrAuthApi F).mac_hdr s.uc.auth s.uc.epoch ktr.1.toList = .ok (Authenticator.macHdrUnchecked F s.uc.auth s.uc.epoch ktr.1.toList) :=
      Authenticator.macHdr_of_lt F s.uc.auth s.uc.epoch ktr.1.toList (by have := hbok.2; omega) (by rw [List.length_append, List.length_append, show Authenticator.hdrLabel.length = 33 by decide, show (toBEBytes 8 s.uc.epoch).length = 8 by simp [toBEBytes], hhdr64]; decide)
    have hfull_len : (ktr.1.toList ++ Authenticator.macHdrUnchecked F s.uc.auth s.uc.epoch ktr.1.toList).length = 96 := by
      rw [List.length_append, hhdr64, Authenticator.length_macHdrUnchecked F s.uc.auth s.uc.epoch ktr.1.toList]
    obtain ⟨e0, henc, hwf0⟩ := hexp_ok "v1/chunked/send_ek.rs:63" (by rw [hfull_len]) (by rw [hfull_len]; decide); obtain ⟨_, _, hnc⟩ := hnc_ok hwf0 (by rw [hfull_len]; decide)
    dsimp only [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.send_hdr_chunk, CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.send_header]; rw [hgen]
    dsimp only [Bind.bind, Except.bind]; rw [hmac]; dsimp only [Bind.bind, Except.bind, liftM, monadLift, MonadLift.monadLift, liftSpqrPanic]; rw [henc]; dsimp only [Bind.bind, Except.bind]; rw [hnc]; exact ⟨_, _, rfl⟩
  | headerReceived s =>
    have htake32 : (tape.take SHARED_SECRET_SIZE).length = SHARED_SECRET_SIZE := by simp [SHARED_SECRET_SIZE]; omega
    let rand : List.Vector (BitVec 8) SHARED_SECRET_SIZE := ⟨tape.take SHARED_SECRET_SIZE, htake32⟩
    obtain ⟨⟨ct1V, esV, ssV⟩, henc1⟩ := Option.isSome_iff_exists.mp (hK s.uc.hdr rand hbok.2.1)
    have hencaps : encaps1 K s.uc.hdr tape = .ok ((ct1V.toList, esV.toList, ssV.toList), tape.drop SHARED_SECRET_SIZE) := by simp [encaps1, bytesToVector?, htake32, rand, henc1]
    have hhkdf : (spqrAuthApi F).hkdf_to_vec (List.replicate 32 0#8) ssV.toList (sckaKeyInfoPrefix ++ u64ToBeBytes s.uc.epoch) 32 =
        .ok (hkdfToVecUnchecked F (List.replicate 32 0#8) ssV.toList (sckaKeyInfoPrefix ++ u64ToBeBytes s.uc.epoch) 32) :=
      hkdfToVec_of_le F (List.replicate 32 0#8) ssV.toList (sckaKeyInfoPrefix ++ u64ToBeBytes s.uc.epoch) (okmLen := 32) (by decide)
    obtain ⟨e0, henc, hwf0⟩ := hexp_ok "v1/chunked/send_ct.rs:131" (msg := ct1V.toList) (by rw [List.Vector.toList_length]) (by rw [List.Vector.toList_length]; decide)
    obtain ⟨_, _, hnc⟩ := hnc_ok hwf0 (by rw [List.Vector.toList_length]; decide)
    dsimp only [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.send_ct1_chunk, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.send_ct1]
    rw [hencaps]; dsimp only [Bind.bind, Except.bind]; rw [hhkdf]; dsimp only [Bind.bind, Except.bind, liftM, monadLift, MonadLift.monadLift, liftSpqrPanic, spqrAuthApi]; rw [henc]; dsimp only [Bind.bind, Except.bind]; rw [hnc]; exact ⟨_, _, rfl⟩

/-- Under `Encaps1Total K` and `TopStateTight F K stateBs`, `sendPanicsPureB ... = true` occurs exclusively via `Chain.sendKey` counter overflow (`c4`). -/
theorem topStateTight_send_panics_c4 {F : ShaCompress} {K : MlKem} {stateBs tape : Bytes}
    (hK : Encaps1Total K) (htight : TopStateTight F K stateBs)
    (hpan : sendPanicsPureB (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape) = true) :
    ∃ (stPb : PqRatchetState) (v1Pb : V1State) (st0 : States spqrPolyApi (spqrAuthApi F))
      (sOut : V1Send spqrPolyApi (spqrAuthApi F)) (tape' : Bytes) (ch0 ch1 : Chain),
      spqrDecodeState stateBs = .ok stPb ∧ stPb.inner = some (.v1 v1Pb) ∧
      States.from_pb spqrPolyApi (spqrAuthApi F) v1Pb = .ok st0 ∧ st0.send K (coinsTapePad tape) = .ok (sOut, tape') ∧
      Chain0Reached F stPb ch0 ∧ Option.casesOn sOut.key (ch1 = ch0) (fun es => Chain.addEpoch (spqrHkdfWith F) ch0 es = .ok ch1) ∧
      sOut.msg.epoch ≠ 0#64 ∧ Chain.sendKey (spqrHkdfWith F) ch1 (sOut.msg.epoch - 1#64) = .error (.panic .ctrOverflow) := by
  obtain ⟨w, hw⟩ := htight; have hsize : stateBs.length < 2 ^ 64 := by have := topStateTightW_length_le F K hw; omega
  have hdec_top := decodeState_topBytes F K w.st w.vn? w.ch? (hw.htop.hbytes ▸ hsize)
  rw [← hw.htop.hbytes, decodeState_spqrDeps_eq] at hdec_top
  rcases hdec : spqrDecodeState stateBs with _ | stPb <;> [simp [hdec, Functor.map, Except.map] at hdec_top; skip]
  simp only [hdec, Functor.map, Except.map] at hdec_top
  replace hdec_top := Except.ok.inj hdec_top
  have hpq : stPb.inner = some (.v1 w.st.into_pb) ∧ stPb.versionNegotiation = w.vn? ∧ stPb.chain = w.ch?.map Chain.intoPb := by
    unfold pqRatchetStateToPb topPb at hdec_top; cases hin : stPb.inner with
    | none => simp [hin, Option.map] at hdec_top
    | some inner =>
      cases inner with
      | v1 pb =>
        have hinj : some pb = some w.st.into_pb ∧ stPb.versionNegotiation = w.vn? ∧ stPb.chain = w.ch?.map Chain.intoPb := by
          simpa [hin, Option.map] using hdec_top
        exact ⟨congrArg (some ∘ PqRatchetState.Inner.v1) (Option.some.inj hinj.1), hinj.2.1, hinj.2.2⟩
  rcases hpq with ⟨hin, hvn_eq, hch_eq⟩; have hcodec := st_bCodec F w.st hw.hbok.1
  obtain ⟨sOut, tape', hsendB⟩ := braid_send_ok F K hK w.st (coinsTapePad tape) hw.hbok.1 (by unfold coinsTapePad; simp)
  have hep_pos : 1 ≤ w.st.epoch.toNat := by have := hw.htop.hsendLe; omega
  obtain ⟨hm_ep, _, -, -⟩ := send_facts F K w.st sOut.state (coinsTapePad tape) tape' sOut.msg sOut.key hsendB
  let secret' : Nat → Bytes := match sOut.key with | none => w.secret | some es => Function.update w.secret es.epoch.toNat es.secret
  have hok' : ChainOk F w.authKey w.dir secret' w.sendCtr w.recvSet w.chE := by
    refine chainOk_congr F w.authKey w.dir w.secret secret' w.sendCtr w.recvSet w.chE hw.htop.hok fun e _ he => ?_
    dsimp only [secret']
    cases hk : sOut.key with
    | none => rfl
    | some es =>
      obtain ⟨hes_ep, -⟩ := chainCur_send_key F K w.st sOut.state (coinsTapePad tape) tape' sOut.msg es hep_pos (hk ▸ hsendB)
      have hcur := hw.htop.hcur
      have hne : e ≠ es.epoch.toNat := by omega
      dsimp only; rw [Function.update_of_ne hne]
  have hsec : ∀ es, sOut.key = some es → es.secret = secret' es.epoch.toNat := fun es hk => by
    dsimp only [secret']; rw [hk]; dsimp only; rw [Function.update_self]
  obtain ⟨chain1, hadd, hok1, _, hsend1, hle1⟩ := tsnd_send_addEpoch F K w.authKey w.dir secret' w.st sOut.state w.sendCtr w.recvSet
    w.chE hok' hw.htop.hcur hep_pos (coinsTapePad tape) tape' sOut.msg sOut.key hsendB hsec
  have hep_ne : sOut.msg.epoch ≠ 0#64 := fun h0 => by have : sOut.msg.epoch.toNat = 0 := congrArg BitVec.toNat h0; rw [hm_ep] at this; omega
  have hebv_nat : (sOut.msg.epoch - 1#64).toNat = w.st.epoch.toNat - 1 := by
    rw [hm_ep, BitVec.toNat_sub_of_le (show 1#64 ≤ w.st.epoch by rw [BitVec.le_def]; exact hep_pos)]; rfl
  have hc0 : Chain0Reached F stPb w.chE := by
    rcases hw.htop.hch with hch_some | ⟨hch_none, hvn_some, hcv⟩
    · exact Or.inl ⟨w.chE.intoPb, by rw [hch_eq, hch_some]; rfl, chain_fromPb_intoPb F w.authKey w.dir w.secret w.sendCtr w.recvSet w.chE hw.htop.hok⟩
    · exact Or.inr ⟨by rw [hch_eq, hch_none]; rfl, vnOf w.dir w.authKey, by rw [hvn_eq, hvn_some], rfl, hcv⟩
  have hadd_opt : Option.casesOn sOut.key (chain1 = w.chE) (fun es => Chain.addEpoch (spqrHkdfWith F) w.chE es = .ok chain1) := by
    cases hk : sOut.key <;> rw [hk] at hadd <;> [exact (Except.ok.inj hadd).symm; exact hadd]
  by_cases hctr_lt : w.sendCtr (w.st.epoch.toNat - 1) + 1 < 2 ^ 32
  · exfalso
    have hpt' : PartyTop F K w.authKey w.dir secret' w.st w.sendEp w.sendCtr w.recvSet stateBs := ⟨w.vn?, w.ch?, w.chE, { hw.htop with hok := hok' }⟩
    obtain ⟨bytes', hsendTop, -⟩ := top_send F K w.authKey w.dir secret' w.st sOut.state w.sendEp w.sendCtr w.recvSet
      stateBs hpt' hsize hcodec (coinsTapePad tape) tape' sOut.msg sOut.key hsendB hsec hctr_lt
    unfold CryptoVerification.LibsignalSpqrV1.spqrV1 CryptoVerification.LibsignalSpqrV1.spqrV1Assembled CryptoVerification.LibsignalSpqrV1.toSpqrModel at hsendTop
    dsimp only at hsendTop
    cases hs : (send (spqrDeps F K) (spqrHkdfWith F) stateBs (coinsTapePad tape)).1 with
    | error e => rw [hs] at hsendTop; nomatch hsendTop
    | ok s => unfold sendPanicsPureB at hpan; rw [hs] at hpan; nomatch hpan
  · have herr := sendKey_err_of_ge F w.authKey w.dir secret' w.sendCtr w.recvSet chain1 hok1
      (sOut.msg.epoch - 1#64) (by rw [hsend1, hw.htop.hsendEp, hebv_nat]; have := hw.htop.hsendLe; omega)
      (by rw [hebv_nat]; exact (epoch_sub_one_le_chainCur w.st).trans hle1) (by rw [hebv_nat]; exact hctr_lt)
    exact ⟨stPb, w.st.into_pb, w.st, sOut, tape', w.chE, chain1, rfl, hin, hcodec, hsendB, hc0, hadd_opt, hep_ne, herr⟩

end LibsignalBinary.Proofs.Cli.SpqrSendPanic
