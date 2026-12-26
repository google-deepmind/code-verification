/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.SynSkipKey.WitnessBase
import LibsignalBinary.Proofs.CryptoGames.AEAD.CBCProof.CBCDec
public import LibsignalBinary.Proofs.Cli.MainDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExec -- proof-setup: allow-public-import

/-!
# Image-Free Computational Witness for `Synthetic/Bug15` (`synthetic-skipped-key-replay`)

Constructs a domain-valid `PqParty` (`bug15St1`) reached via one clean out-of-order whisper `recv`
(counter `1`, caching skipped key `0`, and advancing SPQR to the chained fixed point
`bug15SpqrState1`), then a single whisper `recv` for counter `0` (`bug15RecvInp`):
1. `bug15ConsumeMk`: models Bug15's mutated `RatchetState::consume_message_key` which clones
   instead of removing consumed skipped keys.
2. `bug15_st1_in_domain`: `PqxdhPartyInSpecDomain realPEParams bug15St1`.
3. `bug15_recv_exec_and_ne`: `cliExecPre` holds for `bug15Hops` (with `allowSampleNttExcuse := False`,
   `spqrRecvTerminates := fun st msg => st = bug15SpqrState1 ∧ msg = spqrMsgGreater`), and
   `cliExecEval` strictly differs from `pqxdhExpectedOutcome` because the persisted `SessionRecord`
   retains the consumed skipped key (`1` vs `0` message keys on the single receiver chain).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Computational.SynSkipKey.Bug15Witness

open Arm64.Process (bytesOfString initFsState)
open CryptoGames (Party)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  ChainKey GhostState IdentityKey KeyPair MessageKeyGenerator MessageType Mut
  PublicKey RatchetState ReceiverChain SessionState ShaCompress SignalMessage
  SignalProtocolError TripleRatchet currentVersion
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (recv spqrDeps spqrHkdfWith)
open CryptoVerification.E2E (
  Bytes ReachablePqxdhSession encodeRecordUnderExtras pqxdhSessionParams
  pqxdhSpqrSession wireWhisper
)
open CryptoVerification.SignalSession (
  Cmd Inputs Outcome PqParty PqxdhPartyInSpecDomain cliProcessInputs filesOf
  fsView observe partyAddress pqRecvInputs pqRecvWhisperModel
  pqxdhExpectedOutcome realCrypto realPEParams realPqxdhPrims sessionFile
  stdinCapBytes
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ProtoChainData ProtoMessageKeyData ProtoSessionData
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc3 (PoolSerializeBounded)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (PoolDeserializeBounded)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (
  encodeChainRaw encodeRecordStructure encodeSessionStructure sessEnc
)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (sessDec)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (addressTextBytes)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliHrmModelOps)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  evalDhRatchetStep evalTryDecryptWithState ratchetDecSignalDom
  ratchetDecSignalEval ratchetIsSelfSend
)
open LibsignalBinary.Proofs.Cli.MainDeps (concreteStoresSpqrOps hrmStackMax)
open LibsignalBinary.Proofs.Cli.MainRunDefs (cliRunDom cliRunEval)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  reachPqFor_invCli reachPqFor_topStateTight serviceIdParse_validCliName
  validCliAddress_of_pair
)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  RcsSeedInv chainsOk_of_ratEvalDhRatchetStep chainsOk_of_rcsSeedInv
  dirValidRead_pqInputsFor reachPqFor_encodeRecord_le_1209331_of_eq
  reachPqFor_session_clone_bounds sessionDataBounded_of_parts
  sessionDataParts_reachPqFor
)
open LibsignalBinary.Proofs.Cli.MainBridge5 (
  decodeIdentityKey_serialize evalLoadSession_pqInputsFor ext_dirValidRead_nil
  mut_exec_bind mut_exec_liftE serializeAddrs_expected_for
  signalMessage_tryFrom_bounds storesEval_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  cliExecEval cliExecPre cliExec_valid_of_run cmdEffInput cmdToCallVal
  concreteHrmModelOps defaultHrmModelOps reachPqFor_senderChainClamped
  sessDeserBounded_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  PqxdhPartyInSpecDomainFor ReachablePqxdhSessionFor
  pqRecvInputsFor_partyAddress pqxdhPartyInSpecDomainFor_partyAddress_iff
  reachablePqxdhSessionFor_partyAddress_iff validAddressPair_partyAddress
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliAddEpochMaxPhys cliAddEpochMaxSlots cliCallocStack cliDecodeMaxPhys
  cliDecodeMaxSlots cliHookStack cliKeyCodecPhys cliKeyCodecSlots
  cliProtocolOps cliSessCodecPhys cliSessCodecSlots cliSpqrSendBudgets
)
open LibsignalBinary.Proofs.Cli.LinkPureLaws (cliProtocolFullLawsFor_holds)
open LibsignalBinary.Proofs.Cli.Spec (pqSessionOf)
open BugInjection.Proofs.Computational.SynSkipKey.RecvRefute (
  encodeRecordStructure_ne_of_sess_len_lt
  encodeSessionStructure_len_lt_of_single_rc_mk_cons
)
open BugInjection.Proofs.Computational.SynSkipKey.WitnessBase (
  baseGA baseIdA baseIdB baseMeA baseSpkPub baseXA base_init_spec base_reach0
  cliRun_recv_2 commit_peer_session_bytes_fsView filesOf_mkBaseParty_session
  mkBaseParty mkWhisperMsg mkWhisperMsg_cbcDec mkWhisperMsg_tryFrom
  mkWhisperMsg_verifyMac mut_exec_get mut_exec_pure mut_exec_set mut_exec_throw
  pqxdhPartyInSpecDomain_of_reach pqxdhSpqrSession_init_eq reach_of_whisper_step
  spqrMsgGreater spqrRecv_state0_greater spqrRecv_state1_greater spqrState0
  spqrState1 stdin_cap_eq whisper_tryDecrypt_ok
)

/-! ## 1. Mutated `consume_message_key` (Clone Instead of Remove) & `Bug15` Model Ops -/

/-- Bug15 mutated `take_skipped_key`: looks up the skipped key without removing it. -/
@[expose] def bug15PeekSkippedKey (their : PublicKey) (counter : BitVec 32) :
    Mut RatchetState (Option MessageKeyGenerator) := do
  let s ← get
  let some chainIdx := s.findReceiverChainIndex their | return none
  let some c := s.receiverChains[chainIdx]? | throw .panic
  let some pos := c.messageKeys.findIdx? (fun mk => mk.counter == counter) | return none
  let some key := c.messageKeys[pos]? | throw .panic
  return some key

/-- Pure specification of Bug15's mutated `RatchetState::consume_message_key`, retaining consumed
skipped message keys in the receiver chain. -/
@[expose] def bug15ConsumeMk (F : ShaCompress) (their : PublicKey) (chainKey : ChainKey)
    (counter : BitVec 32) (msgType : MessageType) (rs : RatchetState) :
    Except SignalProtocolError MessageKeyGenerator × RatchetState :=
  if counter < chainKey.index then
    Mut.exec (do
      match ← bug15PeekSkippedKey their counter with
      | some k => return k
      | none => throw (.duplicatedMessage chainKey.index counter)) rs
  else
    RatchetState.consumeMessageKey F their chainKey counter msgType rs

theorem bug15ConsumeMk_seed_len_lt (F : ShaCompress) (theirEk : PublicKey) (ck : ChainKey)
    (counter : BitVec 32) (msgType : MessageType) {rs rs' : RatchetState}
    {mkg : MessageKeyGenerator}
    (hseed : ∀ rc ∈ rs.receiverChains, ∀ g ∈ rc.messageKeys, g.seed.length < 2 ^ 61)
    (hok : bug15ConsumeMk F theirEk ck counter msgType rs = (.ok mkg, rs')) :
    mkg.seed.length < 2 ^ 61 := by
  unfold bug15ConsumeMk at hok
  split_ifs at hok with hlt
  · unfold bug15PeekSkippedKey at hok
    rw [mut_exec_bind] at hok
    rw [mut_exec_bind, mut_exec_get] at hok; dsimp only at hok
    cases hidx : rs.findReceiverChainIndex theirEk with
    | none => rw [hidx, mut_exec_pure] at hok; dsimp only at hok; rw [mut_exec_throw] at hok; cases hok
    | some chainIdx =>
      rw [hidx] at hok; dsimp only at hok
      cases hc : rs.receiverChains[chainIdx]? with
      | none => rw [hc, mut_exec_throw] at hok; cases hok
      | some c =>
        rw [hc] at hok; dsimp only at hok
        cases hpos : c.messageKeys.findIdx? (fun mk => mk.counter == counter) with
        | none => rw [hpos, mut_exec_pure] at hok; dsimp only at hok; rw [mut_exec_throw] at hok; cases hok
        | some pos =>
          rw [hpos] at hok; dsimp only at hok
          cases hkey : c.messageKeys[pos]? with
          | none => rw [hkey, mut_exec_throw] at hok; cases hok
          | some key =>
            rw [hkey, mut_exec_pure] at hok; dsimp only at hok; rw [mut_exec_pure] at hok
            have hk_eq : key = mkg := by
              injection hok with h1 _; injection h1 with h1'
            subst hk_eq
            exact hseed c (List.mem_of_getElem? hc) key (List.mem_of_getElem? hkey)
  · exact LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.consumeMessageKey_seed_len_lt
      F theirEk ck counter msgType hseed hok

/-- Concrete `pqr0` extracted from `base_init_spec`. -/
noncomputable def bug15Pqr0 : BitVec 256 :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec base_init_spec))

private theorem bug15_base_spec :
    ∃ (pA : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey)
      (ck0 : BitVec 256) (ephA : KeyPair),
      baseGA.party = .A ∧
      baseGA.session =
        (((SessionState.new currentVersion baseIdA baseIdB pA.1
            (spqrState0 bug15Pqr0)).addReceiverChain
          baseSpkPub ⟨ck0, 0#32⟩).setSenderChain ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage := by
  let pA := Classical.choose base_init_spec
  let ck0 := Classical.choose (Classical.choose_spec base_init_spec)
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec base_init_spec))
  obtain ⟨ephA, _, hparty, _, hsess⟩ := hspec
  exact ⟨pA, ck0, ephA, hparty, hsess⟩

/-- Fixed-point chained SPQR state reached after whisper `recv` #1. -/
@[expose] noncomputable def bug15SpqrState1 : Bytes := spqrState1 bug15Pqr0

/-! ## 2. Step 1: Reachable State `bug15G1` with Cached Skipped Key `0` -/

private theorem bug15_step1_exists :
    ∃ (g1 : GhostState Bytes)
      (pA : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey)
      (ephA : KeyPair) (ck2 : ChainKey) (mkg0 : MessageKeyGenerator),
      ReachablePqxdhSession realPEParams baseMeA baseXA g1 ∧
      g1.party = .A ∧
      ck2.index = 2#32 ∧
      mkg0.counter = 0#32 ∧
      mkg0.seed.length = 32 ∧
      g1.session =
        { sessionVersion := currentVersion.zeroExtend 32
          localIdentity := baseIdA
          remoteIdentity := some baseIdB
          rootKey := pA.1
          previousCounter := 0#32
          senderChain := some ⟨ephA, ⟨pA.2, 0#32⟩⟩
          receiverChains := [⟨baseSpkPub, some ck2, [mkg0]⟩]
          pendingPreKey := false
          pqRatchetState := bug15SpqrState1 } := by
  obtain ⟨pA, ck0, ephA, hparty, hsess⟩ := bug15_base_spec
  let ck0' : ChainKey := ⟨ck0, 0#32⟩
  let mkg0 : MessageKeyGenerator := ck0'.messageKeys realCrypto.F
  let ck1 : ChainKey :=
    ⟨CryptoGames.HKDF.bytesToKey32
      (CryptoGames.Ratchet.chainHmac realCrypto.F ck0 CryptoGames.Ratchet.chainKeySeed), 1#32⟩
  let ck2 : ChainKey :=
    ⟨CryptoGames.HKDF.bytesToKey32
      (CryptoGames.Ratchet.chainHmac realCrypto.F ck1.key CryptoGames.Ratchet.chainKeySeed), 2#32⟩
  let mkg1 : MessageKeyGenerator := ck1.messageKeys realCrypto.F
  let sm1 := mkWhisperMsg baseSpkPub 1#32 0#32 mkg1 [0x42#8] baseIdB baseIdA
  let rs0 : RatchetState :=
    ⟨pA.1, some ⟨ephA, ⟨pA.2, 0#32⟩⟩, [⟨baseSpkPub, some ck0', []⟩], 0#32, 25000⟩
  let rs1 : RatchetState :=
    { rs0 with receiverChains := [⟨baseSpkPub, some ck2, [mkg0]⟩] }
  have hfind0 : rs0.findReceiverChainKey baseSpkPub = .ok (some ck0') := by
    unfold RatchetState.findReceiverChainKey RatchetState.findReceiverChainIndex
    simp [rs0]
  have hens : Mut.exec (RatchetState.ensureReceiverChain realCrypto baseSpkPub 0#256) rs0 =
      (.ok ck0', rs0) := by
    unfold RatchetState.ensureReceiverChain
    rw [mut_exec_bind]
    have hg : Mut.exec (get : Mut RatchetState _) rs0 = (.ok rs0, rs0) := rfl
    rw [hg]; dsimp only; rw [mut_exec_bind, mut_exec_liftE, hfind0]; rfl
  have hcmk : Mut.exec (RatchetState.consumeMessageKey realCrypto.F baseSpkPub ck0' 1#32 .whisper)
      rs0 = (.ok mkg1, rs1) := by
    unfold RatchetState.consumeMessageKey
    have hnot_lt : ¬ (1#32 < ck0'.index) := by dsimp only [ck0']; decide
    have hjump : (1#32 - ck0'.index).toNat = 1 := by dsimp only [ck0']; decide
    have hnot_far : ¬ (25000 < 1) := by decide
    simp only [hnot_lt, ↓reduceIte, hjump]
    rw [mut_exec_bind, mut_exec_get]; dsimp only [rs0]
    simp only [hnot_far, ↓reduceIte]
    unfold RatchetState.advanceChain RatchetState.storeSkippedKey
      RatchetState.setReceiverChainKey ChainKey.nextChainKey
    have h01 : ck0'.index < 1#32 := by dsimp only [ck0']; decide
    have hnot_max : ck0'.index ≠ BitVec.allOnes 32 := by dsimp only [ck0']; decide
    have hnot_max1 : (0#32 + 1 : BitVec 32) ≠ BitVec.allOnes 32 := by decide
    have hnot_11 : ¬ ((0#32 + 1 : BitVec 32) < 1#32) := by decide
    have hfi0 : rs0.findReceiverChainIndex baseSpkPub = some 0 := by
      unfold RatchetState.findReceiverChainIndex; simp [rs0]
    let rsMid : RatchetState :=
      { rs0 with receiverChains := [⟨baseSpkPub, some ck0', [mkg0]⟩] }
    have hfi_s : rsMid.findReceiverChainIndex baseSpkPub = some 0 := by
      unfold RatchetState.findReceiverChainIndex; simp [rsMid]
    have hmax_mk : ¬ (CryptoGames.LibsignalSession.maxMessageKeys < ([mkg0] : List MessageKeyGenerator).length) := by
      simp [CryptoGames.LibsignalSession.maxMessageKeys]
    simp only [h01, ↓reduceIte]
    rw [mut_exec_bind, mut_exec_bind, mut_exec_bind, mut_exec_get]; dsimp only
    rw [hfi0]
    dsimp only [rs0, List.getElem?_cons_zero, List.set_cons_zero,
      List.length_cons, List.length_nil, CryptoGames.LibsignalSession.maxMessageKeys]
    simp only [show ¬ (2000 < 0 + 1) by decide, ↓reduceIte]
    rw [mut_exec_set]; dsimp only
    rw [mut_exec_bind, mut_exec_liftE]; simp only [hnot_max, ↓reduceIte]
    unfold RatchetState.advanceChain; dsimp only [ck0']
    rw [mut_exec_pure]; dsimp only
    rw [mut_exec_bind, mut_exec_liftE]; simp only [hnot_max1, ↓reduceIte]
    rw [mut_exec_bind, mut_exec_bind, mut_exec_get]; dsimp only
    rw [hfi_s]; dsimp only [rsMid, rs0, List.getElem?_cons_zero, List.set_cons_zero]
    rw [mut_exec_set]; dsimp only
    rw [mut_exec_pure]; rfl
  have hlocA : baseGA.session.localIdentity = baseIdA := by rw [hsess]; rfl
  have htd := whisper_tryDecrypt_ok (s := baseGA.session) (remIk := baseIdB)
    (srk := baseSpkPub) (ctr := 1#32) (prevCtr := 0#32) (rc := 0#256)
    (ck := ck0') (rs1 := rs0) (rs2 := rs1) (mkg := mkg1)
    (st' := bug15SpqrState1) (ptext := [0x42#8])
    (expected := (pqxdhSessionParams realPEParams).expectedAddrs .A)
    (by rw [hsess]; rfl) (by rw [hsess]; rfl)
    (by rw [hsess]; exact spqrRecv_state0_greater bug15Pqr0)
    (by rw [hsess]; exact hens) hcmk
  rw [hlocA] at htd
  have htf : SignalMessage.tryFrom protoSignalCodec sm1.serialized = .ok sm1 :=
    mkWhisperMsg_tryFrom baseSpkPub 1#32 0#32 mkg1 [0x42#8] baseIdB baseIdA (by decide)
  obtain ⟨g1, hR1, hparty1, hsess1⟩ := reach_of_whisper_step base_reach0 hparty htf htd
  have hmkg0_len : mkg0.seed.length = 32 := by
    dsimp only [mkg0, ChainKey.messageKeys]
    simp [CryptoGames.Ratchet.chainHmac, CryptoGames.HMAC.hmacWith]
  refine ⟨g1, pA, ephA, ck2, mkg0, hR1, hparty1, rfl, rfl, hmkg0_len, ?_⟩
  rw [hsess1, hsess]; rfl

/-- Reachable `GhostState` with 1 cached skipped key (counter `0`) and chained SPQR state
`bug15SpqrState1`. -/
noncomputable def bug15G1 : GhostState Bytes :=
  Classical.choose bug15_step1_exists

/-- Domain-valid `PqParty` for `Synthetic/Bug15`'s attack whisper `recv`. -/
@[expose] noncomputable def bug15St1 : PqParty :=
  mkBaseParty bug15G1

/-- `bug15St1` lies in `PqxdhPartyInSpecDomain realPEParams`. -/
theorem bug15_st1_in_domain : PqxdhPartyInSpecDomain realPEParams bug15St1 := by
  obtain ⟨_, _, _, _, hR1, hparty1, _, _, _, _⟩ := Classical.choose_spec bug15_step1_exists
  exact pqxdhPartyInSpecDomain_of_reach hR1 hparty1

/-- Cached skipped `MessageKeyGenerator` (counter `0`) stored in `bug15G1`. -/
noncomputable def bug15Mkg0 : MessageKeyGenerator :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec bug15_step1_exists))))

private theorem bug15_g1_spec :
    ∃ (pA : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey)
      (ephA : KeyPair) (ck2 : ChainKey),
      ReachablePqxdhSession realPEParams baseMeA baseXA bug15G1 ∧
      bug15G1.party = .A ∧
      ck2.index = 2#32 ∧
      bug15Mkg0.counter = 0#32 ∧
      bug15Mkg0.seed.length = 32 ∧
      bug15G1.session =
        { sessionVersion := currentVersion.zeroExtend 32
          localIdentity := baseIdA
          remoteIdentity := some baseIdB
          rootKey := pA.1
          previousCounter := 0#32
          senderChain := some ⟨ephA, ⟨pA.2, 0#32⟩⟩
          receiverChains := [⟨baseSpkPub, some ck2, [bug15Mkg0]⟩]
          pendingPreKey := false
          pqRatchetState := bug15SpqrState1 } := by
  let pA := Classical.choose (Classical.choose_spec bug15_step1_exists)
  let ephA := Classical.choose (Classical.choose_spec (Classical.choose_spec bug15_step1_exists))
  let ck2 := Classical.choose (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec bug15_step1_exists)))
  exact ⟨pA, ephA, ck2, Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec bug15_step1_exists))))⟩

/-! ## 3. Attack Whisper `recv` (Counter `0`) & Persisted Session Separation -/

/-- Attack whisper `SignalMessage` (counter `0`, `pqRatchet = [2, 1, 0]`, plaintext `"A"`). -/
@[expose] noncomputable def bug15Sm : SignalMessage :=
  mkWhisperMsg baseSpkPub 0#32 0#32 bug15Mkg0 [0x41#8] baseIdB baseIdA

/-- Serialized whisper message body (without the `0x02` wire prefix). -/
@[expose] noncomputable def bug15Body : Bytes := bug15Sm.serialized

/-- Pre-attack `ProtoSessionData` corresponding to `bug15G1`. -/
@[expose] noncomputable def bug15Sd1 : ProtoSessionData :=
  ProtoSessionData.ofSession (pqSessionOf baseXA bug15G1)

/-- Concrete whisper `recv` CLI input for `Synthetic/Bug15`. -/
@[expose] noncomputable def bug15RecvInp : Inputs :=
  pqRecvInputs realPEParams bug15St1 (wireWhisper :: bug15Body) 0#256

/-- Skipped-key-hit domain predicate for `Bug15`'s `consume_message_key`. -/
@[expose] def bug15ConsumeMkDom (theirEk : PublicKey) (ck : ChainKey) (ctr : BitVec 32)
    (_mt : MessageType) (rs : RatchetState) : Prop :=
  ctr < ck.index ∧
  ∃ (idx : Nat) (rc : ReceiverChain) (mk0 : MessageKeyGenerator)
    (tail : List MessageKeyGenerator),
    rs.receiverChains.findIdx? (fun c => c.senderRatchetKey == theirEk) = some idx ∧
    rs.receiverChains[idx]? = some rc ∧
    rc.messageKeys = mk0 :: tail ∧
    mk0.counter = ctr ∧
    1 ≤ mk0.seed.length ∧ mk0.seed.length ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ ∧
    VerifiedLibraries.Mallocng.Pure.mallocPhysCost mk0.seed.length ≤ cliProtocolOps.consumeMkPhys ∧
    VerifiedLibraries.Mallocng.Pure.mallocSlotsCost mk0.seed.length ≤ cliProtocolOps.consumeMkSlots

/-- Witness-scoped `try_decrypt_with_state` predicate for `Bug15`. -/
@[expose] def bug15TryDecryptPred (sd : ProtoSessionData) (sm : SignalMessage)
    (mt : MessageType) (sNm : List (BitVec 8)) (sDv : BitVec 8)
    (rNm : List (BitVec 8)) (rDv : BitVec 8) (tape : List (BitVec 8)) : Prop :=
  sd = bug15Sd1 ∧ sm = bug15Sm ∧ mt = .whisper ∧
  sNm = bytesOfString (partyAddress .B).name ∧ sDv = BitVec.ofNat 8 (partyAddress .B).device ∧
  rNm = bytesOfString (partyAddress .A).name ∧ rDv = BitVec.ofNat 8 (partyAddress .A).device ∧
  tape = keyToBytes32 0#256

/-- `CliProtocolModelOps` for `Bug15`: overrides `consumeMkEval := bug15ConsumeMk`, disables
`SampleNTT` excuses, enables MAC verification, and scopes `spqrRecvTerminates`, `consumeMkDom`,
and `tryDecryptPred` to the skipped-key-hit witness. -/
@[expose] noncomputable def bug15ProtocolOps : CliProtocolModelOps :=
  { cliProtocolOps with
    consumeMkEval := bug15ConsumeMk
    consumeMk_seed_len_lt := fun F theirEk ck counter msgType _ _ _ hseed hok =>
      bug15ConsumeMk_seed_len_lt F theirEk ck counter msgType hseed hok
    allowSampleNttExcuse := False
    allowSignalMsgVerifyMac := True
    spqrRecvTerminates := fun stBs msgBs =>
      stBs = bug15SpqrState1 ∧ msgBs = spqrMsgGreater
    tryDecryptPred := bug15TryDecryptPred
    consumeMkDom := bug15ConsumeMkDom }

/-- Clean `CliStoresSpqrOps` for `Bug15` (`SignalMessage::new` is unmutated). -/
@[expose] noncomputable def bug15StoresSpqrOps : CliStoresSpqrOps :=
  concreteStoresSpqrOps sessDec sessEnc PoolDeserializeBounded PoolSerializeBounded
    cliSpqrSendBudgets cliSessCodecPhys cliSessCodecSlots cliKeyCodecPhys cliKeyCodecSlots
    cliDecodeMaxPhys cliDecodeMaxSlots cliAddEpochMaxPhys cliAddEpochMaxSlots
    cliCallocStack cliHookStack

/-- Closed HRM stack bound for `Bug15`. -/
@[expose] noncomputable def bug15HrmStack : Nat :=
  hrmStackMax bug15ProtocolOps bug15StoresSpqrOps

/-- Whisper-`recv`-only `CliHrmModelOps` for `Bug15` (`initDom/decPrekeyDom/encDom := False`). -/
@[expose] noncomputable def bug15Hops : CliHrmModelOps :=
  { defaultHrmModelOps bug15ProtocolOps bug15StoresSpqrOps bug15HrmStack with
    initDom := fun _ _ _ _ _ _ _ _ _ _ => False
    decPrekeyDom := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => False
    encDom := fun _ _ _ _ _ _ _ _ _ _ => False }

theorem bug15RecvInp_argv : bug15RecvInp.argv = (Cmd.recv (partyAddress .B)).argv := by
  unfold bug15RecvInp CryptoVerification.SignalSession.pqRecvInputs; rfl

theorem bug15Body_tryFrom : SignalMessage.tryFrom protoSignalCodec bug15Body = .ok bug15Sm :=
  mkWhisperMsg_tryFrom baseSpkPub 0#32 0#32 bug15Mkg0 [0x41#8] baseIdB baseIdA (by decide)

theorem bug15Body_cap : (wireWhisper :: bug15Body).length ≤ stdinCapBytes := by
  have hle : bug15Sm.serialized.length ≤ ([0x41#8] : Bytes).length + 512 :=
    LibsignalBinary.Proofs.Cli.MainBridge8.signalMessage_new_len_le
      (by unfold spqrMsgGreater; decide) nofun
  change (wireWhisper :: bug15Sm.serialized).length ≤ 1048576
  simp only [List.length_cons, List.length_nil] at hle ⊢
  omega

private theorem bug15_evalTryDecrypt_ok {pops : CliProtocolModelOps}
    {sd : ProtoSessionData} {sm : SignalMessage}
    {rName lName tape pt : Bytes} {rDev lDev : BitVec 8}
    {localIk remoteIk : IdentityKey} {tr : TripleRatchet Bytes}
    {ck : ChainKey} {rs2 : RatchetState} {mkg : MessageKeyGenerator}
    {spqrOut : CryptoVerification.LibsignalSpqrV1.Recv}
    {salt : CryptoGames.HKDF.Salt}
    (hloc : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey
      sd.localIdentityPublic = .ok localIk)
    (hrem_ne : sd.remoteIdentityPublic.isEmpty = false)
    (hrem : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey
      sd.remoteIdentityPublic = .ok remoteIk)
    (hself : LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.isSameAccountBool
      localIk lName remoteIk rName = false)
    (htr : pops.trExtract sd false = .ok tr)
    (hfind : tr.ratchet.findReceiverChainKey sm.senderRatchetKey = .ok (some ck))
    (hcmk : pops.consumeMkEval realCrypto.F sm.senderRatchetKey ck sm.counter .whisper tr.ratchet =
      (.ok mkg, rs2))
    (hspqr : recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
      tr.pqrState sm.pqRatchet = .ok spqrOut)
    (hsalt : CryptoVerification.LibsignalSpqrV1.recvKeyToSalt? spqrOut.key = some salt)
    (hmac : pops.verifyMacEval realCrypto.F sm
      (LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.serializeProtocolAddresses
        CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse
        rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32))
      tr.remoteIdentityKey tr.localIdentityKey
      (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.evalMkgGenerateKeys realCrypto.F
        (.seed mkg) salt).macKey = true)
    (hcbc : CryptoGames.LibsignalSession.aesCbcDecrypt CryptoGames.AES256.aes256Dec
      (CryptoVerification.LibsignalAesCbc.bytesToKey
        (keyToBytes32 (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.evalMkgGenerateKeys
          realCrypto.F (.seed mkg) salt).cipherKey))
      (CryptoGames.CBC.bytesToBlock
        (CryptoGames.CBC.blockToBytesLE
          (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.evalMkgGenerateKeys
            realCrypto.F (.seed mkg) salt).iv))
      sm.ciphertext = some pt)
    (hcommit : pops.commitSpqrState = true := by rfl) :
    evalTryDecryptWithState realCrypto.F realPqxdhPrims.K pops sd sm rName rDev lName lDev tape =
      .ok (pt, { LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyTrProto
          { tr with ratchet := rs2, pqrState := spqrOut.state } sd with
        pendingPreKey := none, pendingKyberPreKey := none }, tr.remoteIdentityKey) := by
  unfold evalTryDecryptWithState
  simp only [hloc, hrem_ne, hrem, Bool.false_eq_true, ↓reduceIte, Except.map, hself, htr,
    hfind, Except.toOption, hcmk, hspqr, hsalt, hmac, Bool.not_true, hcbc, hcommit]

/-- Main pure witness theorem for `Synthetic/Bug15`:
- `cliExecPre` holds for `bug15Hops` on `bug15RecvInp`;
- the `cliExecEval` outcome strictly differs from `pqxdhExpectedOutcome` because the mutant
  retains `bug15Mkg0` in the persisted `SessionRecord` (`1` skipped key vs clean `0`). -/
theorem bug15_recv_exec_and_ne :
    let fs0 := initFsState (cliProcessInputs bug15RecvInp)
    let cmd := Cmd.recv (partyAddress .B)
    cliExecPre (cliRunDom bug15Hops) (cliRunEval bug15Hops) cmd fs0.tree
      (keyToBytes32 0#256) (wireWhisper :: bug15Body) ∧
    cliExecEval (cliRunEval bug15Hops) cmd fs0 (keyToBytes32 0#256) (wireWhisper :: bug15Body) ≠
      pqxdhExpectedOutcome realPEParams bug15RecvInp
        (pqRecvWhisperModel realPEParams bug15St1 bug15Body 0#256) := by
  intro fs0 cmd
  have hpair := validAddressPair_partyAddress
  have hdom : PqxdhPartyInSpecDomainFor realPEParams (partyAddress .A) (partyAddress .B) bug15St1 :=
    pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr bug15_st1_in_domain
  have hlaws := cliProtocolFullLawsFor_holds
  obtain ⟨pA, ephA, ck2, hR1, hparty1, hck2_idx, hmkg0_ctr, hmkg0_len, hsess1⟩ := bug15_g1_spec
  have hR1for : ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B)
      baseMeA baseXA bug15G1 :=
    reachablePqxdhSessionFor_partyAddress_iff.mpr hR1
  have hb := reachPqFor_session_clone_bounds hR1for rfl
  have hinv := reachPqFor_invCli hR1for
  have hparts := sessionDataParts_reachPqFor hR1for rfl
  have hcl := reachPqFor_senderChainClamped hR1for
  set rName := bytesOfString (partyAddress .B).name
  set rDev := BitVec.ofNat 8 (partyAddress .B).device
  set lName := bytesOfString (partyAddress .A).name
  set lDev := BitVec.ofNat 8 (partyAddress .A).device
  have hfs0_tree_eq : fs0.tree = (initFsState (cliProcessInputs
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInputsFor realPEParams
        (partyAddress .A) (partyAddress .B) bug15St1 cmd []
        (keyToBytes32 0#256) (wireWhisper :: bug15Body)))).tree := by
    dsimp only [fs0, bug15RecvInp, cmd]
    rw [← pqRecvInputsFor_partyAddress]; rfl
  have hfs0_eq : fs0.entries = (initFsState (cliProcessInputs
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInputsFor realPEParams
        (partyAddress .A) (partyAddress .B) bug15St1 cmd []
        (keyToBytes32 0#256) (wireWhisper :: bug15Body)))).entries :=
    congrArg Arm64.FsTree.entries hfs0_tree_eq
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := bug15St1)
    (cmd := cmd) (extra := []) (coins := keyToBytes32 0#256) (stdin := wireWhisper :: bug15Body)
    hpair (by intro _ h; cases h) (by intro _ h; cases h)
  have hload := evalLoadSession_pqInputsFor hlaws hpair hdom
    (cmd := cmd) (extra := []) (coins := keyToBytes32 0#256) (stdin := wireWhisper :: bug15Body)
    (by intro _ h; cases h) (by intro _ h; cases h)
  have hstores := storesEval_pqInputsFor hpair hdom
    (cmd := cmd) (extra := []) (coins := keyToBytes32 0#256) (stdin := wireWhisper :: bug15Body)
    (by intro _ h; cases h) (by intro _ h; cases h)
  have hres_own' : LibsignalBinary.Proofs.Cli.MainRunDefs.resolveOwnAddress? fs0.entries [] =
      some (lName, lDev) := by rw [hfs0_eq]; exact hstores.1
  have hpeer' : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalPeerIdentity fs0.entries [] rName =
      some (some baseIdB) := by rw [hfs0_eq]; exact hstores.2.2.2.1
  have hload' : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalLoadSession sessDec
      fs0.entries [] rName rDev =
      some (some ([], some (.ofSession (pqSessionOf baseXA bug15G1)))) := by
    rw [hfs0_eq]; exact hload
  set sd1 := ProtoSessionData.ofSession (pqSessionOf baseXA bug15G1)
  set rs1 : RatchetState :=
    ⟨pA.1, some ⟨ephA, ⟨pA.2, 0#32⟩⟩, [⟨baseSpkPub, some ck2, [bug15Mkg0]⟩], 0#32, 25000⟩
  set tr1 : TripleRatchet Bytes := ⟨rs1, bug15SpqrState1, baseIdA, baseIdB⟩
  have htr_ext : bug15ProtocolOps.trExtract sd1 false = .ok tr1 := by
    dsimp only [bug15ProtocolOps]
    rw [hlaws.trExtract_false baseXA bug15G1 hcl, hsess1]; rfl
  have hfind1 : rs1.findReceiverChainKey baseSpkPub = .ok (some ck2) := by
    unfold RatchetState.findReceiverChainKey RatchetState.findReceiverChainIndex
    simp [rs1]
  have hbug_cmk : bug15ConsumeMk realCrypto.F baseSpkPub ck2 0#32 .whisper rs1 =
      (.ok bug15Mkg0, rs1) := by
    unfold bug15ConsumeMk
    have hlt : 0#32 < ck2.index := by rw [hck2_idx]; decide
    simp only [hlt, ↓reduceIte]
    unfold bug15PeekSkippedKey
    have hfi : rs1.findReceiverChainIndex baseSpkPub = some 0 := by
      unfold RatchetState.findReceiverChainIndex; simp [rs1]
    have hctr : (bug15Mkg0.counter == 0#32) = true := by rw [hmkg0_ctr]; decide
    simp only [mut_exec_bind, show (get : Mut RatchetState _).exec rs1 = (.ok rs1, rs1) from rfl,
      hfi, rs1, List.getElem?_cons_zero, List.findIdx?_cons, hctr, ↓reduceIte]
    rfl
  set rsClean : RatchetState :=
    { rs1 with receiverChains := [⟨baseSpkPub, some ck2, []⟩] }
  have hclean_cmk : Mut.exec (RatchetState.consumeMessageKey realCrypto.F baseSpkPub ck2 0#32 .whisper)
      rs1 = (.ok bug15Mkg0, rsClean) := by
    unfold RatchetState.consumeMessageKey
    have hlt : 0#32 < ck2.index := by rw [hck2_idx]; decide
    simp only [hlt, ↓reduceIte]
    unfold RatchetState.takeSkippedKey
    have hfi : rs1.findReceiverChainIndex baseSpkPub = some 0 := by
      unfold RatchetState.findReceiverChainIndex; simp [rs1]
    have hctr : (bug15Mkg0.counter == 0#32) = true := by rw [hmkg0_ctr]; decide
    simp only [mut_exec_bind, show (get : Mut RatchetState _).exec rs1 = (.ok rs1, rs1) from rfl,
      hfi, rs1, List.getElem?_cons_zero, List.findIdx?_cons, hctr, ↓reduceIte]
    rfl
  have hloc_dec : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey
      sd1.localIdentityPublic = .ok baseIdA := by
    dsimp only [sd1, ProtoSessionData.ofSession, pqSessionOf]
    rw [hsess1]; exact decodeIdentityKey_serialize baseIdA
  have hrem_ne : sd1.remoteIdentityPublic.isEmpty = false := by
    dsimp only [sd1, ProtoSessionData.ofSession, pqSessionOf]
    rw [hsess1]; rfl
  have hrem_dec : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey
      sd1.remoteIdentityPublic = .ok baseIdB := by
    dsimp only [sd1, ProtoSessionData.ofSession, pqSessionOf]
    rw [hsess1]; exact decodeIdentityKey_serialize baseIdB
  have hself_f : LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.isSameAccountBool
      baseIdA lName baseIdB rName = false :=
    LibsignalBinary.Proofs.Cli.MainBridge2.isSameAccountBool_validPair hpair .A baseIdA baseIdB
  have hspqr1 : recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
      bug15SpqrState1 spqrMsgGreater = .ok { key := some [], state := bug15SpqrState1 } :=
    spqrRecv_state1_greater bug15Pqr0
  have hsd1_after : ({ LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyTrProto tr1 sd1 with
      pendingPreKey := none, pendingKyberPreKey := none } : ProtoSessionData) = sd1 := by
    dsimp only [sd1, LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyTrProto,
      ProtoSessionData.ofSession, pqSessionOf, tr1, rs1]
    rw [hsess1]
    rfl
  have hsm_ek : bug15Sm.senderRatchetKey = baseSpkPub := rfl
  have hsm_ctr : bug15Sm.counter = 0#32 := rfl
  have hsm_pq : bug15Sm.pqRatchet = spqrMsgGreater := rfl
  have hser_addr := LibsignalBinary.Proofs.Cli.MainBridge5.serializeAddrs_expected_for
    realPEParams (partyAddress .A) (partyAddress .B) hpair .A
  dsimp only [LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty, Party.other] at hser_addr
  have htd_bug : evalTryDecryptWithState realCrypto.F realPqxdhPrims.K bug15ProtocolOps
      sd1 bug15Sm rName rDev lName lDev (keyToBytes32 0#256) =
      .ok ([0x41#8], sd1, baseIdB) := by
    have h := bug15_evalTryDecrypt_ok (pops := bug15ProtocolOps) (sd := sd1) (sm := bug15Sm)
      (rName := rName) (lName := lName) (tape := keyToBytes32 0#256) (pt := [0x41#8])
      (rDev := rDev) (lDev := lDev) (tr := tr1) (ck := ck2) (rs2 := rs1) (mkg := bug15Mkg0)
      (spqrOut := { key := some [], state := bug15SpqrState1 }) (salt := none)
      hloc_dec hrem_ne hrem_dec hself_f htr_ext
      (by rw [hsm_ek]; exact hfind1)
      (by rw [hsm_ek, hsm_ctr]; exact hbug_cmk)
      (by rw [hsm_pq]; exact hspqr1)
      (by decide)
      (by dsimp only [tr1, rName, rDev, lName, lDev]; rw [hser_addr]
          exact mkWhisperMsg_verifyMac baseSpkPub 0#32 0#32 bug15Mkg0 [0x41#8] baseIdB baseIdA _)
      (by rw [LibsignalBinary.Proofs.Cli.MainBridge5.bytesToKey_keyToBytes32,
            CryptoGames.CBC.bytesToBlock_blockToBytesLE]
          exact mkWhisperMsg_cbcDec baseSpkPub 0#32 0#32 bug15Mkg0 [0x41#8] baseIdB baseIdA)
    rw [h, hsd1_after]
  obtain ⟨hser_eq, hser9, hct_le, hpq_le⟩ := signalMessage_tryFrom_bounds bug15Body_tryFrom
  have hbody_le : bug15Body.length ≤ stdinCapBytes := by
    have := bug15Body_cap; simp only [List.length_cons] at this; omega
  have hcap_val : stdinCapBytes = 1048576 := rfl
  have hp_len (Q : Party) :
      (bytesOfString (LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty
        (partyAddress .A) (partyAddress .B) Q).name).length ≤ 8180 := by
    cases Q <;> decide
  have hser_sd1 : PoolSerializeBounded [] (some sd1) :=
    hlaws.sessSerBounded_of_bounded [] sd1 (by simp) nofun (sessionDataBounded_of_parts hparts)
  have hdom_dec : ratchetDecSignalDom realCrypto.F realPqxdhPrims.K bug15ProtocolOps
      bug15StoresSpqrOps fs0.tree bug15Sm rName rDev lName lDev [] [] [] (keyToBytes32 0#256) := by
    refine ⟨hp_len .B, hp_len .A,
      serviceIdParse_validCliName (validCliAddress_of_pair hpair .B),
      serviceIdParse_validCliName (validCliAddress_of_pair hpair .A),
      by omega, by rw [hser_eq]; omega, by omega,
      by unfold VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ; omega,
      by rw [hser_eq]; omega,
      by rw [hfs0_tree_eq]; exact ext_dirValidRead_nil _ _ _ ▸
        hdvr.2.2.2.2.1 (partyAddress .B) (validCliAddress_of_pair hpair .B) [] nofun,
      by rw [hfs0_tree_eq]; exact ext_dirValidRead_nil _ _ _ ▸
        hdvr.2.2.2.1 (partyAddress .B) (validCliAddress_of_pair hpair .B) [] nofun,
      by decide, by decide, fun bs hg hne => by
        rw [hfs0_tree_eq] at hg
        exact sessDeserBounded_pqInputsFor (cmd := cmd) (extra := []) (coins := keyToBytes32 0#256)
          (stdin := wireWhisper :: bug15Body) hlaws hpair hdom (by intro _ h; cases h)
          (by intro _ h; cases h) hg hne, ?_⟩
    intro prev curr hls
    dsimp only [bug15StoresSpqrOps, concreteStoresSpqrOps] at hls
    rw [show fs0.tree.entries = fs0.entries from rfl, hload'] at hls
    simp only [Option.some.injEq, Prod.mk.injEq] at hls
    rcases hls with ⟨rfl, rfl⟩
    refine ⟨rfl, fun sd hsd => ?_⟩
    injection hsd with hsd'; subst hsd'
    refine ⟨hb.1, hb.2.1, hb.2.2.1, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, trivial,
      fun pt sd'' rik hev => ?_, fun selfS tr htr => ?_⟩
    · rw [htd_bug] at hev; injection hev with hp'; rcases Prod.mk.inj hp' with ⟨_, hp''⟩
      rcases Prod.mk.inj hp'' with ⟨rfl, _⟩; exact hser_sd1
    · obtain ⟨hrem_tr, hpqr_tr, hrcs_tr, hmfj⟩ := hlaws.trExtract_ok baseXA bug15G1 selfS tr htr
      have hrc_inv : RcsSeedInv tr.ratchet.receiverChains :=
        ⟨hrcs_tr ▸ hinv.receiverChains_len, fun rc_c hrc_c => by
          rw [hrcs_tr] at hrc_c
          exact ⟨(hinv.receiverChains_inv rc_c hrc_c).2.2.1,
                 (hinv.receiverChains_inv rc_c hrc_c).2.2.2⟩⟩
      have hok_tr := chainsOk_of_rcsSeedInv hrc_inv
      have hpqr_eq : tr.pqrState = bug15SpqrState1 := by rw [hpqr_tr, hsess1]
      have htr_rcs : tr.ratchet.receiverChains = [⟨baseSpkPub, some ck2, [bug15Mkg0]⟩] := by
        rw [hrcs_tr, hsess1]
      have htr_find : tr.ratchet.findReceiverChainKey bug15Sm.senderRatchetKey = .ok (some ck2) := by
        unfold RatchetState.findReceiverChainKey RatchetState.findReceiverChainIndex
        rw [htr_rcs, hsm_ek]; simp
      refine ⟨hb.2.2.2.2.2.2.1,
        by dsimp only [sd1, ProtoSessionData.ofSession, pqSessionOf]; rw [hrem_tr]; exact decodeIdentityKey_serialize _,
        ⟨bug15G1.session.receiverChains, rfl⟩, hok_tr,
        fun hself => hmfj (by
          rw [hself]; unfold ratchetIsSelfSend
          rw [hloc_dec, hrem_ne, hrem_dec]; exact hself_f),
        fun rs_dh ck_dh hst => (chainsOk_of_ratEvalDhRatchetStep hok_tr hst).2,
        by have h286 : bug15G1.session.pqRatchetState.length ≤ 286196 := hb.2.2.2.1; rw [hpqr_tr]; omega,
        hlaws.trPqrValid_topStateTight _ (hpqr_tr ▸ reachPqFor_topStateTight hR1for),
        by have := hrc_inv.1; omega,
        fun rc_ch hrc_ch mkg hmkg => by
          rw [hrcs_tr] at hrc_ch; have := (hinv.receiverChains_inv rc_ch hrc_ch).2.2.2 mkg hmkg; omega,
        fun _ => by simp [keyToBytes32],
        Or.inr ⟨hpqr_eq, rfl⟩, trivial, trivial, trivial,
        fun ck_c _ hck_eq => by
          rw [htr_find] at hck_eq; dsimp only [Except.toOption] at hck_eq
          injection hck_eq with hck_o; injection hck_o with hck_e; subst hck_e
          refine ⟨by rw [hsm_ctr, hck2_idx]; decide, 0, ⟨baseSpkPub, some ck2, [bug15Mkg0]⟩, bug15Mkg0, [],
            by rw [htr_rcs, hsm_ek]; simp, by rw [htr_rcs]; rfl, rfl, by rw [hmkg0_ctr, hsm_ctr],
            by omega, by rw [hmkg0_len]; unfold VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ; decide,
            by rw [hmkg0_len]; unfold cliProtocolOps; decide,
            by rw [hmkg0_len]; unfold cliProtocolOps; decide⟩,
        fun hnone => by rw [htr_find] at hnone; cases hnone⟩
  have hdec_val : ratchetDecSignalEval realCrypto.F realPqxdhPrims.K bug15ProtocolOps
      bug15StoresSpqrOps fs0.entries bug15Sm rName rDev lName lDev [] [] [] (keyToBytes32 0#256) =
      .ok ([0x41#8], [], [(rName, baseIdB.publicKey.serialize)],
        [(addressTextBytes rName rDev, encodeRecordStructure [] (some sd1))]) := by
    unfold ratchetDecSignalEval
    have hload_b : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalLoadSession
        bug15StoresSpqrOps.sessDec fs0.entries [] rName rDev =
        some (some ([], some sd1)) := hload'
    rw [hload_b]; dsimp only
    have hsv4 : sd1.sessionVersion = 4#32 := by
      dsimp only [sd1, ProtoSessionData.ofSession, pqSessionOf]; rw [hsess1]; rfl
    have hmv4 : bug15Sm.messageVersion = 4#8 := rfl
    rw [hsv4, hmv4]
    rw [htd_bug]; dsimp only
    rw [hpeer']; dsimp only
    simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  have hrec1_eq : encodeRecordStructure [] (some sd1) = encodeRecordUnderExtras (fun _ => baseXA) bug15G1 := by
    have hs := hlaws.sessEnc_curr hR1for rfl
    exact Option.some.inj hs
  have hrec1_le : (encodeRecordStructure [] (some sd1)).length ≤ Arm64.FS_SAFE_MAX_FILESIZE := by
    rw [hrec1_eq]
    have := reachPqFor_encodeRecord_le_1209331_of_eq hR1for rfl
    unfold Arm64.FS_SAFE_MAX_FILESIZE; omega
  have hcom_bug := commit_peer_session_bytes_fsView bug15G1 (wireWhisper :: bug15Body) 0#256
    (encodeRecordStructure [] (some sd1)) hrec1_le
  obtain ⟨hdom2, hev2⟩ := cliRun_recv_2 bug15Hops
    fs0.tree rName lName rDev lDev bug15Body (keyToBytes32 0#256) hres_own'
  rw [show fs0.tree.entries = fs0.entries from rfl] at hev2
  obtain ⟨hpre, hev⟩ := cliExec_valid_of_run (rd := cliRunDom bug15Hops) (re := cliRunEval bug15Hops)
    cmd (partyAddress .B) fs0 (keyToBytes32 0#256) (wireWhisper :: bug15Body)
    (validCliAddress_of_pair hpair .B) rfl (by simp [LibsignalBinary.Proofs.Cli.IoDefs.FILE_CAP])
    (by dsimp only [LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap, cmd]
        rw [stdin_cap_eq]
        exact decide_eq_true bug15Body_cap)
    (by simp [cmd, LibsignalBinary.Proofs.Cli.MainBridge8.cmdIsSend])
    (by dsimp only [cmdToCallVal, cmdEffInput, wireWhisper]
        rw [hdom2]
        refine ⟨by rw [hfs0_tree_eq]; exact hdvr.1 [] nofun, fun sm' htf' => ?_⟩
        rw [bug15Body_tryFrom] at htf'; injection htf' with hsm'; subst hsm'; exact hdom_dec)
    (by intro st' out hok
        dsimp only [cmdToCallVal, cmdEffInput, wireWhisper] at hok
        rw [hev2] at hok
        dsimp only [bug15Hops, defaultHrmModelOps, concreteHrmModelOps] at hok
        rw [bug15Body_tryFrom] at hok; dsimp only at hok
        rw [hdec_val] at hok; injection hok with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩
        exact hcom_bug.1)
  refine ⟨hpre, ?_⟩
  rw [hev]
  dsimp only [cmdToCallVal, cmdEffInput, wireWhisper]
  rw [hev2]; dsimp only [bug15Hops, defaultHrmModelOps, concreteHrmModelOps]
  rw [bug15Body_tryFrom]; dsimp only; rw [hdec_val]; dsimp only
  -- Clean whisper recv model evaluation
  have hens1 : Mut.exec (RatchetState.ensureReceiverChain realCrypto baseSpkPub 0#256) rs1 =
      (.ok ck2, rs1) := by
    unfold RatchetState.ensureReceiverChain
    rw [mut_exec_bind, show (get : Mut RatchetState _).exec rs1 = (.ok rs1, rs1) from rfl]
    dsimp only; rw [mut_exec_bind, mut_exec_liftE, hfind1]; rfl
  have htd_clean := whisper_tryDecrypt_ok (s := bug15G1.session) (remIk := baseIdB)
    (srk := baseSpkPub) (ctr := 0#32) (prevCtr := 0#32) (rc := 0#256)
    (ck := ck2) (rs1 := rs1) (rs2 := rsClean) (mkg := bug15Mkg0)
    (st' := bug15SpqrState1) (ptext := [0x41#8])
    (expected := (pqxdhSessionParams realPEParams).expectedAddrs .A)
    (by rw [hsess1]) (by rw [hsess1])
    (by rw [hsess1]; exact hspqr1) (by rw [hsess1]; exact hens1) hclean_cmk
  have hloc1 : bug15G1.session.localIdentity = baseIdA := by rw [hsess1]
  rw [hloc1] at htd_clean
  set sClean : SessionState Bytes :=
    { bug15G1.session with
      rootKey := rsClean.rootKey
      senderChain := rsClean.senderChain
      receiverChains := rsClean.receiverChains
      previousCounter := rsClean.previousCounter
      pendingPreKey := false
      pqRatchetState := bug15SpqrState1 }
  set gClean : GhostState Bytes := { bug15G1 with session := sClean }
  have hCleanMod : pqRecvWhisperModel realPEParams bug15St1 bug15Body 0#256 =
      some (some (mkBaseParty gClean, [0x41#8])) := by
    unfold pqRecvWhisperModel CryptoVerification.SignalSession.pqxdhSessionDecryptModel
    dsimp only [bug15St1, mkBaseParty]
    rw [bug15Body_tryFrom]; dsimp only
    rw [hparty1,
      show (realPEParams.C : _) = realCrypto from rfl,
      show (bug15Sm : SignalMessage) = mkWhisperMsg baseSpkPub 0#32 0#32 bug15Mkg0 [0x41#8] baseIdB baseIdA from rfl,
      htd_clean]
    dsimp only [sClean]
    have hrem_c : sClean.remoteIdentity = some baseIdB := by dsimp only [sClean]; rw [hsess1]
    rw [hrem_c]; dsimp only [PqParty.trusts]
    simp only [decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    dsimp only [gClean, sClean]
    rw [hparty1, hloc1, show bug15G1.session.remoteIdentity = some baseIdB by rw [hsess1]]
  rw [hCleanMod]
  unfold pqxdhExpectedOutcome observe; dsimp only [Option.map]
  intro hEq
  injection hEq with _ _ hFiles
  have hAt := congrFun hFiles (sessionFile (partyAddress .B))
  dsimp only [fs0, bug15RecvInp, bug15St1, rName, rDev] at hAt
  rw [hcom_bug.2, filesOf_mkBaseParty_session bug15G1 gClean (wireWhisper :: bug15Body) 0#256] at hAt
  injection hAt with hBytes
  obtain ⟨gCleanR, hRClean, _, hsCleanR⟩ := reach_of_whisper_step hR1 hparty1 bug15Body_tryFrom htd_clean
  have hRCleanFor : ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B)
      baseMeA baseXA gCleanR :=
    reachablePqxdhSessionFor_partyAddress_iff.mpr hRClean
  have hCleanEnc : encodeRecordStructure [] (some (.ofSession (pqSessionOf baseXA gClean))) =
      encodeRecordUnderExtras (fun _ => baseXA) gClean := by
    have hs := hlaws.sessEnc_curr (g := gClean) hRCleanFor
      (hsCleanR.trans (by dsimp only [gClean, sClean]; rw [hloc1]))
    exact Option.some.inj hs
  rw [← hCleanEnc] at hBytes
  set sdClean := ProtoSessionData.ofSession (pqSessionOf baseXA gClean)
  set chClean : ProtoChainData := ProtoChainData.ofReceiverChain ⟨baseSpkPub, some ck2, []⟩
  have hsdClean_eq : sdClean = { sdClean with receiverChains := [chClean] } := by
    dsimp only [sdClean, ProtoSessionData.ofSession, pqSessionOf, gClean, sClean, rsClean, chClean]
    rfl
  have hsd1_eq : sd1 =
      { sdClean with
        receiverChains := [{ chClean with messageKeys := [ProtoMessageKeyData.ofGenerator bug15Mkg0] }] } := by
    dsimp only [sd1, sdClean, ProtoSessionData.ofSession, pqSessionOf, gClean, sClean,
      rsClean, rs1, chClean, ProtoChainData.ofReceiverChain]
    rw [hsess1]; rfl
  have hch_lt64 : (encodeChainRaw { chClean with
      messageKeys := [ProtoMessageKeyData.ofGenerator bug15Mkg0] }).length < 2 ^ 64 := by
    have hlt_sd : (encodeSessionStructure sd1).length < 2 ^ 64 := by
      have := hrec1_le
      have hge := RecvRefute.encodeDelimited_len_ge_two 0x0a#8 (encodeSessionStructure sd1)
      have hrec_len : (encodeRecordStructure [] (some sd1)).length =
          (LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeDelimited 0x0a#8
            (encodeSessionStructure sd1)).length := by
        unfold encodeRecordStructure LibsignalBinary.Proofs.Protocol.SessionEncode1.encodePrevSessions
        simp
      rw [LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeDelimited_length] at hrec_len
      unfold LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1.nestedMsgFieldLen at hrec_len
      unfold Arm64.FS_SAFE_MAX_FILESIZE at this; omega
    have hle_ch : (encodeChainRaw { chClean with
        messageKeys := [ProtoMessageKeyData.ofGenerator bug15Mkg0] }).length ≤
        (encodeSessionStructure sd1).length := by
      rw [hsd1_eq]; unfold encodeSessionStructure
      dsimp only [LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeChainList]
      simp only [List.length_append, List.append_nil,
        LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeDelimited_length]
      unfold LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1.nestedMsgFieldLen; omega
    omega
  have hsess_lt : (encodeSessionStructure sdClean).length < (encodeSessionStructure sd1).length := by
    rw [hsdClean_eq, hsd1_eq]
    exact encodeSessionStructure_len_lt_of_single_rc_mk_cons sdClean chClean
      (ProtoMessageKeyData.ofGenerator bug15Mkg0) hch_lt64
  have hsess_lt64 : (encodeSessionStructure sd1).length < 2 ^ 64 := by
    have hrec_len : (encodeRecordStructure [] (some sd1)).length =
        (LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeDelimited 0x0a#8
          (encodeSessionStructure sd1)).length := by
      unfold encodeRecordStructure LibsignalBinary.Proofs.Protocol.SessionEncode1.encodePrevSessions
      simp
    rw [LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeDelimited_length] at hrec_len
    unfold LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1.nestedMsgFieldLen at hrec_len
    have := hrec1_le; unfold Arm64.FS_SAFE_MAX_FILESIZE at this; omega
  exact encodeRecordStructure_ne_of_sess_len_lt hsess_lt hsess_lt64 hBytes.symm

/-- Concrete witness facts discharging `Bug15TryDecryptHitPre` for `bug15Sd1`, `bug15Sm`,
`partyAddress .B` → `partyAddress .A`. -/
theorem bug15_tryDecryptHit_witness :
    let rName := bytesOfString (partyAddress .B).name
    let rDev := BitVec.ofNat 8 (partyAddress .B).device
    let lName := bytesOfString (partyAddress .A).name
    let lDev := BitVec.ofNat 8 (partyAddress .A).device
    ∃ (localIk remoteIk : IdentityKey) (tr : TripleRatchet (List (BitVec 8)))
      (ck : ChainKey) (idx : Nat) (rc : ReceiverChain)
      (mk0 : MessageKeyGenerator) (mksTail : List MessageKeyGenerator)
      (spqrOut : CryptoVerification.LibsignalSpqrV1.Recv) (salt : CryptoGames.HKDF.Salt)
      (pt : List (BitVec 8)),
      LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey bug15Sd1.localIdentityPublic = .ok localIk ∧
      bug15Sd1.remoteIdentityPublic.isEmpty = false ∧
      LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey bug15Sd1.remoteIdentityPublic = .ok remoteIk ∧
      bug15ProtocolOps.trExtract bug15Sd1
        (LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.isSameAccountBool localIk lName remoteIk rName) = .ok tr ∧
      (tr.ratchet.findReceiverChainKey bug15Sm.senderRatchetKey).toOption = some (some ck) ∧
      bug15Sm.counter < ck.index ∧
      tr.ratchet.receiverChains.findIdx? (fun c => c.senderRatchetKey == bug15Sm.senderRatchetKey) = some idx ∧
      tr.ratchet.receiverChains[idx]? = some rc ∧
      rc.messageKeys = mk0 :: mksTail ∧
      mk0.counter = bug15Sm.counter ∧
      1 ≤ mk0.seed.length ∧ mk0.seed.length ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ ∧
      VerifiedLibraries.Mallocng.Pure.mallocPhysCost mk0.seed.length ≤ bug15ProtocolOps.consumeMkPhys ∧
      VerifiedLibraries.Mallocng.Pure.mallocSlotsCost mk0.seed.length ≤ bug15ProtocolOps.consumeMkSlots ∧
      bug15ProtocolOps.consumeMkEval realCrypto.F bug15Sm.senderRatchetKey ck bug15Sm.counter .whisper tr.ratchet =
        (.ok mk0, tr.ratchet) ∧
      bug15ProtocolOps.spqrRecvTerminates tr.pqrState bug15Sm.pqRatchet ∧
      recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) tr.pqrState bug15Sm.pqRatchet =
        .ok spqrOut ∧
      CryptoVerification.LibsignalSpqrV1.recvKeyToSalt? spqrOut.key = some salt ∧
      spqrOut.state = tr.pqrState ∧
      bug15Sm.verifyMacWithAddresses realCrypto.F
        (LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.serializeProtocolAddresses
          CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse
          rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32))
        tr.remoteIdentityKey tr.localIdentityKey
        (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.evalMkgGenerateKeys realCrypto.F (.seed mk0) salt).macKey = true ∧
      CryptoGames.LibsignalSession.aesCbcDecrypt CryptoGames.AES256.aes256Dec
        (CryptoVerification.LibsignalAesCbc.bytesToKey
          (keyToBytes32 (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.evalMkgGenerateKeys
            realCrypto.F (.seed mk0) salt).cipherKey))
        (CryptoGames.CBC.bytesToBlock
          (CryptoGames.CBC.blockToBytesLE
            (LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.evalMkgGenerateKeys
              realCrypto.F (.seed mk0) salt).iv))
        bug15Sm.ciphertext = some pt := by
  intro rName rDev lName lDev
  have hpair := validAddressPair_partyAddress
  have hlaws := cliProtocolFullLawsFor_holds
  obtain ⟨pA, ephA, ck2, hR1, _, hck2_idx, hmkg0_ctr, hmkg0_len, hsess1⟩ := bug15_g1_spec
  have hR1for : ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B)
      baseMeA baseXA bug15G1 :=
    reachablePqxdhSessionFor_partyAddress_iff.mpr hR1
  have hcl := reachPqFor_senderChainClamped hR1for
  set rs1 : RatchetState :=
    ⟨pA.1, some ⟨ephA, ⟨pA.2, 0#32⟩⟩, [⟨baseSpkPub, some ck2, [bug15Mkg0]⟩], 0#32, 25000⟩
  set tr1 : TripleRatchet Bytes := ⟨rs1, bug15SpqrState1, baseIdA, baseIdB⟩
  have hloc_dec : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey
      bug15Sd1.localIdentityPublic = .ok baseIdA := by
    dsimp only [bug15Sd1, ProtoSessionData.ofSession, pqSessionOf]; rw [hsess1]; exact decodeIdentityKey_serialize baseIdA
  have hrem_ne : bug15Sd1.remoteIdentityPublic.isEmpty = false := by
    dsimp only [bug15Sd1, ProtoSessionData.ofSession, pqSessionOf]; rw [hsess1]; rfl
  have hrem_dec : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey
      bug15Sd1.remoteIdentityPublic = .ok baseIdB := by
    dsimp only [bug15Sd1, ProtoSessionData.ofSession, pqSessionOf]; rw [hsess1]; exact decodeIdentityKey_serialize baseIdB
  have hself_f : LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.isSameAccountBool
      baseIdA lName baseIdB rName = false :=
    LibsignalBinary.Proofs.Cli.MainBridge2.isSameAccountBool_validPair hpair .A baseIdA baseIdB
  have htr_ext : bug15ProtocolOps.trExtract bug15Sd1 false = .ok tr1 := by
    dsimp only [bug15ProtocolOps, bug15Sd1]
    rw [hlaws.trExtract_false baseXA bug15G1 hcl, hsess1]; rfl
  have hsm_ek : bug15Sm.senderRatchetKey = baseSpkPub := rfl
  have hsm_ctr : bug15Sm.counter = 0#32 := rfl
  have hsm_pq : bug15Sm.pqRatchet = spqrMsgGreater := rfl
  have hfind1 : rs1.findReceiverChainKey baseSpkPub = .ok (some ck2) := by
    unfold RatchetState.findReceiverChainKey RatchetState.findReceiverChainIndex; simp [rs1]
  have hfi : rs1.findReceiverChainIndex baseSpkPub = some 0 := by
    unfold RatchetState.findReceiverChainIndex; simp [rs1]
  have hbug_cmk : bug15ConsumeMk realCrypto.F baseSpkPub ck2 0#32 .whisper rs1 = (.ok bug15Mkg0, rs1) := by
    unfold bug15ConsumeMk
    have hlt : 0#32 < ck2.index := by rw [hck2_idx]; decide
    simp only [hlt, ↓reduceIte]; unfold bug15PeekSkippedKey
    have hctr : (bug15Mkg0.counter == 0#32) = true := by rw [hmkg0_ctr]; decide
    simp only [mut_exec_bind, show (get : Mut RatchetState _).exec rs1 = (.ok rs1, rs1) from rfl,
      hfi, rs1, List.getElem?_cons_zero, List.findIdx?_cons, hctr, ↓reduceIte]; rfl
  have hser_addr := LibsignalBinary.Proofs.Cli.MainBridge5.serializeAddrs_expected_for
    realPEParams (partyAddress .A) (partyAddress .B) hpair .A
  dsimp only [LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty, Party.other] at hser_addr
  refine ⟨baseIdA, baseIdB, tr1, ck2, 0, ⟨baseSpkPub, some ck2, [bug15Mkg0]⟩, bug15Mkg0, [],
    { key := some [], state := bug15SpqrState1 }, none, [0x41#8],
    hloc_dec, hrem_ne, hrem_dec, by rw [hself_f]; exact htr_ext,
    by rw [hsm_ek]; dsimp only [tr1]; rw [hfind1]; rfl,
    by rw [hsm_ctr, hck2_idx]; decide,
    by rw [hsm_ek]; dsimp only [tr1, rs1]; simp,
    rfl, rfl, by rw [hmkg0_ctr, hsm_ctr],
    by omega, by rw [hmkg0_len]; unfold VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ; decide,
    by rw [hmkg0_len]; unfold bug15ProtocolOps cliProtocolOps; decide,
    by rw [hmkg0_len]; unfold bug15ProtocolOps cliProtocolOps; decide,
    by rw [hsm_ek, hsm_ctr]; exact hbug_cmk,
    ⟨rfl, hsm_pq⟩, by rw [hsm_pq]; exact spqrRecv_state1_greater bug15Pqr0,
    by decide, rfl, ?_, ?_⟩
  · dsimp only [rName, rDev, lName, lDev]; rw [hser_addr]
    exact mkWhisperMsg_verifyMac baseSpkPub 0#32 0#32 bug15Mkg0 [0x41#8] baseIdB baseIdA _
  · rw [LibsignalBinary.Proofs.Cli.MainBridge5.bytesToKey_keyToBytes32,
      CryptoGames.CBC.bytesToBlock_blockToBytesLE]
    exact mkWhisperMsg_cbcDec baseSpkPub 0#32 0#32 bug15Mkg0 [0x41#8] baseIdB baseIdA

end BugInjection.Proofs.Computational.SynSkipKey.Bug15Witness
