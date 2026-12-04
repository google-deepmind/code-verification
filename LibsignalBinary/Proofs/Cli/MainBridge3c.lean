/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.Spec
public import LibsignalBinary.Proofs.Cli.AddressParamDefs
public import LibsignalBinary.Proofs.Cli.HandshakeInitiate0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.ConsumeMessageKey.ModelDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap

/-! # Session-Data Boundedness & `ChainsOk` Preservation Helpers (`Cli.MainBridge3c`)
Proves `SessionDataBounded`, `SessionDataParts`, and `RcsSeedInv` preservation across session
constructors, `evalDhRatchetStep`, `consumeMessageKey`, and `evalTryDecryptWithState` for
[LibsignalBinary](../../../README.md). -/

set_option autoImplicit false
public section
namespace LibsignalBinary.Proofs.Cli.MainBridge3c

open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.Ratchet (messageKeySeed)
open CryptoGames.LibsignalSession (ShaCompress SignalProtocolError PublicKey IdentityKey KeyPair
  ChainKey MessageKeyGenerator ReceiverChain RatchetState MessageType SignalMessage
  OutgoingTripleRatchet TripleRatchet GhostState Mut liftE maxMessageKeys initializeRecipientSession)
open CryptoVerification.SessionModel (ChainsOk)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrDeps spqrHkdfWith spqrV1 toSpqrModel recv
  recvKeyToSalt? length_hmacWith)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.E2E (PEParams LocalIdentity RecordExtras PreKeyMessageFields
  ReachablePqxdhSession responderRecordExtras pqxdhSpqrSession)
open CryptoVerification.SignalSession (Address)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (TopStateTight
  topStateTight_length_le topStateTight_init topStateTight_recv)
open LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap (ReachablePqxdhSessionWithAddrs
  pqxdhSessionParamsWithAddrs reachPqWithAddrs_invCli reachPqWithAddrs_pqLength_le_286196)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (ReachablePqxdhSessionFor serializedAddressesFor
  pqxdhSessionParamsFor reachablePqxdhSessionFor_partyAddress_iff)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoMessageKeyData ProtoChainKeyData
  ProtoChainData ProtoPendingPreKeyData ProtoPendingKyberData ProtoSessionData)
open LibsignalBinary.Proofs.Cli.Spec (pqSessionOf)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PreKeyBundleData)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (applyOtrChain applyOtrProto applyTrProto)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (initBuildSessionState)
open LibsignalBinary.Proofs.Cli.RatchetDefs (mallocPhysCost_le_linear mallocSlotsCost_le_const
  vecU8ClonePhysCost vecU8CloneSlotsCost optChainKeyClonePhysCost optChainKeyCloneSlotsCost
  optPendingPreKeyClonePhysCost optPendingPreKeyCloneSlotsCost optPendingKyberClonePhysCost
  optPendingKyberCloneSlotsCost amortizedVecClonePhys amortizedVecCloneSlots amortizedMkClonePhys
  amortizedMkCloneSlots amortizedMkSliceClonePhys amortizedMkSliceCloneSlots amortizedVecMkClonePhys
  amortizedVecMkCloneSlots amortizedProtoChainClonePhys amortizedProtoChainCloneSlots
  amortizedOptChainClonePhys amortizedOptChainCloneSlots amortizedChainSliceClonePhys
  amortizedChainSliceCloneSlots amortizedVecChainClonePhys amortizedVecChainCloneSlots
  amortizedSessionClonePhysCost amortizedSessionCloneSlotsCost ProtoMessageKeyCloneBounded
  ProtoChainCloneBounded SessionStructureCloneBounded)

/-! ## 1. `SessionDataBounded`, `SessionDataParts`, & `RcsSeedInv` -/

/-- Structural and clone-budget invariant on `ProtoSessionData` sufficient for
`PoolSerializeBounded`, `ArchiveCurrBounded`, `PromoteMatchingBounded`, and `SessionTargetReady`. -/
@[expose] def SessionDataBounded (sd : ProtoSessionData) : Prop :=
  SessionStructureCloneBounded sd ∧ amortizedSessionClonePhysCost sd ≤ 33554432 ∧
  amortizedSessionCloneSlotsCost sd ≤ 16384 ∧ sd.pqRatchetState.length ≤ 286196 ∧
  sd.localIdentityPublic.length ≤ 64 ∧ sd.remoteIdentityPublic.length ≤ 64 ∧
  sd.rootKey.length ≤ 64 ∧ sd.aliceBaseKey.length ≤ 64 ∧ sd.receiverChains.length ≤ 5 ∧
  (∀ ch ∈ sd.receiverChains,
    ch.senderRatchetKey.length ≤ 64 ∧ ch.senderRatchetKeyPrivate.length ≤ 64 ∧
    (∀ ck, ch.chainKey = some ck → ck.key.length ≤ 64) ∧ ch.messageKeys.length ≤ 2000 ∧
    ∀ mk ∈ ch.messageKeys, mk.cipherKey = [] ∧ mk.macKey = [] ∧ mk.iv = [] ∧ mk.seed.length ≤ 64) ∧
  (∀ ch, sd.senderChain = some ch →
    ch.senderRatchetKey.length ≤ 64 ∧ ch.senderRatchetKeyPrivate.length ≤ 64 ∧
    (∀ ck, ch.chainKey = some ck → ck.key.length ≤ 64) ∧ ch.messageKeys = []) ∧
  (∀ p, sd.pendingPreKey = some p → p.baseKey.length ≤ 64) ∧
  (∀ k, sd.pendingKyberPreKey = some k → k.ciphertext.length ≤ 2048)

/-- Receiver-chain list invariant tracking `≤ 5` chains, `≤ 2000` keys per chain, and 32-byte seeds. -/
@[expose] def RcsSeedInv (cs : List ReceiverChain) : Prop :=
  cs.length ≤ 5 ∧ ∀ rc ∈ cs, rc.messageKeys.length ≤ 2000 ∧ ∀ mk ∈ rc.messageKeys, mk.seed.length = 32

theorem chainsOk_of_rcsSeedInv {rs : RatchetState} (h : RcsSeedInv rs.receiverChains) :
    ChainsOk rs := fun rc hrc =>
  ⟨(h.2 rc hrc).1, fun k hk hnil => by have h32 := (h.2 rc hrc).2 k hk; rw [hnil] at h32; simp at h32⟩

/-- Exact field-shape witness implying `SessionDataBounded` across all session constructors. -/
@[expose] def SessionDataParts (sd : ProtoSessionData) : Prop :=
  sd.localIdentityPublic.length = 33 ∧ sd.remoteIdentityPublic.length = 33 ∧
  sd.rootKey.length = 32 ∧ sd.aliceBaseKey.length = 33 ∧ sd.pqRatchetState.length ≤ 286196 ∧
  (∀ sc, sd.senderChain = some sc →
    (sc.senderRatchetKey.length = 0 ∨ sc.senderRatchetKey.length = 33) ∧
    (sc.senderRatchetKeyPrivate.length = 0 ∨ sc.senderRatchetKeyPrivate.length = 32) ∧
    (∀ ck, sc.chainKey = some ck → ck.key.length = 32) ∧ sc.messageKeys = []) ∧
  (∃ rcs : List ReceiverChain,
    sd.receiverChains = rcs.map ProtoChainData.ofReceiverChain ∧ RcsSeedInv rcs) ∧
  (∀ p, sd.pendingPreKey = some p → p.baseKey.length = 33) ∧
  (∀ k, sd.pendingKyberPreKey = some k → k.ciphertext.length = 1569)

theorem archiveCurrBounded_of_sessionDataBounded {pops : CliProtocolModelOps} {sd : ProtoSessionData}
    (harch : ∀ s : ProtoSessionData,
      s.pqRatchetState.length ≤ 300000 ∧
      s.localIdentityPublic.length ≤ 64 ∧ s.remoteIdentityPublic.length ≤ 64 ∧
      s.rootKey.length ≤ 64 ∧ s.aliceBaseKey.length ≤ 64 ∧ s.receiverChains.length ≤ 5 ∧
      (∀ ch ∈ s.receiverChains,
        ch.senderRatchetKey.length ≤ 64 ∧ ch.senderRatchetKeyPrivate.length ≤ 64 ∧
        ch.messageKeys.length ≤ 2000 ∧
        ∀ mk ∈ ch.messageKeys,
          mk.cipherKey.length ≤ 64 ∧ mk.macKey.length ≤ 64 ∧
          mk.iv.length ≤ 64 ∧ mk.seed.length ≤ 64) ∧
      (∀ ch, s.senderChain = some ch →
        ch.senderRatchetKey.length ≤ 64 ∧ ch.senderRatchetKeyPrivate.length ≤ 64 ∧
        ch.messageKeys.length ≤ 2000 ∧
        ∀ mk ∈ ch.messageKeys,
          mk.cipherKey.length ≤ 64 ∧ mk.macKey.length ≤ 64 ∧
          mk.iv.length ≤ 64 ∧ mk.seed.length ≤ 64) ∧
      (∀ p, s.pendingPreKey = some p → p.baseKey.length ≤ 64) ∧
      (∀ k, s.pendingKyberPreKey = some k → k.ciphertext.length ≤ 2048) →
      pops.archiveCurrBounded (some s))
    (hb : SessionDataBounded sd) :
    pops.archiveCurrBounded (some sd) := by
  rcases hb with ⟨_, _, _, hpq, hl1, hl2, hl3, hl4, hrc5, hrcs, hsc, hpp, hpk⟩
  refine harch sd ⟨by omega, hl1, hl2, hl3, hl4, hrc5, ?_, ?_, hpp, hpk⟩
  · intro ch hch; obtain ⟨a, b, _, d, emk⟩ := hrcs ch hch
    refine ⟨a, b, d, fun mk hmk => ?_⟩
    obtain ⟨c1, c2, c3, c4⟩ := emk mk hmk
    exact ⟨by simp [c1], by simp [c2], by simp [c3], c4⟩
  · intro ch hch; obtain ⟨a, b, _, dmks⟩ := hsc ch hch
    exact ⟨a, b, by simp [dmks], fun _ h => by rw [dmks] at h; cases h⟩

private theorem mkSlice_clone_bounds (mks : List MessageKeyGenerator)
    (hlen : ∀ mk ∈ mks, mk.seed.length = 32) :
    (∀ pm ∈ mks.map ProtoMessageKeyData.ofGenerator, ProtoMessageKeyCloneBounded pm) ∧
    amortizedMkSliceClonePhys (mks.map ProtoMessageKeyData.ofGenerator) = 2048 * mks.length ∧
    amortizedMkSliceCloneSlots (mks.map ProtoMessageKeyData.ofGenerator) = mks.length := by
  induction mks with
  | nil => exact ⟨(fun _ h => nomatch h), rfl, rfl⟩
  | cons mk rest ih =>
    have h32 := hlen mk (List.mem_cons_self ..)
    obtain ⟨ih_b, ih_p, ih_s⟩ := ih fun x hx => hlen x (List.mem_cons_of_mem _ hx)
    have h0_p : amortizedVecClonePhys [] = 0 := rfl
    have h32_p : amortizedVecClonePhys mk.seed = 2048 := by unfold amortizedVecClonePhys; rw [h32]; decide
    have h0_s : amortizedVecCloneSlots [] = 0 := rfl
    have h32_s : amortizedVecCloneSlots mk.seed = 1 := by unfold amortizedVecCloneSlots; rw [h32]; decide
    refine ⟨fun pm hpm => ?_, ?_, ?_⟩
    · rw [List.map_cons, List.mem_cons] at hpm
      rcases hpm with rfl | hmem
      · unfold ProtoMessageKeyCloneBounded ProtoMessageKeyData.ofGenerator MAX_MALLOC_REQ
        dsimp only; rw [h32]; decide
      · exact ih_b pm hmem
    · simp only [List.map_cons, amortizedMkSliceClonePhys, amortizedMkClonePhys,
        ProtoMessageKeyData.ofGenerator, h0_p, h32_p, ih_p, List.length_cons]; omega
    · simp only [List.map_cons, amortizedMkSliceCloneSlots, amortizedMkCloneSlots,
        ProtoMessageKeyData.ofGenerator, h0_s, h32_s, ih_s, List.length_cons]; omega

private theorem recvChains_clone_bounds (rcs : List ReceiverChain)
    (hinv : ∀ rc ∈ rcs, rc.messageKeys.length ≤ 2000 ∧ ∀ mk ∈ rc.messageKeys, mk.seed.length = 32) :
    (∀ ch ∈ rcs.map ProtoChainData.ofReceiverChain, ProtoChainCloneBounded ch) ∧
    amortizedChainSliceClonePhys (rcs.map ProtoChainData.ofReceiverChain) ≤ 5650608 * rcs.length ∧
    amortizedChainSliceCloneSlots (rcs.map ProtoChainData.ofReceiverChain) ≤ 2192 * rcs.length := by
  induction rcs with
  | nil => exact ⟨(fun _ h => nomatch h), Nat.zero_le _, Nat.zero_le _⟩
  | cons rc rest ih =>
    obtain ⟨hmk_len, hmk_seed⟩ := hinv rc (List.mem_cons_self ..)
    obtain ⟨ih_b, ih_p, ih_s⟩ := ih fun x hx => hinv x (List.mem_cons_of_mem _ hx)
    obtain ⟨hmb, hmp, hms⟩ := mkSlice_clone_bounds rc.messageKeys hmk_seed
    have hsrk_len : rc.senderRatchetKey.serialize.length = 33 := by simp [PublicKey.serialize]
    have hm32 : mallocPhysCost 32 = 132608 := by decide
    have hm33 : mallocPhysCost 33 = 132656 := by decide
    have hv_sl : ∀ bs, vecU8CloneSlotsCost bs ≤ 64 := fun bs => by
      unfold vecU8CloneSlotsCost; split <;> [exact Nat.zero_le _; exact mallocSlotsCost_le_const _]
    have hcb : ProtoChainCloneBounded (.ofReceiverChain rc) := by
      unfold ProtoChainCloneBounded ProtoChainData.ofReceiverChain; dsimp only
      refine ⟨by unfold MAX_MALLOC_REQ; omega, by unfold MAX_MALLOC_REQ; simp, ?_,
        by rw [List.length_map]; unfold MAX_MALLOC_REQ; omega, hmb⟩
      cases rc.chainKey with
      | none => trivial
      | some ck =>
        dsimp only [Option.map, ProtoChainKeyData.ofChainKey]
        have hk32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
        rw [hk32]; unfold MAX_MALLOC_REQ; decide
    have hcp : amortizedProtoChainClonePhys (.ofReceiverChain rc) ≤ 5650608 := by
      unfold amortizedProtoChainClonePhys ProtoChainData.ofReceiverChain; dsimp only
      have hp_srk : vecU8ClonePhysCost rc.senderRatchetKey.serialize = 132656 := by
        unfold vecU8ClonePhysCost; rw [hsrk_len]; simp [hm33]
      have hp_priv : vecU8ClonePhysCost [] = 0 := rfl
      have hp_ck : optChainKeyClonePhysCost (rc.chainKey.map .ofChainKey) ≤ 132608 := by
        cases rc.chainKey with
        | none => exact Nat.zero_le _
        | some ck =>
          dsimp only [Option.map, optChainKeyClonePhysCost, ProtoChainKeyData.ofChainKey]
          have hk32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
          unfold vecU8ClonePhysCost; rw [hk32]; simp [hm32]
      have hp_mks : amortizedVecMkClonePhys (rc.messageKeys.map .ofGenerator) ≤ 5385344 := by
        unfold amortizedVecMkClonePhys; rw [List.length_map, hmp]
        split <;> [exact Nat.zero_le _; (have := mallocPhysCost_le_linear (104 * rc.messageKeys.length); omega)]
      omega
    have hcs : amortizedProtoChainCloneSlots (.ofReceiverChain rc) ≤ 2192 := by
      unfold amortizedProtoChainCloneSlots ProtoChainData.ofReceiverChain; dsimp only
      have hs_ck : optChainKeyCloneSlotsCost (rc.chainKey.map .ofChainKey) ≤ 64 := by
        cases rc.chainKey <;> [exact Nat.zero_le _; exact hv_sl _]
      have hs_mks : amortizedVecMkCloneSlots (rc.messageKeys.map .ofGenerator) ≤ 2064 := by
        unfold amortizedVecMkCloneSlots; rw [List.length_map, hms]
        split <;> [exact Nat.zero_le _; (have := mallocSlotsCost_le_const (104 * rc.messageKeys.length); omega)]
      have := hv_sl rc.senderRatchetKey.serialize; have : vecU8CloneSlotsCost [] = 0 := rfl; omega
    refine ⟨fun ch hch => by rw [List.map_cons, List.mem_cons] at hch; exact hch.elim (· ▸ hcb) (ih_b ch),
      by simp only [List.map_cons, amortizedChainSliceClonePhys, List.length_cons]; omega,
      by simp only [List.map_cons, amortizedChainSliceCloneSlots, List.length_cons]; omega⟩

theorem sessionDataBounded_of_parts {sd : ProtoSessionData} (hp : SessionDataParts sd) :
    SessionDataBounded sd := by
  rcases hp with ⟨hloc, hrem, hrk, habk, hpq, hsc_p, ⟨rcs, hrcs_eq, hrcs_len, hrcs_inv⟩, hpp_p, hpk_p⟩
  have hm32 : mallocPhysCost 32 = 132608 := by decide
  have hm33 : mallocPhysCost 33 = 132656 := by decide
  have hm1569 : mallocPhysCost 1569 = 206384 := by decide
  have hv_sl : ∀ bs, vecU8CloneSlotsCost bs ≤ 64 := fun bs => by
    unfold vecU8CloneSlotsCost; split <;> [exact Nat.zero_le _; exact mallocSlotsCost_le_const _]
  obtain ⟨hrc_b, hrc_p, hrc_s⟩ := recvChains_clone_bounds rcs hrcs_inv
  have hsc : (match sd.senderChain with | none => True | some ch => ProtoChainCloneBounded ch) ∧
      amortizedOptChainClonePhys sd.senderChain ≤ 397872 ∧
      amortizedOptChainCloneSlots sd.senderChain ≤ 192 := by
    cases hsc0 : sd.senderChain with
    | none => exact ⟨trivial, Nat.zero_le _, Nat.zero_le _⟩
    | some sc =>
      obtain ⟨hs1, hs2, hsck, hsmk⟩ := hsc_p sc hsc0
      have hp1 : vecU8ClonePhysCost sc.senderRatchetKey ≤ 132656 := by
        unfold vecU8ClonePhysCost; rcases hs1 with h0 | h33 <;> [ (rw [h0]; decide) ; (rw [h33]; simp [hm33]) ]
      have hp2 : vecU8ClonePhysCost sc.senderRatchetKeyPrivate ≤ 132608 := by
        unfold vecU8ClonePhysCost; rcases hs2 with h0 | h32 <;> [ (rw [h0]; decide) ; (rw [h32]; simp [hm32]) ]
      have hp3 : optChainKeyClonePhysCost sc.chainKey ≤ 132608 ∧
          (match sc.chainKey with | none => True | some ck => ck.key.length ≤ MAX_MALLOC_REQ) ∧
          optChainKeyCloneSlotsCost sc.chainKey ≤ 64 := by
        cases hck : sc.chainKey with
        | none => exact ⟨Nat.zero_le _, trivial, Nat.zero_le _⟩
        | some ck =>
          have hk32 := hsck ck hck
          refine ⟨by dsimp only [optChainKeyClonePhysCost]; unfold vecU8ClonePhysCost; rw [hk32]; simp [hm32],
            by dsimp only; rw [hk32]; unfold MAX_MALLOC_REQ; decide, hv_sl ck.key⟩
      have := hv_sl sc.senderRatchetKey; have := hv_sl sc.senderRatchetKeyPrivate
      refine ⟨⟨by unfold MAX_MALLOC_REQ; rcases hs1 with h | h <;> omega,
        by unfold MAX_MALLOC_REQ; rcases hs2 with h | h <;> omega,
        hp3.2.1, by rw [hsmk]; simp, (fun _ h => by rw [hsmk] at h; cases h)⟩,
        by dsimp only [amortizedOptChainClonePhys, amortizedProtoChainClonePhys, amortizedVecMkClonePhys]; rw [hsmk]; simp; omega,
        by dsimp only [amortizedOptChainCloneSlots, amortizedProtoChainCloneSlots, amortizedVecMkCloneSlots]; rw [hsmk]; simp; have := hp3.2.2; omega⟩
  have hppk : (match sd.pendingPreKey with | none => True | some p => p.baseKey.length ≤ MAX_MALLOC_REQ) ∧
      optPendingPreKeyClonePhysCost sd.pendingPreKey ≤ 132656 ∧
      optPendingPreKeyCloneSlotsCost sd.pendingPreKey ≤ 64 := by
    cases hp0 : sd.pendingPreKey with
    | none => exact ⟨trivial, Nat.zero_le _, Nat.zero_le _⟩
    | some p =>
      have hl := hpp_p p hp0
      exact ⟨by unfold MAX_MALLOC_REQ; omega,
        by dsimp only [optPendingPreKeyClonePhysCost]; unfold vecU8ClonePhysCost; rw [hl]; simp [hm33], hv_sl _⟩
  have hpkpk : (match sd.pendingKyberPreKey with | none => True | some p => p.ciphertext.length ≤ MAX_MALLOC_REQ) ∧
      optPendingKyberClonePhysCost sd.pendingKyberPreKey ≤ 206384 ∧
      optPendingKyberCloneSlotsCost sd.pendingKyberPreKey ≤ 64 := by
    cases hk0 : sd.pendingKyberPreKey with
    | none => exact ⟨trivial, Nat.zero_le _, Nat.zero_le _⟩
    | some k =>
      have hl := hpk_p k hk0
      exact ⟨by unfold MAX_MALLOC_REQ; omega,
        by dsimp only [optPendingKyberClonePhysCost]; unfold vecU8ClonePhysCost; rw [hl]; simp [hm1569], hv_sl _⟩
  refine ⟨⟨by unfold MAX_MALLOC_REQ; omega, by unfold MAX_MALLOC_REQ; omega, by unfold MAX_MALLOC_REQ; omega,
    hsc.1, by rw [hrcs_eq, List.length_map]; unfold MAX_MALLOC_REQ; omega,
    by rw [hrcs_eq]; exact hrc_b, hppk.1, hpkpk.1,
    by unfold MAX_MALLOC_REQ; omega, by unfold MAX_MALLOC_REQ; omega⟩,
    ?_, ?_, hpq, by omega, by omega, by omega, by omega,
    by rw [hrcs_eq, List.length_map]; exact hrcs_len, ?_, ?_,
    fun p hp0 => by have := hpp_p p hp0; omega,
    fun k hk0 => by have := hpk_p k hk0; omega⟩
  · unfold amortizedSessionClonePhysCost
    have : vecU8ClonePhysCost sd.localIdentityPublic = 132656 := by unfold vecU8ClonePhysCost; rw [hloc]; simp [hm33]
    have : vecU8ClonePhysCost sd.remoteIdentityPublic = 132656 := by unfold vecU8ClonePhysCost; rw [hrem]; simp [hm33]
    have : vecU8ClonePhysCost sd.rootKey = 132608 := by unfold vecU8ClonePhysCost; rw [hrk]; simp [hm32]
    have : vecU8ClonePhysCost sd.aliceBaseKey = 132656 := by unfold vecU8ClonePhysCost; rw [habk]; simp [hm33]
    have : vecU8ClonePhysCost sd.pqRatchetState ≤ 1367540 := by
      unfold vecU8ClonePhysCost; split <;> [exact Nat.zero_le _; (have := mallocPhysCost_le_linear sd.pqRatchetState.length; omega)]
    have : amortizedVecChainClonePhys sd.receiverChains ≤ 29334904 := by
      rw [hrcs_eq]; unfold amortizedVecChainClonePhys; rw [List.length_map]
      split <;> [exact Nat.zero_le _; (have := mallocPhysCost_le_linear (104 * rcs.length); omega)]
    have := hsc.2.1; have := hppk.2.1; have := hpkpk.2.1; omega
  · unfold amortizedSessionCloneSlotsCost
    have : amortizedVecChainCloneSlots sd.receiverChains ≤ 11024 := by
      rw [hrcs_eq]; unfold amortizedVecChainCloneSlots; rw [List.length_map]
      split <;> [exact Nat.zero_le _; (have := mallocSlotsCost_le_const (104 * rcs.length); omega)]
    have := hv_sl sd.localIdentityPublic; have := hv_sl sd.remoteIdentityPublic; have := hv_sl sd.rootKey
    have := hv_sl sd.aliceBaseKey; have := hv_sl sd.pqRatchetState
    have := hsc.2.2; have := hppk.2.2; have := hpkpk.2.2; omega
  · intro ch hch
    rw [hrcs_eq, List.mem_map] at hch
    rcases hch with ⟨rc, hrc, rfl⟩
    obtain ⟨hml, hms⟩ := hrcs_inv rc hrc
    dsimp only [ProtoChainData.ofReceiverChain]
    have hsrk : rc.senderRatchetKey.serialize.length = 33 := by simp [PublicKey.serialize]
    refine ⟨by omega, by simp, fun ck hck => ?_, by rw [List.length_map]; exact hml, fun mk hmk => ?_⟩
    · cases hrc_ck : rc.chainKey with
      | none => simp [hrc_ck] at hck
      | some rck =>
        rw [hrc_ck] at hck; injection hck with hck'; subst hck'
        dsimp only [ProtoChainKeyData.ofChainKey]
        have hk32 : (keyToBytes32 rck.key).length = 32 := by simp [keyToBytes32]
        omega
    · rw [List.mem_map] at hmk
      rcases hmk with ⟨g, hg, rfl⟩
      have hs32 := hms g hg
      exact ⟨rfl, rfl, rfl, by dsimp only [ProtoMessageKeyData.ofGenerator]; omega⟩
  · intro ch hch
    obtain ⟨hs1, hs2, hsck, hsmk⟩ := hsc_p ch hch
    exact ⟨by rcases hs1 with h | h <;> omega, by rcases hs2 with h | h <;> omega,
      fun ck hck => by have := hsck ck hck; omega, hsmk⟩

/-! ## 2. `ChainsOk` & `RcsSeedInv` Preservation Across `evalDhRatchetStep` & `consumeMessageKey` -/

private theorem mem_drop_imp_mem {α : Type} : ∀ (n : Nat) (l : List α) (y : α), y ∈ l.drop n → y ∈ l
  | 0, _, _, h => h
  | _ + 1, [], _, h => by cases h
  | n + 1, _ :: xs, y, h => List.mem_cons_of_mem _ (mem_drop_imp_mem n xs y h)

private theorem hsEvalDhRatchetStep_mem {pops : CliProtocolModelOps} {rs rs1 : RatchetState}
    {theirEk : PublicKey} {tape : List (BitVec 8)} {ck : ChainKey}
    (hstep : HandshakeTryDecrypt0.evalDhRatchetStep pops rs theirEk tape = some (rs1, ck)) :
    rs1.receiverChains.length ≤ 5 ∧
    ∀ rc ∈ rs1.receiverChains, rc ∈ rs.receiverChains ∨ rc.messageKeys = [] := by
  unfold HandshakeTryDecrypt0.evalDhRatchetStep at hstep
  rcases hsc : rs.senderChain with _ | oldSc
  · rw [hsc] at hstep; cases hstep
  · rw [hsc] at hstep; dsimp only at hstep
    rcases hc1 : pops.createChainEval (keyToBytes32 rs.rootKey) theirEk oldSc.ratchetKey.privateKey with _ | ⟨rk1Bs, recvCk⟩
    · rw [hc1] at hstep; cases hstep
    · rw [hc1] at hstep; dsimp only at hstep
      rw [dite_eq_iff] at hstep
      rcases hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
      · rcases hc2 : pops.createChainEval rk1Bs theirEk _ with _ | ⟨rk2Bs, sendCk⟩
        · rw [hc2] at hstep; cases hstep
        · rw [hc2] at hstep; dsimp only at hstep
          injection hstep with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩; dsimp only
          refine ⟨by rw [List.length_drop]; omega, fun rc hrc => ?_⟩
          have hm := mem_drop_imp_mem _ _ rc hrc; rw [List.mem_append, List.mem_singleton] at hm
          exact hm.elim Or.inl fun he => Or.inr (by rw [he])
      · cases hstep

private theorem ratEvalDhRatchetStep_mem {pops : CliProtocolModelOps} {rs rs1 : RatchetState}
    {theirEk : PublicKey} {tape : List (BitVec 8)} {ck : ChainKey}
    (hstep : RatchetDefs.evalDhRatchetStep pops rs theirEk tape = some (rs1, ck)) :
    rs1.receiverChains.length ≤ 5 ∧
    ∀ rc ∈ rs1.receiverChains, rc ∈ rs.receiverChains ∨ rc.messageKeys = [] := by
  unfold RatchetDefs.evalDhRatchetStep at hstep
  rcases hsc : rs.senderChain with _ | oldSc
  · rw [hsc] at hstep; cases hstep
  · rw [hsc] at hstep; dsimp only at hstep
    rcases hc1 : pops.createChainEval (keyToBytes32 rs.rootKey) theirEk oldSc.ratchetKey.privateKey with _ | ⟨rk1Bs, recvCk⟩
    · rw [hc1] at hstep; cases hstep
    · rw [hc1] at hstep; dsimp only at hstep
      rw [dite_eq_iff] at hstep
      rcases hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
      · rcases hc2 : pops.createChainEval rk1Bs theirEk _ with _ | ⟨rk2Bs, sendCk⟩
        · rw [hc2] at hstep; cases hstep
        · rw [hc2] at hstep; dsimp only at hstep
          injection hstep with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩; dsimp only
          refine ⟨by rw [List.length_drop]; omega, fun rc hrc => ?_⟩
          have hm := mem_drop_imp_mem _ _ rc hrc; rw [List.mem_append, List.mem_singleton] at hm
          exact hm.elim Or.inl fun he => Or.inr (by rw [he])
      · cases hstep

theorem chainsOk_of_hsEvalDhRatchetStep {pops : CliProtocolModelOps} {rs rs1 : RatchetState}
    {theirEk : PublicKey} {tape : List (BitVec 8)} {ck : ChainKey} (hok : ChainsOk rs)
    (hstep : HandshakeTryDecrypt0.evalDhRatchetStep pops rs theirEk tape = some (rs1, ck)) :
    rs1.receiverChains.length ≤ 5 ∧ ChainsOk rs1 := by
  obtain ⟨hl, hm⟩ := hsEvalDhRatchetStep_mem hstep
  exact ⟨hl, fun rc hrc => (hm rc hrc).elim (hok rc) fun he => ⟨by simp [he], (fun _ h => by rw [he] at h; cases h)⟩⟩

theorem rcsSeedInv_of_hsEvalDhRatchetStep {pops : CliProtocolModelOps} {rs rs1 : RatchetState}
    {theirEk : PublicKey} {tape : List (BitVec 8)} {ck : ChainKey} (hinv : RcsSeedInv rs.receiverChains)
    (hstep : HandshakeTryDecrypt0.evalDhRatchetStep pops rs theirEk tape = some (rs1, ck)) :
    RcsSeedInv rs1.receiverChains := by
  obtain ⟨hl, hm⟩ := hsEvalDhRatchetStep_mem hstep
  exact ⟨hl, fun rc hrc => (hm rc hrc).elim (hinv.2 rc) fun he => ⟨by simp [he], (fun _ h => by rw [he] at h; cases h)⟩⟩

theorem chainsOk_of_ratEvalDhRatchetStep {pops : CliProtocolModelOps} {rs rs1 : RatchetState}
    {theirEk : PublicKey} {tape : List (BitVec 8)} {ck : ChainKey} (hok : ChainsOk rs)
    (hstep : RatchetDefs.evalDhRatchetStep pops rs theirEk tape = some (rs1, ck)) :
    rs1.receiverChains.length ≤ 5 ∧ ChainsOk rs1 := by
  obtain ⟨hl, hm⟩ := ratEvalDhRatchetStep_mem hstep
  exact ⟨hl, fun rc hrc => (hm rc hrc).elim (hok rc) fun he => ⟨by simp [he], (fun _ h => by rw [he] at h; cases h)⟩⟩

theorem rcsSeedInv_of_ratEvalDhRatchetStep {pops : CliProtocolModelOps} {rs rs1 : RatchetState}
    {theirEk : PublicKey} {tape : List (BitVec 8)} {ck : ChainKey} (hinv : RcsSeedInv rs.receiverChains)
    (hstep : RatchetDefs.evalDhRatchetStep pops rs theirEk tape = some (rs1, ck)) :
    RcsSeedInv rs1.receiverChains := by
  obtain ⟨hl, hm⟩ := ratEvalDhRatchetStep_mem hstep
  exact ⟨hl, fun rc hrc => (hm rc hrc).elim (hinv.2 rc) fun he => ⟨by simp [he], (fun _ h => by rw [he] at h; cases h)⟩⟩

private theorem mem_set_or {α : Type} : ∀ (l : List α) (i : Nat) (v y : α), y ∈ l.set i v → y = v ∨ y ∈ l
  | [], _, _, _, h => by simp at h
  | _ :: xs, 0, v, y, h => (List.mem_cons.mp h).elim (Or.inl ·) fun hy => Or.inr (List.mem_cons_of_mem _ hy)
  | x :: xs, i + 1, v, y, h =>
    (List.mem_cons.mp h).elim (fun hy => Or.inr (hy ▸ List.mem_cons_self ..)) fun hy =>
      (mem_set_or xs i v y hy).elim Or.inl fun hm => Or.inr (List.mem_cons_of_mem x hm)

private theorem length_eraseIdx_le {α : Type} : ∀ (l : List α) (i : Nat), (l.eraseIdx i).length ≤ l.length
  | [], _ => le_refl 0
  | _ :: xs, 0 => Nat.le_succ xs.length
  | _ :: xs, i + 1 => Nat.succ_le_succ (length_eraseIdx_le xs i)

private theorem mem_of_mem_eraseIdx {α : Type} : ∀ (l : List α) (i : Nat) (y : α), y ∈ l.eraseIdx i → y ∈ l
  | [], _, _, h => h
  | _ :: _, 0, _, h => List.mem_cons_of_mem _ h
  | x :: xs, i + 1, y, h =>
    (List.mem_cons.mp h).elim (fun e => e ▸ List.mem_cons_self ..) fun hm =>
      List.mem_cons_of_mem x (mem_of_mem_eraseIdx xs i y hm)

private theorem mem_of_mem_dropLast {α : Type} : ∀ (l : List α) (y : α), y ∈ l.dropLast → y ∈ l
  | [], _, h => h
  | [_], _, h => by simp at h
  | x :: _ :: xs, y, h =>
    (List.mem_cons.mp h).elim (fun e => e ▸ List.mem_cons_self ..) fun hm =>
      List.mem_cons_of_mem x (mem_of_mem_dropLast (_ :: xs) y hm)

private theorem mut_exec_bind {σ α β : Type} (m : Mut σ α) (f : α → Mut σ β) (s : σ) :
    Mut.exec (m >>= f) s =
      match Mut.exec m s with | (.ok a, s') => Mut.exec (f a) s' | (.error e, s') => (.error e, s') := by
  cases h : m s with | mk r s' =>
    cases r <;> (simp [Mut.exec, h, bind, ExceptT.bind, ExceptT.mk, StateT.bind, ExceptT.bindCont,
      StateT.run, ExceptT.run]; try rfl)

private theorem mut_exec_pure {σ α : Type} (a : α) (s : σ) : Mut.exec (pure a : Mut σ α) s = (.ok a, s) := rfl
private theorem mut_exec_throw {σ α : Type} (e : SignalProtocolError) (s : σ) :
    Mut.exec (throw e : Mut σ α) s = (.error e, s) := rfl
private theorem mut_exec_get {σ : Type} (s : σ) : Mut.exec (get : Mut σ σ) s = (.ok s, s) := rfl
private theorem mut_exec_set {σ : Type} (s' s : σ) : Mut.exec (set s' : Mut σ Unit) s = (.ok (), s') := rfl
private theorem mut_exec_liftE {σ α : Type} (r : Except SignalProtocolError α) (s : σ) :
    Mut.exec (liftE r : Mut σ α) s = (r, s) := by cases r <;> rfl

private theorem advanceChain_rcsInv (F : ShaCompress) (their : PublicKey) (counter : BitVec 32) :
    ∀ (fuel : Nat) (ck ck' : ChainKey) (r r' : RatchetState), RcsSeedInv r.receiverChains →
      Mut.exec (RatchetState.advanceChain F their counter fuel ck) r = (.ok ck', r') →
      RcsSeedInv r'.receiverChains := by
  intro fuel ck ck' r r' hr h
  induction fuel generalizing ck r with
  | zero =>
    unfold RatchetState.advanceChain at h
    simp only [mut_exec_pure, Prod.mk.injEq] at h; rcases h with ⟨-, rfl⟩; exact hr
  | succ fuel ih =>
    unfold RatchetState.advanceChain at h
    by_cases hlt : ck.index < counter
    · simp only [hlt, ↓reduceIte, mut_exec_bind] at h
      rcases hs : Mut.exec (RatchetState.storeSkippedKey their (ck.messageKeys F)) r with ⟨_ | u, r1⟩
      · rw [hs] at h; cases h
      · rw [hs] at h; dsimp only at h
        have hr1 : RcsSeedInv r1.receiverChains := by
          unfold RatchetState.storeSkippedKey at hs; simp only [mut_exec_bind, mut_exec_get] at hs
          rcases hidx : r.findReceiverChainIndex their with _ | idx
          · simp [hidx, mut_exec_throw] at hs
          · simp only [hidx] at hs
            rcases hc : r.receiverChains[idx]? with _ | c
            · simp [hc, mut_exec_throw] at hs
            · simp only [hc, mut_exec_set, Prod.mk.injEq] at hs; rcases hs with ⟨-, rfl⟩
              have hc_ok := hr.2 c (List.mem_of_getElem? hc)
              have hk_seed : (ck.messageKeys F).seed.length = 32 :=
                length_hmacWith F (keyToBytes32 ck.key) [messageKeySeed]
              refine ⟨by rw [List.length_set]; exact hr.1, fun rc hmem => ?_⟩
              rcases mem_set_or r.receiverChains idx _ rc hmem with rfl | hmem0
              · dsimp only; set keys1 := ck.messageKeys F :: c.messageKeys
                have hk1_elem : ∀ mk ∈ keys1, mk.seed.length = 32 := fun mk hmk =>
                  (List.mem_cons.mp hmk).elim (fun e => e ▸ hk_seed) (hc_ok.2 mk)
                have hm_max : maxMessageKeys = 2000 := rfl
                by_cases hgt : maxMessageKeys < keys1.length
                · simp only [hgt, ↓reduceIte]
                  exact ⟨by rw [List.length_dropLast]; simp only [keys1, List.length_cons] at hgt ⊢; omega,
                    fun mk hmk => hk1_elem mk (mem_of_mem_dropLast keys1 mk hmk)⟩
                · simp only [hgt, ↓reduceIte]; exact ⟨by omega, hk1_elem⟩
              · exact hr.2 rc hmem0
        rcases hn : ck.nextChainKey F with _ | ck1
        · simp [hn, mut_exec_liftE] at h
        · simp only [hn, mut_exec_liftE] at h
          exact ih ck1 r1 hr1 h
    · simp only [hlt, ↓reduceIte, mut_exec_pure, Prod.mk.injEq] at h; rcases h with ⟨-, rfl⟩; exact hr

theorem consumeMessageKey_preserves_rcsSeedInv {F : ShaCompress} {their : PublicKey}
    {ck : ChainKey} {counter : BitVec 32} {msgType : MessageType}
    {r r' : RatchetState} {mkg : MessageKeyGenerator}
    (hr : RcsSeedInv r.receiverChains)
    (h : RatchetState.consumeMessageKey F their ck counter msgType r = (.ok mkg, r')) :
    RcsSeedInv r'.receiverChains := by
  change Mut.exec (RatchetState.consumeMessageKey F their ck counter msgType) r = (.ok mkg, r') at h
  unfold RatchetState.consumeMessageKey at h
  by_cases hlt : counter < ck.index
  · simp only [hlt, ↓reduceIte, mut_exec_bind] at h
    rcases htk : Mut.exec (RatchetState.takeSkippedKey their counter) r with ⟨_ | (_ | k), r1⟩
    · rw [htk] at h; cases h
    · rw [htk] at h; simp [mut_exec_throw] at h
    · rw [htk] at h; simp only [mut_exec_pure, Prod.mk.injEq] at h; rcases h with ⟨-, rfl⟩
      unfold RatchetState.takeSkippedKey at htk; simp only [mut_exec_bind, mut_exec_get] at htk
      rcases hidx : r.findReceiverChainIndex their with _ | idx
      · simp only [hidx, mut_exec_pure, Prod.mk.injEq] at htk; rcases htk with ⟨-, rfl⟩; exact hr
      · simp only [hidx] at htk
        rcases hc : r.receiverChains[idx]? with _ | c
        · simp [hc, mut_exec_throw] at htk
        · simp only [hc] at htk
          rcases hpos : c.messageKeys.findIdx? (fun mk => mk.counter == counter) with _ | pos
          · simp only [hpos, mut_exec_pure, Prod.mk.injEq] at htk; rcases htk with ⟨-, rfl⟩; exact hr
          · simp only [hpos] at htk
            rcases hk : c.messageKeys[pos]? with _ | key
            · simp [hk, mut_exec_throw] at htk
            · simp only [hk, mut_exec_bind, mut_exec_set, mut_exec_pure, Prod.mk.injEq] at htk
              rcases htk with ⟨-, rfl⟩; have hc_ok := hr.2 c (List.mem_of_getElem? hc)
              refine ⟨by rw [List.length_set]; exact hr.1, fun rc hmem => ?_⟩
              rcases mem_set_or r.receiverChains idx _ rc hmem with rfl | hmem0
              · exact ⟨Nat.le_trans (length_eraseIdx_le c.messageKeys pos) hc_ok.1,
                  fun mk hmk => hc_ok.2 mk (mem_of_mem_eraseIdx c.messageKeys pos mk hmk)⟩
              · exact hr.2 rc hmem0
  · simp only [hlt, ↓reduceIte, mut_exec_bind, mut_exec_get] at h
    split_ifs at h with hjump
    · simp [mut_exec_throw] at h
    · simp only [mut_exec_bind] at h
      rcases hadv : Mut.exec (RatchetState.advanceChain F their counter (counter - ck.index).toNat ck) r with ⟨_ | ck1, r1⟩
      · rw [hadv] at h; cases h
      · rw [hadv] at h; dsimp only at h
        have hr1 := advanceChain_rcsInv F their counter (counter - ck.index).toNat ck ck1 r r1 hr hadv
        rcases hn : ck1.nextChainKey F with _ | ck2
        · simp [hn, mut_exec_liftE] at h
        · simp only [hn, mut_exec_liftE] at h
          rcases hset : Mut.exec (RatchetState.setReceiverChainKey their ck2) r1 with ⟨_ | u, r2⟩
          · rw [hset] at h; cases h
          · rw [hset] at h; simp only [mut_exec_pure, Prod.mk.injEq] at h; rcases h with ⟨-, rfl⟩
            unfold RatchetState.setReceiverChainKey at hset; simp only [mut_exec_bind, mut_exec_get] at hset
            rcases hidx : r1.findReceiverChainIndex their with _ | idx
            · simp [hidx, mut_exec_throw] at hset
            · simp only [hidx] at hset
              rcases hc : r1.receiverChains[idx]? with _ | c
              · simp [hc, mut_exec_throw] at hset
              · simp only [hc, mut_exec_set, Prod.mk.injEq] at hset; rcases hset with ⟨-, rfl⟩
                have hc_ok := hr1.2 c (List.mem_of_getElem? hc)
                exact ⟨by rw [List.length_set]; exact hr1.1, fun rc hmem =>
                  (mem_set_or r1.receiverChains idx _ rc hmem).elim (fun e => by rw [e]; exact hc_ok) (hr1.2 rc)⟩

/-! ## 3. Producers & Transformers for `SessionDataParts` / `SessionDataBounded` -/

private theorem reachablePqxdhSessionWithAddrs_of_for {W : PEParams} {aA aB : Address}
    {me : LocalIdentity} {x : RecordExtras} {g : GhostState (List (BitVec 8))}
    (hR : ReachablePqxdhSessionFor W aA aB me x g) :
    ReachablePqxdhSessionWithAddrs W (serializedAddressesFor uuidTryParse aA aB)
      (serializedAddressesFor uuidTryParse aB aA) me x g := by
  have hp : pqxdhSessionParamsWithAddrs W (serializedAddressesFor uuidTryParse aA aB)
      (serializedAddressesFor uuidTryParse aB aA) = pqxdhSessionParamsFor W aA aB := rfl
  induction hR with
  | initiate X P me b t x g hi => exact .initiate X P me b t x g hi
  | recvPrekey X P me k m rc x g pt hr => exact .recvPrekey X P me k m rc x g pt hr
  | send m r _ hlen ih => exact hp ▸ .send m r ih hlen
  | recv _ hlen hrec ih => exact .recv ih hlen (hp.symm ▸ hrec)

theorem sessionDataParts_reachPqFor {W : PEParams} {aA aB : Address} {me : LocalIdentity}
    {x : RecordExtras} {g₀ g : GhostState (List (BitVec 8))}
    (hR : ReachablePqxdhSessionFor W aA aB me x g₀) (hsess : g₀.session = g.session) :
    SessionDataParts (.ofSession (pqSessionOf x g)) := by
  have hsd_eq : ProtoSessionData.ofSession (pqSessionOf x g) =
      ProtoSessionData.ofSession (pqSessionOf x g₀) := by unfold ProtoSessionData.ofSession pqSessionOf; rw [hsess]
  rw [hsd_eq]
  have hW := reachablePqxdhSessionWithAddrs_of_for hR
  have inv := reachPqWithAddrs_invCli hW
  have hpq := reachPqWithAddrs_pqLength_le_286196 hW
  obtain ⟨rem, hrem⟩ := inv.remoteIdentity_some
  refine ⟨inv.localIdentity_len,
    by dsimp only [ProtoSessionData.ofSession, pqSessionOf]; rw [hrem]; exact inv.remoteIdentity_len rem hrem,
    inv.rootKey_len, inv.aliceBaseKey_len, hpq, fun sc hsc => ?_,
    ⟨g₀.session.receiverChains, rfl, ⟨inv.receiverChains_len,
      fun rc hrc => ⟨(inv.receiverChains_inv rc hrc).2.2.1, (inv.receiverChains_inv rc hrc).2.2.2⟩⟩⟩,
    fun p hp0 => ?_, fun k hk0 => ?_⟩
  · dsimp only [ProtoSessionData.ofSession, pqSessionOf] at hsc
    cases hsc0 : g₀.session.senderChain with
    | none => simp [hsc0] at hsc
    | some msc =>
      rw [hsc0] at hsc; injection hsc with hsc'; subst hsc'
      obtain ⟨hl1, hl2, hl3⟩ := inv.senderChain_inv msc hsc0
      refine ⟨Or.inr hl1, Or.inr hl2, fun ck hck => ?_, rfl⟩
      injection hck with hck'; subst hck'; exact hl3
  · dsimp only [ProtoSessionData.ofSession, pqSessionOf] at hp0
    split_ifs at hp0
    · injection hp0 with hp0'; subst hp0'; exact inv.pending_baseKey_len
    · cases hp0
  · dsimp only [ProtoSessionData.ofSession, pqSessionOf] at hk0
    split_ifs at hk0
    · cases hky : x.kyber with
      | none => simp [hky] at hk0
      | some ky => rw [hky] at hk0; injection hk0 with hk0'; subst hk0'; exact inv.kyber_ciphertext_len ky hky
    · cases hk0

theorem sessionDataParts_reachPq {W : PEParams} {me : LocalIdentity} {x : RecordExtras}
    {g₀ g : GhostState (List (BitVec 8))}
    (hR : ReachablePqxdhSession W me x g₀) (hsess : g₀.session = g.session) :
    SessionDataParts (.ofSession (pqSessionOf x g)) :=
  sessionDataParts_reachPqFor (reachablePqxdhSessionFor_partyAddress_iff.mpr hR) hsess

theorem sessionDataParts_bobInit (W : PEParams) (P : CryptoGames.Party) (me : LocalIdentity)
    (m : PreKeyMessageFields) (ourIk : IdentityKey) (ourSpk : KeyPair) (rk ck pqrKey : BitVec 256) :
    let st0 := initializeRecipientSession (pqxdhSpqrSession W) ourIk ⟨⟨m.idPub⟩⟩ ourSpk rk ck pqrKey
    let bobSd := ProtoSessionData.ofSession (pqSessionOf (responderRecordExtras me m) ⟨P, st0, 1, [1]⟩)
    SessionDataParts bobSd ∧ TopStateTight W.C.F W.Q.K bobSd.pqRatchetState := by
  intro st0 bobSd
  have htight : TopStateTight W.C.F W.Q.K st0.pqRatchetState := topStateTight_init W.C.F W.Q.K .b2a pqrKey
  have hloc : bobSd.localIdentityPublic.length = 33 := by
    simp [bobSd, ProtoSessionData.ofSession, pqSessionOf, st0, initializeRecipientSession,
      CryptoGames.LibsignalSession.SessionState.new, CryptoGames.LibsignalSession.SessionState.setSenderChain,
      IdentityKey.serialize, PublicKey.serialize]
  have hrem : bobSd.remoteIdentityPublic.length = 33 := by
    simp [bobSd, ProtoSessionData.ofSession, pqSessionOf, st0, initializeRecipientSession,
      CryptoGames.LibsignalSession.SessionState.new, CryptoGames.LibsignalSession.SessionState.setSenderChain,
      IdentityKey.serialize, PublicKey.serialize]
  have hrk : bobSd.rootKey.length = 32 := by
    simp [bobSd, ProtoSessionData.ofSession, pqSessionOf, st0, initializeRecipientSession,
      CryptoGames.LibsignalSession.SessionState.new, CryptoGames.LibsignalSession.SessionState.setSenderChain, keyToBytes32]
  have habk : bobSd.aliceBaseKey.length = 33 := by change (PublicKey.serialize ⟨m.baseKey⟩).length = 33; simp [PublicKey.serialize]
  have hpp_none : bobSd.pendingPreKey = none := by
    simp [bobSd, ProtoSessionData.ofSession, pqSessionOf, st0, initializeRecipientSession,
      CryptoGames.LibsignalSession.SessionState.new, CryptoGames.LibsignalSession.SessionState.setSenderChain]
  have hpk_none : bobSd.pendingKyberPreKey = none := by
    simp [bobSd, ProtoSessionData.ofSession, pqSessionOf, st0, initializeRecipientSession,
      CryptoGames.LibsignalSession.SessionState.new, CryptoGames.LibsignalSession.SessionState.setSenderChain]
  refine ⟨⟨hloc, hrem, hrk, habk, topStateTight_length_le W.C.F W.Q.K htight, fun sc hsc => ?_,
    ⟨[], rfl, ⟨Nat.zero_le 5, (fun _ h => nomatch h)⟩⟩,
    (fun _ hp0 => by rw [hpp_none] at hp0; cases hp0),
    (fun _ hk0 => by rw [hpk_none] at hk0; cases hk0)⟩, htight⟩
  dsimp only [bobSd, ProtoSessionData.ofSession, pqSessionOf, st0, initializeRecipientSession,
    CryptoGames.LibsignalSession.SessionState.new, CryptoGames.LibsignalSession.SessionState.setSenderChain, Option.map] at hsc
  injection hsc with hsc'; subst hsc'; dsimp only [ProtoChainData.ofSenderChain]
  refine ⟨Or.inr (by simp [PublicKey.serialize]), Or.inr ourSpk.privateKey.bytes.toList_length, fun ck' hck => ?_, rfl⟩
  injection hck with hck'; subst hck'; simp [ProtoChainKeyData.ofChainKey, keyToBytes32]

theorem sessionDataBounded_initBuildSessionState (ourIk : IdentityKey) (bundle : PreKeyBundleData)
    (basePub : PublicKey) (sendKp : KeyPair) (sendRk : List (BitVec 8)) (recvCk sendCk : ChainKey)
    (pqState ctBs : List (BitVec 8)) (localRegId : BitVec 32)
    (hrk : sendRk.length = 32) (hpq : pqState.length ≤ 286196) (hct : ctBs.length = 1568) :
    SessionDataBounded (initBuildSessionState ourIk bundle basePub sendKp sendRk recvCk sendCk pqState ctBs localRegId) := by
  refine sessionDataBounded_of_parts ⟨?_, ?_, hrk, ?_, hpq, ?_, ?_, ?_, ?_⟩
  · simp [initBuildSessionState, IdentityKey.serialize, PublicKey.serialize]
  · simp [initBuildSessionState, IdentityKey.serialize, PublicKey.serialize]
  · simp [initBuildSessionState, PublicKey.serialize]
  · intro sc hsc; dsimp only [initBuildSessionState] at hsc; injection hsc with hsc'; subst hsc'
    refine ⟨Or.inr (by simp [PublicKey.serialize]), Or.inr sendKp.privateKey.bytes.toList_length, fun ck hck => ?_, rfl⟩
    injection hck with hck'; subst hck'; simp [ProtoChainKeyData.ofChainKey, keyToBytes32]
  · refine ⟨[⟨bundle.signedPreKeyPublic, some recvCk, []⟩], rfl, ⟨by simp, fun rc hrc => ?_⟩⟩
    rw [List.mem_singleton] at hrc; subst hrc; exact ⟨Nat.zero_le _, (fun _ h => nomatch h)⟩
  · intro p hp0; dsimp only [initBuildSessionState] at hp0; injection hp0 with hp0'; subst hp0'; simp [PublicKey.serialize]
  · intro k hk0; dsimp only [initBuildSessionState] at hk0; injection hk0 with hk0'; subst hk0'; simp [hct]

theorem sessionDataParts_applyOtrProto {sd : ProtoSessionData} {otr : OutgoingTripleRatchet (List (BitVec 8))}
    (hp : SessionDataParts sd) (hpq : otr.pqrState.length ≤ 286196) :
    SessionDataParts (applyOtrProto otr sd) := by
  rcases hp with ⟨hloc, hrem, hrk, habk, _, hsc, hrcs, hpp, hpk⟩
  refine ⟨hloc, hrem, hrk, habk, hpq, fun sc hsc' => ?_, hrcs, hpp, hpk⟩
  dsimp only [applyOtrProto] at hsc'; injection hsc' with hsc''; subst hsc''
  cases h0 : sd.senderChain with
  | none =>
    dsimp only [applyOtrChain]
    refine ⟨Or.inl rfl, Or.inl rfl, fun ck hck => ?_, rfl⟩
    injection hck with hck'; subst hck'; simp [ProtoChainKeyData.ofChainKey, keyToBytes32]
  | some oldCh =>
    obtain ⟨hs1, hs2, _, hmk⟩ := hsc oldCh h0
    dsimp only [applyOtrChain]
    refine ⟨hs1, hs2, fun ck hck => ?_, hmk⟩
    injection hck with hck'; subst hck'; simp [ProtoChainKeyData.ofChainKey, keyToBytes32]

private theorem spqrV1_recv_of_deps_ok {F : ShaCompress} {K : MlKem} {stBs msgBs : List (BitVec 8)}
    {spqrOut salt} (hrv : recv (spqrDeps F K) (spqrHkdfWith F) stBs msgBs = .ok spqrOut)
    (hsalt : recvKeyToSalt? spqrOut.key = some salt) :
    (spqrV1 F K).recv stBs msgBs = .ok (spqrOut.state, salt) := by
  unfold spqrV1 CryptoVerification.LibsignalSpqrV1.spqrV1Assembled toSpqrModel
  dsimp only; rw [hrv]; dsimp only; rw [hsalt]

private theorem applyTrProto_clear_parts {F : ShaCompress} {K : MlKem}
    {sd : ProtoSessionData} {tr : TripleRatchet (List (BitVec 8))} {rs1 rs2 : RatchetState}
    {ck : ChainKey} {sm : SignalMessage} {msgType : MessageType}
    {mkg : MessageKeyGenerator} {spqrOut salt}
    (hp : SessionDataParts sd) (hrs1_inv : RcsSeedInv rs1.receiverChains)
    (htight0 : TopStateTight F K tr.pqrState)
    (hmk : RatchetState.consumeMessageKey F sm.senderRatchetKey ck sm.counter msgType rs1 = (.ok mkg, rs2))
    (hrv : recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet = .ok spqrOut)
    (hsalt : recvKeyToSalt? spqrOut.key = some salt) :
    SessionDataParts
      { applyTrProto { tr with ratchet := rs2, pqrState := spqrOut.state } sd with
        pendingPreKey := none, pendingKyberPreKey := none } := by
  have hrs2_inv := consumeMessageKey_preserves_rcsSeedInv hrs1_inv hmk
  have hpq2 := topStateTight_length_le F K (topStateTight_recv F K htight0 (spqrV1_recv_of_deps_ok hrv hsalt))
  refine ⟨hp.1, hp.2.1, by simp [applyTrProto, keyToBytes32], hp.2.2.2.1, hpq2,
    fun sc hsc => ?_, ⟨rs2.receiverChains, rfl, hrs2_inv⟩, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  dsimp only [applyTrProto] at hsc
  cases hsc0 : rs2.senderChain with
  | none => simp [hsc0] at hsc
  | some msc =>
    rw [hsc0] at hsc; injection hsc with hsc'; subst hsc'; dsimp only [ProtoChainData.ofSenderChain]
    refine ⟨Or.inr (by simp [PublicKey.serialize]), Or.inr msc.ratchetKey.privateKey.bytes.toList_length, fun ck' hck => ?_, rfl⟩
    injection hck with hck'; subst hck'; simp [ProtoChainKeyData.ofChainKey, keyToBytes32]

private theorem clear_tail_parts {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {sd sd'' : ProtoSessionData} {tr : TripleRatchet (List (BitVec 8))} {rs1 : RatchetState}
    {ck : ChainKey} {sm : SignalMessage} {msgType : MessageType}
    {sName rName : List (BitVec 8)} {sDev32 rDev32 : BitVec 32} {pt : List (BitVec 8)}
    (hp : SessionDataParts sd) (hrs1_inv : RcsSeedInv rs1.receiverChains)
    (htight0 : TopStateTight F K tr.pqrState)
    (hafter : ∀ tr', applyTrProto tr' (pops.trSessionAfter sd) = applyTrProto tr' sd)
    (hev : (let (mkRes, rs2) := RatchetState.consumeMessageKey F sm.senderRatchetKey ck sm.counter msgType rs1
      match mkRes with
      | .error .panic => HrmSpecs.HrmEval.panic | .error _ => .err
      | .ok mkg =>
        match recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet with
        | .error (.panic _) => .panic | .error (.err _) => .err
        | .ok spqrOut =>
          match recvKeyToSalt? spqrOut.key with
          | none => .panic | some salt =>
            let mks := ExtDepsProtocol3.evalMkgGenerateKeys F (.seed mkg) salt
            let serAddrs := ExtDepsProtocolLayout.serializeProtocolAddresses
              CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse sName sDev32 rName rDev32
            if !sm.verifyMacWithAddresses F serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey then .err
            else match CryptoGames.LibsignalSession.aesCbcDecrypt CryptoGames.AES256.aes256Dec
                (CryptoVerification.LibsignalAesCbc.bytesToKey (keyToBytes32 mks.cipherKey))
                (CryptoGames.CBC.bytesToBlock (CryptoGames.CBC.blockToBytesLE mks.iv)) sm.ciphertext with
              | none => .err
              | some pt' => .ok (pt', { applyTrProto { tr with ratchet := rs2, pqrState := spqrOut.state }
                  (pops.trSessionAfter sd) with pendingPreKey := none, pendingKyberPreKey := none })) =
      .ok (pt, sd'')) :
    SessionDataParts sd'' := by
  dsimp only at hev
  rcases hmk : RatchetState.consumeMessageKey F sm.senderRatchetKey ck sm.counter msgType rs1 with ⟨e_mk | mkg, rs2⟩
  · rw [hmk] at hev; cases e_mk <;> cases hev
  · rw [hmk] at hev; dsimp only at hev
    rcases hrv : recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet with e_rv | spqrOut
    · rw [hrv] at hev; cases e_rv <;> cases hev
    · rw [hrv] at hev; dsimp only at hev
      rcases hsalt : recvKeyToSalt? spqrOut.key with _ | salt
      · rw [hsalt] at hev; cases hev
      · rw [hsalt] at hev; dsimp only at hev; split_ifs at hev
        rcases hdec : CryptoGames.LibsignalSession.aesCbcDecrypt CryptoGames.AES256.aes256Dec _ _ sm.ciphertext with _ | pt'
        · rw [hdec] at hev; cases hev
        · rw [hdec] at hev; injection hev with h'; rcases Prod.mk.inj h' with ⟨_, rfl⟩
          rw [hafter]; exact applyTrProto_clear_parts hp hrs1_inv htight0 hmk hrv hsalt

theorem sessionDataParts_hsTryDecrypt {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {sd sd'' : ProtoSessionData} {sm : SignalMessage} {msgType : MessageType}
    {sName rName : List (BitVec 8)} {sDev32 rDev32 : BitVec 32} {tape pt : List (BitVec 8)}
    (hp : SessionDataParts sd)
    (htr_inv : ∀ selfS tr, pops.trExtract sd selfS = .ok tr →
      RcsSeedInv tr.ratchet.receiverChains ∧ TopStateTight F K tr.pqrState)
    (hafter : ∀ tr, applyTrProto tr (pops.trSessionAfter sd) = applyTrProto tr sd)
    (hev : HandshakeTryDecrypt0.evalTryDecryptWithState F K pops sd sm msgType sName sDev32 rName rDev32 tape =
      .ok (pt, sd'')) :
    SessionDataParts sd'' := by
  unfold HandshakeTryDecrypt0.evalTryDecryptWithState at hev; dsimp only at hev
  rcases htr : pops.trExtract sd (HandshakeTryDecrypt0.evalIsSelfSend sd rName sName) with _ | tr
  · rw [htr] at hev; cases hev
  · rw [htr] at hev; dsimp only at hev
    obtain ⟨hr_inv0, htight0⟩ := htr_inv _ tr htr
    rcases hf : (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption with _ | (_ | ck0)
    · rw [hf] at hev; cases hev
    · rw [hf] at hev; dsimp only at hev
      rcases hs : HandshakeTryDecrypt0.evalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape with _ | ⟨rs1, ck⟩
      · rw [hs] at hev; cases hev
      · rw [hs] at hev; exact clear_tail_parts hp (rcsSeedInv_of_hsEvalDhRatchetStep hr_inv0 hs) htight0 hafter hev
    · rw [hf] at hev; exact clear_tail_parts hp hr_inv0 htight0 hafter hev

theorem sessionDataParts_ratTryDecrypt {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {sd sd'' : ProtoSessionData} {sm : SignalMessage} {remIk : IdentityKey}
    {sName rName : List (BitVec 8)} {sDev rDev : BitVec 8} {tape pt : List (BitVec 8)}
    (hp : SessionDataParts sd)
    (htr_inv : ∀ selfS tr, pops.trExtract sd selfS = .ok tr →
      RcsSeedInv tr.ratchet.receiverChains ∧ TopStateTight F K tr.pqrState)
    (hev : RatchetDefs.evalTryDecryptWithState F K pops sd sm sName sDev rName rDev tape =
      .ok (pt, sd'', remIk)) :
    SessionDataParts sd'' := by
  unfold RatchetDefs.evalTryDecryptWithState at hev; dsimp only at hev
  rcases htr : pops.trExtract sd _ with _ | tr
  · rw [htr] at hev; cases hev
  · rw [htr] at hev; dsimp only at hev; obtain ⟨hr_inv0, htight0⟩ := htr_inv _ tr htr
    have htail : ∀ rs1 ck, RcsSeedInv rs1.receiverChains →
        (let (mkRes, rs2) := RatchetState.consumeMessageKey F sm.senderRatchetKey ck sm.counter .whisper rs1
         match mkRes with
         | .error .panic => HrmSpecs.HrmEval.panic | .error _ => .err
         | .ok mkg =>
           match recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet with
           | .error (.panic _) => .panic | .error (.err _) => .err
           | .ok spqrOut =>
             match recvKeyToSalt? spqrOut.key with
             | none => .panic | some salt =>
               let mks := ExtDepsProtocol3.evalMkgGenerateKeys F (.seed mkg) salt
               let serAddrs := ExtDepsProtocolLayout.serializeProtocolAddresses
                 CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse sName (sDev.zeroExtend 32) rName (rDev.zeroExtend 32)
               if !sm.verifyMacWithAddresses F serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey then .err
               else match CryptoGames.LibsignalSession.aesCbcDecrypt CryptoGames.AES256.aes256Dec
                   (CryptoVerification.LibsignalAesCbc.bytesToKey (keyToBytes32 mks.cipherKey))
                   (CryptoGames.CBC.bytesToBlock (CryptoGames.CBC.blockToBytesLE mks.iv)) sm.ciphertext with
                 | none => .err
                 | some pt' => .ok (pt', { applyTrProto { tr with ratchet := rs2, pqrState := spqrOut.state }
                     sd with pendingPreKey := none, pendingKyberPreKey := none }, tr.remoteIdentityKey)) =
          .ok (pt, sd'', remIk) → SessionDataParts sd'' := by
      intro rs1 ck hrs1_inv ht; dsimp only at ht
      rcases hmk : RatchetState.consumeMessageKey F sm.senderRatchetKey ck sm.counter .whisper rs1 with ⟨e_mk | mkg, rs2⟩
      · rw [hmk] at ht; cases e_mk <;> cases ht
      · rw [hmk] at ht; dsimp only at ht
        rcases hrv : recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet with e_rv | spqrOut
        · rw [hrv] at ht; cases e_rv <;> cases ht
        · rw [hrv] at ht; dsimp only at ht
          rcases hsalt : recvKeyToSalt? spqrOut.key with _ | salt
          · rw [hsalt] at ht; cases ht
          · rw [hsalt] at ht; dsimp only at ht; split_ifs at ht
            rcases hdec : CryptoGames.LibsignalSession.aesCbcDecrypt CryptoGames.AES256.aes256Dec _ _ sm.ciphertext with _ | pt'
            · rw [hdec] at ht; cases ht
            · rw [hdec] at ht; injection ht with h'; rcases Prod.mk.inj h' with ⟨_, h''⟩
              rcases Prod.mk.inj h'' with ⟨rfl, _⟩; exact applyTrProto_clear_parts hp hrs1_inv htight0 hmk hrv hsalt
    rcases hf : (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption with _ | (_ | ck0)
    · rw [hf] at hev; cases hev
    · rw [hf] at hev; dsimp only at hev
      rcases hs : RatchetDefs.evalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape with _ | ⟨rs1, ck⟩
      · rw [hs] at hev; cases hev
      · rw [hs] at hev; dsimp only at hev; exact htail rs1 ck (rcsSeedInv_of_ratEvalDhRatchetStep hr_inv0 hs) hev
    · rw [hf] at hev; dsimp only at hev; exact htail tr.ratchet ck0 hr_inv0 hev

end LibsignalBinary.Proofs.Cli.MainBridge3c
