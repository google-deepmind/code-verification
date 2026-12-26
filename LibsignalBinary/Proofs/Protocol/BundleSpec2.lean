/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalTripleRatchetRepr
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import LibsignalBinary.Proofs.Runtime.Defs
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.ConsumeMessageKey.ModelDefs
public import LibsignalBinary.Proofs.Protocol.BundleLoadedCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.BundleSpec1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionBuild1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionBuild2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionBuild3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionBuild4a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionBuild4b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionBuild4c -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionBuild5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionBuild5 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionBuild6a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionBuild6 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMutators1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMutators -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord5 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord6a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord6 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AllocGrow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh3a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh4a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Pqxdh -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetKeys1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetKeys1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetKeys2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetKeys3a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetKeys3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetKeys -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet4 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet9 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet10a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet11 -- proof-setup: allow-public-import

/-!
# Session, PQXDH, Double Ratchet, & Triple Ratchet Bundles (`Protocol.BundleSpec2`)

Assembles `ProtocolSessionContracts` and `ProtocolRatchetPqxdhContracts` (`0-sorry`) from
`ProtocolFullPlacement`, `ProtocolFullLoadedCtx`, `ProtocolExtRoCtx`, and `ProtocolFullExtDeps` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.BundleSpec2

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk Dfrac MachineRegs Reaches StackBelow SepProp SepPersistent emp regsOwn ptsToUninit)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (divergeSpec)
open CryptoGames.HKDF (Salt)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey PrivateKey KeyPair IdentityKey ChainKey
  MessageKeyGenerator MessageType RatchetState OutgoingTripleRatchet TripleRatchet
)
open CryptoGames.LibsignalSessionApi (Session SessionRecord)
open CryptoVerification.SessionModel (ChainsOk)
open LibsignalBinary.Proofs.Runtime.Defs (panicSym panicWithHookSym)
open LibsignalBinary.Proofs.Crypto.Curve25519.Edwards (
  EdwardsTorsionFreePlacement EdwardsTorsionFreeCtx
)
open LibsignalBinary.Proofs.Protocol.Placement2 (ProtocolExtRoCtx SampleNttStuckPost)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  ProtocolFullPlacement ProtocolFullLoadedCtx ProtocolPqxdhCanonPlacement
  protocolFullLoadedCtx_to_allocDrop protocolFullLoadedCtx_to_core
  protocolFullLoadedCtx_to_pqxdhCanon
  protocolFullLoadedCtx_to_crypto protocolFullLoadedCtx_to_codecsCoreNoTryFrom
  protocolFullLoadedCtx_to_session protocolFullLoadedCtx_to_sessionCore
  protocolFullLoadedCtx_to_ratchetPqxdh
  protocolFullLoadedCtx_to_ratchetCore protocolFullLoadedCtx_to_setSessionState
  protocolFullLoadedCtx_to_sessionSerialize protocolFullLoadedCtx_to_findRecvChain
  protocolFullLoadedCtx_to_consumeMk
  protocolFullLoadedCtx_to_fmtAndErr protocolExtRoCtx_to_mergedRo
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustBoxSliceOwn KeyPairAt ProtoSessionData ProtoPendingKyberData
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (EdPointRep)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (
  decodeIdentityKey sessionStateRemoteIkSpec sessionStateWithSenderChainSpec
)
open LibsignalBinary.Proofs.Protocol.BundleSpec1 (
  ProtocolFullExtDeps memmove_in_buf_of_deps prostPrimitives_of_deps
  sessionRecordCodecs_of_deps public_key_is_canonical_atom_of_deps
)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (
  sessionStateNewSym sessionStateLocalIkSym sessionStateRemoteIkSym
  sessionStateNewPhysNeed sessionStateNewSlotsNeed
  sessionStateNewSpec sessionStateLocalIkSpec sessionStateLocalIkExactSpec session_state_new_sym_ok
)
open LibsignalBinary.Proofs.Protocol.SessionBuild2 (
  session_state_local_ik_sym_ok session_state_local_ik_exact_sym_ok
)
open LibsignalBinary.Proofs.Protocol.SessionBuild3 (
  sessionStateRemoteIkExactSpec session_state_remote_ik_sym_ok session_state_remote_ik_exact_sym_ok
)
open LibsignalBinary.Proofs.Protocol.SessionBuild4a (
  sessionStateSetUnackPreKeyMsgSym sessionStateSetUnackPhysNeed sessionStateSetUnackSlotsNeed
  sessionStateSetUnackPreKeyMsgSpec sessionStateSetUnackPreKeyMsgSecsSpec
  session_state_set_unack_sym_ok session_state_set_unack_secs_sym_ok
)
open LibsignalBinary.Proofs.Protocol.SessionBuild4b (
  sessionStateUnackItemsSym sessionStateUnackItemsSpec unackEval
)
open LibsignalBinary.Proofs.Protocol.SessionBuild4c (
  session_state_unack_items_ts_sym_ok session_state_unack_items_sym_ok
)
open LibsignalBinary.Proofs.Protocol.SessionBuild5a (
  sessionStateWithSenderChainSym sessionStateWithSenderChainPhysNeed
  sessionStateWithSenderChainSlotsNeed sessionStateWithSenderChainStackNeed
)
open LibsignalBinary.Proofs.Protocol.SessionBuild5 (session_state_with_sender_chain_sym_ok)
open LibsignalBinary.Proofs.Protocol.SessionBuild6a (
  sessionStateWithReceiverChainSym sessionStateWithReceiverChainSpec
  sessionStateWithReceiverChainPhysNeed sessionStateWithReceiverChainSlotsNeed
  sessionStateWithReceiverChainStackNeed
)
open LibsignalBinary.Proofs.Protocol.SessionBuild6 (session_state_with_receiver_chain_sym_ok)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (
  spqrChainParamsSym setUnackKyberPreKeyIdSym setKyberCiphertextSym
  clearUnackPreKeyMsgSym setSessionStateSym chainKeyToPbSym
  spqrChainParamsSpec setUnackKyberPreKeyIdSpec setKyberCiphertextSpec
  clearUnackPreKeyMsgSpec setSessionStateRawSpec setSessionStateSpec chainKeyToPbSpec
  spqr_chain_params_sym_ok set_unack_kyber_pre_key_id_sym_ok set_kyber_ciphertext_sym_ok
  clear_unack_pre_key_msg_sym_ok set_session_state_raw_sym_ok set_session_state_sym_ok
  chain_key_to_pb_sym_ok
)
open LibsignalBinary.Proofs.Protocol.SessionMutators (
  otrApplyToSessionStateSym otrApplyToSessionStateSpec otr_apply_to_session_state_sym_ok
)
open LibsignalBinary.Proofs.Protocol.SessionClone2 (sessionStructureCloneAtom)
open LibsignalBinary.Proofs.Protocol.SessionClone (
  sessionStructureCloneSpec session_structure_clone_sym_ok
)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (
  sessionRecordPromoteStateSym sessionRecordPromoteOldSessionSym
  sessionRecordPromoteMatchingSym sessionRecordDeserializeSym
  promotePrev promoteOldPrev promoteMatch sessDec recordDecodePhys recordDecodeSlots
)
open LibsignalBinary.Proofs.Protocol.SessionRecord2 (
  ArchiveCurrBounded archiveCurrPhys archiveCurrSlots archiveStackNeed
)
open LibsignalBinary.Proofs.Protocol.SessionRecord3 (
  sessionRecordPromoteStateSpec sessionRecordPromoteOldSessionSpec
  session_record_promote_state_sym_ok session_record_promote_old_session_sym_ok
)
open LibsignalBinary.Proofs.Protocol.SessionRecord5a (
  sessionRecordPromoteMatchingSpec PromoteMatchingBounded
  promoteMatchLoopPhys promoteMatchLoopSlots promoteMatchStackNeed
)
open LibsignalBinary.Proofs.Protocol.SessionRecord5 (session_record_promote_matching_sym_ok)
open LibsignalBinary.Proofs.Protocol.SessionRecord6a (sessionRecordDeserializeSpec)
open LibsignalBinary.Proofs.Protocol.SessionRecord6 (session_record_deserialize_sym_ok)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (sessEnc)
open LibsignalBinary.Proofs.Protocol.SessionEncode5a (
  sessionRecordSerializeSym SessionRecordSerializeBounded
  sessionRecordSerializePhysCost sessionRecordSerializeSlotsCost sessionRecordSerializeStackNeed
)
open LibsignalBinary.Proofs.Protocol.SessionEncode (
  IO_CALL_PHYS IO_CALL_SLOTS sessionRecordSerializeSpec sessionRecordSerializeBudgetSpec
  session_record_serialize_sym_ok session_record_serialize_budget_sym_ok
)
open LibsignalBinary.Proofs.Protocol.AllocGrow (
  growOneChainSym growOneMessageKeySym growOneSpeSym rawVecGrowOneFreshSpec rawVecGrowOneGrowSpec
  grow_one_chain_fresh_sym_ok grow_one_chain_grow_sym_ok grow_one_message_key_fresh_sym_ok
  grow_one_message_key_grow_sym_ok grow_one_spe_fresh_sym_ok grow_one_spe_grow_sym_ok
)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  handshakeKeysDeriveSym initializeBobSessionSym RecipientParamsOwn
  pqxdhDeriveKeys pqxdhBobPreDecapsOk pqxdhBobEval
)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (handshakeKeysDeriveSpec handshake_keys_derive_sym_ok)
open LibsignalBinary.Proofs.Protocol.Pqxdh3a (
  pqxdhAcceptPhysNeed pqxdhAcceptSlotsNeed pqxdhAcceptSubStack
)
open LibsignalBinary.Proofs.Protocol.Pqxdh4a (
  initBobPostAcceptPhysNeed initBobPostAcceptSlotsNeed initBobPostAcceptSubStack initializeBobSessionSpec
)
open LibsignalBinary.Proofs.Protocol.Pqxdh (
  initialize_bob_session_pqxdh_sym_ok initialize_bob_session_pqxdh_stuck
)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1a (
  chainKeyMessageKeysSym chainKeyNextChainKeySym rootKeyCreateChainSym
  messageKeyGenGenerateKeysSym mkgGenerateKeysSym MessageKeyGenVal
)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1 (
  createChainEval chainKeyMessageKeysCallSpec chainKeyNextChainKeyCallSpec
  chain_key_message_keys_sym_ok chain_key_next_chain_key_sym_ok
)
open LibsignalBinary.Proofs.Protocol.RatchetKeys2 (rootKeyCreateChainSpec root_key_create_chain_sym_ok)
open LibsignalBinary.Proofs.Protocol.RatchetKeys3a (messageKeyGenGenerateKeysCallSpec)
open LibsignalBinary.Proofs.Protocol.RatchetKeys3 (message_key_gen_generate_keys_sym_ok)
open LibsignalBinary.Proofs.Protocol.RatchetKeys (
  mkgGenerateKeysSpec mkg_generate_keys_sym_ok mkg_generate_keys_valid_sym_ok
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet1a (
  ratchetFindRecvChainKeySym ratchetConsumeMessageKeySym
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet1 (
  ratchetFindRecvChainKeySpec ratchet_find_recv_chain_key_sym_ok
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2a (
  ratchetConsumeMkPhysNeed ratchetConsumeMkSlotsNeed ratchetConsumeMkStackNeed
  ratchetConsumeMessageKeySpec
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2 (
  ratchetConsumeMessageKeyAbortSpec ratchet_consume_message_key_abort_sym_ok
  ratchet_consume_message_key_sym_ok ratchet_consume_message_key_valid_sym_ok
)
open LibsignalBinary.Proofs.Protocol.TripleRatchet1 (
  trApplyToSessionStateSym otrFromSessionStateSym trFromSessionStateSym
  trApplyPhysNeed trApplySlotsNeed trApplyStackNeed trApplyToSessionStateSpec
)
open LibsignalBinary.Proofs.Protocol.TripleRatchet3 (tr_apply_to_session_state_sym_ok)
open LibsignalBinary.Proofs.Protocol.TripleRatchet4 (
  otrExtract otrSessionAfter otrFromPhysNeed otrFromSlotsNeed otrFromStackNeed otrFromSessionStateSpec
)
open LibsignalBinary.Proofs.Protocol.TripleRatchet9 (otr_from_session_state_sym_ok)
open LibsignalBinary.Proofs.Protocol.TripleRatchet10a (
  ProtoReceiverChainsWf trExtract trSessionAfter
  trFromPhysNeed trFromSlotsNeed trFromStackNeed trFromSessionStateSpec
)
open LibsignalBinary.Proofs.Protocol.TripleRatchet11 (tr_from_session_state_sym_ok)

/-! ## 1. `SessionState`, `SessionRecord`, Clone, & Grow Contracts (`ProtocolSessionContracts`) -/

structure ProtocolSessionContracts (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl) : Prop where
  session_state_new_ok :
    ∀ sretPtr ourIkPtr theirIkPtr rkPtr baseKeyPtr pqVecPtr dqOik dqTik dqRk dqBk
      ver ourIk theirIk rk baseKey pqState pa sa pn sln sn,
      sessionStateNewPhysNeed ≤ pn → sessionStateNewSlotsNeed ≤ sln → 128 + m.mallocStackNeed ≤ sn →
      AbiCallOk onExit (pl.symAddr sessionStateNewSym) ctx
        (sessionStateNewSpec m.Heap m.Block sretPtr ourIkPtr theirIkPtr rkPtr baseKeyPtr pqVecPtr
          dqOik dqTik dqRk dqBk ver ourIk theirIk rk baseKey pqState pa sa pn sln sn)
  session_state_local_ik_exact_ok : ∀ block sretPtr selfPtr dq sd sn, 112 ≤ sn →
    AbiCallOk onExit (pl.symAddr sessionStateLocalIkSym) ctx
      (sessionStateLocalIkExactSpec pl block sretPtr selfPtr dq sd sn)
  session_state_local_ik_ok : ∀ block sretPtr selfPtr dq sd sn,
    (∃ ik, decodeIdentityKey sd.localIdentityPublic = .ok ik) → sretPtr.toNat % 8 = 0 → 112 ≤ sn →
    AbiCallOk onExit (pl.symAddr sessionStateLocalIkSym) ctx
      (sessionStateLocalIkSpec block sretPtr selfPtr dq sd sn)
  session_state_remote_ik_exact_ok : ∀ block sretPtr selfPtr dq sd sn, 176 ≤ sn →
    AbiCallOk onExit (pl.symAddr sessionStateRemoteIkSym) ctx
      (sessionStateRemoteIkExactSpec pl block sretPtr selfPtr dq sd sn)
  session_state_remote_ik_ok : ∀ block sretPtr selfPtr dq sd sn,
    (sd.remoteIdentityPublic.isEmpty = true ∨ ∃ ik, decodeIdentityKey sd.remoteIdentityPublic = .ok ik) →
    sretPtr.toNat % 8 = 0 → 176 ≤ sn →
    AbiCallOk onExit (pl.symAddr sessionStateRemoteIkSym) ctx
      (sessionStateRemoteIkSpec block sretPtr selfPtr dq sd sn)
  session_state_set_unack_secs_ok :
    ∀ selfPtr baseKeyPtr dqBk sd opkId spkId baseKey tvSec tvNsec pa sa pn sln sn,
      sessionStateSetUnackPhysNeed ≤ pn → sessionStateSetUnackSlotsNeed ≤ sln →
      144 + Nat.max 144 (Nat.max (32 + m.mallocStackNeed) m.freeStackNeed) ≤ sn →
      AbiCallOk onExit (pl.symAddr sessionStateSetUnackPreKeyMsgSym) ctx
        (sessionStateSetUnackPreKeyMsgSecsSpec m.Heap m.Block selfPtr baseKeyPtr dqBk
          sd opkId spkId baseKey tvSec tvNsec pa sa pn sln sn)
  session_state_set_unack_ok :
    ∀ selfPtr baseKeyPtr dqBk sd opkId spkId baseKey tvSec tvNsec pa sa pn sln sn,
      tvSec.toNat < 2 ^ 63 → tvNsec.toNat < 1000000000 →
      tvSec * 1000#64 + (tvNsec / 1000000#32).zeroExtend 64 = tvSec →
      sessionStateSetUnackPhysNeed ≤ pn → sessionStateSetUnackSlotsNeed ≤ sln →
      144 + Nat.max 144 (Nat.max (32 + m.mallocStackNeed) m.freeStackNeed) ≤ sn →
      AbiCallOk onExit (pl.symAddr sessionStateSetUnackPreKeyMsgSym) ctx
        (sessionStateSetUnackPreKeyMsgSpec m.Heap m.Block selfPtr baseKeyPtr dqBk
          sd opkId spkId baseKey tvSec tvNsec pa sa pn sln sn)
  session_state_unack_items_ts_ok : ∀ block sretPtr selfPtr dq sd sn,
    (∀ p, sd.pendingPreKey = some p → (PublicKey.deserialize p.baseKey).isOk = true →
      p.timestamp.toNat < 2 ^ 63) → 176 ≤ sn →
    AbiCallOk onExit (pl.symAddr sessionStateUnackItemsSym) ctx
      (sessionStateUnackItemsSpec block unackEval sretPtr selfPtr dq sd sn)
  session_state_unack_items_ok : ∀ block sretPtr selfPtr dq sd sn panicStack,
    (∀ p, sd.pendingPreKey = some p → (PublicKey.deserialize p.baseKey).isOk = true →
      2 ^ 63 ≤ p.timestamp.toNat →
      AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec panicStack emp)) →
    432 + panicStack ≤ sn →
    AbiCallOk onExit (pl.symAddr sessionStateUnackItemsSym) ctx
      (sessionStateUnackItemsSpec block unackEval sretPtr selfPtr dq sd sn)
  session_state_with_sender_chain_ok :
    ∀ sretPtr selfPtr ourKpPtr ckPtr dqKp dqCk sd ourKp ck pa sa pn sln sn,
      sessionStateWithSenderChainPhysNeed ≤ pn → sessionStateWithSenderChainSlotsNeed ≤ sln →
      sessionStateWithSenderChainStackNeed m ≤ sn →
      AbiCallOk onExit (pl.symAddr sessionStateWithSenderChainSym) ctx
        (sessionStateWithSenderChainSpec m.Heap m.Block sretPtr selfPtr ourKpPtr ckPtr
          dqKp dqCk sd ourKp ck pa sa pn sln sn)
  session_state_with_receiver_chain_ok :
    ∀ sretPtr selfPtr theirEkPtr ckPtr dqEk dqCk sd theirEk ck pa sa pn sln sn,
      sd.receiverChains.length ≤ 5 →
      sessionStateWithReceiverChainPhysNeed ≤ pn → sessionStateWithReceiverChainSlotsNeed ≤ sln →
      sessionStateWithReceiverChainStackNeed m ≤ sn →
      AbiCallOk onExit (pl.symAddr sessionStateWithReceiverChainSym) ctx
        (sessionStateWithReceiverChainSpec m.Heap m.Block sretPtr selfPtr theirEkPtr ckPtr
          dqEk dqCk sd theirEk ck pa sa pn sln sn)
  set_unack_kyber_pre_key_id_ok : ∀ block selfPtr sd (p : ProtoPendingKyberData) preKeyId,
    AbiCallOk onExit (pl.symAddr setUnackKyberPreKeyIdSym) ctx
      (setUnackKyberPreKeyIdSpec block selfPtr sd p preKeyId)
  set_kyber_ciphertext_ok : ∀ selfPtr sd ct pa sa,
    AbiCallOk onExit (pl.symAddr setKyberCiphertextSym) ctx
      (setKyberCiphertextSpec m.Heap m.Block selfPtr sd ct pa sa m.freeStackNeed)
  clear_unack_pre_key_msg_ok : ∀ selfPtr sd pa sa,
    AbiCallOk onExit (pl.symAddr clearUnackPreKeyMsgSym) ctx
      (clearUnackPreKeyMsgSpec m.Heap m.Block selfPtr sd pa sa m.freeStackNeed)
  set_session_state_raw_ok : ∀ recPtr srcStatePtr prev curr newSd pa sa,
    AbiCallOk onExit (pl.symAddr setSessionStateSym) ctx
      (setSessionStateRawSpec m.Heap m.Block recPtr srcStatePtr prev curr newSd pa sa m.freeStackNeed)
  set_session_state_ok : ∀ recPtr srcStatePtr (rec : SessionRecord (List (BitVec 8)))
    (newSess : Session (List (BitVec 8))) pa sa,
    AbiCallOk onExit (pl.symAddr setSessionStateSym) ctx
      (setSessionStateSpec m.Heap m.Block recPtr srcStatePtr rec newSess pa sa m.freeStackNeed)
  session_structure_clone_ok : ∀ {sym : String} srcBlock sretPtr srcPtr dq sd pa sa,
    pl.symAddr sym = pl.atomAddr sessionStructureCloneAtom.id →
    AbiCallOk onExit (pl.symAddr sym) ctx
      (sessionStructureCloneSpec m.Heap m.Block srcBlock sretPtr srcPtr dq sd pa sa m.mallocStackNeed)
  session_record_promote_state_ok : ∀ recPtr srcStatePtr prev curr newSd pa sa pn sln sn,
    recPtr ≠ 0#64 → recPtr.toNat % 8 = 0 → ArchiveCurrBounded curr →
    archiveCurrPhys curr ≤ pn → archiveCurrSlots curr ≤ sln → 32 + archiveStackNeed m ≤ sn →
    AbiCallOk onExit (pl.symAddr sessionRecordPromoteStateSym) ctx
      (sessionRecordPromoteStateSpec m.Heap m.Block promotePrev recPtr srcStatePtr
        prev curr newSd pa sa pn sln sn)
  session_record_promote_old_session_ok : ∀ recPtr srcStatePtr prev curr idx newSd pa sa pn sln sn,
    recPtr ≠ 0#64 → recPtr.toNat % 8 = 0 → ArchiveCurrBounded curr →
    archiveCurrPhys curr ≤ pn → archiveCurrSlots curr ≤ sln → 64 + archiveStackNeed m ≤ sn →
    AbiCallOk onExit (pl.symAddr sessionRecordPromoteOldSessionSym) ctx
      (sessionRecordPromoteOldSessionSpec m.Heap m.Block promoteOldPrev recPtr srcStatePtr
        prev curr idx newSd pa sa pn sln sn)
  session_record_promote_matching_ok : ∀ sretPtr recPtr bkPtr dqBk prev curr ver bkBs pa sa pn sln sn,
    recPtr ≠ 0#64 → recPtr.toNat % 8 = 0 → PromoteMatchingBounded prev curr →
    promoteMatchLoopPhys curr prev ≤ pn → promoteMatchLoopSlots curr prev ≤ sln →
    promoteMatchStackNeed m ≤ sn →
    AbiCallOk onExit (pl.symAddr sessionRecordPromoteMatchingSym) ctx
      (sessionRecordPromoteMatchingSpec m.Heap m.Block promoteMatch sretPtr recPtr bkPtr dqBk
        prev curr ver bkBs pa sa pn sln sn)
  session_record_deserialize_ok : ∀ sretPtr slicePtr dqSlice bs pa sa codecPhys codecSlots,
    recordDecodePhys bs ≤ codecPhys → recordDecodeSlots bs ≤ codecSlots →
    AbiCallOk onExit (pl.symAddr sessionRecordDeserializeSym) ctx
      (sessionRecordDeserializeSpec m sessDec sretPtr slicePtr dqSlice bs pa sa codecPhys codecSlots)
  session_record_serialize_budget_ok : ∀ pn sn st sretPtr recPtr dqRec prev curr pa sa,
    SessionRecordSerializeBounded prev curr → sessionRecordSerializePhysCost prev curr ≤ pn →
    sessionRecordSerializeSlotsCost prev curr ≤ sn → sessionRecordSerializeStackNeed m ≤ st →
    AbiCallOk onExit (pl.symAddr sessionRecordSerializeSym) ctx
      (sessionRecordSerializeBudgetSpec m sessEnc pn sn st sretPtr recPtr dqRec prev curr pa sa)
  session_record_serialize_ok : ∀ sretPtr recPtr dqRec prev curr pa sa,
    SessionRecordSerializeBounded prev curr → sessionRecordSerializePhysCost prev curr ≤ IO_CALL_PHYS →
    sessionRecordSerializeSlotsCost prev curr ≤ IO_CALL_SLOTS →
    AbiCallOk onExit (pl.symAddr sessionRecordSerializeSym) ctx
      (sessionRecordSerializeSpec m sessEnc sretPtr recPtr dqRec prev curr pa sa)
  grow_one_chain_fresh_ok : ∀ selfPtr oldPtr pa sa,
    AbiCallOk onExit (pl.symAddr growOneChainSym) ctx
      (rawVecGrowOneFreshSpec m.Heap m.Block selfPtr oldPtr 104 pa sa m.mallocStackNeed)
  grow_one_chain_grow_ok : ∀ selfPtr oldPtr oldCap bs pa sa,
    AbiCallOk onExit (pl.symAddr growOneChainSym) ctx
      (rawVecGrowOneGrowSpec m.Heap m.Block selfPtr oldPtr 104 oldCap bs pa sa (Nat.max 64 m.reallocStackNeed))
  grow_one_message_key_fresh_ok : ∀ selfPtr oldPtr pa sa,
    AbiCallOk onExit (pl.symAddr growOneMessageKeySym) ctx
      (rawVecGrowOneFreshSpec m.Heap m.Block selfPtr oldPtr 104 pa sa m.mallocStackNeed)
  grow_one_message_key_grow_ok : ∀ selfPtr oldPtr oldCap bs pa sa,
    AbiCallOk onExit (pl.symAddr growOneMessageKeySym) ctx
      (rawVecGrowOneGrowSpec m.Heap m.Block selfPtr oldPtr 104 oldCap bs pa sa (Nat.max 64 m.reallocStackNeed))
  grow_one_spe_fresh_ok : ∀ selfPtr oldPtr pa sa,
    AbiCallOk onExit (pl.symAddr growOneSpeSym) ctx
      (rawVecGrowOneFreshSpec m.Heap m.Block selfPtr oldPtr 48 pa sa m.mallocStackNeed)
  grow_one_spe_grow_ok : ∀ selfPtr oldPtr oldCap bs pa sa,
    AbiCallOk onExit (pl.symAddr growOneSpeSym) ctx
      (rawVecGrowOneGrowSpec m.Heap m.Block selfPtr oldPtr 48 oldCap bs pa sa (Nat.max 64 m.reallocStackNeed))

theorem protocolSessionContracts_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {Rep : EdPointRep}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8)}
    (hpl : ProtocolFullPlacement pl) (hctx : ctx ⊢ ProtocolFullLoadedCtx pl)
    (hextRo : ctx ⊢ ProtocolExtRoCtx pl)
    (deps : ProtocolFullExtDeps onExit pl ctx m F Rep kyberDecaps spqrInitB2A) :
    ProtocolSessionContracts onExit pl ctx m :=
  have hcore := protocolFullLoadedCtx_to_core hctx
  have hcodecs := protocolFullLoadedCtx_to_codecsCoreNoTryFrom hctx
  have hsess := protocolFullLoadedCtx_to_session hctx
  have hsessCore := protocolFullLoadedCtx_to_sessionCore hctx
  have hset := protocolFullLoadedCtx_to_setSessionState hctx
  have hser := protocolFullLoadedCtx_to_sessionSerialize hctx
  have halloc := protocolFullLoadedCtx_to_allocDrop hctx
  have hmro := protocolExtRoCtx_to_mergedRo hextRo
  have hfmt := protocolFullLoadedCtx_to_fmtAndErr hctx hextRo
  have hmm := memmove_in_buf_of_deps hpl deps.ext.runtimeCtx deps.memmoveCode deps.ndef_memcpy
  have hprost := prostPrimitives_of_deps hpl hctx deps
  have hrc := sessionRecordCodecs_of_deps hpl hctx hextRo deps
  { session_state_new_ok := fun sretPtr ourIkPtr theirIkPtr rkPtr baseKeyPtr pqVecPtr dqOik dqTik dqRk dqBk ver ourIk theirIk rk baseKey pqState pa sa pn sln sn hpn hsln hsn =>
      session_state_new_sym_ok m sretPtr ourIkPtr theirIkPtr rkPtr baseKeyPtr pqVecPtr
        dqOik dqTik dqRk dqBk ver ourIk theirIk rk baseKey pqState pa sa pn sln sn
        hpl.core deps.ext.runtime hcore hsessCore deps.ext.runtimeCtx deps.ext.mallocCtx hpn hsln hsn
    session_state_local_ik_exact_ok := fun block sretPtr selfPtr dq sd sn hsn =>
      session_state_local_ik_exact_sym_ok block sretPtr selfPtr dq sd sn
        hpl.core hcore hsessCore halloc deps.ext.maxLogOff hsn hpl.log_align hpl.log_bnd
    session_state_local_ik_ok := fun block sretPtr selfPtr dq sd sn hok hal hsn =>
      session_state_local_ik_sym_ok block sretPtr selfPtr dq sd sn hok hal
        hpl.core hcore hsessCore halloc deps.ext.maxLogOff hsn hpl.log_align hpl.log_bnd
    session_state_remote_ik_exact_ok := fun block sretPtr selfPtr dq sd sn hsn =>
      session_state_remote_ik_exact_sym_ok block sretPtr selfPtr dq sd sn
        hpl.core hcore hsessCore halloc deps.ext.maxLogOff hsn hpl.log_align hpl.log_bnd
    session_state_remote_ik_ok := fun block sretPtr selfPtr dq sd sn hok hal hsn =>
      session_state_remote_ik_sym_ok block sretPtr selfPtr dq sd sn hok hal
        hpl.core hcore hsessCore halloc deps.ext.maxLogOff hsn hpl.log_align hpl.log_bnd
    session_state_set_unack_secs_ok := fun selfPtr baseKeyPtr dqBk sd opkId spkId baseKey tvSec tvNsec pa sa pn sln sn hpn hsln hsn =>
      session_state_set_unack_secs_sym_ok m selfPtr baseKeyPtr dqBk sd opkId spkId baseKey tvSec tvNsec
        pa sa pn sln sn hpl.core deps.ext.runtime hcore hsess deps.ext.runtimeCtx deps.ext.mallocCtx hpn hsln hsn
    session_state_set_unack_ok := fun selfPtr baseKeyPtr dqBk sd opkId spkId baseKey tvSec tvNsec pa sa pn sln sn hsec hnsec hts hpn hsln hsn =>
      session_state_set_unack_sym_ok m selfPtr baseKeyPtr dqBk sd opkId spkId baseKey tvSec tvNsec
        pa sa pn sln sn hsec hnsec hts hpl.core deps.ext.runtime hcore hsess
        deps.ext.runtimeCtx deps.ext.mallocCtx hpn hsln hsn
    session_state_unack_items_ts_ok := fun block sretPtr selfPtr dq sd sn hts hsn =>
      session_state_unack_items_ts_sym_ok block sretPtr selfPtr dq sd sn hts
        hpl.core deps.ext.runtime hcore hsessCore hfmt deps.ext.runtimeCtx deps.ext.maxLogOff
        hsn hpl.ro320_nz hpl.log_align hpl.log_bnd
    session_state_unack_items_ok := fun block sretPtr selfPtr dq sd sn panicStack hpanic hsn =>
      session_state_unack_items_sym_ok block sretPtr selfPtr dq sd sn panicStack
        hpl.core hpl.ext deps.ext.runtime hcore hsessCore hfmt deps.ext.runtimeCtx deps.ext.maxLogOff
        hpanic hsn hpl.ro320_nz hpl.log_align hpl.log_bnd
    session_state_with_sender_chain_ok := fun sretPtr selfPtr ourKpPtr ckPtr dqKp dqCk sd ourKp ck pa sa pn sln sn hpn hsln hsn =>
      session_state_with_sender_chain_sym_ok m sretPtr selfPtr ourKpPtr ckPtr dqKp dqCk sd ourKp ck
        pa sa pn sln sn hpl.core deps.ext.runtime hcore hsessCore halloc
        deps.ext.runtimeCtx deps.ext.mallocCtx hpn hsln hsn
    session_state_with_receiver_chain_ok := fun sretPtr selfPtr theirEkPtr ckPtr dqEk dqCk sd theirEk ck pa sa pn sln sn hlen5 hpn hsln hsn =>
      session_state_with_receiver_chain_sym_ok m sretPtr selfPtr theirEkPtr ckPtr dqEk dqCk sd theirEk ck
        pa sa pn sln sn hlen5 hpl.core deps.ext.runtime hcore hsessCore halloc
        deps.ext.runtimeCtx deps.ext.mallocCtx deps.ext.maxLogOff deps.memmoveCode
        hpn hsln hsn hpl.sym_memmove deps.ndef_memcpy hpl.log_align hpl.log_bnd
    set_unack_kyber_pre_key_id_ok := fun block selfPtr sd p preKeyId =>
      set_unack_kyber_pre_key_id_sym_ok block selfPtr sd p preKeyId hpl.core hsess
    set_kyber_ciphertext_ok := fun selfPtr sd ct pa sa =>
      set_kyber_ciphertext_sym_ok m selfPtr sd ct pa sa hpl.core hsessCore deps.ext.runtimeCtx deps.ext.mallocCtx
    clear_unack_pre_key_msg_ok := fun selfPtr sd pa sa =>
      clear_unack_pre_key_msg_sym_ok m selfPtr sd pa sa hpl.core hsessCore deps.ext.runtimeCtx deps.ext.mallocCtx
    set_session_state_raw_ok := fun recPtr srcStatePtr prev curr newSd pa sa =>
      set_session_state_raw_sym_ok m recPtr srcStatePtr prev curr newSd pa sa
        hpl.core halloc hset deps.ext.runtimeCtx deps.ext.mallocCtx
    set_session_state_ok := fun recPtr srcStatePtr rec newSess pa sa =>
      set_session_state_sym_ok m recPtr srcStatePtr rec newSess pa sa
        hpl.core halloc hset deps.ext.runtimeCtx deps.ext.mallocCtx
    session_structure_clone_ok := fun srcBlock sretPtr srcPtr dq sd pa sa hsym =>
      session_structure_clone_sym_ok m srcBlock sretPtr srcPtr dq sd pa sa hsym
        hpl.core hser deps.ext.runtimeCtx deps.ext.mallocCtx
    session_record_promote_state_ok := fun recPtr srcStatePtr prev curr newSd pa sa pn sln sn hnz hal hbnd hpn hsl hsn =>
      session_record_promote_state_sym_ok m hrc hmm recPtr srcStatePtr prev curr newSd pa sa pn sln sn
        hnz hal hbnd hpn hsl hsn hpl.core halloc hsessCore deps.ext.runtimeCtx deps.ext.mallocCtx
    session_record_promote_old_session_ok := fun recPtr srcStatePtr prev curr idx newSd pa sa pn sln sn hnz hal hbnd hpn hsl hsn =>
      session_record_promote_old_session_sym_ok m hrc hmm recPtr srcStatePtr prev curr idx newSd
        pa sa pn sln sn hnz hal hbnd hpn hsl hsn hpl.core halloc hsessCore deps.ext.runtimeCtx deps.ext.mallocCtx
    session_record_promote_matching_ok := fun sretPtr recPtr bkPtr dqBk prev curr ver bkBs pa sa pn sln sn hnz hal hbnd hpn hsl hsn =>
      session_record_promote_matching_sym_ok m hrc hmm deps.supp.subtle_black_box_hpke_ok
        sretPtr recPtr bkPtr dqBk prev curr ver bkBs pa sa pn sln sn hnz hal hbnd hpn hsl hsn
        hpl.ro169_nz hpl.core halloc hsessCore hmro hfmt deps.ext.runtimeCtx deps.ext.mallocCtx
    session_record_deserialize_ok := fun sretPtr slicePtr dqSlice bs pa sa cp cs hcp hcs =>
      session_record_deserialize_sym_ok m hrc sretPtr slicePtr dqSlice bs pa sa cp cs hcp hcs
        hpl.core halloc hsessCore hmro deps.ext.runtimeCtx deps.ext.mallocCtx
    session_record_serialize_budget_ok := fun pn sn st sretPtr recPtr dqRec prev curr pa sa hbnd hp hs hst =>
      session_record_serialize_budget_sym_ok m pn sn st sretPtr recPtr dqRec prev curr pa sa
        hbnd hp hs hst hpl.core halloc hcodecs hsessCore hser deps.ext.runtimeCtx deps.ext.mallocCtx hprost
    session_record_serialize_ok := fun sretPtr recPtr dqRec prev curr pa sa hbnd hp hs =>
      session_record_serialize_sym_ok m sretPtr recPtr dqRec prev curr pa sa hbnd hp hs
        hpl.core halloc hcodecs hsessCore hser deps.ext.runtimeCtx deps.ext.mallocCtx hprost
    grow_one_chain_fresh_ok := fun selfPtr oldPtr pa sa =>
      grow_one_chain_fresh_sym_ok m selfPtr oldPtr pa sa hpl.core halloc deps.ext.runtimeCtx deps.ext.mallocCtx
    grow_one_chain_grow_ok := fun selfPtr oldPtr oldCap bs pa sa =>
      grow_one_chain_grow_sym_ok m selfPtr oldPtr oldCap bs pa sa hpl.core halloc deps.ext.runtimeCtx deps.ext.mallocCtx
    grow_one_message_key_fresh_ok := fun selfPtr oldPtr pa sa =>
      grow_one_message_key_fresh_sym_ok m selfPtr oldPtr pa sa hpl.core halloc deps.ext.runtimeCtx deps.ext.mallocCtx
    grow_one_message_key_grow_ok := fun selfPtr oldPtr oldCap bs pa sa =>
      grow_one_message_key_grow_sym_ok m selfPtr oldPtr oldCap bs pa sa hpl.core halloc deps.ext.runtimeCtx deps.ext.mallocCtx
    grow_one_spe_fresh_ok := fun selfPtr oldPtr pa sa =>
      grow_one_spe_fresh_sym_ok m selfPtr oldPtr pa sa hpl.core halloc deps.ext.runtimeCtx deps.ext.mallocCtx
    grow_one_spe_grow_ok := fun selfPtr oldPtr oldCap bs pa sa =>
      grow_one_spe_grow_sym_ok m selfPtr oldPtr oldCap bs pa sa hpl.core halloc deps.ext.runtimeCtx deps.ext.mallocCtx }

/-! ## 2. PQXDH, Double Ratchet, & Triple Ratchet Contracts (`ProtocolRatchetPqxdhContracts`) -/

structure ProtocolRatchetPqxdhContracts (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8)) : Prop where
  handshake_keys_derive_ok : ∀ sretPtr secretsPtr dqSec secretsBs pa sa sn, 464 + 5120 ≤ sn →
    AbiCallOk onExit (pl.symAddr handshakeKeysDeriveSym) ctx
      (handshakeKeysDeriveSpec (pqxdhDeriveKeys F) m.Heap sretPtr secretsPtr dqSec secretsBs pa sa sn)
  initialize_bob_session_pqxdh_ok :
    ∀ sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr dqP dqCt dqRkp
      ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
      ourOpkKp selfSess ourRatchetKp pa sa pn sln sn,
      ProtocolPqxdhCanonPlacement pl → EdwardsTorsionFreePlacement pl →
      (ctx ⊢ EdwardsTorsionFreeCtx pl) →
      pqxdhAcceptPhysNeed + initBobPostAcceptPhysNeed ≤ pn →
      pqxdhAcceptSlotsNeed + initBobPostAcceptSlotsNeed ≤ sln →
      768 + Nat.max (4944 + pqxdhAcceptSubStack m) (initBobPostAcceptSubStack m) ≤ sn →
      AbiCallOk onExit (pl.symAddr initializeBobSessionSym) ctx
        (initializeBobSessionSpec m.Heap m.Block pqxdhBobPreDecapsOk
          (pqxdhBobEval F kyberDecaps spqrInitB2A) sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr
          dqP dqCt dqRkp ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
          ourOpkKp selfSess ourRatchetKp pa sa pn sln sn)
  initialize_bob_session_pqxdh_stuck_ok :
    ∀ callPhys callSlots callStack,
      ProtocolPqxdhCanonPlacement pl → EdwardsTorsionFreePlacement pl →
      (ctx ⊢ EdwardsTorsionFreeCtx pl) →
      pqxdhAcceptPhysNeed ≤ callPhys → pqxdhAcceptSlotsNeed ≤ callSlots →
      768 + (4944 + pqxdhAcceptSubStack m) ≤ callStack →
      ∀ (rb : MachineRegs) sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr dqP dqCt dqRkp
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
        ourOpkKp selfSess ourRatchetKp pa sa cap,
        rb.sp.toNat % 16 = 0 → callStack ≤ cap →
        rb.x8 = sretPtr → rb.x0 = paramsPtr → rb.x1 = ourRatchetKpPtr →
        sretPtr.toNat % 8 = 0 → sretPtr.toNat + 344 ≤ 2 ^ 64 →
        pqxdhBobPreDecapsOk ourIk ourIdSk ourSpkKp theirIk theirEk ctBs ourOpkKp = true →
        ¬ Kyber1024DecapsTerminates kpkSec → callPhys ≤ pa → callSlots ≤ sa →
        Reaches onExit (pl.symAddr initializeBobSessionSym)
          (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 344 ∗
            RecipientParamsOwn m.Block paramsPtr ctBoxPtr dqP
              ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ourOpkKp selfSess ∗
            RustBoxSliceOwn m.Block ctBoxPtr dqCt ctBs ∗
            KeyPairAt ourRatchetKpPtr dqRkp ourRatchetKp ∗ m.Heap pa sa)
          (SampleNttStuckPost pl)
  spqr_chain_params_ok : ∀ selfConn,
    AbiCallOk onExit (pl.symAddr spqrChainParamsSym) ctx (spqrChainParamsSpec selfConn)
  chain_key_to_pb_ok : ∀ sretPtr ckPtr dq ck pa sa,
    AbiCallOk onExit (pl.symAddr chainKeyToPbSym) ctx
      (chainKeyToPbSpec m.Heap m.Block sretPtr ckPtr dq ck pa sa m.mallocStackNeed)
  otr_apply_to_session_state_ok :
    ∀ otrPtr statePtr (otr : OutgoingTripleRatchet (List (BitVec 8))) sd pa sa,
      AbiCallOk onExit (pl.symAddr otrApplyToSessionStateSym) ctx
        (otrApplyToSessionStateSpec m.Heap m.Block otrPtr statePtr otr sd pa sa
          m.mallocStackNeed m.freeStackNeed)
  chain_key_message_keys_ok : ∀ ckPtr sretPtr dqCk ck pa sa sn, 80 + max 5120 m.mallocStackNeed ≤ sn →
    AbiCallOk onExit (pl.symAddr chainKeyMessageKeysSym) ctx
      (chainKeyMessageKeysCallSpec F m.Heap m.Block ckPtr sretPtr dqCk ck pa sa sn)
  chain_key_next_chain_key_ok : ∀ ckPtr sretPtr dqCk ck pa sa sn, 5200 ≤ sn →
    AbiCallOk onExit (pl.symAddr chainKeyNextChainKeySym) ctx
      (chainKeyNextChainKeyCallSpec F m.Heap ckPtr sretPtr dqCk ck pa sa sn)
  root_key_create_chain_ok :
    ∀ sretPtr rkPtr theirRkPtr ourPrivPtr dqRk dqTrk dqPriv rk theirRk ourPriv pa sa pn sln sn,
      rkPtr ≠ 0#64 → mallocPhysCost 32 ≤ pn → mallocSlotsCost 32 ≤ sln →
      576 + max (4256 + m.mallocStackNeed) (max 5120 m.freeStackNeed) ≤ sn →
      AbiCallOk onExit (pl.symAddr rootKeyCreateChainSym) ctx
        (rootKeyCreateChainSpec m.Heap m.Block (createChainEval F)
          sretPtr rkPtr theirRkPtr ourPrivPtr dqRk dqTrk dqPriv rk theirRk ourPriv pa sa pn sln sn)
  message_key_gen_generate_keys_ok :
    ∀ mkgPtr optKeyPtr sretPtr (mkg : MessageKeyGenerator) (salt : Salt) pa sa sn,
      496 + max 5120 m.freeStackNeed ≤ sn →
      AbiCallOk onExit (pl.symAddr messageKeyGenGenerateKeysSym) ctx
        (messageKeyGenGenerateKeysCallSpec F m.Heap m.Block mkgPtr optKeyPtr sretPtr mkg salt pa sa sn)
  mkg_generate_keys_ok :
    ∀ selfPtr pqOptPtr sretPtr (v : MessageKeyGenVal) (salt : Salt) pa sa panicStack sn,
      496 + max 5120 (max m.freeStackNeed panicStack) ≤ sn →
      (∀ mk s, v = .keys mk → salt = some s →
        AbiCallOk onExit (pl.symAddr panicSym) ctx (divergeSpec panicStack emp)) →
      AbiCallOk onExit (pl.symAddr mkgGenerateKeysSym) ctx
        (mkgGenerateKeysSpec F m.Heap m.Block selfPtr pqOptPtr sretPtr v salt pa sa sn)
  mkg_generate_keys_valid_ok :
    ∀ selfPtr pqOptPtr sretPtr (v : MessageKeyGenVal) (salt : Salt) pa sa sn,
      (∀ mk, v = .keys mk → salt = none) → 496 + max 5120 m.freeStackNeed ≤ sn →
      AbiCallOk onExit (pl.symAddr mkgGenerateKeysSym) ctx
        (mkgGenerateKeysSpec F m.Heap m.Block selfPtr pqOptPtr sretPtr v salt pa sa sn)
  ratchet_find_recv_chain_key_ok : ∀ block sretPtr rsPtr theirEkPtr dqRs dqEk rs theirEk sn, 464 ≤ sn →
    AbiCallOk onExit (pl.symAddr ratchetFindRecvChainKeySym) ctx
      (ratchetFindRecvChainKeySpec block sretPtr rsPtr theirEkPtr dqRs dqEk rs theirEk sn)
  ratchet_consume_message_key_abort_ok :
    ∀ abortPre sretPtr rsPtr theirEkPtr ckPtr addrStrPtr dqEk dqCk dqAddr
      (rs : RatchetState) theirEk ck counter (msgType : MessageType) addrStr pa sa pn sln panicStack sn,
      ratchetConsumeMkPhysNeed rs ck counter ≤ pn → ratchetConsumeMkSlotsNeed rs ck counter ≤ sln →
      ratchetConsumeMkStackNeed m panicStack ≤ sn →
      ((RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic →
        AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec panicStack abortPre)) →
      AbiCallOk onExit (pl.symAddr ratchetConsumeMessageKeySym) ctx
        (ratchetConsumeMessageKeyAbortSpec F m.Heap m.Block abortPre sretPtr rsPtr theirEkPtr
          ckPtr addrStrPtr dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr pa sa pn sln sn)
  ratchet_consume_message_key_ok :
    ∀ sretPtr rsPtr theirEkPtr ckPtr addrStrPtr dqEk dqCk dqAddr
      (rs : RatchetState) theirEk ck counter (msgType : MessageType) addrStr pa sa pn sln panicStack sn,
      dqCk = .full → ChainsOk rs → rs.maxForwardJumps < 2 ^ 64 →
      ratchetConsumeMkPhysNeed rs ck counter ≤ pn → ratchetConsumeMkSlotsNeed rs ck counter ≤ sln →
      ratchetConsumeMkStackNeed m panicStack ≤ sn →
      ((RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic →
        AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec panicStack emp)) →
      AbiCallOk onExit (pl.symAddr ratchetConsumeMessageKeySym) ctx
        (ratchetConsumeMessageKeySpec F m.Heap m.Block sretPtr rsPtr theirEkPtr ckPtr addrStrPtr
          dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr pa sa pn sln sn)
  ratchet_consume_message_key_valid_ok :
    ∀ sretPtr rsPtr theirEkPtr ckPtr addrStrPtr dqEk dqCk dqAddr
      (rs : RatchetState) theirEk ck counter (msgType : MessageType) addrStr pa sa pn sln sn,
      dqCk = .full → ChainsOk rs → rs.maxForwardJumps < 2 ^ 64 →
      (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 ≠ .error .panic →
      ratchetConsumeMkPhysNeed rs ck counter ≤ pn → ratchetConsumeMkSlotsNeed rs ck counter ≤ sln →
      ratchetConsumeMkStackNeed m 0 ≤ sn →
      AbiCallOk onExit (pl.symAddr ratchetConsumeMessageKeySym) ctx
        (ratchetConsumeMessageKeySpec F m.Heap m.Block sretPtr rsPtr theirEkPtr ckPtr addrStrPtr
          dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr pa sa pn sln sn)
  tr_apply_to_session_state_ok :
    ∀ trPtr statePtr (tr : TripleRatchet (List (BitVec 8))) sd pa sa pn sln sn,
      trApplyPhysNeed ≤ pn → trApplySlotsNeed ≤ sln → trApplyStackNeed m ≤ sn →
      AbiCallOk onExit (pl.symAddr trApplyToSessionStateSym) ctx
        (trApplyToSessionStateSpec m.Heap m.Block trPtr statePtr tr sd pa sa pn sln sn)
  otr_from_session_state_ok : ∀ sretPtr statePtr sd pa sa pn sln sn,
    otrFromPhysNeed ≤ pn → otrFromSlotsNeed ≤ sln → otrFromStackNeed m ≤ sn →
    AbiCallOk onExit (pl.symAddr otrFromSessionStateSym) ctx
      (otrFromSessionStateSpec m.Heap m.Block otrExtract otrSessionAfter sretPtr statePtr sd pa sa pn sln sn)
  tr_from_session_state_ok : ∀ sretPtr statePtr sd selfSession pa sa pn sln sn,
    ((∃ tr, trExtract sd selfSession = .ok tr) → ProtoReceiverChainsWf sd.receiverChains) →
    trFromPhysNeed ≤ pn → trFromSlotsNeed ≤ sln → trFromStackNeed m ≤ sn →
    AbiCallOk onExit (pl.symAddr trFromSessionStateSym) ctx
      (trFromSessionStateSpec m.Heap m.Block trExtract trSessionAfter sretPtr statePtr sd selfSession pa sa pn sln sn)

theorem protocolRatchetPqxdhContracts_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {Rep : EdPointRep}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8)}
    (hpl : ProtocolFullPlacement pl) (hctx : ctx ⊢ ProtocolFullLoadedCtx pl)
    (hextRo : ctx ⊢ ProtocolExtRoCtx pl)
    (deps : ProtocolFullExtDeps onExit pl ctx m F Rep kyberDecaps spqrInitB2A) :
    ProtocolRatchetPqxdhContracts onExit pl ctx m F kyberDecaps spqrInitB2A :=
  have hcore := protocolFullLoadedCtx_to_core hctx
  have hcanonCtx := protocolFullLoadedCtx_to_pqxdhCanon hctx
  have hcrypto := protocolFullLoadedCtx_to_crypto hctx
  have hsess := protocolFullLoadedCtx_to_sessionCore hctx
  have hrat := protocolFullLoadedCtx_to_ratchetPqxdh hctx
  have hratCore := protocolFullLoadedCtx_to_ratchetCore hctx
  have hfind := protocolFullLoadedCtx_to_findRecvChain hctx
  have hcmk := protocolFullLoadedCtx_to_consumeMk hctx
  have halloc := protocolFullLoadedCtx_to_allocDrop hctx
  have hmro := protocolExtRoCtx_to_mergedRo hextRo
  have hfmt := protocolFullLoadedCtx_to_fmtAndErr hctx hextRo
  have hmm := memmove_in_buf_of_deps hpl deps.ext.runtimeCtx deps.memmoveCode deps.ndef_memcpy
  { handshake_keys_derive_ok := fun sretPtr secretsPtr dqSec secretsBs pa sa sn hst =>
      handshake_keys_derive_sym_ok F m.Heap sretPtr secretsPtr dqSec secretsBs pa sa sn hst
        hpl.core hrat hcrypto deps.ext.runtimeCtx (deps.ext.crypto.sha256_compress_ok pa sa) deps.memset_ok
    initialize_bob_session_pqxdh_ok := fun sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr dqP dqCt dqRkp ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess ourRatchetKp pa sa pn sln sn hplCanon hplTf hctxTf hpn hsln hsn =>
      initialize_bob_session_pqxdh_sym_ok F kyberDecaps spqrInitB2A m
        sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr dqP dqCt dqRkp
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs
        ourOpkKp selfSess ourRatchetKp pa sa pn sln sn
        hpl.core hplCanon deps.ext.runtime deps.ext.crypto deps.supp
        hcore hcrypto hsess hrat halloc hcanonCtx hmro
        deps.ext.runtimeCtx deps.ext.mallocCtx deps.ext.spqr deps.memset_ok
        (public_key_is_canonical_atom_of_deps hpl hplCanon hplTf hctx hctxTf deps) hpn hsln hsn
    initialize_bob_session_pqxdh_stuck_ok := fun cp cs cst hplCanon hplTf hctxTf hpn hsln hsn rb sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr dqP dqCt dqRkp ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess ourRatchetKp pa sa cap hsp hcap hx8 hx0 hx1 hal h344 hpre hdiv hpa hsa =>
      initialize_bob_session_pqxdh_stuck F kyberDecaps m hpl.core hplCanon deps.ext.crypto deps.supp
        hrat hcore halloc hcanonCtx hmro deps.ext.runtimeCtx deps.ext.mallocCtx
        (public_key_is_canonical_atom_of_deps hpl hplCanon hplTf hctx hctxTf deps)
        cp cs cst hpn hsln hsn rb sretPtr paramsPtr ctBoxPtr ourRatchetKpPtr dqP dqCt dqRkp
        ourIk ourIdSk ourSpkKp theirIk theirEk kpkPub kpkSec ctBs ourOpkKp selfSess ourRatchetKp
        pa sa cap hsp hcap hx8 hx0 hx1 hal h344 hpre hdiv hpa hsa
    spqr_chain_params_ok := fun selfConn => spqr_chain_params_sym_ok selfConn hpl.core hratCore
    chain_key_to_pb_ok := fun sretPtr ckPtr dq ck pa sa =>
      chain_key_to_pb_sym_ok m sretPtr ckPtr dq ck pa sa hpl.core hratCore deps.ext.runtimeCtx deps.ext.mallocCtx
    otr_apply_to_session_state_ok := fun otrPtr statePtr otr sd pa sa =>
      otr_apply_to_session_state_sym_ok m otrPtr statePtr otr sd pa sa hpl.core hratCore deps.ext.runtimeCtx deps.ext.mallocCtx
    chain_key_message_keys_ok := fun ckPtr sretPtr dqCk ck pa sa sn hst =>
      chain_key_message_keys_sym_ok m F ckPtr sretPtr dqCk ck pa sa sn hst
        hpl.core hrat hcrypto deps.ext.runtimeCtx deps.ext.mallocCtx deps.ext.crypto deps.memset_ok
    chain_key_next_chain_key_ok := fun ckPtr sretPtr dqCk ck pa sa sn hst =>
      chain_key_next_chain_key_sym_ok F m.Heap ckPtr sretPtr dqCk ck pa sa sn hst
        hpl.core hrat hcrypto deps.ext.runtimeCtx deps.ext.crypto deps.memset_ok
    root_key_create_chain_ok := fun sretPtr rkPtr theirRkPtr ourPrivPtr dqRk dqTrk dqPriv rk theirRk ourPriv pa sa pn sln sn hrk hpn hsln hsn =>
      root_key_create_chain_sym_ok m F sretPtr rkPtr theirRkPtr ourPrivPtr dqRk dqTrk dqPriv
        rk theirRk ourPriv pa sa pn sln sn hrk hpn hsln hsn hpl.core deps.ext.runtime
        hrat hcore hcrypto hmro deps.ext.runtimeCtx deps.ext.mallocCtx
        deps.ext.crypto deps.memset_ok deps.supp.subtle_black_box_dalek_ok
    message_key_gen_generate_keys_ok := fun mkgPtr optKeyPtr sretPtr mkg salt pa sa sn hst =>
      message_key_gen_generate_keys_sym_ok m F mkgPtr optKeyPtr sretPtr mkg salt pa sa sn hst
        hpl.core hrat hcrypto deps.ext.runtimeCtx deps.ext.mallocCtx deps.ext.crypto deps.memset_ok
    mkg_generate_keys_ok := fun selfPtr pqOptPtr sretPtr v salt pa sa panicStack sn hst hpanic =>
      mkg_generate_keys_sym_ok m F selfPtr pqOptPtr sretPtr v salt pa sa panicStack sn hst
        hpl.core hrat hcrypto deps.ext.runtimeCtx deps.ext.mallocCtx deps.ext.crypto deps.memset_ok hpanic
    mkg_generate_keys_valid_ok := fun selfPtr pqOptPtr sretPtr v salt pa sa sn hvalid hst =>
      mkg_generate_keys_valid_sym_ok m F selfPtr pqOptPtr sretPtr v salt pa sa sn hvalid hst
        hpl.core hrat hcrypto deps.ext.runtimeCtx deps.ext.mallocCtx deps.ext.crypto deps.memset_ok
    ratchet_find_recv_chain_key_ok := fun block sretPtr rsPtr theirEkPtr dqRs dqEk rs theirEk sn hst =>
      ratchet_find_recv_chain_key_sym_ok block sretPtr rsPtr theirEkPtr dqRs dqEk rs theirEk sn hst
        hpl.core hcore hfind hmro hfmt deps.ext.maxLogOff
        deps.supp.subtle_black_box_dalek_ok hpl.ro297_nz hpl.log_align hpl.log_bnd
    ratchet_consume_message_key_abort_ok := fun abortPre sretPtr rsPtr theirEkPtr ckPtr addrStrPtr dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr pa sa pn sln panicStack sn hpn hsln hsn hpanic =>
      ratchet_consume_message_key_abort_sym_ok m F abortPre sretPtr rsPtr theirEkPtr ckPtr addrStrPtr
        dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr pa sa pn sln panicStack sn
        hpn hsln hsn hpl.core halloc hcore hcrypto hsess hfind hcmk hmro
        deps.ext.runtimeCtx deps.ext.mallocCtx deps.ext.maxLogOff
        deps.ext.crypto deps.supp.subtle_black_box_dalek_ok deps.memset_ok hmm hpanic
        hpl.log_align hpl.log_bnd
    ratchet_consume_message_key_ok := fun sretPtr rsPtr theirEkPtr ckPtr addrStrPtr dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr pa sa pn sln panicStack sn hdq hch hmj hpn hsln hsn hpanic =>
      ratchet_consume_message_key_sym_ok m F sretPtr rsPtr theirEkPtr ckPtr addrStrPtr
        dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr pa sa pn sln panicStack sn
        hdq hch hmj hpn hsln hsn hpl.core halloc hcore hcrypto hsess hfind hcmk hmro
        deps.ext.runtimeCtx deps.ext.mallocCtx deps.ext.maxLogOff
        deps.ext.crypto deps.supp.subtle_black_box_dalek_ok deps.memset_ok hmm hpanic
        hpl.log_align hpl.log_bnd
    ratchet_consume_message_key_valid_ok := fun sretPtr rsPtr theirEkPtr ckPtr addrStrPtr dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr pa sa pn sln sn hdq hch hmj hv hpn hsln hsn =>
      ratchet_consume_message_key_valid_sym_ok m F sretPtr rsPtr theirEkPtr ckPtr addrStrPtr
        dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr pa sa pn sln sn
        hdq hch hmj hv hpn hsln hsn hpl.core halloc hcore hcrypto hsess hfind hcmk hmro
        deps.ext.runtimeCtx deps.ext.mallocCtx deps.ext.maxLogOff
        deps.ext.crypto deps.supp.subtle_black_box_dalek_ok deps.memset_ok hmm hpl.log_align hpl.log_bnd
    tr_apply_to_session_state_ok := fun trPtr statePtr tr sd pa sa pn sln sn hpn hsln hsn =>
      tr_apply_to_session_state_sym_ok m trPtr statePtr tr sd pa sa pn sln sn
        hpl.core deps.ext.runtime hcore hsess hratCore halloc deps.ext.runtimeCtx deps.ext.mallocCtx hpn hsln hsn
    otr_from_session_state_ok := fun sretPtr statePtr sd pa sa pn sln sn hpn hsln hsn =>
      otr_from_session_state_sym_ok m sretPtr statePtr sd pa sa pn sln sn
        hpl.core hcore hsess hratCore halloc hmro deps.ext.maxLogOff
        deps.ext.runtimeCtx deps.ext.mallocCtx hpl.log_align hpl.log_bnd hpn hsln hsn
    tr_from_session_state_ok := fun sretPtr statePtr sd selfSession pa sa pn sln sn hrcs hpn hsln hsn =>
      tr_from_session_state_sym_ok m sretPtr statePtr sd selfSession pa sa pn sln sn
        hpl.core hcore hsess hratCore halloc hmro deps.ext.maxLogOff
        deps.ext.runtimeCtx deps.ext.mallocCtx hrcs hpl.log_align hpl.log_bnd hpn hsln hsn }

end LibsignalBinary.Proofs.Protocol.BundleSpec2
