/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.SessionMutators1

/-!
# `TripleRatchet::apply_to_session_state` (`Protocol.TripleRatchet1`, `P119`)

Shared symbol definitions for the `TripleRatchet` / `OutgoingTripleRatchet` subsystem in
[LibsignalBinary](../../../README.md)
and `0-sorry` `AbiCallOk` verification of `P119` (`TripleRatchet::apply_to_session_state`,
`0x268f60`, `rfl`-identical to `Cli.ExtDepsProtocol3.trApplyToSessionStateSpec`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.TripleRatchet1

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp
  SepPersistent Entails Reaches ReachesAt regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add ptsToUninit_zero ptsTo_uninit_of_full sepExists_intro sepExists_elim
  sepExists_mono sepImp_intro sepImp_mp sepImp_mp_symm pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_assoc emp_sepConj sepConj_emp sepConj_mono_left sepConj_mono_right bupd_intro bupd_frame_r)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (PublicKey PrivateKey KeyPair ChainKey SenderChain ReceiverChain
  RatchetState TripleRatchet OutgoingTripleRatchet SignalProtocolError)
open CryptoGames.LibsignalSessionApi (Session)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx
  rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolCoreCtx
  ProtocolAllocDropCtx ProtocolRatchetPqxdhCtx ProtocolMergedRoCtx ro_alias_cst16_off3b0)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own ProtoMessageKeyData
  ProtoMessageKeySliceOwn VecProtoMessageKeyOwn ProtoChainKeyData OptProtoChainKeyOwn ProtoChainData
  ProtoChainOwn ProtoChainSliceOwn VecProtoChainOwn OptProtoChainOwn OptPendingPreKeyOwn
  OptPendingKyberOwn ProtoSessionData SessionStructureOwn PublicKeyAt PrivateKeyAt KeyPairAt
  IdentityKeyAt ChainKeyAt OptSenderChainAt RatchetStateOwn TripleRatchetOwn)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec_frameX16
  freeBlockNoRefundSpec_frameX30 dropGlueVecMkSpec dropGlueVecMkSpec_frameX16
  dropGlueVecMkSpec_frameX30 drop_glue_vec_message_key_atom_ok dropGlueVecChainSpec
  dropGlueVecChainSpec_frameX16 dropGlueVecChainSpec_frameX30 drop_glue_vec_chain_atom_ok)
open LibsignalBinary.Proofs.Protocol.CoreCurve (BoxSliceRegsOwn publicKeySerializeSym
  publicKeySerializeSpec publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30
  public_key_serialize_sym_ok privateKeySerializeSym privateKeySerializeSpec
  privateKeySerializeSpec_frameX16 privateKeySerializeSpec_frameX30 private_key_serialize_sym_ok)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp reaches_contradict_false
  reaches_pure_4th reaches_mat_uninit reaches_forget_ptsTo reaches_merge_uninit
  reaches_strip_alloc_pure ptsToU64_pair_eq ofNat64_toNat ofNat64_eq_zero_iff
  ofNat64_add_one_ne_zero SimdCsEq simdCsEq_refl simdCsEq_upd simdCsEq_v8_15 simdCsEq_step
  RelocAt reloc_ptsTo reloc_pure reloc_pair reloc_congr reloc_hdr24 reloc_vecU8 reloc_vecChain
  uninit_of_reloc reaches_forget_reloc memcpy_u8_pure memcpy_in_rt)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (reaches_bind_framed reaches_forget_vec_data
  dealloc_no_refund_in_runtime_ctx slt_one_eq_true_iff leBytes128_readSlice32)
open LibsignalBinary.Generated.Protocol (cst16_off170Atom cst16_off3b0Atom cst16_off3b0AtomId
  rNvMNtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB2_21OutgoingTripleRatchet18from_session_stateAtom
  rNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet18from_session_stateAtom
  rNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet22apply_to_session_stateAtom)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueVecMkSpec_frameX16 dropGlueVecMkSpec_frameX30
  dropGlueVecChainSpec_frameX16 dropGlueVecChainSpec_frameX30
  publicKeySerializeSpec_frameX16 publicKeySerializeSpec_frameX30
  privateKeySerializeSpec_frameX16 privateKeySerializeSpec_frameX30
  VerifiedLibraries.MuslRust.memcpyUninitSpec_frameX16
  VerifiedLibraries.MuslRust.memcpyUninitSpec_frameX30

/-! ## 1. Symbols, Pure Update, & Canonical `AbiSpec` (`rfl`-Identical to `Cli.ExtDepsProtocol3`) -/

abbrev otrFromSessionStateAtom :=
  rNvMNtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB2_21OutgoingTripleRatchet18from_session_stateAtom

abbrev trFromSessionStateAtom :=
  rNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet18from_session_stateAtom

abbrev trApplyToSessionStateAtom :=
  rNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet22apply_to_session_stateAtom

@[expose] def otrFromSessionStateSym : String :=
  "_RNvMNtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB2_21OutgoingTripleRatchet18from_session_state"

@[expose] def trFromSessionStateSym : String :=
  "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet18from_session_state"

@[expose] def trApplyToSessionStateSym : String :=
  "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB4_13TripleRatchet22apply_to_session_state"

/-- Pure update of `ProtoSessionData` by `TripleRatchet::apply_to_session_state`
(`rfl`-identical to `Cli.ExtDepsProtocol3.applyTrProto`). -/
@[expose] def applyTrProto (tr : TripleRatchet (List (BitVec 8))) (sd : ProtoSessionData) :
    ProtoSessionData :=
  { sd with
    rootKey := CryptoGames.HMAC.keyToBytes32 tr.ratchet.rootKey
    receiverChains := tr.ratchet.receiverChains.map .ofReceiverChain
    pqRatchetState := tr.pqrState
    senderChain := tr.ratchet.senderChain.map .ofSenderChain
    previousCounter := tr.ratchet.previousCounter }

/-- Soundness of `applyTrProto` against `LibsignalSession.TripleRatchet.applyToSessionState`. -/
theorem applyTrProto_ofSession (tr : TripleRatchet (List (BitVec 8)))
    (s : Session (List (BitVec 8))) :
    applyTrProto tr (.ofSession s) =
      .ofSession { s with state := tr.applyToSessionState s.state } :=
  rfl

/-- Worst-case physical heap budget for `TripleRatchet::apply_to_session_state`. -/
@[expose] def trApplyPhysNeed : Nat :=
  4 * mallocPhysCost 32 + 2 * mallocPhysCost 33

/-- Worst-case slot heap budget for `TripleRatchet::apply_to_session_state`. -/
@[expose] def trApplySlotsNeed : Nat :=
  4 * mallocSlotsCost 32 + 2 * mallocSlotsCost 33

/-- Stack budget for `TripleRatchet::apply_to_session_state`. -/
@[expose] def trApplyStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  224 + max (32 + m.mallocStackNeed) (96 + m.freeStackNeed)

/-- `TripleRatchet::apply_to_session_state(trPtr @ x0 : 264 B, statePtr @ x1 : 344 B)`
(`rfl`-identical to `Cli.ExtDepsProtocol3.trApplyToSessionStateSpec`). -/
@[expose] def trApplyToSessionStateSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (trPtr statePtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (sd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = trPtr ∧ rb.x1 = statePtr ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    TripleRatchetOwn block trPtr .full tr ∗
    SessionStructureOwn block statePtr .full sd ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      ptsToUninit trPtr 264 ∗
      SessionStructureOwn block statePtr .full (applyTrProto tr sd) ∗
      heap pa sa

@[simp] theorem trApplyToSessionStateSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (trPtr statePtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (sd : ProtoSessionData)
    (pa sa pn sln sn : Nat) :
    (trApplyToSessionStateSpec heap block trPtr statePtr tr sd pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem trApplyToSessionStateSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (trPtr statePtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (sd : ProtoSessionData)
    (pa sa pn sln sn : Nat) :
    (trApplyToSessionStateSpec heap block trPtr statePtr tr sd pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 2. Byte-Copy & Uninit Reclamation Helpers for `TripleRatchet` -/

theorem orr_4_of_align16 {x : BitVec 64} (h : x.toNat % 16 = 0) :
    (x ||| 4#64) = x + 4#64 := by
  have hlow : x &&& 15#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    simpa [h] using Nat.and_two_pow_sub_one_eq_mod x.toNat 4
  have hand : x &&& 4#64 = 0#64 := by
    calc x &&& 4#64 = x &&& (15#64 &&& 4#64) := rfl
      _ = (x &&& 15#64) &&& 4#64 := (BitVec.and_assoc x 15#64 4#64).symm
      _ = 0#64 := by rw [hlow]; rfl
  exact (BitVec.add_eq_or_of_and_eq_zero x 4#64 hand).symm

theorem cst16_off3b0_extract (pl : LinkPlacement) :
    RODataAtomLoaded cst16_off3b0Atom pl ⊢
      ptsTo (pl.atomAddr cst16_off3b0AtomId) .discarded cst16_off3b0Atom.bytes :=
  Carbon.ObjLink.roDataAtomLoaded_noRelocs (by decide) (by decide)

theorem cst16_off3b0_le128 :
    leBytes128 (word128OfBytesLE cst16_off3b0Atom.bytes 0) =
      leBytes64 0#64 ++ leBytes64 32#64 := by
  decide

theorem tr_forget_iks {trPtr : BitVec 64} (tr : TripleRatchet (List (BitVec 8)))
    (htr264 : trPtr.toNat + 264 ≤ 2 ^ 64) :
    (IdentityKeyAt (trPtr + 0xc8#64) .full tr.localIdentityKey ∗
      IdentityKeyAt (trPtr + 0xe8#64) .full tr.remoteIdentityKey) ⊢
    |==> ptsToUninit (trPtr + 0xc8#64) 64 := by
  have hb64 : (trPtr + 0xc8#64).toNat + 64 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (0xc8#64 : BitVec 64).toNat = 200 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have r_a : RelocAt (fun q => ptsTo q .full tr.localIdentityKey.publicKey.bytes.toList) .full 32 := by
    have h := reloc_ptsTo .full tr.localIdentityKey.publicKey.bytes.toList
    rwa [tr.localIdentityKey.publicKey.bytes.toList_length] at h
  have r_b : RelocAt (fun q => ptsTo q .full tr.remoteIdentityKey.publicKey.bytes.toList) .full 32 := by
    have h := reloc_ptsTo .full tr.remoteIdentityKey.publicKey.bytes.toList
    rwa [tr.remoteIdentityKey.publicKey.bytes.toList_length] at h
  have hrel : RelocAt (fun q => IdentityKeyAt q .full tr.localIdentityKey ∗
      IdentityKeyAt (q + 32#64) .full tr.remoteIdentityKey) .full 64 := by
    dsimp only [IdentityKeyAt, PublicKeyAt]
    refine reloc_congr (fun q => ?_) (reloc_pair (reloc_pure r_a) (reloc_pure r_b))
    simp only [sepConj_assoc]
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using uninit_of_reloc hrel (trPtr + 0xc8#64) hb64

theorem tr_forget_rs_tail {trPtr : BitVec 64} (rs : RatchetState) (pad : List (BitVec 8))
    (htr264 : trPtr.toNat + 264 ≤ 2 ^ 64) (hpad4 : pad.length = 4) :
    (ptsToU64 (trPtr + 0xa0#64) .full (BitVec.ofNat 64 rs.maxForwardJumps) ∗
      ptsToU32 (trPtr + 0xa8#64) .full rs.previousCounter ∗
      ptsTo (trPtr + 0xac#64) .full pad) ⊢
    |==> ptsToUninit (trPtr + 0xa0#64) 16 := by
  have hb16 : (trPtr + 0xa0#64).toNat + 16 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (0xa0#64 : BitVec 64).toNat = 160 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have r_pad : RelocAt (fun q => ptsTo q .full pad) .full 4 := by
    have h := reloc_ptsTo .full pad; rwa [hpad4] at h
  have hrel : RelocAt (fun q => ptsToU64 q .full (BitVec.ofNat 64 rs.maxForwardJumps) ∗
      ptsToU32 (q + 8#64) .full rs.previousCounter ∗ ptsTo (q + 12#64) .full pad) .full 16 := by
    have hl64 : (leBytes64 (BitVec.ofNat 64 rs.maxForwardJumps)).length = 8 := by simp
    have hl32 : (leBytes32 rs.previousCounter).length = 4 := by simp
    refine reloc_congr (fun q => ?_) (reloc_pair (reloc_pair
      (reloc_ptsTo .full (leBytes64 (BitVec.ofNat 64 rs.maxForwardJumps)))
      (reloc_ptsTo .full (leBytes32 rs.previousCounter))) r_pad)
    simp only [hl64, hl32, Nat.reduceAdd, sepConj_assoc]; rfl
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using uninit_of_reloc hrel (trPtr + 0xa0#64) hb16

private theorem copy104_chunks {bs : List (BitVec 8)} (h : bs.length = 104) :
    (leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16)) ++
    (leBytes128 (word128OfBytesLE bs 32) ++ leBytes128 (word128OfBytesLE bs 48)) ++
    (leBytes128 (word128OfBytesLE bs 64) ++ leBytes128 (word128OfBytesLE bs 80)) ++
    leBytes64 (word64OfBytesLE bs 96) = bs := by
  have c0 : leBytes128 (word128OfBytesLE bs 0) = (bs.drop 0).take 16 :=
    Carbon.Pure.leBytes128_word128OfBytesLE (by omega)
  have c1 : leBytes128 (word128OfBytesLE bs 16) = (bs.drop 16).take 16 :=
    Carbon.Pure.leBytes128_word128OfBytesLE (by omega)
  have c2 : leBytes128 (word128OfBytesLE bs 32) = (bs.drop 32).take 16 :=
    Carbon.Pure.leBytes128_word128OfBytesLE (by omega)
  have c3 : leBytes128 (word128OfBytesLE bs 48) = (bs.drop 48).take 16 :=
    Carbon.Pure.leBytes128_word128OfBytesLE (by omega)
  have c4 : leBytes128 (word128OfBytesLE bs 64) = (bs.drop 64).take 16 :=
    Carbon.Pure.leBytes128_word128OfBytesLE (by omega)
  have c5 : leBytes128 (word128OfBytesLE bs 80) = (bs.drop 80).take 16 :=
    Carbon.Pure.leBytes128_word128OfBytesLE (by omega)
  have c6 : leBytes64 (word64OfBytesLE bs 96) = (bs.drop 96).take 8 :=
    Carbon.Pure.leBytes64_word64OfBytesLE (by omega)
  rw [c0, c1, c2, c3, c4, c5, c6]
  have j : ∀ (k m : Nat) (l : List (BitVec 8)),
      (l.drop k).take m ++ l.drop (k + m) = l.drop k := fun k m l => by
    have hd : l.drop (k + m) = (l.drop k).drop m := by rw [List.drop_drop]
    rw [hd, List.take_append_drop]
  have ht6 : (bs.drop 96).take 8 = bs.drop 96 := List.take_of_length_le (by simp [h])
  simp only [ht6, List.append_assoc]
  rw [show (96 : Nat) = 80 + 16 from rfl, j 80 16 bs,
      show (80 : Nat) = 64 + 16 from rfl, j 64 16 bs,
      show (64 : Nat) = 48 + 16 from rfl, j 48 16 bs,
      show (48 : Nat) = 32 + 16 from rfl, j 32 16 bs,
      show (32 : Nat) = 16 + 16 from rfl, j 16 16 bs,
      show (16 : Nat) = 0 + 16 from rfl, j 0 16 bs, List.drop_zero]

theorem join_copy104_ptsTo {p : BitVec 64} {bs : List (BitVec 8)}
    (hp : p.toNat + 104 ≤ 2 ^ 64) (h : bs.length = 104) :
    (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16)) ∗
      ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE bs 32) ++ leBytes128 (word128OfBytesLE bs 48)) ∗
      ptsTo (p + 64#64) .full (leBytes128 (word128OfBytesLE bs 64) ++ leBytes128 (word128OfBytesLE bs 80)) ∗
      ptsTo (p + 96#64) .full (leBytes64 (word64OfBytesLE bs 96))) =
    ptsTo p .full bs := by
  have m1 := (ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16))
    (bs2 := leBytes128 (word128OfBytesLE bs 32) ++ leBytes128 (word128OfBytesLE bs 48))
    (by simp)).symm
  rw [show (leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16)).length = 32 by simp] at m1
  have m2 := (ptsTo_append (addr := p) (dq := .full)
    (bs1 := (leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16)) ++
            (leBytes128 (word128OfBytesLE bs 32) ++ leBytes128 (word128OfBytesLE bs 48)))
    (bs2 := leBytes128 (word128OfBytesLE bs 64) ++ leBytes128 (word128OfBytesLE bs 80))
    (by simp)).symm
  rw [show ((leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16)) ++
      (leBytes128 (word128OfBytesLE bs 32) ++ leBytes128 (word128OfBytesLE bs 48))).length = 64
      by simp] at m2
  have m3 := (ptsTo_append (addr := p) (dq := .full)
    (bs1 := ((leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16)) ++
            (leBytes128 (word128OfBytesLE bs 32) ++ leBytes128 (word128OfBytesLE bs 48))) ++
            (leBytes128 (word128OfBytesLE bs 64) ++ leBytes128 (word128OfBytesLE bs 80)))
    (bs2 := leBytes64 (word64OfBytesLE bs 96))
    (by simp)).symm
  rw [show (((leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16)) ++
      (leBytes128 (word128OfBytesLE bs 32) ++ leBytes128 (word128OfBytesLE bs 48))) ++
      (leBytes128 (word128OfBytesLE bs 64) ++ leBytes128 (word128OfBytesLE bs 80))).length = 96
      by simp] at m3
  have h1 := hp
  rw [← sepConj_assoc, m1, ← sepConj_assoc, m2, m3, copy104_chunks h]

@[expose] def someScBytes (sc : SenderChain) : List (BitVec 8) :=
  leBytes32 1#32 ++
    (sc.ratchetKey.publicKey.bytes.toList ++
      (sc.ratchetKey.privateKey.bytes.toList ++
        (keyToBytes32 sc.chainKey.key ++ leBytes32 sc.chainKey.index)))

theorem someScBytes_len (sc : SenderChain) : (someScBytes sc).length = 104 := by
  simp [someScBytes, sc.ratchetKey.publicKey.bytes.toList_length,
    sc.ratchetKey.privateKey.bytes.toList_length, keyToBytes32]

theorem optSenderChain_some_eq {p : BitVec 64} (sc : SenderChain)
    (hp : p.toNat + 104 ≤ 2 ^ 64) :
    OptSenderChainAt p .full (some sc) = ptsTo p .full (someScBytes sc) := by
  dsimp only [OptSenderChainAt, KeyPairAt, PublicKeyAt, PrivateKeyAt, ChainKeyAt, ptsToU32, someScBytes]
  have hp64 : (p + 4#64).toNat + 64 ≤ 2 ^ 64 := by bv_omega
  have hp32a : (p + 4#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have hp32b : ((p + 4#64) + 32#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have hp36 : (p + 0x44#64).toNat + 36 ≤ 2 ^ 64 := by bv_omega
  rw [pure_eq_emp hp, pure_eq_emp hp64, pure_eq_emp hp32a, pure_eq_emp hp32b, pure_eq_emp hp36]
  simp only [emp_sepConj]
  have l4a : (leBytes32 1#32).length = 4 := by simp
  have l32p : sc.ratchetKey.publicKey.bytes.toList.length = 32 := sc.ratchetKey.publicKey.bytes.toList_length
  have l32s : sc.ratchetKey.privateKey.bytes.toList.length = 32 := sc.ratchetKey.privateKey.bytes.toList_length
  have l32c : (keyToBytes32 sc.chainKey.key).length = 32 := by simp [keyToBytes32]
  have l4i : (leBytes32 sc.chainKey.index).length = 4 := by simp
  rw [ptsTo_append (by simp [l4a, l32p, l32s, l32c, l4i]), l4a,
      ptsTo_append (by simp [l32p, l32s, l32c, l4i]), l32p,
      ptsTo_append (by simp [l32s, l32c, l4i]), l32s,
      ptsTo_append (by simp [l32c, l4i]), l32c]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

@[expose] def TrSavedStack (spFrame : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsTo (spFrame + 0x80#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (spFrame + 0x90#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
  ptsTo (spFrame + 0xa0#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
  ptsTo (spFrame + 0xb0#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
  ptsTo (spFrame + 0xc0#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (spFrame + 0xd0#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

@[expose] def NewScWords (statePtr w21 w22 w23 w24 w25 : BitVec 64) (w28 : BitVec 32)
    (ckPad : List (BitVec 8)) : SepProp :=
  ptsToU64 (statePtr + 0x90#64) .full w21 ∗
  ptsToU64 (statePtr + 0x98#64) .full w22 ∗
  ptsToU64 (statePtr + 0xa0#64) .full w21 ∗
  ptsToU64 (statePtr + 0xa8#64) .full w23 ∗
  ptsToU64 (statePtr + 0xb0#64) .full w24 ∗
  ptsToU64 (statePtr + 0xb8#64) .full w23 ∗
  ptsToU64 (statePtr + 0xc0#64) .full 0#64 ∗
  ptsToU64 (statePtr + 0xc8#64) .full 8#64 ∗
  ptsToU64 (statePtr + 0xd0#64) .full 0#64 ∗
  ptsToU64 (statePtr + 0xd8#64) .full 32#64 ∗
  ptsToU64 (statePtr + 0xe0#64) .full w25 ∗
  ptsToU64 (statePtr + 0xe8#64) .full 32#64 ∗
  ptsToU32 (statePtr + 0xf0#64) .full w28 ∗
  ptsTo (statePtr + 0xf4#64) .full ckPad

/-! ## 3. Seam Lemmas for `P119` (`TripleRatchet::apply_to_session_state`) -/

set_option maxHeartbeats 400000 in
theorem tr_apply_tail_120 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (tr : TripleRatchet (List (BitVec 8)))
    (oldRcs : List ProtoChainData) (oldPq : List (BitVec 8))
    (spFrame : BitVec 64) (stackRem : Nat) (rb0 rb : MachineRegs) (paCur saCur : Nat)
    (w21 w22 w23 w24 w25 w28 : BitVec 64) ( WandRes : SepProp )
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded trApplyToSessionStateAtom pl)
    (hcst3b0 : ctx ⊢ ptsTo (pl.atomAddr cst16_off3b0AtomId) .discarded cst16_off3b0Atom.bytes)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hst344 : rb0.x1.toNat + 344 ≤ 2 ^ 64)
    (hsp_eq : spFrame = rb0.sp - 224#64) (hsp_bound : 224 ≤ rb0.sp.toNat)
    (hsp_al : spFrame.toNat % 16 = 0)
    (hstack_rem : 96 + m.freeStackNeed ≤ stackRem)
    (hwand : ∀ ckPad : List (BitVec 8), ckPad.length = 4 →
      (WandRes ∗ NewScWords rb0.x1 w21 w22 w23 w24 w25 (BitVec.truncate 32 w28) ckPad) ⊢
        OptProtoChainOwn m.Block (rb0.x1 + 0x90#64) .full (tr.ratchet.senderChain.map .ofSenderChain))
    (e_sp : rb.sp = spFrame) (e_29 : rb.x29 = spFrame + 128#64)
    (e_19 : rb.x19 = rb0.x0) (e_20 : rb.x20 = rb0.x1)
    (e_21 : rb.x21 = w21) (e_22 : rb.x22 = w22) (e_23 : rb.x23 = w23)
    (e_24 : rb.x24 = w24) (e_25 : rb.x25 = w25) (e_28 : rb.x28 = w28)
    (hsimd : SimdCsEq rb0 rb) :
    Reaches onExit (pl.atomAddr trApplyToSessionStateAtom.id + 0x120#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spFrame stackRem ∗
        VecProtoChainOwn m.Block rb0.x0 .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
        ptsToUninit (rb0.x0 + 0x18#64) 152 ∗
        RustVecU8Own m.Block (rb0.x0 + 0xb0#64) .full tr.pqrState ∗
        ptsToUninit (rb0.x0 + 0xc8#64) 64 ∗
        VecProtoChainOwn m.Block (rb0.x1 + 0x48#64) .full oldRcs ∗
        RustVecU8Own m.Block (rb0.x1 + 0x78#64) .full oldPq ∗
        ptsToUninit (rb0.x1 + 0x90#64) 104 ∗
        WandRes ∗
        ptsToUninit spFrame 128 ∗ TrSavedStack spFrame rb0 ∗ m.Heap paCur saCur)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (224 + stackRem) ∗
        (ptsToUninit rb0.x0 264 ∗
          VecProtoChainOwn m.Block (rb0.x1 + 0x48#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
          RustVecU8Own m.Block (rb0.x1 + 0x78#64) .full tr.pqrState ∗
          OptProtoChainOwn m.Block (rb0.x1 + 0x90#64) .full (tr.ratchet.senderChain.map .ofSenderChain) ∗
          m.Heap paCur saCur)) := by
  have hv_ch := hpl.no_veneers trApplyToSessionStateAtom.id 0x150
  have hv_pq := hpl.no_veneers trApplyToSessionStateAtom.id 0x178
  have hr : rb =
      { rb with sp := spFrame, x29 := spFrame + 128#64, x19 := rb0.x0, x20 := rb0.x1,
                x21 := w21, x22 := w22, x23 := w23, x24 := w24, x25 := w25, x28 := w28 } := by
    cases rb; dsimp only at e_sp e_29 e_19 e_20 e_21 e_22 e_23 e_24 e_25 e_28 ⊢
    rw [e_sp, e_29, e_19, e_20, e_21, e_22, e_23, e_24, e_25, e_28]
  rw [hr]
  have hsplit104 : ptsToUninit (rb0.x1 + 0x90#64) 104 =
      (ptsToUninit (rb0.x1 + 0x90#64) 100 ∗ ptsToUninit (rb0.x1 + 0xf4#64) 4) := by
    rw [ptsToUninit_add (addr := rb0.x1 + 0x90#64) (m := 100) (n := 4) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hsplit104]
  sym_steps to 0x12c
  apply Carbon.Reaches.with_ctx_ptsTo_discarded hcst3b0
  sym_step
  apply Carbon.Reaches.drop_discarded_after_regs
  sym_steps to 0x150
  rw [cst16_off3b0_le128]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h8w : BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 := rfl
  have h32w : BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = 32#64 := rfl
  rw [h8w, h32w,
      ← ptsToU64_pair_eq (rb0.x1 + 0x90#64), ← ptsToU64_pair_eq (rb0.x1 + 0xa0#64),
      ← ptsToU64_pair_eq (rb0.x1 + 0xb0#64), ← ptsToU64_pair_eq (rb0.x1 + 0xc0#64),
      ← ptsToU64_pair_eq (rb0.x1 + 0xd0#64), ← ptsToU64_pair_eq (rb0.x1 + 0xe0#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_mat_uninit (rb0.x1 + 0xf4#64) 4 (by sep_frame; exact Entails.rfl) fun ckPad hckPad => ?_
  have hpack_sc := hwand ckPad hckPad
  conv at hpack_sc => dsimp only [NewScWords, ptsToU64, ptsToU32]
  sep_rw [hpack_sc]
  -- Drop `oldRcs` via `drop_glue<Vec<Chain>>`
  sym_bind_regs rbPreCh
  have hsimd_preCh : SimdCsEq rb0 rbPreCh := simdCsEq_v8_15 hsimd
  sym_call (drop_glue_vec_chain_atom_ok m (rb0.x1 + 0x48#64) oldRcs paCur saCur hpl hdrop hrt hm)
  have hsimd1 := simdCsEq_step hsimd_preCh ‹CalleeSavedPreserved _ _›
  -- Open `tr.ratchet.receiverChains`, `tr.pqrState`, and `oldPq`
  let newRcs := tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain
  conv in (VecProtoChainOwn m.Block rb0.x0 .full _) => dsimp only [VecProtoChainOwn]
  conv in (RustVecU8Own m.Block (rb0.x0 + 0xb0#64) .full tr.pqrState) => dsimp only [RustVecU8Own]
  conv in (RustVecU8Own m.Block (rb0.x1 + 0x78#64) .full oldPq) => dsimp only [RustVecU8Own]
  sym_open_inv as ⟨rcCap, rcBuf, pqCap, pqBuf, oldPqCap, oldPqBuf,
    _, hrcLe, hrc63, hrc104, hrcNe, hrcAl, hrcBnd,
    _, hpqLe, hpq63, hpqNe, hpqBnd,
    hpqState24, holdPqLe, holdPq63, holdPqNe, holdPqBnd⟩
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb0.x0 (BitVec.ofNat 64 rcCap) rcBuf)]
  sep_rw [Entails.of_eq (by
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using
      ptsToU64_pair_eq (rb0.x0 + 0xb0#64) (BitVec.ofNat 64 pqCap) pqBuf)]
  sym_steps to 0x16c
  rw [Carbon.Pure.leBytes128_append, ← ptsToU64_pair_eq (rb0.x1 + 0x48#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hrcState24 : (rb0.x1 + 0x48#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have hpack_rc :
      (ptsToU64 (rb0.x1 + 0x48#64) .full (BitVec.ofNat 64 rcCap) ∗
        ptsToU64 (rb0.x1 + 0x50#64) .full rcBuf ∗
        ptsTo (rb0.x1 + 0x58#64) .full (leBytes64 (BitVec.ofNat 64 newRcs.length)) ∗
        if rcCap = 0 then emp
        else ProtoChainSliceOwn m.Block rcBuf .full newRcs ∗
          ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * newRcs.length))
            (104 * (rcCap - newRcs.length)) ∗
          m.Block rcBuf (104 * rcCap)) ⊢
      VecProtoChainOwn m.Block (rb0.x1 + 0x48#64) .full newRcs := by
    dsimp only [VecProtoChainOwn]
    refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) rcCap)
    refine Entails.trans ?_ (sepExists_intro _ rcBuf)
    rw [pure_eq_emp ⟨hrcState24, hrcLe, hrc63, hrc104, hrcNe, hrcAl, hrcBnd⟩, emp_sepConj]
    dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte]; sep_frame
  sep_rw [hpack_rc]
  refine reaches_forget_ptsTo rb0.x0 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (rb0.x0 + 16#64) 8 (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_merge_uninit rb0.x0 16 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit rb0.x0 24 152 (by decide) (by sep_frame; exact Entails.rfl) ?_
  have hend_pq : ∀ (rb2 : MachineRegs),
      rb2.sp = spFrame → rb2.x19 = rb0.x0 → rb2.x21 = rb0.x1 + 0x78#64 → SimdCsEq rb0 rb2 →
      Reaches onExit (pl.atomAddr trApplyToSessionStateAtom.id + 0x17c#64)
        (ctx ∗ regsOwn rb2 ∗ StackBelow spFrame stackRem ∗
          ptsToUninit rb0.x0 176 ∗
          ptsTo (rb0.x0 + 0xb0#64) .full (leBytes64 (BitVec.ofNat 64 pqCap) ++ leBytes64 pqBuf) ∗
          ptsToU64 (rb0.x0 + 0xc0#64) .full (BitVec.ofNat 64 tr.pqrState.length) ∗
          (if pqCap = 0 then emp
           else ptsTo pqBuf .full tr.pqrState ∗
             ptsToUninit (pqBuf + BitVec.ofNat 64 tr.pqrState.length) (pqCap - tr.pqrState.length) ∗
             m.Block pqBuf pqCap) ∗
          ptsToUninit (rb0.x0 + 0xc8#64) 64 ∗
          VecProtoChainOwn m.Block (rb0.x1 + 0x48#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
          ptsToUninit (rb0.x1 + 0x78#64) 24 ∗
          OptProtoChainOwn m.Block (rb0.x1 + 0x90#64) .full (tr.ratchet.senderChain.map .ofSenderChain) ∗
          ptsToUninit spFrame 128 ∗ TrSavedStack spFrame rb0 ∗ m.Heap paCur saCur)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (224 + stackRem) ∗
          (ptsToUninit rb0.x0 264 ∗
            VecProtoChainOwn m.Block (rb0.x1 + 0x48#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
            RustVecU8Own m.Block (rb0.x1 + 0x78#64) .full tr.pqrState ∗
            OptProtoChainOwn m.Block (rb0.x1 + 0x90#64) .full (tr.ratchet.senderChain.map .ofSenderChain) ∗
            m.Heap paCur saCur)) := by
    intro rb2 hs2 h19_2 h21_2 hsimd_e
    have hr2 : rb2 = { rb2 with sp := spFrame, x19 := rb0.x0, x21 := rb0.x1 + 0x78#64 } := by
      cases rb2; dsimp only at hs2 h19_2 h21_2 ⊢; rw [hs2, h19_2, h21_2]
    rw [hr2]; dsimp only [TrSavedStack, ptsToU64]
    subst hsp_eq
    sym_steps
    sym_stack_free
    rw [show stackRem + 224 = 224 + stackRem by omega]
    rw [Carbon.Pure.leBytes128_append, ← ptsToU64_pair_eq (rb0.x1 + 0x78#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_forget_ptsTo (rb0.x0 + 0xb0#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (rb0.x0 + 0xc0#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_merge_uninit (rb0.x0 + 0xb0#64) 16 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 176 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 200 64 (by decide) (by sep_frame; exact Entails.rfl) ?_
    have hsimd_f := simdCsEq_v8_15 hsimd_e
    obtain ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ := hsimd_f
    have hpack_pq :
        (ptsToU64 (rb0.x1 + 0x78#64) .full (BitVec.ofNat 64 pqCap) ∗
          ptsToU64 (rb0.x1 + 0x80#64) .full pqBuf ∗
          ptsTo (rb0.x1 + 0x88#64) .full (leBytes64 (BitVec.ofNat 64 tr.pqrState.length)) ∗
          if pqCap = 0 then emp
          else ptsTo pqBuf .full tr.pqrState ∗
            ptsToUninit (pqBuf + BitVec.ofNat 64 tr.pqrState.length) (pqCap - tr.pqrState.length) ∗
            m.Block pqBuf pqCap) ⊢
        RustVecU8Own m.Block (rb0.x1 + 0x78#64) .full tr.pqrState := by
      dsimp only [RustVecU8Own]
      refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) pqCap)
      refine Entails.trans ?_ (sepExists_intro _ pqBuf)
      rw [pure_eq_emp ⟨hpqState24, hpqLe, hpq63, hpqNe, hpqBnd⟩, emp_sepConj]
      dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte]; sep_frame
    sym_ret
    sep_rw [hpack_pq]; sep_frame
  by_cases hpq0 : oldPqCap = 0
  · subst hpq0; simp only [↓reduceIte]
    sym_branch hpq_br
    refine reaches_forget_reloc (reloc_hdr24 .full 0#64 oldPqBuf (BitVec.ofNat 64 oldPq.length))
      (rb0.x1 + 0x78#64) hpqState24
      (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rb2
    exact Reaches.mono_pre (by sep_frame)
      (hend_pq rb2 rfl rfl rfl (simdCsEq_v8_15 hsimd1))
  · simp only [hpq0, ↓reduceIte]
    sym_branch hpq_br
    · exfalso; exact hpq0 ((ofNat64_eq_zero_iff (by omega)).mp hpq_br)
    · refine reaches_forget_vec_data oldPqBuf oldPqCap oldPq holdPqLe (by omega)
        (by sep_frame; exact Entails.rfl) ?_
      sym_steps
      sym_bind_regs rbPrePq
      have hsimd_prePq : SimdCsEq rb0 rbPrePq := simdCsEq_v8_15 hsimd1
      sym_call (dealloc_no_refund_in_runtime_ctx m oldPqBuf oldPqCap paCur saCur hpl hrt hm)
      have hsimd2 := simdCsEq_step hsimd_prePq ‹CalleeSavedPreserved _ _›
      refine reaches_forget_reloc (reloc_hdr24 .full (BitVec.ofNat 64 oldPqCap) oldPqBuf (BitVec.ofNat 64 oldPq.length))
        (rb0.x1 + 0x78#64) hpqState24
        (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rb2
      exact Reaches.mono_pre (by sep_frame) (hend_pq rb2 rfl rfl rfl hsimd2)

end LibsignalBinary.Proofs.Protocol.TripleRatchet1
