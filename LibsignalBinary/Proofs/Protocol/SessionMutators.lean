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
public import LibsignalBinary.Proofs.Protocol.SessionMutators1 -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.SessionClone0

/-! # `SessionState`, `SessionRecord`, & Ratchet Mutators (`Protocol.SessionMutators`) — `0-sorry` `AbiCallOk` contracts (`_atom_ok` and `_sym_ok`) and `.FrameX16` / `.FrameX30` -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionMutators

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp SepPersistent Entails Reaches regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsToUninit_zero sepExists_intro sepImp_intro sepImp_mp_symm pure_sepConj_elim_left sepConj_assoc emp_sepConj sepConj_emp sepConj_mono_left bupd_intro bupd_mono bupd_frame_l bupd_frame_r)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (ChainKey OutgoingTripleRatchet)
open CryptoGames.LibsignalSessionApi (Session)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolRatchetPqxdhCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own ProtoMessageKeyData ProtoChainKeyData OptProtoChainKeyOwn ProtoChainData ProtoChainOwn ProtoMessageKeySliceOwn VecProtoMessageKeyOwn OptProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn ProtoSessionData SessionStructureOwn ChainKeyAt PublicKeyAt PrivateKeyAt KeyPairAt IdentityKeyAt OutgoingTripleRatchetOwn)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp reaches_contradict_false reaches_pure_4th reaches_mat_uninit reaches_forget_ptsTo reaches_merge_uninit reaches_strip_alloc_pure ptsToU64_pair_eq ofNat64_eq_zero_iff ofNat64_add_one_ne_zero SimdCsEq simdCsEq_refl simdCsEq_upd simdCsEq_v8_15 simdCsEq_step RelocAt reloc_ptsTo reloc_pure reloc_pair reloc_congr reloc_hdr24 uninit_of_reloc reaches_forget_reloc)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (reaches_bind_framed reaches_forget_vec_data dealloc_no_refund_in_runtime_ctx slt_one_eq_true_iff cmn3_hi_false leBytes128_pair_of_len32 leBytes128_readSlice32 SessionCoreFrame)
open LibsignalBinary.Generated.Protocol (rNvMNtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB2_21OutgoingTripleRatchet22apply_to_session_stateAtom)

export LibsignalBinary.Proofs.Protocol.SessionMutators1 (spqrChainParamsAtom spqrChainParamsSym spqrChainParamsSpec spqr_chain_params_atom_ok spqr_chain_params_sym_ok)
export LibsignalBinary.Proofs.Protocol.SessionMutators1 (spqrChainParamsSpec_frameX16 spqrChainParamsSpec_frameX30 setUnackKyberPreKeyIdSpec_frameX16 setUnackKyberPreKeyIdSpec_frameX30)
export LibsignalBinary.Proofs.Protocol.SessionMutators1 (setUnackKyberPreKeyIdAtom setUnackKyberPreKeyIdSym setUnackKyberPreKeyIdSpec set_unack_kyber_pre_key_id_atom_ok set_unack_kyber_pre_key_id_sym_ok)
export LibsignalBinary.Proofs.Protocol.SessionMutators1 (setKyberCiphertextAtom setKyberCiphertextSym setKyberCiphertextSpec set_kyber_ciphertext_atom_ok set_kyber_ciphertext_sym_ok)
export LibsignalBinary.Proofs.Protocol.SessionMutators1 (setKyberCiphertextSpec_frameX16 setKyberCiphertextSpec_frameX30 clearUnackPreKeyMsgSpec_frameX16 clearUnackPreKeyMsgSpec_frameX30)
export LibsignalBinary.Proofs.Protocol.SessionMutators1 (clearUnackPreKeyMsgAtom clearUnackPreKeyMsgSym clearUnackPreKeyMsgSpec clear_unack_pre_key_msg_atom_ok clear_unack_pre_key_msg_sym_ok)
export LibsignalBinary.Proofs.Protocol.SessionMutators1 (setSessionStateAtom setSessionStateSym setSessionStateRawSpec set_session_state_raw_atom_ok set_session_state_raw_sym_ok)
export LibsignalBinary.Proofs.Protocol.SessionMutators1 (setSessionStateRawSpec_frameX16 setSessionStateRawSpec_frameX30 setSessionStateSpec_frameX16 setSessionStateSpec_frameX30)
export LibsignalBinary.Proofs.Protocol.SessionMutators1 (setSessionStateSpec set_session_state_atom_ok set_session_state_sym_ok chainKeyToPbSpec_frameX16 chainKeyToPbSpec_frameX30)
export LibsignalBinary.Proofs.Protocol.SessionMutators1 (chainKeyToPbAtom chainKeyToPbSym chainKeyToPbSpec chain_key_to_pb_atom_ok chain_key_to_pb_sym_ok)

abbrev otrApplyToSessionStateAtom := rNvMNtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB2_21OutgoingTripleRatchet22apply_to_session_stateAtom
@[expose] def otrApplyToSessionStateSym : String := "_RNvMNtCsaH01afIOROt_18libsignal_protocol14triple_ratchetNtB2_21OutgoingTripleRatchet22apply_to_session_state"

/-! ## 7. `OutgoingTripleRatchet::apply_to_session_state` (`otrApplyToSessionStateAtom`) -/

@[expose] def applyOtrChain (ck : ChainKey) (oldSc : Option ProtoChainData) : ProtoChainData :=
  match oldSc with
  | some ch => { ch with chainKey := some (.ofChainKey ck) }
  | none => { senderRatchetKey := [], senderRatchetKeyPrivate := [], messageKeys := [], chainKey := some (.ofChainKey ck) }

@[expose] def applyOtrProto (otr : OutgoingTripleRatchet (List (BitVec 8))) (sd : ProtoSessionData) : ProtoSessionData :=
  { sd with pqRatchetState := otr.pqrState, senderChain := some (applyOtrChain otr.senderChainKey sd.senderChain) }

theorem applyOtrProto_ofSession (otr : OutgoingTripleRatchet (List (BitVec 8))) (s : Session (List (BitVec 8))) (hsc : s.state.senderChain.isSome) :
    applyOtrProto otr (.ofSession s) = .ofSession { s with state := otr.applyToSessionState s.state } := by
  cases h : s.state.senderChain with
  | none => simp [h] at hsc
  | some _ => simp [applyOtrProto, applyOtrChain, ProtoSessionData.ofSession, OutgoingTripleRatchet.applyToSessionState, ProtoChainData.ofSenderChain, h]

@[expose] def otrApplyToSessionStateSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (otrPtr statePtr : BitVec 64) (otr : OutgoingTripleRatchet (List (BitVec 8))) (sd : ProtoSessionData) (physAvail slotsAvail allocStackNeed freeStackNeed : Nat) : AbiSpec :=
  { stackNeed := 128 + max allocStackNeed freeStackNeed
    pre := fun rb => ⌜rb.x0 = otrPtr ∧ rb.x1 = statePtr ∧ mallocPhysCost 32 ≤ physAvail ∧ mallocSlotsCost 32 ≤ slotsAvail⌝ ∗ OutgoingTripleRatchetOwn block otrPtr .full otr ∗ SessionStructureOwn block statePtr .full sd ∗ heap physAvail slotsAvail
    post := fun _ _ => ptsToUninit otrPtr 200 ∗ SessionStructureOwn block statePtr .full (applyOtrProto otr sd) ∗ heap (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32) }
theorem otrApplyToSessionStateSpec_frameX16 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (otrPtr statePtr : BitVec 64) (otr : OutgoingTripleRatchet (List (BitVec 8))) (sd : ProtoSessionData) (pa sa an fn : Nat) : (otrApplyToSessionStateSpec heap block otrPtr statePtr otr sd pa sa an fn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem otrApplyToSessionStateSpec_frameX30 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (otrPtr statePtr : BitVec 64) (otr : OutgoingTripleRatchet (List (BitVec 8))) (sd : ProtoSessionData) (pa sa an fn : Nat) : (otrApplyToSessionStateSpec heap block otrPtr statePtr otr sd pa sa an fn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private def otrFieldSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (otrPtr statePtr : BitVec 64) (otr : OutgoingTripleRatchet (List (BitVec 8))) (oldPq : List (BitVec 8)) (oldSc : Option ProtoChainData) (pa sa an fn : Nat) : AbiSpec :=
  { stackNeed := 128 + max an fn
    pre := fun rb => ⌜rb.x0 = otrPtr ∧ rb.x1 = statePtr ∧ statePtr.toNat + 344 ≤ 2 ^ 64 ∧ mallocPhysCost 32 ≤ pa ∧ mallocSlotsCost 32 ≤ sa⌝ ∗ OutgoingTripleRatchetOwn block otrPtr .full otr ∗ RustVecU8Own block (statePtr + 0x78#64) .full oldPq ∗ OptProtoChainOwn block (statePtr + 0x90#64) .full oldSc ∗ heap pa sa
    post := fun _ _ => ptsToUninit otrPtr 200 ∗ RustVecU8Own block (statePtr + 0x78#64) .full otr.pqrState ∗ OptProtoChainOwn block (statePtr + 0x90#64) .full (some (applyOtrChain otr.senderChainKey oldSc)) ∗ heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) }

private theorem otr_forget_mid {otrPtr : BitVec 64} (otr : OutgoingTripleRatchet (List (BitVec 8))) (hotr200 : otrPtr.toNat + 200 ≤ 2 ^ 64) :
    (KeyPairAt (otrPtr + 0x18#64) .full otr.senderRatchetKey ∗ IdentityKeyAt (otrPtr + 0x58#64) .full otr.localIdentityKey ∗ IdentityKeyAt (otrPtr + 0x78#64) .full otr.remoteIdentityKey) ⊢ |==> ptsToUninit (otrPtr + 0x18#64) 128 := by
  have hm128 : (otrPtr + 0x18#64).toNat + 128 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (0x18#64 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have r_a : RelocAt (fun q => ptsTo q .full otr.senderRatchetKey.publicKey.bytes.toList) .full 32 := by have h := reloc_ptsTo .full otr.senderRatchetKey.publicKey.bytes.toList; rwa [otr.senderRatchetKey.publicKey.bytes.toList_length] at h
  have r_b : RelocAt (fun q => ptsTo q .full otr.senderRatchetKey.privateKey.bytes.toList) .full 32 := by have h := reloc_ptsTo .full otr.senderRatchetKey.privateKey.bytes.toList; rwa [otr.senderRatchetKey.privateKey.bytes.toList_length] at h
  have r_c : RelocAt (fun q => ptsTo q .full otr.localIdentityKey.publicKey.bytes.toList) .full 32 := by have h := reloc_ptsTo .full otr.localIdentityKey.publicKey.bytes.toList; rwa [otr.localIdentityKey.publicKey.bytes.toList_length] at h
  have r_d : RelocAt (fun q => ptsTo q .full otr.remoteIdentityKey.publicKey.bytes.toList) .full 32 := by have h := reloc_ptsTo .full otr.remoteIdentityKey.publicKey.bytes.toList; rwa [otr.remoteIdentityKey.publicKey.bytes.toList_length] at h
  have hmid_rel : RelocAt (fun q => KeyPairAt q .full otr.senderRatchetKey ∗ IdentityKeyAt (q + 64#64) .full otr.localIdentityKey ∗ IdentityKeyAt (q + 96#64) .full otr.remoteIdentityKey) .full 128 := by
    dsimp only [KeyPairAt, IdentityKeyAt, PublicKeyAt, PrivateKeyAt]
    refine reloc_congr (fun q => ?_) (reloc_pair (reloc_pair (reloc_pure (reloc_pair (reloc_pure r_a) (reloc_pure r_b))) (reloc_pure r_c)) (reloc_pure r_d))
    simp only [Nat.reduceAdd, sepConj_assoc]
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using uninit_of_reloc hmid_rel (otrPtr + 0x18#64) hm128

private theorem otr_forget_tail {otrPtr : BitVec 64} (otr : OutgoingTripleRatchet (List (BitVec 8))) (pad : List (BitVec 8)) (hotr200 : otrPtr.toNat + 200 ≤ 2 ^ 64) (hpad7 : pad.length = 7) :
    (ptsToU32 (otrPtr + 0xbc#64) .full otr.previousCounter ∗ ptsToU8 (otrPtr + 0xc0#64) .full otr.sessionVersion ∗ ptsTo (otrPtr + 0xc1#64) .full pad) ⊢ |==> ptsToUninit (otrPtr + 0xbc#64) 12 := by
  have ht12 : (otrPtr + 0xbc#64).toNat + 12 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (0xbc#64 : BitVec 64).toNat = 188 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have r_pad : RelocAt (fun q => ptsTo q .full pad) .full 7 := by have h := reloc_ptsTo .full pad; rwa [hpad7] at h
  have htail_rel : RelocAt (fun q => ptsToU32 q .full otr.previousCounter ∗ ptsToU8 (q + 4#64) .full otr.sessionVersion ∗ ptsTo (q + 5#64) .full pad) .full 12 := by
    have hl32 : (leBytes32 otr.previousCounter).length = 4 := by simp
    refine reloc_congr (fun q => ?_) (reloc_pair (reloc_pair (reloc_ptsTo .full (leBytes32 otr.previousCounter)) (reloc_ptsTo .full [otr.sessionVersion])) r_pad)
    simp only [hl32, List.length_singleton, Nat.reduceAdd, sepConj_assoc]; rfl
  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using uninit_of_reloc htail_rel (otrPtr + 0xbc#64) ht12

private def OtrScPrefix (statePtr : BitVec 64) (w0 w1 w2 w3 w4 w5 w6 w7 w8 : BitVec 64) : SepProp :=
  ptsToU64 (statePtr + 0x90#64) .full w0 ∗ ptsToU64 (statePtr + 0x98#64) .full w1 ∗ ptsToU64 (statePtr + 0xa0#64) .full w2 ∗
  ptsToU64 (statePtr + 0xa8#64) .full w3 ∗ ptsToU64 (statePtr + 0xb0#64) .full w4 ∗ ptsToU64 (statePtr + 0xb8#64) .full w5 ∗
  ptsToU64 (statePtr + 0xc0#64) .full w6 ∗ ptsToU64 (statePtr + 0xc8#64) .full w7 ∗ ptsToU64 (statePtr + 0xd0#64) .full w8

private def OtrScTarget (block : BitVec 64 → Nat → SepProp) (statePtr : BitVec 64) (tch : ProtoChainData) : SepProp :=
  RustVecU8Own block (statePtr + 0x90#64) .full tch.senderRatchetKey ∗
  RustVecU8Own block (statePtr + 0xa8#64) .full tch.senderRatchetKeyPrivate ∗
  VecProtoMessageKeyOwn block (statePtr + 0xc0#64) .full tch.messageKeys

private def OtrSavedStack (rb0 : MachineRegs) (idx : BitVec 32) : SepProp :=
  ptsToUninit (rb0.sp - 128#64) 28 ∗ ptsTo ((rb0.sp - 128#64) + 28#64) .full (leBytes32 idx) ∗
  ptsTo ((rb0.sp - 128#64) + 32#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗ ptsTo ((rb0.sp - 128#64) + 48#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
  ptsTo ((rb0.sp - 128#64) + 64#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗ ptsTo ((rb0.sp - 128#64) + 80#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
  ptsTo ((rb0.sp - 128#64) + 96#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗ ptsTo ((rb0.sp - 128#64) + 112#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

set_option maxHeartbeats 400000 in
private theorem otr_field_join_c4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (otr : OutgoingTripleRatchet (List (BitVec 8))) (oldPq : List (BitVec 8)) (oldSc : Option ProtoChainData)
    (rb0 : MachineRegs) (newCkBuf : BitVec 64) (pa1 sa1 : Nat)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded otrApplyToSessionStateAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hst344 : rb0.x1.toNat + 344 ≤ 2 ^ 64) (hsp_bound : 128 ≤ rb0.sp.toNat) (hsp_al : (rb0.sp - 128#64).toNat % 16 = 0)
    (hckNe : newCkBuf ≠ 0#64) (hckBnd : newCkBuf.toNat + 32 ≤ 2 ^ 64)
    (rb1 : MachineRegs) (w0 w1 w2 w3 w4 w5 w6 w7 w8 : BitVec 64)
    (hsp1 : rb1.sp = rb0.sp - 128#64) (hx29 : rb1.x29 = (rb0.sp - 128#64) + 32#64)
    (hx19 : rb1.x19 = rb0.x0) (hx24 : rb1.x24 = rb0.x1) (hx0_c : rb1.x0 = newCkBuf)
    (hw0 : rb1.x22 = w0) (hw1 : rb1.x28 = w1) (hw2 : rb1.x25 = w2) (hw3 : rb1.x26 = w3)
    (hw4 : rb1.x23 = w4) (hw5 : rb1.x11 = w5) (hw6 : rb1.x27 = w6) (hw7 : rb1.x8 = w7) (hw8 : rb1.x21 = w8)
    (hsimd_j : SimdCsEq rb0 rb1) :
    Reaches onExit (pl.atomAddr otrApplyToSessionStateAtom.id + 0xc4#64)
      (ctx ∗ regsOwn rb1 ∗ StackBelow (rb0.sp - 128#64) (max m.mallocStackNeed m.freeStackNeed) ∗
        RustVecU8Own m.Block rb0.x0 .full otr.pqrState ∗ ptsToUninit (rb0.x0 + 0x18#64) 176 ∗
        RustVecU8Own m.Block (rb0.x1 + 0x78#64) .full oldPq ∗ ptsToUninit (rb0.x1 + 0x90#64) 104 ∗
        ptsTo newCkBuf .full (keyToBytes32 otr.senderChainKey.key) ∗ m.Block newCkBuf 32 ∗
        (OtrScPrefix rb0.x1 w0 w1 w2 w3 w4 w5 w6 w7 w8 -∗ OtrScTarget m.Block rb0.x1 (applyOtrChain otr.senderChainKey oldSc)) ∗
        m.Heap pa1 sa1 ∗ OtrSavedStack rb0 otr.senderChainKey.index)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (128 + max m.mallocStackNeed m.freeStackNeed) ∗
        (ptsToUninit rb0.x0 200 ∗ RustVecU8Own m.Block (rb0.x1 + 0x78#64) .full otr.pqrState ∗ OptProtoChainOwn m.Block (rb0.x1 + 0x90#64) .full (some (applyOtrChain otr.senderChainKey oldSc)) ∗ m.Heap pa1 sa1)) := by
  have hven_d2 := hpl.no_veneers otrApplyToSessionStateAtom.id 0xfc
  have hkey32 : (keyToBytes32 otr.senderChainKey.key).length = 32 := by simp [keyToBytes32]
  have hsc104 : (rb0.x1 + 0x90#64).toNat + 104 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (0x90#64 : BitVec 64).toNat = 144 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hpq24 : (rb0.x1 + 0x78#64).toNat + 24 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (0x78#64 : BitVec 64).toNat = 120 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  let tch := applyOtrChain otr.senderChainKey oldSc
  have hr1 : rb1 = { rb1 with sp := rb0.sp - 128#64, x29 := (rb0.sp - 128#64) + 32#64, x19 := rb0.x0, x24 := rb0.x1, x0 := newCkBuf, x22 := w0, x28 := w1, x25 := w2, x26 := w3, x23 := w4, x11 := w5, x27 := w6, x8 := w7, x21 := w8 } := by
    cases rb1; dsimp only at hsp1 hx29 hx19 hx24 hx0_c hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 hw8 ⊢; rw [hsp1, hx29, hx19, hx24, hx0_c, hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8]
  rw [hr1]; conv => arg 3; dsimp only [RustVecU8Own, OtrSavedStack]
  sym_open_inv as ⟨pqCap, pqBuf, oldPqCap, oldPqBuf, _, hpqLe, hpq63, hpqNe, hpqBnd, _, holdPqLe, holdPq63, holdPqNe, holdPqBnd⟩
  sym_steps to 0xf0
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [← ptsToU64_pair_eq (rb0.x1 + 0x90#64), ← ptsToU64_pair_eq (rb0.x1 + 0xa0#64), ← ptsToU64_pair_eq (rb0.x1 + 0xb0#64),
      ← ptsToU64_pair_eq (rb0.x1 + 0xc0#64), ← ptsToU64_pair_eq (rb0.x1 + 0xd0#64), ← ptsToU64_pair_eq (rb0.x1 + 0xe0#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_mat_uninit (rb0.x1 + 0xf4#64) 4 (by sep_frame; exact Entails.rfl) fun ckPad hckPad => ?_
  have hpack_sc :
      (OtrScPrefix rb0.x1 w0 w1 w2 w3 w4 w5 w6 w7 w8 ∗ (OtrScPrefix rb0.x1 w0 w1 w2 w3 w4 w5 w6 w7 w8 -∗ OtrScTarget m.Block rb0.x1 tch) ∗
        ptsToU64 (rb0.x1 + 0xd8#64) .full 32#64 ∗ ptsToU64 (rb0.x1 + 0xe0#64) .full newCkBuf ∗ ptsToU64 (rb0.x1 + 0xe8#64) .full 32#64 ∗
        ptsTo (rb0.x1 + 0xf0#64) .full (leBytes32 otr.senderChainKey.index) ∗ ptsTo (rb0.x1 + 0xf4#64) .full ckPad ∗
        ptsTo newCkBuf .full (keyToBytes32 otr.senderChainKey.key) ∗ m.Block newCkBuf 32) ⊢
      OptProtoChainOwn m.Block (rb0.x1 + 0x90#64) .full (some tch) := by
    have hwand := sepImp_mp_symm (OtrScPrefix rb0.x1 w0 w1 w2 w3 w4 w5 w6 w7 w8) (OtrScTarget m.Block rb0.x1 tch)
    sep_rw [hwand]; dsimp only [OptProtoChainOwn, ProtoChainOwn, OtrScTarget, OptProtoChainKeyOwn, RustVecU8Own]
    have hck_eq : tch.chainKey = some (.ofChainKey otr.senderChainKey) := by cases oldSc <;> rfl
    rw [hck_eq, pure_eq_emp hsc104, emp_sepConj, show (rb0.x1 + 0x90#64) + 24#64 = rb0.x1 + 0xa8#64 by bv_omega, show (rb0.x1 + 0x90#64) + 48#64 = rb0.x1 + 0xc0#64 by bv_omega, show (rb0.x1 + 0x90#64) + 72#64 = rb0.x1 + 0xd8#64 by bv_omega]
    dsimp only
    have hpack_ck :
        (ptsToU64 (rb0.x1 + 0xd8#64) .full 32#64 ∗ ptsToU64 (rb0.x1 + 0xe0#64) .full newCkBuf ∗ ptsToU64 (rb0.x1 + 0xe8#64) .full 32#64 ∗
          ptsTo (rb0.x1 + 0xf0#64) .full (leBytes32 otr.senderChainKey.index) ∗ ptsTo (rb0.x1 + 0xf4#64) .full ckPad ∗
          ptsTo newCkBuf .full (keyToBytes32 otr.senderChainKey.key) ∗ m.Block newCkBuf 32) ⊢
        (∃ₛ pad : List (BitVec 8), ⌜(rb0.x1 + 0xd8#64).toNat + 32 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
          (∃ₛ c : Nat, ∃ₛ b : BitVec 64, ⌜(rb0.x1 + 0xd8#64).toNat + 24 ≤ 2 ^ 64 ∧ (ProtoChainKeyData.ofChainKey otr.senderChainKey).key.length ≤ c ∧ c < 2 ^ 63 ∧ b ≠ 0#64 ∧ b.toNat + c ≤ 2 ^ 64⌝ ∗
            ptsToU64 (rb0.x1 + 0xd8#64) .full (BitVec.ofNat 64 c) ∗ ptsToU64 ((rb0.x1 + 0xd8#64) + 8#64) .full b ∗ ptsToU64 ((rb0.x1 + 0xd8#64) + 16#64) .full (BitVec.ofNat 64 (ProtoChainKeyData.ofChainKey otr.senderChainKey).key.length) ∗
            if c = 0 then emp else ptsTo b .full (ProtoChainKeyData.ofChainKey otr.senderChainKey).key ∗ if Dfrac.full = .full then ptsToUninit (b + BitVec.ofNat 64 (ProtoChainKeyData.ofChainKey otr.senderChainKey).key.length) (c - (ProtoChainKeyData.ofChainKey otr.senderChainKey).key.length) ∗ m.Block b c else emp) ∗
          ptsToU32 ((rb0.x1 + 0xd8#64) + 24#64) .full (ProtoChainKeyData.ofChainKey otr.senderChainKey).index ∗ ptsTo ((rb0.x1 + 0xd8#64) + 28#64) .full pad) := by
      dsimp only [ProtoChainKeyData.ofChainKey]
      have hd8_32 : (rb0.x1 + 0xd8#64).toNat + 32 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (0xd8#64 : BitVec 64).toNat = 216 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
      refine Entails.trans ?_ (sepExists_intro _ ckPad); rw [pure_eq_emp ⟨hd8_32, hckPad⟩, emp_sepConj]
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro (fun c => ∃ₛ b, _) 32))
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ newCkBuf))
      rw [pure_eq_emp ⟨by omega, by simp [hkey32], by decide, hckNe, hckBnd⟩, emp_sepConj, hkey32, show (rb0.x1 + 0xd8#64) + 8#64 = rb0.x1 + 0xe0#64 by bv_omega, show (rb0.x1 + 0xd8#64) + 16#64 = rb0.x1 + 0xe8#64 by bv_omega, show (rb0.x1 + 0xd8#64) + 24#64 = rb0.x1 + 0xf0#64 by bv_omega, show (rb0.x1 + 0xd8#64) + 28#64 = rb0.x1 + 0xf4#64 by bv_omega]
      have h32z : (32 = 0) = False := by decide
      simp only [h32z, ↓reduceIte, Nat.sub_self, ptsToUninit_zero, emp_sepConj]; sep_frame
    sep_rw [hpack_ck]; sep_frame
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb0.x0 (BitVec.ofNat 64 pqCap) pqBuf)]
  conv at hpack_sc => dsimp only [OtrScPrefix, ptsToU64]
  conv => arg 3; dsimp only [OtrScPrefix, ptsToU64]
  sep_rw [hpack_sc]
  have hend_pq : ∀ (rb2 : MachineRegs),
      rb2.sp = rb0.sp - 128#64 → rb2.x19 = rb0.x0 → rb2.x20 = rb0.x1 + 0x78#64 → SimdCsEq rb0 rb2 →
      Reaches onExit (pl.atomAddr otrApplyToSessionStateAtom.id + 0x100#64)
        (ctx ∗ regsOwn rb2 ∗ StackBelow (rb0.sp - 128#64) (max m.mallocStackNeed m.freeStackNeed) ∗
          ptsTo rb0.x0 .full (leBytes64 (BitVec.ofNat 64 pqCap) ++ leBytes64 pqBuf) ∗ ptsTo (rb0.x0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 otr.pqrState.length)) ∗
          (if pqCap = 0 then emp else ptsTo pqBuf .full otr.pqrState ∗ ptsToUninit (pqBuf + BitVec.ofNat 64 otr.pqrState.length) (pqCap - otr.pqrState.length) ∗ m.Block pqBuf pqCap) ∗
          ptsToUninit (rb0.x0 + 0x18#64) 176 ∗ ptsToUninit (rb0.x1 + 0x78#64) 24 ∗ OptProtoChainOwn m.Block (rb0.x1 + 0x90#64) .full (some tch) ∗ m.Heap pa1 sa1 ∗ OtrSavedStack rb0 otr.senderChainKey.index)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (128 + max m.mallocStackNeed m.freeStackNeed) ∗
          (ptsToUninit rb0.x0 200 ∗ RustVecU8Own m.Block (rb0.x1 + 0x78#64) .full otr.pqrState ∗ OptProtoChainOwn m.Block (rb0.x1 + 0x90#64) .full (some tch) ∗ m.Heap pa1 sa1)) := by
    intro rb2 hsp2 hx19_2 hx20_2 hsimd_e
    have hr2 : rb2 = { rb2 with sp := rb0.sp - 128#64, x19 := rb0.x0, x20 := rb0.x1 + 0x78#64 } := by cases rb2; dsimp only at hsp2 hx19_2 hx20_2 ⊢; rw [hsp2, hx19_2, hx20_2]
    rw [hr2]; dsimp only [OtrSavedStack]; sym_steps; sym_stack_free
    rw [show max m.mallocStackNeed m.freeStackNeed + 128 = 128 + max m.mallocStackNeed m.freeStackNeed by omega]
    rw [Carbon.Pure.leBytes128_append, ← ptsToU64_pair_eq (rb0.x1 + 0x78#64)]
    refine reaches_forget_ptsTo rb0.x0 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo (rb0.x0 + 16#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_merge_uninit rb0.x0 16 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit rb0.x0 24 176 (by decide) (by sep_frame; exact Entails.rfl) ?_
    obtain ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ := hsimd_e
    have hpack_pq :
        (ptsToU64 (rb0.x1 + 0x78#64) .full (BitVec.ofNat 64 pqCap) ∗ ptsToU64 (rb0.x1 + 0x80#64) .full pqBuf ∗ ptsTo (rb0.x1 + 0x88#64) .full (leBytes64 (BitVec.ofNat 64 otr.pqrState.length)) ∗
          if pqCap = 0 then emp else ptsTo pqBuf .full otr.pqrState ∗ ptsToUninit (pqBuf + BitVec.ofNat 64 otr.pqrState.length) (pqCap - otr.pqrState.length) ∗ m.Block pqBuf pqCap) ⊢
        RustVecU8Own m.Block (rb0.x1 + 0x78#64) .full otr.pqrState := by
      dsimp only [RustVecU8Own]; refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) pqCap); refine Entails.trans ?_ (sepExists_intro _ pqBuf)
      rw [pure_eq_emp ⟨hpq24, hpqLe, hpq63, hpqNe, hpqBnd⟩, emp_sepConj]; dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte]; sep_frame
    sym_ret; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_rw [hpack_pq]; sep_frame
  by_cases hpq0 : oldPqCap = 0
  · subst hpq0; simp only [↓reduceIte]; sym_branch hpq_br
    refine reaches_forget_reloc (reloc_hdr24 .full 0#64 oldPqBuf (BitVec.ofNat 64 oldPq.length)) (rb0.x1 + 0x78#64) hpq24 (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rb2; exact Reaches.mono_pre (by dsimp only [OtrSavedStack]; sep_frame) (hend_pq rb2 rfl rfl rfl (simdCsEq_upd hsimd_j rfl))
  · simp only [hpq0, ↓reduceIte]; sym_branch hpq_br
    · exfalso; exact hpq0 ((ofNat64_eq_zero_iff (by omega)).mp hpq_br)
    · refine reaches_forget_vec_data oldPqBuf oldPqCap oldPq holdPqLe (by omega) (by sep_frame; exact Entails.rfl) ?_
      sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m oldPqBuf oldPqCap pa1 sa1 hpl hrt hm); have hcs := ‹CalleeSavedPreserved _ rb_ret›
      refine reaches_forget_reloc (reloc_hdr24 .full (BitVec.ofNat 64 oldPqCap) oldPqBuf (BitVec.ofNat 64 oldPq.length)) (rb0.x1 + 0x78#64) hpq24 (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rb2
      exact Reaches.mono_pre (by dsimp only [OtrSavedStack]; sep_frame) (hend_pq rb2 rfl rfl rfl (simdCsEq_upd (simdCsEq_step (simdCsEq_upd hsimd_j rfl) hcs) rfl))

set_option maxHeartbeats 400000 in
private theorem otr_field_some_ck {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (otr : OutgoingTripleRatchet (List (BitVec 8))) (oldPq : List (BitVec 8)) (ch : ProtoChainData) (oldCk : ProtoChainKeyData)
    (rb0 rbPre : MachineRegs) (newCkBuf : BitVec 64) (pa1 sa1 c1 c2 c3 : Nat) (b1 b2 b3 : BitVec 64)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded otrApplyToSessionStateAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hst344 : rb0.x1.toNat + 344 ≤ 2 ^ 64) (hsp_bound : 128 ≤ rb0.sp.toNat) (hsp_al : (rb0.sp - 128#64).toNat % 16 = 0)
    (hckNe : newCkBuf ≠ 0#64) (hckBnd : newCkBuf.toNat + 32 ≤ 2 ^ 64)
    (hpre_sp : rbPre.sp = rb0.sp - 128#64) (hpre_29 : rbPre.x29 = (rb0.sp - 128#64) + 32#64)
    (hpre_19 : rbPre.x19 = rb0.x0) (hpre_20 : rbPre.x20 = BitVec.zeroExtend 64 otr.senderChainKey.index)
    (hpre_24 : rbPre.x24 = rb0.x1) (hpre_0 : rbPre.x0 = newCkBuf)
    (hpre_22 : rbPre.x22 = BitVec.ofNat 64 c1) (hsimd_pre : SimdCsEq rb0 rbPre)
    (hu72 : (ptsToU64 (rb0.x1 + 0x90#64) .full (BitVec.ofNat 64 c1) ∗ ptsToU64 (rb0.x1 + 0x98#64) .full b1 ∗ ptsToU64 (rb0.x1 + 0xa0#64) .full (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗ ptsToU64 (rb0.x1 + 0xa8#64) .full (BitVec.ofNat 64 c2) ∗ ptsToU64 (rb0.x1 + 0xb0#64) .full b2 ∗ ptsToU64 (rb0.x1 + 0xb8#64) .full (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗ ptsToU64 (rb0.x1 + 0xc0#64) .full (BitVec.ofNat 64 c3) ∗ ptsToU64 (rb0.x1 + 0xc8#64) .full b3 ∗ ptsToU64 (rb0.x1 + 0xd0#64) .full (BitVec.ofNat 64 ch.messageKeys.length)) ⊢ |==> ptsToUninit (rb0.x1 + 0x90#64) 72) :
    Reaches onExit (pl.atomAddr otrApplyToSessionStateAtom.id + 0x5c#64)
      (ctx ∗ regsOwn rbPre ∗ StackBelow (rb0.sp - 128#64) (max m.mallocStackNeed m.freeStackNeed) ∗
        (RustVecU8Own m.Block rb0.x0 .full otr.pqrState ∗ RustVecU8Own m.Block (rb0.x1 + 0x78#64) .full oldPq) ∗
        OptProtoChainKeyOwn m.Block (rb0.x1 + 0xd8#64) .full (some oldCk) ∗
        ptsToUninit (rb0.x0 + 0x18#64) 176 ∗
        ptsToU64 (rb0.x1 + 0x90#64) .full (BitVec.ofNat 64 c1) ∗ ptsToU64 (rb0.x1 + 0x98#64) .full b1 ∗ ptsToU64 (rb0.x1 + 0xa0#64) .full (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗
        ptsToU64 (rb0.x1 + 0xa8#64) .full (BitVec.ofNat 64 c2) ∗ ptsToU64 (rb0.x1 + 0xb0#64) .full b2 ∗ ptsToU64 (rb0.x1 + 0xb8#64) .full (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗
        ptsToU64 (rb0.x1 + 0xc0#64) .full (BitVec.ofNat 64 c3) ∗ ptsToU64 (rb0.x1 + 0xc8#64) .full b3 ∗ ptsToU64 (rb0.x1 + 0xd0#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗
        (OtrScPrefix rb0.x1 (BitVec.ofNat 64 c1) b1 (BitVec.ofNat 64 ch.senderRatchetKey.length) (BitVec.ofNat 64 c2) b2 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) (BitVec.ofNat 64 c3) b3 (BitVec.ofNat 64 ch.messageKeys.length) -∗ OtrScTarget m.Block rb0.x1 (applyOtrChain otr.senderChainKey (some ch))) ∗
        ptsTo newCkBuf .full (keyToBytes32 otr.senderChainKey.key) ∗ m.Block newCkBuf 32 ∗ m.Heap pa1 sa1 ∗ OtrSavedStack rb0 otr.senderChainKey.index)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (128 + max m.mallocStackNeed m.freeStackNeed) ∗
        (ptsToUninit rb0.x0 200 ∗ RustVecU8Own m.Block (rb0.x1 + 0x78#64) .full otr.pqrState ∗ OptProtoChainOwn m.Block (rb0.x1 + 0x90#64) .full (some (applyOtrChain otr.senderChainKey (some ch))) ∗ m.Heap pa1 sa1)) := by
  have hven_d1 := hpl.no_veneers otrApplyToSessionStateAtom.id 0x90
  have hjoin := otr_field_join_c4 m otr oldPq (some ch) rb0 newCkBuf pa1 sa1 hpl hcode hrt hm hst344 hsp_bound hsp_al hckNe hckBnd
  dsimp only [OtrSavedStack] at hjoin
  have hrPre : rbPre = { rbPre with sp := rb0.sp - 128#64, x29 := (rb0.sp - 128#64) + 32#64, x19 := rb0.x0, x20 := BitVec.zeroExtend 64 otr.senderChainKey.index, x24 := rb0.x1, x0 := newCkBuf, x22 := BitVec.ofNat 64 c1 } := by
    cases rbPre; dsimp only at hpre_sp hpre_29 hpre_19 hpre_20 hpre_24 hpre_0 hpre_22 ⊢; rw [hpre_sp, hpre_29, hpre_19, hpre_20, hpre_24, hpre_0, hpre_22]
  rw [hrPre]
  have hm98 : (ptsToU64 (rb0.x1 + 0x98#64) .full b1 ∗ ptsToU64 (rb0.x1 + 0xa0#64) .full (BitVec.ofNat 64 ch.senderRatchetKey.length)) =
      ptsTo (rb0.x1 + 0x98#64) .full (leBytes64 b1 ++ leBytes64 (BitVec.ofNat 64 ch.senderRatchetKey.length)) := by
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using ptsToU64_pair_eq (rb0.x1 + 0x98#64) b1 (BitVec.ofNat 64 ch.senderRatchetKey.length)
  conv => arg 3; pattern (OptProtoChainKeyOwn m.Block (rb0.x1 + 0xd8#64) .full (some oldCk)); dsimp only [OptProtoChainKeyOwn, RustVecU8Own]
  sym_open_inv as ⟨oldCkPad, oldCkCap, oldCkBuf, _, holdCkPad, hd8_24, holdCkLe, holdCk63, holdCkNe, holdCkBnd⟩
  dsimp only [OtrSavedStack]; sep_rw [Entails.of_eq hm98]
  by_cases hck0 : oldCkCap = 0
  · subst hck0; simp only [↓reduceIte]; sym_steps to 0x78; sym_branch hhi
    sep_rw [Entails.of_eq hm98.symm]
    refine Reaches.bupd_left (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ (ptsToU64 (rb0.x1 + 0x90#64) .full (BitVec.ofNat 64 c1) ∗ ptsToU64 (rb0.x1 + 0x98#64) .full b1 ∗ ptsToU64 (rb0.x1 + 0xa0#64) .full (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗ ptsToU64 (rb0.x1 + 0xa8#64) .full (BitVec.ofNat 64 c2) ∗ ptsToU64 (rb0.x1 + 0xb0#64) .full b2 ∗ ptsToU64 (rb0.x1 + 0xb8#64) .full (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗ ptsToU64 (rb0.x1 + 0xc0#64) .full (BitVec.ofNat 64 c3) ∗ ptsToU64 (rb0.x1 + 0xc8#64) .full b3 ∗ ptsToU64 (rb0.x1 + 0xd0#64) .full (BitVec.ofNat 64 ch.messageKeys.length)) ∗ _) (Entails.trans (sepConj_mono_left _ hu72) (bupd_frame_r _ _))) ?_
    refine reaches_forget_reloc (reloc_hdr24 .full 0#64 oldCkBuf (BitVec.ofNat 64 oldCk.key.length)) (rb0.x1 + 0xd8#64) hd8_24 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo ((rb0.x1 + 0xd8#64) + 24#64) 4 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo ((rb0.x1 + 0xd8#64) + 28#64) 4 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) holdCkPad ?_
    refine reaches_merge_uninit (rb0.x1 + 0xd8#64) 24 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (rb0.x1 + 0xd8#64) 28 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (rb0.x1 + 0x90#64) 72 32 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rb1
    exact Reaches.mono_pre (by sep_frame) (hjoin rb1 (BitVec.ofNat 64 c1) b1 (BitVec.ofNat 64 ch.senderRatchetKey.length) (BitVec.ofNat 64 c2) b2 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) (BitVec.ofNat 64 c3) b3 (BitVec.ofNat 64 ch.messageKeys.length) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hsimd_pre rfl))
  · simp only [hck0, ↓reduceIte]; sym_steps to 0x78; sym_branch hhi
    · exfalso; rw [cmn3_hi_false (by omega) holdCk63] at hhi; cases hhi
    · sep_rw [Entails.of_eq hm98.symm]
      refine reaches_forget_vec_data oldCkBuf oldCkCap oldCk.key holdCkLe (by omega) (by sep_frame; exact Entails.rfl) ?_
      sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m oldCkBuf oldCkCap pa1 sa1 hpl hrt hm)
      have hcs := ‹CalleeSavedPreserved _ rb_ret›; have hsimd3 := simdCsEq_step (simdCsEq_upd hsimd_pre rfl) hcs
      sym_steps to 0xc4
      refine reaches_forget_ptsTo ((rb0.sp - 128#64) + 8#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
      refine reaches_merge_uninit (rb0.sp - 128#64) 8 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (rb0.sp - 128#64) 24 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine Reaches.bupd_left (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ (ptsToU64 (rb0.x1 + 0x90#64) .full (BitVec.ofNat 64 c1) ∗ ptsToU64 (rb0.x1 + 0x98#64) .full b1 ∗ ptsToU64 (rb0.x1 + 0xa0#64) .full (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗ ptsToU64 (rb0.x1 + 0xa8#64) .full (BitVec.ofNat 64 c2) ∗ ptsToU64 (rb0.x1 + 0xb0#64) .full b2 ∗ ptsToU64 (rb0.x1 + 0xb8#64) .full (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗ ptsToU64 (rb0.x1 + 0xc0#64) .full (BitVec.ofNat 64 c3) ∗ ptsToU64 (rb0.x1 + 0xc8#64) .full b3 ∗ ptsToU64 (rb0.x1 + 0xd0#64) .full (BitVec.ofNat 64 ch.messageKeys.length)) ∗ _) (Entails.trans (sepConj_mono_left _ hu72) (bupd_frame_r _ _))) ?_
      refine reaches_forget_reloc (reloc_hdr24 .full (BitVec.ofNat 64 oldCkCap) oldCkBuf (BitVec.ofNat 64 oldCk.key.length)) (rb0.x1 + 0xd8#64) hd8_24 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo ((rb0.x1 + 0xd8#64) + 24#64) 4 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) (by simp) ?_
      refine reaches_forget_ptsTo ((rb0.x1 + 0xd8#64) + 28#64) 4 (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) holdCkPad ?_
      refine reaches_merge_uninit (rb0.x1 + 0xd8#64) 24 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (rb0.x1 + 0xd8#64) 28 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (rb0.x1 + 0x90#64) 72 32 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rb1
      exact Reaches.mono_pre (by sep_frame) (hjoin rb1 (BitVec.ofNat 64 c1) b1 (BitVec.ofNat 64 ch.senderRatchetKey.length) (BitVec.ofNat 64 c2) b2 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) (BitVec.ofNat 64 c3) b3 (BitVec.ofNat 64 ch.messageKeys.length) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hsimd3 rfl))

set_option maxHeartbeats 400000 in
private theorem otr_field_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (otrPtr statePtr : BitVec 64) (otr : OutgoingTripleRatchet (List (BitVec 8))) (oldPq : List (BitVec 8)) (oldSc : Option ProtoChainData) (pa sa : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolRatchetPqxdhCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr otrApplyToSessionStateAtom.id) ctx (otrFieldSpec m.Heap m.Block otrPtr statePtr otr oldPq oldSc pa sa m.mallocStackNeed m.freeStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded otrApplyToSessionStateAtom pl := Entails.trans hctx (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have hven_shim := hpl.no_veneers otrApplyToSessionStateAtom.id 0x2c; have hven_alloc := hpl.no_veneers otrApplyToSessionStateAtom.id 0x38
  have hven_d1 := hpl.no_veneers otrApplyToSessionStateAtom.id 0x90
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have halloc := rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [otrFieldSpec, OutgoingTripleRatchetOwn, ChainKeyAt]
  refine reaches_pure_4th fun ⟨hx0, hx1, hst344, hpa, hsa⟩ => ?_; subst hx0 hx1
  sym_open_inv as ⟨padOtr, hotr200, hpadOtr7, _⟩
  rw [show (rb0.x0 + 0x98#64) + 0x20#64 = rb0.x0 + 0xb8#64 by bv_omega]
  refine Reaches.bupd_left (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ (KeyPairAt (rb0.x0 + 0x18#64) .full otr.senderRatchetKey ∗ IdentityKeyAt (rb0.x0 + 0x58#64) .full otr.localIdentityKey ∗ IdentityKeyAt (rb0.x0 + 0x78#64) .full otr.remoteIdentityKey) ∗ _) (Entails.trans (sepConj_mono_left _ (otr_forget_mid otr hotr200)) (bupd_frame_r _ _))) ?_
  refine Reaches.bupd_left (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ (ptsToU32 (rb0.x0 + 0xbc#64) .full otr.previousCounter ∗ ptsToU8 (rb0.x0 + 0xc0#64) .full otr.sessionVersion ∗ ptsTo (rb0.x0 + 0xc1#64) .full padOtr) ∗ _) (Entails.trans (sepConj_mono_left _ (otr_forget_tail otr padOtr hotr200 hpadOtr7)) (bupd_frame_r _ _))) ?_
  have hkey32 : (keyToBytes32 otr.senderChainKey.key).length = 32 := by simp [keyToBytes32]
  have hsc104 : (rb0.x1 + 0x90#64).toNat + 104 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (0x90#64 : BitVec 64).toNat = 144 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  sym_stack_alloc 128
  have hsp_al : (rb0.sp - 128#64).toNat % 16 = 0 := by rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)]; change (rb0.sp.toNat - 128) % 16 = 0; omega
  sym_steps; sym_call hshim; have hsimd1 := simdCsEq_step (simdCsEq_refl rb0) ‹CalleeSavedPreserved _ _›; sym_steps
  have ha1 : 1 ≤ (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat := by decide
  have ha2 : (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat ≤ MAX_MALLOC_REQ := by decide
  have ha3 : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 := by decide
  have ha4 : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat := by decide
  sym_call halloc; have hsimd2 := simdCsEq_step hsimd1 ‹CalleeSavedPreserved _ _›; sym_branch hbr_oom
  · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]; exact reaches_contradict_false (by sep_cancel)
  · let newCkBuf := rb_ret.x0
    let pa1 := pa - mallocPhysCost 32; let sa1 := sa - mallocSlotsCost 32
    rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat = 32 from rfl]
    refine reaches_strip_alloc_pure (o := newCkBuf) (n := 32) (by sep_frame; exact Entails.rfl) fun hckNe _ hckBnd => ?_
    let tch := applyOtrChain otr.senderChainKey oldSc
    let ScPrefix := OtrScPrefix rb0.x1
    let ScTarget := OtrScTarget m.Block rb0.x1 tch
    let SavedStack := OtrSavedStack rb0 otr.senderChainKey.index
    have hjoin := otr_field_join_c4 m otr oldPq oldSc rb0 newCkBuf pa1 sa1 hpl hcode hrt hm hst344 hsp_bound hsp_al hckNe hckBnd
    dsimp only [OtrSavedStack] at hjoin
    cases oldSc with
    | none =>
      dsimp only [OptProtoChainOwn]; sym_open_inv as ⟨scTail, _, hscTail⟩; sym_steps to 0x58; sym_branch hsc_none; sym_steps to 0xc4
      rw [leBytes128_readSlice32 hkey32]
      refine reaches_forget_ptsTo (rb0.x0 + 0x98#64) 32 (by sep_frame; exact Entails.rfl) hkey32 ?_
      refine reaches_forget_ptsTo (rb0.x0 + 0xb8#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
      refine reaches_merge_uninit (rb0.x0 + 0x18#64) 128 32 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (rb0.x0 + 0x18#64) 160 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (rb0.x0 + 0x18#64) 164 12 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo (rb0.x1 + 0x90#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
      refine reaches_forget_ptsTo ((rb0.x1 + 0x90#64) + 8#64) 96 (by sep_frame; exact Entails.rfl) hscTail ?_
      refine reaches_merge_uninit (rb0.x1 + 0x90#64) 8 96 (by decide) (by sep_frame; exact Entails.rfl) ?_
      have hwand_emp : emp ⊢ (ScPrefix 0#64 1#64 0#64 0#64 1#64 0#64 0#64 8#64 0#64 -∗ ScTarget) := by
        refine sepImp_intro ?_; rw [emp_sepConj]; dsimp only [ScPrefix, ScTarget, OtrScPrefix, OtrScTarget, tch, applyOtrChain, RustVecU8Own, VecProtoMessageKeyOwn]
        have hv1 : (ptsToU64 (rb0.x1 + 0x90#64) .full 0#64 ∗ ptsToU64 (rb0.x1 + 0x98#64) .full 1#64 ∗ ptsToU64 (rb0.x1 + 0xa0#64) .full 0#64) ⊢ (∃ₛ c : Nat, ∃ₛ b : BitVec 64, ⌜(rb0.x1 + 0x90#64).toNat + 24 ≤ 2 ^ 64 ∧ ([] : List (BitVec 8)).length ≤ c ∧ c < 2 ^ 63 ∧ b ≠ 0#64 ∧ b.toNat + c ≤ 2 ^ 64⌝ ∗ ptsToU64 (rb0.x1 + 0x90#64) .full (BitVec.ofNat 64 c) ∗ ptsToU64 ((rb0.x1 + 0x90#64) + 8#64) .full b ∗ ptsToU64 ((rb0.x1 + 0x90#64) + 16#64) .full (BitVec.ofNat 64 ([] : List (BitVec 8)).length) ∗ if c = 0 then emp else ptsTo b .full ([] : List (BitVec 8)) ∗ if Dfrac.full = .full then ptsToUninit (b + BitVec.ofNat 64 ([] : List (BitVec 8)).length) (c - ([] : List (BitVec 8)).length) ∗ m.Block b c else emp) := by
          refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) 0); refine Entails.trans ?_ (sepExists_intro _ 1#64)
          rw [pure_eq_emp ⟨by omega, Nat.zero_le 0, by decide, by decide, by decide⟩, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte, sepConj_emp]; sep_frame
        have hv2 : (ptsToU64 (rb0.x1 + 0xa8#64) .full 0#64 ∗ ptsToU64 (rb0.x1 + 0xb0#64) .full 1#64 ∗ ptsToU64 (rb0.x1 + 0xb8#64) .full 0#64) ⊢ (∃ₛ c : Nat, ∃ₛ b : BitVec 64, ⌜(rb0.x1 + 0xa8#64).toNat + 24 ≤ 2 ^ 64 ∧ ([] : List (BitVec 8)).length ≤ c ∧ c < 2 ^ 63 ∧ b ≠ 0#64 ∧ b.toNat + c ≤ 2 ^ 64⌝ ∗ ptsToU64 (rb0.x1 + 0xa8#64) .full (BitVec.ofNat 64 c) ∗ ptsToU64 ((rb0.x1 + 0xa8#64) + 8#64) .full b ∗ ptsToU64 ((rb0.x1 + 0xa8#64) + 16#64) .full (BitVec.ofNat 64 ([] : List (BitVec 8)).length) ∗ if c = 0 then emp else ptsTo b .full ([] : List (BitVec 8)) ∗ if Dfrac.full = .full then ptsToUninit (b + BitVec.ofNat 64 ([] : List (BitVec 8)).length) (c - ([] : List (BitVec 8)).length) ∗ m.Block b c else emp) := by
          have ha8 : (rb0.x1 + 0xa8#64).toNat + 24 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (0xa8#64 : BitVec 64).toNat = 168 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
          refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) 0); refine Entails.trans ?_ (sepExists_intro _ 1#64)
          rw [pure_eq_emp ⟨ha8, Nat.zero_le 0, by decide, by decide, by decide⟩, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte, sepConj_emp]; sep_frame
        have hv3 : (ptsToU64 (rb0.x1 + 0xc0#64) .full 0#64 ∗ ptsToU64 (rb0.x1 + 0xc8#64) .full 8#64 ∗ ptsToU64 (rb0.x1 + 0xd0#64) .full 0#64) ⊢ (∃ₛ c : Nat, ∃ₛ b : BitVec 64, ⌜(rb0.x1 + 0xc0#64).toNat + 24 ≤ 2 ^ 64 ∧ ([] : List ProtoMessageKeyData).length ≤ c ∧ c < 2 ^ 63 ∧ 104 * c < 2 ^ 63 ∧ b ≠ 0#64 ∧ b.toNat % 8 = 0 ∧ b.toNat + 104 * c ≤ 2 ^ 64⌝ ∗ ptsToU64 (rb0.x1 + 0xc0#64) .full (BitVec.ofNat 64 c) ∗ ptsToU64 ((rb0.x1 + 0xc0#64) + 8#64) .full b ∗ ptsToU64 ((rb0.x1 + 0xc0#64) + 16#64) .full (BitVec.ofNat 64 ([] : List ProtoMessageKeyData).length) ∗ if c = 0 then emp else ProtoMessageKeySliceOwn m.Block b .full ([] : List ProtoMessageKeyData) ∗ if Dfrac.full = .full then ptsToUninit (b + BitVec.ofNat 64 (104 * ([] : List ProtoMessageKeyData).length)) (104 * (c - ([] : List ProtoMessageKeyData).length)) ∗ m.Block b (104 * c) else emp) := by
          have hc0_b : (rb0.x1 + 0xc0#64).toNat + 24 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (0xc0#64 : BitVec 64).toNat = 192 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
          refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) 0); refine Entails.trans ?_ (sepExists_intro _ 8#64)
          rw [pure_eq_emp ⟨hc0_b, Nat.zero_le 0, by decide, by decide, by decide, by decide, by decide⟩, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte, sepConj_emp]; sep_frame
        sep_rw [hv1]; sep_rw [hv2]; sep_rw [hv3]; sep_frame
      sym_bind_regs rb1
      exact Reaches.mono_pre (by simp only [Nat.add_sub_cancel_left]; rw [← emp_sepConj (m.Heap pa1 sa1)]; sep_rw [hwand_emp]; dsimp only [ScPrefix, ScTarget, tch]; sep_frame)
        (hjoin rb1 0#64 1#64 0#64 0#64 1#64 0#64 0#64 8#64 0#64 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd2))
    | some ch =>
      conv => arg 3; dsimp only [OptProtoChainOwn, ProtoChainOwn]
      let HoldPqCk := RustVecU8Own m.Block rb0.x0 .full otr.pqrState ∗ RustVecU8Own m.Block (rb0.x1 + 0x78#64) .full oldPq ∗ OptProtoChainKeyOwn m.Block ((rb0.x1 + 0x90#64) + 72#64) .full ch.chainKey
      refine Reaches.mono_pre (P' := ctx ∗ regsOwn _ ∗ StackBelow _ _ ∗ HoldPqCk ∗
        (⌜(rb0.x1 + 0x90#64).toNat + 104 ≤ 2 ^ 64⌝ ∗ RustVecU8Own m.Block (rb0.x1 + 0x90#64) .full ch.senderRatchetKey ∗ RustVecU8Own m.Block ((rb0.x1 + 0x90#64) + 24#64) .full ch.senderRatchetKeyPrivate ∗ VecProtoMessageKeyOwn m.Block ((rb0.x1 + 0x90#64) + 48#64) .full ch.messageKeys) ∗
        ptsToUninit (rb0.x0 + 0x18#64) 128 ∗ ptsTo (rb0.x0 + 0x98#64) .full (keyToBytes32 otr.senderChainKey.key) ∗ ptsToU32 (rb0.x0 + 0xb8#64) .full otr.senderChainKey.index ∗ ptsToUninit (rb0.x0 + 0xbc#64) 12 ∗
        ptsToUninit newCkBuf 32 ∗ m.Block newCkBuf 32 ∗ m.Heap pa1 sa1 ∗
        ptsToUninit (rb0.sp - 128#64) 32 ∗ ptsTo ((rb0.sp - 128#64) + 32#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗ ptsTo ((rb0.sp - 128#64) + 48#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗ ptsTo ((rb0.sp - 128#64) + 64#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗ ptsTo ((rb0.sp - 128#64) + 80#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗ ptsTo ((rb0.sp - 128#64) + 96#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗ ptsTo ((rb0.sp - 128#64) + 112#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19))
        (by dsimp only [HoldPqCk]; simp only [Nat.add_sub_cancel_left]; sep_frame) ?_
      conv => arg 3; dsimp only [RustVecU8Own, VecProtoMessageKeyOwn]
      sym_open_inv as ⟨c1, b1, c2, b2, c3, b3, _, hb1_24, hle1, hc1_63, hne1, hbnd1, hb2_24, hle2, hc2_63, hne2, hbnd2, hb3_24, hle3, hc3_63, h104_3, hne3, hal3, hbnd3⟩
      conv => arg 3; dsimp only [HoldPqCk]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hb2_24 hb3_24
      let H1 := if c1 = 0 then emp else ptsTo b1 .full ch.senderRatchetKey ∗ ptsToUninit (b1 + BitVec.ofNat 64 ch.senderRatchetKey.length) (c1 - ch.senderRatchetKey.length) ∗ m.Block b1 c1
      let H2 := if c2 = 0 then emp else ptsTo b2 .full ch.senderRatchetKeyPrivate ∗ ptsToUninit (b2 + BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) (c2 - ch.senderRatchetKeyPrivate.length) ∗ m.Block b2 c2
      let H3 := if c3 = 0 then emp else ProtoMessageKeySliceOwn m.Block b3 .full ch.messageKeys ∗ ptsToUninit (b3 + BitVec.ofNat 64 (104 * ch.messageKeys.length)) (104 * (c3 - ch.messageKeys.length)) ∗ m.Block b3 (104 * c3)
      have hwand_some : (H1 ∗ H2 ∗ H3) ⊢ (ScPrefix (BitVec.ofNat 64 c1) b1 (BitVec.ofNat 64 ch.senderRatchetKey.length) (BitVec.ofNat 64 c2) b2 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) (BitVec.ofNat 64 c3) b3 (BitVec.ofNat 64 ch.messageKeys.length) -∗ ScTarget) := by
        refine sepImp_intro ?_; dsimp only [ScTarget, OtrScTarget, tch, applyOtrChain, RustVecU8Own, VecProtoMessageKeyOwn]
        have hv1 : (ptsToU64 (rb0.x1 + 0x90#64) .full (BitVec.ofNat 64 c1) ∗ ptsToU64 (rb0.x1 + 0x98#64) .full b1 ∗ ptsToU64 (rb0.x1 + 0xa0#64) .full (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗ H1) ⊢ (∃ₛ c : Nat, ∃ₛ b : BitVec 64, ⌜(rb0.x1 + 0x90#64).toNat + 24 ≤ 2 ^ 64 ∧ ch.senderRatchetKey.length ≤ c ∧ c < 2 ^ 63 ∧ b ≠ 0#64 ∧ b.toNat + c ≤ 2 ^ 64⌝ ∗ ptsToU64 (rb0.x1 + 0x90#64) .full (BitVec.ofNat 64 c) ∗ ptsToU64 ((rb0.x1 + 0x90#64) + 8#64) .full b ∗ ptsToU64 ((rb0.x1 + 0x90#64) + 16#64) .full (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗ if c = 0 then emp else ptsTo b .full ch.senderRatchetKey ∗ if Dfrac.full = .full then ptsToUninit (b + BitVec.ofNat 64 ch.senderRatchetKey.length) (c - ch.senderRatchetKey.length) ∗ m.Block b c else emp) := by
          refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) c1); refine Entails.trans ?_ (sepExists_intro _ b1)
          rw [pure_eq_emp ⟨hb1_24, hle1, hc1_63, hne1, hbnd1⟩, emp_sepConj]; dsimp only [H1]; simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte]; sep_frame
        have hv2 : (ptsToU64 (rb0.x1 + 0xa8#64) .full (BitVec.ofNat 64 c2) ∗ ptsToU64 (rb0.x1 + 0xb0#64) .full b2 ∗ ptsToU64 (rb0.x1 + 0xb8#64) .full (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗ H2) ⊢ (∃ₛ c : Nat, ∃ₛ b : BitVec 64, ⌜(rb0.x1 + 0xa8#64).toNat + 24 ≤ 2 ^ 64 ∧ ch.senderRatchetKeyPrivate.length ≤ c ∧ c < 2 ^ 63 ∧ b ≠ 0#64 ∧ b.toNat + c ≤ 2 ^ 64⌝ ∗ ptsToU64 (rb0.x1 + 0xa8#64) .full (BitVec.ofNat 64 c) ∗ ptsToU64 ((rb0.x1 + 0xa8#64) + 8#64) .full b ∗ ptsToU64 ((rb0.x1 + 0xa8#64) + 16#64) .full (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗ if c = 0 then emp else ptsTo b .full ch.senderRatchetKeyPrivate ∗ if Dfrac.full = .full then ptsToUninit (b + BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) (c - ch.senderRatchetKeyPrivate.length) ∗ m.Block b c else emp) := by
          refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) c2); refine Entails.trans ?_ (sepExists_intro _ b2)
          rw [pure_eq_emp ⟨hb2_24, hle2, hc2_63, hne2, hbnd2⟩, emp_sepConj]; dsimp only [H2]; simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte]; sep_frame
        have hv3 : (ptsToU64 (rb0.x1 + 0xc0#64) .full (BitVec.ofNat 64 c3) ∗ ptsToU64 (rb0.x1 + 0xc8#64) .full b3 ∗ ptsToU64 (rb0.x1 + 0xd0#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗ H3) ⊢ (∃ₛ c : Nat, ∃ₛ b : BitVec 64, ⌜(rb0.x1 + 0xc0#64).toNat + 24 ≤ 2 ^ 64 ∧ ch.messageKeys.length ≤ c ∧ c < 2 ^ 63 ∧ 104 * c < 2 ^ 63 ∧ b ≠ 0#64 ∧ b.toNat % 8 = 0 ∧ b.toNat + 104 * c ≤ 2 ^ 64⌝ ∗ ptsToU64 (rb0.x1 + 0xc0#64) .full (BitVec.ofNat 64 c) ∗ ptsToU64 ((rb0.x1 + 0xc0#64) + 8#64) .full b ∗ ptsToU64 ((rb0.x1 + 0xc0#64) + 16#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗ if c = 0 then emp else ProtoMessageKeySliceOwn m.Block b .full ch.messageKeys ∗ if Dfrac.full = .full then ptsToUninit (b + BitVec.ofNat 64 (104 * ch.messageKeys.length)) (104 * (c - ch.messageKeys.length)) ∗ m.Block b (104 * c) else emp) := by
          refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) c3); refine Entails.trans ?_ (sepExists_intro _ b3)
          rw [pure_eq_emp ⟨hb3_24, hle3, hc3_63, h104_3, hne3, hal3, hbnd3⟩, emp_sepConj]; dsimp only [H3]; simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte]; sep_frame
        have hperm_w : ((H1 ∗ H2 ∗ H3) ∗ ScPrefix (BitVec.ofNat 64 c1) b1 (BitVec.ofNat 64 ch.senderRatchetKey.length) (BitVec.ofNat 64 c2) b2 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) (BitVec.ofNat 64 c3) b3 (BitVec.ofNat 64 ch.messageKeys.length)) =
            ((ptsToU64 (rb0.x1 + 0x90#64) .full (BitVec.ofNat 64 c1) ∗ ptsToU64 (rb0.x1 + 0x98#64) .full b1 ∗ ptsToU64 (rb0.x1 + 0xa0#64) .full (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗ H1) ∗
              (ptsToU64 (rb0.x1 + 0xa8#64) .full (BitVec.ofNat 64 c2) ∗ ptsToU64 (rb0.x1 + 0xb0#64) .full b2 ∗ ptsToU64 (rb0.x1 + 0xb8#64) .full (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗ H2) ∗
              (ptsToU64 (rb0.x1 + 0xc0#64) .full (BitVec.ofNat 64 c3) ∗ ptsToU64 (rb0.x1 + 0xc8#64) .full b3 ∗ ptsToU64 (rb0.x1 + 0xd0#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗ H3)) := by dsimp only [ScPrefix, OtrScPrefix]; sep_perm
        rw [hperm_w]; sep_rw [hv1]; sep_rw [hv2]; sep_rw [hv3]; sep_frame
      refine Reaches.mono_pre (P' := ctx ∗ regsOwn _ ∗ StackBelow _ _ ∗ RustVecU8Own m.Block rb0.x0 .full otr.pqrState ∗ ptsToUninit (rb0.x0 + 0x18#64) 128 ∗ ptsTo (rb0.x0 + 0x98#64) .full (keyToBytes32 otr.senderChainKey.key) ∗ ptsToU32 (rb0.x0 + 0xb8#64) .full otr.senderChainKey.index ∗ ptsToUninit (rb0.x0 + 0xbc#64) 12 ∗ RustVecU8Own m.Block (rb0.x1 + 0x78#64) .full oldPq ∗ ptsToU64 (rb0.x1 + 0x90#64) .full (BitVec.ofNat 64 c1) ∗ ptsToU64 (rb0.x1 + 0x98#64) .full b1 ∗ ptsToU64 (rb0.x1 + 0xa0#64) .full (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗ ptsToU64 (rb0.x1 + 0xa8#64) .full (BitVec.ofNat 64 c2) ∗ ptsToU64 (rb0.x1 + 0xb0#64) .full b2 ∗ ptsToU64 (rb0.x1 + 0xb8#64) .full (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗ ptsToU64 (rb0.x1 + 0xc0#64) .full (BitVec.ofNat 64 c3) ∗ ptsToU64 (rb0.x1 + 0xc8#64) .full b3 ∗ ptsToU64 (rb0.x1 + 0xd0#64) .full (BitVec.ofNat 64 ch.messageKeys.length) ∗ OptProtoChainKeyOwn m.Block (rb0.x1 + 0xd8#64) .full ch.chainKey ∗ (ScPrefix (BitVec.ofNat 64 c1) b1 (BitVec.ofNat 64 ch.senderRatchetKey.length) (BitVec.ofNat 64 c2) b2 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) (BitVec.ofNat 64 c3) b3 (BitVec.ofNat 64 ch.messageKeys.length) -∗ ScTarget) ∗ ptsToUninit newCkBuf 32 ∗ m.Block newCkBuf 32 ∗ m.Heap pa1 sa1 ∗ ptsToUninit (rb0.sp - 128#64) 32 ∗ ptsTo ((rb0.sp - 128#64) + 32#64) .full _ ∗ ptsTo ((rb0.sp - 128#64) + 48#64) .full _ ∗ ptsTo ((rb0.sp - 128#64) + 64#64) .full _ ∗ ptsTo ((rb0.sp - 128#64) + 80#64) .full _ ∗ ptsTo ((rb0.sp - 128#64) + 96#64) .full _ ∗ ptsTo ((rb0.sp - 128#64) + 112#64) .full _)
        (by dsimp only [H1, H2, H3] at hwand_some; sep_rw [hwand_some]; sep_frame) ?_
      sym_steps to 0x58; sym_branch hsc_none
      · exfalso; rw [ofNat64_add_one_ne_zero hc1_63] at hsc_none; cases hsc_none
      · rw [leBytes128_readSlice32 hkey32]
        refine reaches_forget_ptsTo (rb0.x0 + 0x98#64) 32 (by sep_frame; exact Entails.rfl) hkey32 ?_
        refine reaches_forget_ptsTo (rb0.x0 + 0xb8#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
        refine reaches_merge_uninit (rb0.x0 + 0x18#64) 128 32 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (rb0.x0 + 0x18#64) 160 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (rb0.x0 + 0x18#64) 164 12 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        have h90_72 : (rb0.x1 + 0x90#64).toNat + 72 ≤ 2 ^ 64 := by omega
        have hrel_72 : RelocAt (fun p => ptsToU64 p .full (BitVec.ofNat 64 c1) ∗ ptsToU64 (p + 8#64) .full b1 ∗ ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗ ptsToU64 (p + 24#64) .full (BitVec.ofNat 64 c2) ∗ ptsToU64 (p + 32#64) .full b2 ∗ ptsToU64 (p + 40#64) .full (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗ ptsToU64 (p + 48#64) .full (BitVec.ofNat 64 c3) ∗ ptsToU64 (p + 56#64) .full b3 ∗ ptsToU64 (p + 64#64) .full (BitVec.ofNat 64 ch.messageKeys.length)) .full 72 := by
          refine reloc_congr (fun p => ?_) (reloc_pair (reloc_pair (reloc_hdr24 .full (BitVec.ofNat 64 c1) b1 (BitVec.ofNat 64 ch.senderRatchetKey.length)) (reloc_hdr24 .full (BitVec.ofNat 64 c2) b2 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length))) (reloc_hdr24 .full (BitVec.ofNat 64 c3) b3 (BitVec.ofNat 64 ch.messageKeys.length)))
          simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
        have hu72 := uninit_of_reloc hrel_72 (rb0.x1 + 0x90#64) h90_72
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hu72
        cases hck_case : ch.chainKey with
        | none =>
          have hm98 : (ptsToU64 (rb0.x1 + 0x98#64) .full b1 ∗ ptsToU64 (rb0.x1 + 0xa0#64) .full (BitVec.ofNat 64 ch.senderRatchetKey.length)) =
              ptsTo (rb0.x1 + 0x98#64) .full (leBytes64 b1 ++ leBytes64 (BitVec.ofNat 64 ch.senderRatchetKey.length)) := by
            simpa [BitVec.add_assoc, BitVec.reduceAdd] using ptsToU64_pair_eq (rb0.x1 + 0x98#64) b1 (BitVec.ofNat 64 ch.senderRatchetKey.length)
          dsimp only [OptProtoChainKeyOwn]; sym_open_inv as ⟨ckTail, _, hckTail⟩
          sep_rw [Entails.of_eq hm98]
          sym_steps to 0x78; sym_branch hhi
          sep_rw [Entails.of_eq hm98.symm]
          refine Reaches.bupd_left (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ (ptsToU64 (rb0.x1 + 0x90#64) .full (BitVec.ofNat 64 c1) ∗ ptsToU64 (rb0.x1 + 0x98#64) .full b1 ∗ ptsToU64 (rb0.x1 + 0xa0#64) .full (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗ ptsToU64 (rb0.x1 + 0xa8#64) .full (BitVec.ofNat 64 c2) ∗ ptsToU64 (rb0.x1 + 0xb0#64) .full b2 ∗ ptsToU64 (rb0.x1 + 0xb8#64) .full (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗ ptsToU64 (rb0.x1 + 0xc0#64) .full (BitVec.ofNat 64 c3) ∗ ptsToU64 (rb0.x1 + 0xc8#64) .full b3 ∗ ptsToU64 (rb0.x1 + 0xd0#64) .full (BitVec.ofNat 64 ch.messageKeys.length)) ∗ _) (Entails.trans (sepConj_mono_left _ hu72) (bupd_frame_r _ _))) ?_
          refine reaches_forget_ptsTo (rb0.x1 + 0xd8#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
          refine reaches_forget_ptsTo ((rb0.x1 + 0xd8#64) + 8#64) 24 (by sep_frame; exact Entails.rfl) hckTail ?_
          refine reaches_merge_uninit (rb0.x1 + 0xd8#64) 8 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit (rb0.x1 + 0x90#64) 72 32 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          sym_bind_regs rb1
          exact Reaches.mono_pre (by dsimp only [ScPrefix, ScTarget, tch]; rw [show BitVec.ofNat 64 (32 + 18446744073709551612) = 28#64 from rfl]; simp only [Nat.reduceAdd]; sep_frame)
            (hjoin rb1 (BitVec.ofNat 64 c1) b1 (BitVec.ofNat 64 ch.senderRatchetKey.length) (BitVec.ofNat 64 c2) b2 (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) (BitVec.ofNat 64 c3) b3 (BitVec.ofNat 64 ch.messageKeys.length) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd2))
        | some oldCk =>
          sym_bind_regs rbPre
          exact Reaches.mono_pre (by dsimp only [ScPrefix, ScTarget, tch, OtrSavedStack]; rw [show BitVec.ofNat 64 (32 + 18446744073709551612) = 28#64 from rfl]; simp only [Nat.reduceAdd]; sep_frame)
            (otr_field_some_ck m otr oldPq ch oldCk rb0 rbPre newCkBuf pa1 sa1 c1 c2 c3 b1 b2 b3 hpl hcode hrt hm hst344 hsp_bound hsp_al hckNe hckBnd rfl rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd2) hu72)

theorem otr_apply_to_session_state_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (otrPtr statePtr : BitVec 64) (otr : OutgoingTripleRatchet (List (BitVec 8))) (sd : ProtoSessionData) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolRatchetPqxdhCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr otrApplyToSessionStateAtom.id) ctx (otrApplyToSessionStateSpec m.Heap m.Block otrPtr statePtr otr sd physAvail slotsAvail m.mallocStackNeed m.freeStackNeed) := by
  let R := SessionCoreFrame m.Block statePtr sd ∗ OptPendingPreKeyOwn m.Block (statePtr + 0xf8#64) .full sd.pendingPreKey ∗ OptPendingKyberOwn m.Block (statePtr + 0x128#64) .full sd.pendingKyberPreKey
  refine AbiCallOk.conseq (spec := (otrFieldSpec m.Heap m.Block otrPtr statePtr otr sd.pqRatchetState sd.senderChain physAvail slotsAvail m.mallocStackNeed m.freeStackNeed).frame R) (Nat.le_refl _) (fun rb => ?_) (fun _ _ => ?_) ((otr_field_ok m otrPtr statePtr otr sd.pqRatchetState sd.senderChain physAvail slotsAvail hpl hctx hrt hm).frame R)
  · dsimp only [otrApplyToSessionStateSpec, otrFieldSpec, AbiSpec.frame, SessionStructureOwn, R, SessionCoreFrame]
    simp only [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hx0, hx1, hpa, hsa⟩ => ?_
    have hp : ∀ Q, (OutgoingTripleRatchetOwn m.Block otrPtr .full otr ∗ ⌜statePtr.toNat + 344 ≤ 2 ^ 64⌝ ∗ Q) = (⌜statePtr.toNat + 344 ≤ 2 ^ 64⌝ ∗ OutgoingTripleRatchetOwn m.Block otrPtr .full otr ∗ Q) := fun _ => by sep_perm
    rw [hp]; refine pure_sepConj_elim_left fun hbnd => ?_
    rw [pure_eq_emp ⟨hx0, hx1, hbnd, hpa, hsa⟩, pure_eq_emp hbnd, emp_sepConj]; sep_frame
  · dsimp only [otrApplyToSessionStateSpec, otrFieldSpec, AbiSpec.frame, SessionStructureOwn, applyOtrProto, R, SessionCoreFrame]; sep_frame

theorem otr_apply_to_session_state_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (otrPtr statePtr : BitVec 64) (otr : OutgoingTripleRatchet (List (BitVec 8))) (sd : ProtoSessionData) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolRatchetPqxdhCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr otrApplyToSessionStateSym) ctx (otrApplyToSessionStateSpec m.Heap m.Block otrPtr statePtr otr sd physAvail slotsAvail m.mallocStackNeed m.freeStackNeed) := by
  unfold otrApplyToSessionStateSym; rw [hpl.sym_03]; exact otr_apply_to_session_state_atom_ok m otrPtr statePtr otr sd physAvail slotsAvail hpl hctx hrt hm

end LibsignalBinary.Proofs.Protocol.SessionMutators
