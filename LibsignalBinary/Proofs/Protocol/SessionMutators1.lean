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
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AllocGrow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DropGlue -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.SessionClone0

/-! # `SessionState`, `SessionRecord`, & Ratchet Mutators (`Protocol.SessionMutators1`) — `0-sorry` `AbiCallOk` contracts (`_atom_ok` and `_sym_ok`) and `.FrameX16` / `.FrameX30` -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionMutators1

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp SepPersistent Entails Reaches ReachesAt regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsToUninit_zero ptsTo_uninit_of_full sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_left sepImp_intro sepImp_mp_symm pure_intro pure_sepConj_elim_left sepConj_assoc emp_sepConj sepConj_emp sepConj_mono_left sepConj_mono_right bupd_intro bupd_mono bupd_frame_l bupd_frame_r conditionHolds_CS_addPState)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (ChainKey)
open CryptoGames.LibsignalSessionApi (Session SessionRecord)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpy_uninit_sym_ok)
open VerifiedLibraries.RustStd (rustDeallocSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx ProtocolSessionCtx ProtocolRatchetPqxdhCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own RustVecVecU8Own ProtoMessageKeySliceOwn VecProtoMessageKeyOwn ProtoChainKeyData OptProtoChainKeyOwn ProtoChainData ProtoChainOwn VecProtoChainOwn OptProtoChainOwn ProtoPendingPreKeyData OptPendingPreKeyOwn ProtoPendingKyberData OptPendingKyberOwn ProtoSessionData SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn ChainKeyAt)
open LibsignalBinary.Proofs.Protocol.AllocGrow (BoxSliceRetOwn)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec drop_glue_session_structure_atom_ok)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp reaches_contradict_false reaches_pure_4th reaches_mat_uninit reaches_forget_ptsTo reaches_merge_uninit reaches_strip_alloc_pure ptsToU64_pair_eq ofNat64_eq_zero_iff ofNat64_add_one_ne_zero SimdCsEq simdCsEq_refl simdCsEq_upd simdCsEq_v8_15 simdCsEq_step RelocAt reloc_ptsTo reloc_pure reloc_pair reloc_congr reloc_hdr24 reloc_ppk_tail reloc_sessionStructure uninit_of_reloc reaches_forget_reloc)
open LibsignalBinary.Generated.Protocol (rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet17spqr_chain_paramsAtom rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState35set_unacknowledged_kyber_pre_key_idAtom rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState20set_kyber_ciphertextAtom rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState36clear_unacknowledged_pre_key_messageAtom rNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord17set_session_stateAtom rNvMs0_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtNtNtB7_7ratchet4keys8ChainKey5to_pbAtom)

abbrev spqrChainParamsAtom := rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet17spqr_chain_paramsAtom
abbrev setUnackKyberPreKeyIdAtom := rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState35set_unacknowledged_kyber_pre_key_idAtom
abbrev setKyberCiphertextAtom := rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState20set_kyber_ciphertextAtom
abbrev clearUnackPreKeyMsgAtom := rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState36clear_unacknowledged_pre_key_messageAtom
abbrev setSessionStateAtom := rNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord17set_session_stateAtom
abbrev chainKeyToPbAtom := rNvMs0_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtNtNtB7_7ratchet4keys8ChainKey5to_pbAtom

@[expose] def spqrChainParamsSym : String := "_RNvNtCsaH01afIOROt_18libsignal_protocol7ratchet17spqr_chain_params"
@[expose] def setUnackKyberPreKeyIdSym : String := "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState35set_unacknowledged_kyber_pre_key_id"
@[expose] def setKyberCiphertextSym : String := "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState20set_kyber_ciphertext"
@[expose] def clearUnackPreKeyMsgSym : String := "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState36clear_unacknowledged_pre_key_message"
@[expose] def setSessionStateSym : String := "_RNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord17set_session_state"
@[expose] def chainKeyToPbSym : String := "_RNvMs0_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtNtNtB7_7ratchet4keys8ChainKey5to_pb"

/-! ## 0. Local Deallocation, Condition-Code, & SIMD Slice Helpers -/

theorem reaches_bind_framed {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64} {P A Q Frame : SepProp} {post : BitVec 64 → SepProp} (hperm : P ⊢ A ∗ Frame) (hstep : ReachesAt onExit pc nextPc A Q) (hcont : Reaches onExit nextPc (Q ∗ Frame) post) : Reaches onExit pc P post :=
  Reaches.mono_pre hperm (ReachesAt.to_reaches (ReachesAt.frame Frame hstep) hcont)
theorem reaches_forget_vec_data {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} (bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) (hle : bs.length ≤ cap) (hbnd : cap ≤ 2 ^ 64) {post : BitVec 64 → SepProp} (hperm : P ⊢ (ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ∗ R) (hk : Reaches onExit pc (ptsToUninit bufPtr cap ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm (reaches_forget_ptsTo bufPtr bs.length (by sep_frame; exact Entails.rfl) rfl ?_)
  refine reaches_merge_uninit bufPtr bs.length (cap - bs.length) (by omega) (by sep_frame; exact Entails.rfl) ?_
  rwa [show bs.length + (cap - bs.length) = cap by omega]
theorem dealloc_no_refund_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64) (req pa sa : Nat) (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed) := by
  refine AbiCallOk.conseq (spec := freeBlockBudgetSpec m.Heap m.Block ptr req pa sa m.freeStackNeed) (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_) (rust_dealloc_block_in_runtime_ctx m ptr req pa sa hpl.runtime hrt hm)
  dsimp only [freeBlockBudgetSpec, freeBlockNoRefundSpec]; exact m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)
theorem slt_one_eq_true_iff {cap : Nat} (h63 : cap < 2 ^ 63) : BitVec.slt (BitVec.ofNat 64 cap) 1#64 = true ↔ cap = 0 := by
  have htn : (BitVec.ofNat 64 cap).toNat = cap := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [BitVec.slt, BitVec.toInt, htn, show (1#64 : BitVec 64).toNat = 1 from rfl, decide_eq_true_eq]; omega
theorem ofNat64_sub_one {n : Nat} (h1 : 1 ≤ n) (hlt : n < 2 ^ 63) : BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  have htn : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hle : 1#64 ≤ BitVec.ofNat 64 n := by rw [BitVec.le_def, htn]; exact h1
  rw [BitVec.toNat_sub_of_le hle, htn, show (1#64 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
theorem cmn3_hi_false {cap : Nat} (h1 : 1 ≤ cap) (h63 : cap < 2 ^ 63) : ConditionHolds .HI (Carbon.addPState (BitVec.ofNat 64 cap - 1#64) 3#64) = false := by
  have hsub_tn : (BitVec.ofNat 64 cap - 1#64).toNat = cap - 1 := by rw [ofNat64_sub_one h1 h63, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcs : (Carbon.addPState (BitVec.ofNat 64 cap - 1#64) 3#64).c = false := by
    change ConditionHolds .CS (Carbon.addPState (BitVec.ofNat 64 cap - 1#64) 3#64) = false
    rw [conditionHolds_CS_addPState, hsub_tn, show (3#64 : BitVec 64).toNat = 3 from rfl]; exact decide_eq_false (by omega)
  simp [ConditionHolds, hcs]
theorem leBytes128_pair_of_len32 {bs : List (BitVec 8)} (h : bs.length = 32) : leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) = bs := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega), Carbon.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 16) (by omega)]
  have ht : (bs.drop 16).take 16 = bs.drop 16 := List.take_of_length_le (by simp [h])
  rw [List.drop_zero, ht, List.take_append_drop]
theorem leBytes128_readSlice32 {bs : List (BitVec 8)} (h : bs.length = 32) :
    leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 0 16) 0) ++ leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs 16 16) 0) = bs := by
  dsimp only [Carbon.Pure.readSlice]
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (xs := (bs.drop 0).take 16) (off := 0) (by simp [h]), Carbon.Pure.leBytes128_word128OfBytesLE (xs := (bs.drop 16).take 16) (off := 0) (by simp [h])]
  have ht : (bs.drop 16).take 16 = bs.drop 16 := List.take_of_length_le (by simp [h])
  simp only [List.drop_zero, List.take_take, Nat.min_self, ht, List.take_append_drop]
theorem leBytes128_pair64 (w0 w1 : BitVec 64) : leBytes128 (word128OfBytesLE (leBytes64 w0 ++ leBytes64 w1) 0) = leBytes64 w0 ++ leBytes64 w1 := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (xs := leBytes64 w0 ++ leBytes64 w1) (off := 0) (by simp)]
  exact List.take_of_length_le (by simp)

@[expose] def SessionCoreFrame (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (sd : ProtoSessionData) : SepProp :=
  ⌜p.toNat + 344 ≤ 2 ^ 64⌝ ∗ RustVecU8Own block p .full sd.localIdentityPublic ∗
  RustVecU8Own block (p + 0x18#64) .full sd.remoteIdentityPublic ∗ RustVecU8Own block (p + 0x30#64) .full sd.rootKey ∗
  VecProtoChainOwn block (p + 0x48#64) .full sd.receiverChains ∗ RustVecU8Own block (p + 0x60#64) .full sd.aliceBaseKey ∗
  ptsToU32 (p + 0x148#64) .full sd.sessionVersion ∗ ptsToU32 (p + 0x14c#64) .full sd.previousCounter ∗
  ptsToU32 (p + 0x150#64) .full sd.remoteRegistrationId ∗ ptsToU32 (p + 0x154#64) .full sd.localRegistrationId

/-! ## 1. `libsignal_protocol::ratchet::spqr_chain_params` (`spqrChainParamsAtom`) -/

@[expose] def spqrChainParamsSpec (selfConn : Bool) : AbiSpec :=
  { stackNeed := 0, pre := fun rb => ⌜(rb.x0.truncate 32 != 0#32) = selfConn⌝, post := fun _ rb' => ⌜rb'.x0 = (if selfConn then 0xffffffff#64 else 25000#64) ∧ rb'.x1 = 2000#64⌝ }
theorem spqrChainParamsSpec_frameX16 (selfConn : Bool) : (spqrChainParamsSpec selfConn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem spqrChainParamsSpec_frameX30 (selfConn : Bool) : (spqrChainParamsSpec selfConn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem spqr_chain_params_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (selfConn : Bool) (hctx : ctx ⊢ ProtocolRatchetPqxdhCtx pl) : AbiCallOk onExit (pl.atomAddr spqrChainParamsAtom.id) ctx (spqrChainParamsSpec selfConn) := by
  have hcode : ctx ⊢ CodeAtomLoaded spqrChainParamsAtom pl := Entails.trans hctx (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [spqrChainParamsSpec]
  have hperm : (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 0 ∗ ⌜(rb.x0.truncate 32 != 0#32) = selfConn⌝) = (⌜(rb.x0.truncate 32 != 0#32) = selfConn⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 0)) := by sep_perm
  rw [hperm]; refine Reaches.pure_left fun hsc => ?_; sym_steps; sym_ret; subst hsc
  by_cases hz : rb.x0.truncate 32 = 0#32 <;> simp [BitVec.truncate, hz]
theorem spqr_chain_params_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (selfConn : Bool) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolRatchetPqxdhCtx pl) : AbiCallOk onExit (pl.symAddr spqrChainParamsSym) ctx (spqrChainParamsSpec selfConn) := by
  unfold spqrChainParamsSym; rw [hpl.sym_49]; exact spqr_chain_params_atom_ok selfConn hctx

/-! ## 2. `SessionState::set_unacknowledged_kyber_pre_key_id` (`setUnackKyberPreKeyIdAtom`) -/

@[expose] def setUnackKyberPreKeyIdSpec (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (sd : ProtoSessionData) (p : ProtoPendingKyberData) (preKeyId : BitVec 32) : AbiSpec :=
  { stackNeed := 0
    pre := fun rb => ⌜rb.x0 = selfPtr ∧ rb.x1.truncate 32 = preKeyId ∧ sd.pendingKyberPreKey = some p⌝ ∗ SessionStructureOwn block selfPtr .full sd
    post := fun _ _ => SessionStructureOwn block selfPtr .full { sd with pendingKyberPreKey := some { p with preKeyId := preKeyId } } }
theorem setUnackKyberPreKeyIdSpec_frameX16 (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (sd : ProtoSessionData) (p : ProtoPendingKyberData) (preKeyId : BitVec 32) : (setUnackKyberPreKeyIdSpec block selfPtr sd p preKeyId).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem setUnackKyberPreKeyIdSpec_frameX30 (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (sd : ProtoSessionData) (p : ProtoPendingKyberData) (preKeyId : BitVec 32) : (setUnackKyberPreKeyIdSpec block selfPtr sd p preKeyId).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
private def setUnackFieldSpec (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (p : ProtoPendingKyberData) (preKeyId : BitVec 32) : AbiSpec :=
  { stackNeed := 0, pre := fun rb => ⌜rb.x0 = selfPtr ∧ rb.x1.truncate 32 = preKeyId ∧ selfPtr.toNat + 344 ≤ 2 ^ 64⌝ ∗ OptPendingKyberOwn block (selfPtr + 0x128#64) .full (some p), post := fun _ _ => OptPendingKyberOwn block (selfPtr + 0x128#64) .full (some { p with preKeyId := preKeyId }) }
private theorem set_unack_field_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (p : ProtoPendingKyberData) (preKeyId : BitVec 32) (hctx : ctx ⊢ ProtocolSessionCtx pl) : AbiCallOk onExit (pl.atomAddr setUnackKyberPreKeyIdAtom.id) ctx (setUnackFieldSpec block selfPtr p preKeyId) := by
  have hcode : ctx ⊢ CodeAtomLoaded setUnackKyberPreKeyIdAtom pl := Entails.trans hctx (by unfold ProtocolSessionCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [setUnackFieldSpec, OptPendingKyberOwn]
  sym_open_inv [RustVecU8Own]; subst ‹rb.x0 = selfPtr›
  have h140 : (rb.x0 + 0x128#64) + 24#64 = rb.x0 + 0x140#64 := by bv_omega
  rw [h140]; sym_steps; sym_branch hcmn
  · exfalso; rw [ofNat64_add_one_ne_zero ‹cap < 2 ^ 63›] at hcmn; cases hcmn
  · sym_steps; rw [‹rb.x1.truncate 32 = preKeyId›, ← h140]; sym_ret
    refine Entails.trans ?_ (bupd_intro _); refine Entails.trans ?_ (sepExists_intro _ pad)
    rw [pure_eq_emp ⟨by omega, ‹pad.length = 4›⟩, emp_sepConj]; dsimp only [RustVecU8Own]
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro (fun c => ∃ₛ b, _) cap))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ bufPtr))
    rw [pure_eq_emp ⟨by omega, ‹p.ciphertext.length ≤ cap›, ‹cap < 2 ^ 63›, ‹bufPtr ≠ 0#64›, ‹bufPtr.toNat + cap ≤ 2 ^ 64›⟩, emp_sepConj]; sep_frame
theorem set_unack_kyber_pre_key_id_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (sd : ProtoSessionData) (p : ProtoPendingKyberData) (preKeyId : BitVec 32) (hctx : ctx ⊢ ProtocolSessionCtx pl) : AbiCallOk onExit (pl.atomAddr setUnackKyberPreKeyIdAtom.id) ctx (setUnackKyberPreKeyIdSpec block selfPtr sd p preKeyId) := by
  let R := SessionCoreFrame block selfPtr sd ∗ RustVecU8Own block (selfPtr + 0x78#64) .full sd.pqRatchetState ∗ OptProtoChainOwn block (selfPtr + 0x90#64) .full sd.senderChain ∗ OptPendingPreKeyOwn block (selfPtr + 0xf8#64) .full sd.pendingPreKey
  refine AbiCallOk.conseq (spec := (setUnackFieldSpec block selfPtr p preKeyId).frame R) (Nat.le_refl _) (fun rb => ?_) (fun _ _ => ?_) ((set_unack_field_ok block selfPtr p preKeyId hctx).frame R)
  · dsimp only [setUnackKyberPreKeyIdSpec, setUnackFieldSpec, AbiSpec.frame, SessionStructureOwn, R, SessionCoreFrame]
    simp only [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hx0, hx1, hp⟩ => pure_sepConj_elim_left fun hbnd => ?_
    rw [hp, pure_eq_emp ⟨hx0, hx1, hbnd⟩, pure_eq_emp hbnd, emp_sepConj]; sep_frame
  · dsimp only [setUnackKyberPreKeyIdSpec, setUnackFieldSpec, AbiSpec.frame, SessionStructureOwn, R, SessionCoreFrame]; sep_frame
theorem set_unack_kyber_pre_key_id_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (sd : ProtoSessionData) (p : ProtoPendingKyberData) (preKeyId : BitVec 32) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionCtx pl) : AbiCallOk onExit (pl.symAddr setUnackKyberPreKeyIdSym) ctx (setUnackKyberPreKeyIdSpec block selfPtr sd p preKeyId) := by
  unfold setUnackKyberPreKeyIdSym; rw [hpl.sym_13]; exact set_unack_kyber_pre_key_id_atom_ok block selfPtr sd p preKeyId hctx

/-! ## 3. `SessionState::set_kyber_ciphertext` (`setKyberCiphertextAtom`) -/

@[expose] def setKyberCiphertextSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (sd : ProtoSessionData) (ct : List (BitVec 8)) (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec :=
  { stackNeed := 48 + freeStackNeed
    pre := fun rb => ⌜rb.x0 = selfPtr⌝ ∗ SessionStructureOwn block selfPtr .full sd ∗ BoxSliceRetOwn block rb.x1 rb.x2 ct ∗ heap physAvail slotsAvail
    post := fun _ _ => SessionStructureOwn block selfPtr .full { sd with pendingKyberPreKey := some { ciphertext := ct, preKeyId := 0xffffffff#32 } } ∗ heap physAvail slotsAvail }
theorem setKyberCiphertextSpec_frameX16 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (sd : ProtoSessionData) (ct : List (BitVec 8)) (pa sa fn : Nat) : (setKyberCiphertextSpec heap block selfPtr sd ct pa sa fn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem setKyberCiphertextSpec_frameX30 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (sd : ProtoSessionData) (ct : List (BitVec 8)) (pa sa fn : Nat) : (setKyberCiphertextSpec heap block selfPtr sd ct pa sa fn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
private def setKyberFieldSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (oldOpt : Option ProtoPendingKyberData) (ct : List (BitVec 8)) (pa sa fn : Nat) : AbiSpec :=
  { stackNeed := 48 + fn
    pre := fun rb => ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 344 ≤ 2 ^ 64⌝ ∗ OptPendingKyberOwn block (selfPtr + 0x128#64) .full oldOpt ∗ BoxSliceRetOwn block rb.x1 rb.x2 ct ∗ heap pa sa
    post := fun _ _ => OptPendingKyberOwn block (selfPtr + 0x128#64) .full (some { ciphertext := ct, preKeyId := 0xffffffff#32 }) ∗ heap pa sa }
private theorem set_kyber_field_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (oldOpt : Option ProtoPendingKyberData) (ct : List (BitVec 8)) (pa sa : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr setKyberCiphertextAtom.id) ctx (setKyberFieldSpec m.Heap m.Block selfPtr oldOpt ct pa sa m.freeStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded setKyberCiphertextAtom pl := Entails.trans hctx (by unfold ProtocolSessionCtx; sep_cancel)
  have hven := hpl.no_veneers setKyberCiphertextAtom.id 0x34
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [setKyberFieldSpec, BoxSliceRetOwn]
  refine reaches_pure_4th fun ⟨hx0, hbnd344⟩ => ?_; subst hx0
  have hp_box : (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (48 + m.freeStackNeed) ∗ OptPendingKyberOwn m.Block (rb0.x0 + 0x128#64) .full oldOpt ∗ (⌜ct.length < 2 ^ 63 ∧ rb0.x1 ≠ 0#64 ∧ rb0.x1.toNat + ct.length ≤ 2 ^ 64 ∧ rb0.x2 = BitVec.ofNat 64 ct.length⌝ ∗ if ct.length = 0 then emp else ptsTo rb0.x1 .full ct ∗ m.Block rb0.x1 ct.length) ∗ m.Heap pa sa) =
      (⌜ct.length < 2 ^ 63 ∧ rb0.x1 ≠ 0#64 ∧ rb0.x1.toNat + ct.length ≤ 2 ^ 64 ∧ rb0.x2 = BitVec.ofNat 64 ct.length⌝ ∗ (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (48 + m.freeStackNeed) ∗ OptPendingKyberOwn m.Block (rb0.x0 + 0x128#64) .full oldOpt ∗ (if ct.length = 0 then emp else ptsTo rb0.x1 .full ct ∗ m.Block rb0.x1 ct.length) ∗ m.Heap pa sa)) := by sep_perm
  rw [hp_box]; refine Reaches.pure_left fun ⟨hct63, hctNe, hctBnd, hx2⟩ => ?_
  have hp32 : (rb0.x0 + 0x128#64).toNat + 32 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (0x128#64 : BitVec 64).toNat = 296 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hp24 : (rb0.x0 + 0x128#64).toNat + 24 ≤ 2 ^ 64 := by omega
  sym_stack_alloc 48
  have hsp_al : (rb0.sp - 48#64).toNat % 16 = 0 := by rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)]; change (rb0.sp.toNat - 48) % 16 = 0; omega
  have hfinish : ∀ (rb1 : MachineRegs), rb1.sp = rb0.sp - 48#64 → rb1.x19 = rb0.x0 → rb1.x20 = BitVec.ofNat 64 ct.length → rb1.x21 = rb0.x1 →
      CalleeSavedPreserved { rb0 with x19 := rb1.x19, x20 := rb1.x20, x21 := rb1.x21, x29 := rb1.x29, sp := rb1.sp } rb1 →
      Reaches onExit (pl.atomAddr setKyberCiphertextAtom.id + 0x38#64)
        (ctx ∗ regsOwn rb1 ∗ StackBelow (rb0.sp - 48#64) m.freeStackNeed ∗ ptsToUninit (rb0.x0 + 0x128#64) 32 ∗ (if ct.length = 0 then emp else ptsTo rb0.x1 .full ct ∗ m.Block rb0.x1 ct.length) ∗ m.Heap pa sa ∗
          ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗ ptsTo ((rb0.sp - 48#64) + 16#64) .full (leBytes64 rb0.x21) ∗ ptsToUninit ((rb0.sp - 48#64) + 24#64) 8 ∗ ptsTo ((rb0.sp - 48#64) + 32#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19))
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (48 + m.freeStackNeed) ∗ (OptPendingKyberOwn m.Block (rb0.x0 + 0x128#64) .full (some { ciphertext := ct, preKeyId := 0xffffffff#32 }) ∗ m.Heap pa sa)) := by
    intro rb1 hsp1 hx19 hx20 hx21 hcs1
    have hr1 : rb1 = { rb1 with sp := rb0.sp - 48#64, x19 := rb0.x0, x20 := BitVec.ofNat 64 ct.length, x21 := rb0.x1 } := by cases rb1; dsimp only at hsp1 hx19 hx20 hx21 ⊢; rw [hsp1, hx19, hx20, hx21]
    rw [hr1]; sym_steps; sym_stack_free
    refine reaches_mat_uninit ((rb0.x0 + 0x128#64) + 28#64) 4 (by rw [show (rb0.x0 + 0x128#64) + 28#64 = rb0.x0 + 0x144#64 by bv_omega]; sep_frame; exact Entails.rfl) fun pad hpad => ?_
    rcases hcs1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩; sym_ret
    have hpack : (ptsTo (rb0.x0 + 0x128#64) .full (leBytes64 (BitVec.ofNat 64 ct.length) ++ leBytes64 rb0.x1) ∗ ptsTo (rb0.x0 + 0x138#64) .full (leBytes64 (BitVec.ofNat 64 ct.length)) ∗ ptsTo (rb0.x0 + 0x140#64) .full (leBytes32 0xffffffff#32) ∗ ptsTo ((rb0.x0 + 0x128#64) + 28#64) .full pad ∗ (if ct.length = 0 then emp else ptsTo rb0.x1 .full ct ∗ m.Block rb0.x1 ct.length)) ⊢
        OptPendingKyberOwn m.Block (rb0.x0 + 0x128#64) .full (some { ciphertext := ct, preKeyId := 0xffffffff#32 }) := by
      rw [← ptsToU64_pair_eq, show rb0.x0 + 0x138#64 = (rb0.x0 + 0x128#64) + 16#64 by bv_omega, show rb0.x0 + 0x140#64 = (rb0.x0 + 0x128#64) + 24#64 by bv_omega]
      dsimp only [OptPendingKyberOwn, RustVecU8Own]; refine Entails.trans ?_ (sepExists_intro _ pad); rw [pure_eq_emp ⟨hp32, hpad⟩, emp_sepConj]
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro (fun c => ∃ₛ b, _) ct.length)); refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ rb0.x1))
      rw [pure_eq_emp ⟨hp24, Nat.le_refl _, hct63, hctNe, hctBnd⟩, emp_sepConj]
      by_cases hct0 : ct.length = 0 <;> simp only [hct0, ↓reduceIte, Nat.sub_self, ptsToUninit_zero, emp_sepConj, sepConj_emp] <;> sep_frame
    sep_rw [hpack]; sep_frame
  cases oldOpt with
  | none =>
    dsimp only [OptPendingKyberOwn]; sym_open_inv as ⟨tail, _, htail⟩; sym_steps to 0x24; sym_branch hlt
    refine reaches_forget_ptsTo (rb0.x0 + 0x128#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo ((rb0.x0 + 0x128#64) + 8#64) 24 (by sep_frame; exact Entails.rfl) htail ?_
    refine reaches_merge_uninit (rb0.x0 + 0x128#64) 8 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rb1; exact Reaches.mono_pre (by simp only [Nat.add_sub_cancel_left]; sep_frame) (hfinish rb1 rfl rfl hx2 rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  | some oldP =>
    dsimp only [OptPendingKyberOwn]; sym_open_inv [RustVecU8Own]; sym_steps to 0x24; sym_branch hlt
    · have hc0 : cap = 0 := (slt_one_eq_true_iff ‹cap < 2 ^ 63›).mp hlt
      subst hc0; simp only [↓reduceIte]
      refine reaches_forget_reloc (reloc_hdr24 .full _ _ _) (rb0.x0 + 0x128#64) hp24 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo ((rb0.x0 + 0x128#64) + 24#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
      refine reaches_forget_ptsTo ((rb0.x0 + 0x128#64) + 28#64) 4 (by sep_frame; exact Entails.rfl) ‹pad.length = 4› ?_
      refine reaches_merge_uninit (rb0.x0 + 0x128#64) 24 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (rb0.x0 + 0x128#64) 28 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rb1; exact Reaches.mono_pre (by simp only [Nat.add_sub_cancel_left]; sep_frame) (hfinish rb1 rfl rfl hx2 rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp [BitVec.slt] at hlt
      simp only [hc_ne, ↓reduceIte]
      refine reaches_forget_vec_data bufPtr cap oldP.ciphertext ‹oldP.ciphertext.length ≤ cap› (by omega) (by sep_frame; exact Entails.rfl) ?_
      have h130 : (rb0.x0 + 0x128#64) + 8#64 = rb0.x0 + 0x130#64 := by bv_omega
      rw [h130]; sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufPtr cap pa sa hpl hrt hm); have hcs := ‹CalleeSavedPreserved _ rb_ret›; rw [← h130]
      refine reaches_forget_reloc (reloc_hdr24 .full _ _ _) (rb0.x0 + 0x128#64) hp24 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo ((rb0.x0 + 0x128#64) + 24#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
      refine reaches_forget_ptsTo ((rb0.x0 + 0x128#64) + 28#64) 4 (by sep_frame; exact Entails.rfl) ‹pad.length = 4› ?_
      refine reaches_merge_uninit (rb0.x0 + 0x128#64) 24 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (rb0.x0 + 0x128#64) 28 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rb1
      rcases hcs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
      dsimp only at hd8 hd9 hd10 hd11 hd12 hd13 hd14 hd15
      exact Reaches.mono_pre (by simp only [Nat.add_sub_cancel_left]; sep_frame) (hfinish rb1 rfl rfl hx2 rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩)
theorem set_kyber_ciphertext_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (sd : ProtoSessionData) (ct : List (BitVec 8)) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr setKyberCiphertextAtom.id) ctx (setKyberCiphertextSpec m.Heap m.Block selfPtr sd ct physAvail slotsAvail m.freeStackNeed) := by
  let R := SessionCoreFrame m.Block selfPtr sd ∗ RustVecU8Own m.Block (selfPtr + 0x78#64) .full sd.pqRatchetState ∗ OptProtoChainOwn m.Block (selfPtr + 0x90#64) .full sd.senderChain ∗ OptPendingPreKeyOwn m.Block (selfPtr + 0xf8#64) .full sd.pendingPreKey
  refine AbiCallOk.conseq (spec := (setKyberFieldSpec m.Heap m.Block selfPtr sd.pendingKyberPreKey ct physAvail slotsAvail m.freeStackNeed).frame R) (Nat.le_refl _) (fun rb => ?_) (fun _ _ => ?_) ((set_kyber_field_ok m selfPtr sd.pendingKyberPreKey ct physAvail slotsAvail hpl hctx hrt hm).frame R)
  · dsimp only [setKyberCiphertextSpec, setKyberFieldSpec, AbiSpec.frame, SessionStructureOwn, R, SessionCoreFrame]
    simp only [sepConj_assoc]; refine pure_sepConj_elim_left fun hx0 => pure_sepConj_elim_left fun hbnd => ?_
    rw [pure_eq_emp ⟨hx0, hbnd⟩, pure_eq_emp hbnd, emp_sepConj]; sep_frame
  · dsimp only [setKyberCiphertextSpec, setKyberFieldSpec, AbiSpec.frame, SessionStructureOwn, R, SessionCoreFrame]; sep_frame
theorem set_kyber_ciphertext_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (sd : ProtoSessionData) (ct : List (BitVec 8)) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr setKyberCiphertextSym) ctx (setKyberCiphertextSpec m.Heap m.Block selfPtr sd ct physAvail slotsAvail m.freeStackNeed) := by
  unfold setKyberCiphertextSym; rw [hpl.sym_11]; exact set_kyber_ciphertext_atom_ok m selfPtr sd ct physAvail slotsAvail hpl hctx hrt hm

/-! ## 4. `SessionState::clear_unacknowledged_pre_key_message` (`clearUnackPreKeyMsgAtom`) -/

@[expose] def clearUnackPreKeyMsgSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (sd : ProtoSessionData) (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec :=
  { stackNeed := 32 + freeStackNeed
    pre := fun rb => ⌜rb.x0 = selfPtr⌝ ∗ SessionStructureOwn block selfPtr .full sd ∗ heap physAvail slotsAvail
    post := fun _ _ => SessionStructureOwn block selfPtr .full { sd with pendingPreKey := none, pendingKyberPreKey := none } ∗ heap physAvail slotsAvail }
theorem clearUnackPreKeyMsgSpec_frameX16 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (sd : ProtoSessionData) (pa sa fn : Nat) : (clearUnackPreKeyMsgSpec heap block selfPtr sd pa sa fn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem clearUnackPreKeyMsgSpec_frameX30 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (sd : ProtoSessionData) (pa sa fn : Nat) : (clearUnackPreKeyMsgSpec heap block selfPtr sd pa sa fn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
private def clearUnackFieldSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (oldPpk : Option ProtoPendingPreKeyData) (oldPkp : Option ProtoPendingKyberData) (pa sa fn : Nat) : AbiSpec :=
  { stackNeed := 32 + fn
    pre := fun rb => ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 344 ≤ 2 ^ 64⌝ ∗ OptPendingPreKeyOwn block (selfPtr + 0xf8#64) .full oldPpk ∗ OptPendingKyberOwn block (selfPtr + 0x128#64) .full oldPkp ∗ heap pa sa
    post := fun _ _ => OptPendingPreKeyOwn block (selfPtr + 0xf8#64) .full none ∗ OptPendingKyberOwn block (selfPtr + 0x128#64) .full none ∗ heap pa sa }
private def CsAboveX20 (rb0 rb : MachineRegs) : Prop := CalleeSavedPreserved { rb0 with x19 := rb.x19, x20 := rb.x20, x29 := rb.x29, sp := rb.sp } rb
private theorem cs20_refl (r : MachineRegs) : CsAboveX20 r r := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem cs20_upd {r0 r1 r2 : MachineRegs} (h : CsAboveX20 r0 r1) (h21 : r2.x21 = r1.x21 := by rfl) (h22 : r2.x22 = r1.x22 := by rfl) (h23 : r2.x23 = r1.x23 := by rfl) (h24 : r2.x24 = r1.x24 := by rfl) (h25 : r2.x25 = r1.x25 := by rfl) (h26 : r2.x26 = r1.x26 := by rfl) (h27 : r2.x27 = r1.x27 := by rfl) (h28 : r2.x28 = r1.x28 := by rfl) (hs : r2.simd = r1.simd := by rfl) : CsAboveX20 r0 r2 := by
  rcases h with ⟨_, _, e21, e22, e23, e24, e25, e26, e27, e28, _, _, d8, d9, d10, d11, d12, d13, d14, d15⟩
  refine ⟨rfl, rfl, h21.trans e21, h22.trans e22, h23.trans e23, h24.trans e24, h25.trans e25, h26.trans e26, h27.trans e27, h28.trans e28, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rwa [hs]
private theorem cs20_call {r0 r1 r2 : MachineRegs} (h1 : CsAboveX20 r0 r1) (h2 : CalleeSavedPreserved r1 r2) : CsAboveX20 r0 r2 := by
  rcases h1 with ⟨_, _, a21, a22, a23, a24, a25, a26, a27, a28, _, _, a8, a9, a10, a11, a12, a13, a14, a15⟩
  rcases h2 with ⟨_, _, b21, b22, b23, b24, b25, b26, b27, b28, _, _, b8, b9, b10, b11, b12, b13, b14, b15⟩
  exact ⟨rfl, rfl, b21.trans a21, b22.trans a22, b23.trans a23, b24.trans a24, b25.trans a25, b26.trans a26, b27.trans a27, b28.trans a28, rfl, rfl, b8.trans a8, b9.trans a9, b10.trans a10, b11.trans a11, b12.trans a12, b13.trans a13, b14.trans a14, b15.trans a15⟩
private theorem clear_ppk_step {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pa sa : Nat) (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded clearUnackPreKeyMsgAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (spFrame selfPtr : BitVec 64) (rb0 rb : MachineRegs) (hsp_al : spFrame.toNat % 16 = 0) (hp48 : (selfPtr + 0xf8#64).toNat + 48 ≤ 2 ^ 64) (oldPpk : Option ProtoPendingPreKeyData) (hsp : rb.sp = spFrame) (hx0 : rb.x0 = selfPtr) (hcs0 : CsAboveX20 rb0 rb) :
    ReachesAt onExit (pl.atomAddr clearUnackPreKeyMsgAtom.id + 0x0c#64) (pl.atomAddr clearUnackPreKeyMsgAtom.id + 0x28#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spFrame m.freeStackNeed ∗ OptPendingPreKeyOwn m.Block (selfPtr + 0xf8#64) .full oldPpk ∗ m.Heap pa sa)
      (∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spFrame ∧ rb1.x19 = selfPtr ∧ CsAboveX20 rb0 rb1⌝ ∗ regsOwn rb1 ∗ StackBelow spFrame m.freeStackNeed ∗ ptsToUninit (selfPtr + 0xf8#64) 48 ∗ m.Heap pa sa) := by
  have hven := hpl.no_veneers clearUnackPreKeyMsgAtom.id 0x24; unfold ReachesAt
  have hr : rb = { rb with sp := spFrame, x0 := selfPtr } := by cases rb; dsimp only at hsp hx0 ⊢; rw [hsp, hx0]
  rw [hr]; cases oldPpk with
  | none =>
    dsimp only [OptPendingPreKeyOwn]; sym_open_inv as ⟨tail, _, htail⟩; sym_steps to 0x18; sym_branch hlt
    refine reaches_forget_ptsTo (selfPtr + 0xf8#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo ((selfPtr + 0xf8#64) + 8#64) 40 (by sep_frame; exact Entails.rfl) htail ?_
    refine reaches_merge_uninit (selfPtr + 0xf8#64) 8 40 (by decide) (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rb1; sym_pack_post [rb1]; exact cs20_upd hcs0
  | some ppk =>
    dsimp only [OptPendingPreKeyOwn]; sym_open_inv [RustVecU8Own]
    have hp24 : (selfPtr + 0xf8#64).toNat + 24 ≤ 2 ^ 64 := by omega
    have hpt24 : ((selfPtr + 0xf8#64) + 24#64).toNat + 24 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
    have h100 : (selfPtr + 0xf8#64) + 8#64 = selfPtr + 0x100#64 := by bv_omega
    have htail_rel := reloc_ppk_tail .full ppk padEnd ‹padEnd.length = 4›
    sym_steps to 0x18; sym_branch hlt
    · have hc0 : cap = 0 := (slt_one_eq_true_iff ‹cap < 2 ^ 63›).mp hlt
      subst hc0; simp only [↓reduceIte]
      refine reaches_forget_reloc (reloc_hdr24 .full _ _ _) (selfPtr + 0xf8#64) hp24 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_reloc htail_rel ((selfPtr + 0xf8#64) + 24#64) hpt24 (by cases ppk.preKeyId <;> (dsimp only; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; (try exact Entails.rfl))) ?_
      refine reaches_merge_uninit (selfPtr + 0xf8#64) 24 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rb1; sym_pack_post [rb1]; exact cs20_upd hcs0
    · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp [BitVec.slt] at hlt
      simp only [hc_ne, ↓reduceIte]
      refine reaches_forget_vec_data bufPtr cap ppk.baseKey ‹ppk.baseKey.length ≤ cap› (by omega) (by sep_frame; exact Entails.rfl) ?_
      rw [h100]; sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufPtr cap pa sa hpl hrt hm); have hcs := ‹CalleeSavedPreserved _ rb_ret›; rw [← h100]
      refine reaches_forget_reloc (reloc_hdr24 .full _ _ _) (selfPtr + 0xf8#64) hp24 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_reloc htail_rel ((selfPtr + 0xf8#64) + 24#64) hpt24 (by cases ppk.preKeyId <;> (dsimp only; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; (try exact Entails.rfl))) ?_
      refine reaches_merge_uninit (selfPtr + 0xf8#64) 24 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rb1
      rcases hcs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
      rcases hcs0 with ⟨_, _, a21, a22, a23, a24, a25, a26, a27, a28, _, _, a8, a9, a10, a11, a12, a13, a14, a15⟩
      dsimp only at hd8 hd9 hd10 hd11 hd12 hd13 hd14 hd15
      sym_pack_post [rb1]
      exact ⟨rfl, rfl, a21, a22, a23, a24, a25, a26, a27, a28, rfl, rfl, hd8.trans a8, hd9.trans a9, hd10.trans a10, hd11.trans a11, hd12.trans a12, hd13.trans a13, hd14.trans a14, hd15.trans a15⟩
private theorem clear_unack_field_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (oldPpk : Option ProtoPendingPreKeyData) (oldPkp : Option ProtoPendingKyberData) (pa sa : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr clearUnackPreKeyMsgAtom.id) ctx (clearUnackFieldSpec m.Heap m.Block selfPtr oldPpk oldPkp pa sa m.freeStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded clearUnackPreKeyMsgAtom pl := Entails.trans hctx (by unfold ProtocolSessionCtx; sep_cancel)
  have hven2 := hpl.no_veneers clearUnackPreKeyMsgAtom.id 0x44
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [clearUnackFieldSpec]; refine reaches_pure_4th fun ⟨hx0, hbnd344⟩ => ?_; subst hx0
  have hp48 : (rb0.x0 + 0xf8#64).toNat + 48 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (0xf8#64 : BitVec 64).toNat = 248 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hq32 : (rb0.x0 + 0x128#64).toNat + 32 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (0x128#64 : BitVec 64).toNat = 296 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hq24 : (rb0.x0 + 0x128#64).toNat + 24 ≤ 2 ^ 64 := by omega
  sym_stack_alloc 32
  have hsp_al : (rb0.sp - 32#64).toNat % 16 = 0 := by rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)]; change (rb0.sp.toNat - 32) % 16 = 0; omega
  sym_steps to 0x0c; sym_bind_regs rbInit
  have hs1 := clear_ppk_step m pa sa hpl hcode hrt hm (rb0.sp - 32#64) rb0.x0 rb0 rbInit hsp_al hp48 oldPpk rfl rfl (cs20_upd (cs20_refl rb0))
  refine reaches_bind_framed (by simp only [Nat.add_sub_cancel_left]; sep_frame; exact Entails.rfl) hs1 ?_; sym_open_inv as ⟨rb1, hsp1, hx19_1, hcs1⟩
  have hr1 : rb1 = { rb1 with sp := rb0.sp - 32#64, x19 := rb0.x0 } := by cases rb1; dsimp only at hsp1 hx19_1 ⊢; rw [hsp1, hx19_1]
  rw [hr1]
  have hfinish : ∀ (rb2 : MachineRegs), rb2.sp = rb0.sp - 32#64 → rb2.x19 = rb0.x0 → rb2.x20 = vecNoneNicheWord → CsAboveX20 rb0 rb2 →
      Reaches onExit (pl.atomAddr clearUnackPreKeyMsgAtom.id + 0x48#64)
        (ctx ∗ regsOwn rb2 ∗ StackBelow (rb0.sp - 32#64) m.freeStackNeed ∗ ptsTo (rb0.x0 + 0xf8#64) .full (leBytes64 vecNoneNicheWord) ∗ ptsToUninit (rb0.x0 + 0x100#64) 40 ∗ ptsToUninit (rb0.x0 + 0x128#64) 32 ∗ m.Heap pa sa ∗
          ptsTo (rb0.sp - 32#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗ ptsTo ((rb0.sp - 32#64) + 16#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19))
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (32 + m.freeStackNeed) ∗ (OptPendingPreKeyOwn m.Block (rb0.x0 + 0xf8#64) .full none ∗ OptPendingKyberOwn m.Block (rb0.x0 + 0x128#64) .full none ∗ m.Heap pa sa)) := by
    intro rb2 hsp2 hx19_2 hx20_2 hcs2
    have hr2 : rb2 = { rb2 with sp := rb0.sp - 32#64, x19 := rb0.x0, x20 := vecNoneNicheWord } := by cases rb2; dsimp only at hsp2 hx19_2 hx20_2 ⊢; rw [hsp2, hx19_2, hx20_2]
    rw [hr2]; sym_steps; sym_stack_free
    refine reaches_mat_uninit (rb0.x0 + 0x100#64) 40 (by sep_frame; exact Entails.rfl) fun tail40 ht40 => ?_
    refine reaches_mat_uninit (rb0.x0 + 0x130#64) 24 (by rw [show (rb0.x0 + 0x128#64) + 8#64 = rb0.x0 + 0x130#64 by bv_omega]; sep_frame; exact Entails.rfl) fun tail24 ht24 => ?_
    rcases hcs2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩; sym_ret
    have hpack : (ptsTo (rb0.x0 + 0xf8#64) .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (rb0.x0 + 0x100#64) .full tail40 ∗ ptsTo (rb0.x0 + 0x128#64) .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (rb0.x0 + 0x130#64) .full tail24) ⊢
        (OptPendingPreKeyOwn m.Block (rb0.x0 + 0xf8#64) .full none ∗ OptPendingKyberOwn m.Block (rb0.x0 + 0x128#64) .full none) := by
      dsimp only [OptPendingPreKeyOwn, OptPendingKyberOwn]
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ tail40)); refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ tail24))
      rw [pure_eq_emp ⟨hp48, ht40⟩, pure_eq_emp ⟨hq32, ht24⟩, emp_sepConj, emp_sepConj, show (rb0.x0 + 0xf8#64) + 8#64 = rb0.x0 + 0x100#64 by bv_omega, show (rb0.x0 + 0x128#64) + 8#64 = rb0.x0 + 0x130#64 by bv_omega]; sep_frame
    sep_rw [hpack]; sep_frame
  cases oldPkp with
  | none =>
    dsimp only [OptPendingKyberOwn]; sym_open_inv as ⟨tail, _, htail⟩; sym_steps to 0x38
    rw [show (rb0.x0 + 0xf8#64) + 8#64 = rb0.x0 + 0x100#64 by bv_omega]; sym_branch hlt
    refine reaches_forget_ptsTo (rb0.x0 + 0x128#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo ((rb0.x0 + 0x128#64) + 8#64) 24 (by sep_frame; exact Entails.rfl) htail ?_
    refine reaches_merge_uninit (rb0.x0 + 0x128#64) 8 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rb2; exact Reaches.mono_pre (by sep_frame) (hfinish rb2 rfl rfl rfl (cs20_upd hcs1))
  | some pkp =>
    dsimp only [OptPendingKyberOwn]; sym_open_inv [RustVecU8Own]
    have h130 : (rb0.x0 + 0x128#64) + 8#64 = rb0.x0 + 0x130#64 := by bv_omega
    sym_steps to 0x38; rw [show (rb0.x0 + 0xf8#64) + 8#64 = rb0.x0 + 0x100#64 by bv_omega]; sym_branch hlt
    · have hc0 : cap = 0 := (slt_one_eq_true_iff ‹cap < 2 ^ 63›).mp hlt
      subst hc0; simp only [↓reduceIte]
      refine reaches_forget_reloc (reloc_hdr24 .full _ _ _) (rb0.x0 + 0x128#64) hq24 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo ((rb0.x0 + 0x128#64) + 24#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
      refine reaches_forget_ptsTo ((rb0.x0 + 0x128#64) + 28#64) 4 (by sep_frame; exact Entails.rfl) ‹pad.length = 4› ?_
      refine reaches_merge_uninit (rb0.x0 + 0x128#64) 24 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (rb0.x0 + 0x128#64) 28 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rb2; exact Reaches.mono_pre (by sep_frame) (hfinish rb2 rfl rfl rfl (cs20_upd hcs1))
    · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp [BitVec.slt] at hlt
      simp only [hc_ne, ↓reduceIte]
      refine reaches_forget_vec_data bufPtr cap pkp.ciphertext ‹pkp.ciphertext.length ≤ cap› (by omega) (by sep_frame; exact Entails.rfl) ?_
      rw [h130]; sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufPtr cap pa sa hpl hrt hm); have hcs := ‹CalleeSavedPreserved _ rb_ret›; rw [← h130]
      refine reaches_forget_reloc (reloc_hdr24 .full _ _ _) (rb0.x0 + 0x128#64) hq24 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo ((rb0.x0 + 0x128#64) + 24#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
      refine reaches_forget_ptsTo ((rb0.x0 + 0x128#64) + 28#64) 4 (by sep_frame; exact Entails.rfl) ‹pad.length = 4› ?_
      refine reaches_merge_uninit (rb0.x0 + 0x128#64) 24 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (rb0.x0 + 0x128#64) 28 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rb2
      rcases hcs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
      dsimp only at hd8 hd9 hd10 hd11 hd12 hd13 hd14 hd15
      exact Reaches.mono_pre (by sep_frame) (hfinish rb2 rfl rfl rfl (cs20_call (cs20_upd hcs1 (r2 := { rb1 with x19 := rb2.x19, x20 := rb2.x20, x29 := rb2.x29, sp := rb2.sp })) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩))
theorem clear_unack_pre_key_msg_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (sd : ProtoSessionData) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr clearUnackPreKeyMsgAtom.id) ctx (clearUnackPreKeyMsgSpec m.Heap m.Block selfPtr sd physAvail slotsAvail m.freeStackNeed) := by
  let R := SessionCoreFrame m.Block selfPtr sd ∗ RustVecU8Own m.Block (selfPtr + 0x78#64) .full sd.pqRatchetState ∗ OptProtoChainOwn m.Block (selfPtr + 0x90#64) .full sd.senderChain
  refine AbiCallOk.conseq (spec := (clearUnackFieldSpec m.Heap m.Block selfPtr sd.pendingPreKey sd.pendingKyberPreKey physAvail slotsAvail m.freeStackNeed).frame R) (Nat.le_refl _) (fun rb => ?_) (fun _ _ => ?_) ((clear_unack_field_ok m selfPtr sd.pendingPreKey sd.pendingKyberPreKey physAvail slotsAvail hpl hctx hrt hm).frame R)
  · dsimp only [clearUnackPreKeyMsgSpec, clearUnackFieldSpec, AbiSpec.frame, SessionStructureOwn, R, SessionCoreFrame]
    simp only [sepConj_assoc]; refine pure_sepConj_elim_left fun hx0 => pure_sepConj_elim_left fun hbnd => ?_
    rw [pure_eq_emp ⟨hx0, hbnd⟩, pure_eq_emp hbnd, emp_sepConj]; sep_frame
  · dsimp only [clearUnackPreKeyMsgSpec, clearUnackFieldSpec, AbiSpec.frame, SessionStructureOwn, R, SessionCoreFrame]; sep_frame
theorem clear_unack_pre_key_msg_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (sd : ProtoSessionData) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr clearUnackPreKeyMsgSym) ctx (clearUnackPreKeyMsgSpec m.Heap m.Block selfPtr sd physAvail slotsAvail m.freeStackNeed) := by
  unfold clearUnackPreKeyMsgSym; rw [hpl.sym_14]; exact clear_unack_pre_key_msg_atom_ok m selfPtr sd physAvail slotsAvail hpl hctx hrt hm

/-! ## 5. `SessionRecord::set_session_state` (`setSessionStateAtom`) -/

@[expose] def setSessionStateRawSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (recPtr srcStatePtr : BitVec 64) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (newSd : ProtoSessionData) (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec :=
  { stackNeed := 160 + freeStackNeed
    pre := fun rb => ⌜rb.x0 = recPtr ∧ rb.x1 = srcStatePtr⌝ ∗ SessionRecordRawOwn block recPtr .full prev curr ∗ SessionStructureOwn block srcStatePtr .full newSd ∗ heap physAvail slotsAvail
    post := fun _ _ => SessionRecordRawOwn block recPtr .full prev (some newSd) ∗ ptsToUninit srcStatePtr 344 ∗ heap physAvail slotsAvail }
theorem setSessionStateRawSpec_frameX16 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (recPtr srcStatePtr : BitVec 64) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (newSd : ProtoSessionData) (pa sa fn : Nat) : (setSessionStateRawSpec heap block recPtr srcStatePtr prev curr newSd pa sa fn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem setSessionStateRawSpec_frameX30 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (recPtr srcStatePtr : BitVec 64) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (newSd : ProtoSessionData) (pa sa fn : Nat) : (setSessionStateRawSpec heap block recPtr srcStatePtr prev curr newSd pa sa fn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem set_session_state_raw_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (recPtr srcStatePtr : BitVec 64) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (newSd : ProtoSessionData) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hsess : ctx ⊢ ProtocolSessionCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr setSessionStateAtom.id) ctx (setSessionStateRawSpec m.Heap m.Block recPtr srcStatePtr prev curr newSd physAvail slotsAvail m.freeStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded setSessionStateAtom pl := Entails.trans hsess (by unfold ProtocolSessionCtx; sep_cancel)
  have hven_drop := hpl.no_veneers setSessionStateAtom.id 0x20; have hven_mc := hpl.no_veneers setSessionStateAtom.id 0x38
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [setSessionStateRawSpec, SessionRecordRawOwn]; refine reaches_pure_4th fun ⟨hx0, hx1⟩ => ?_; subst hx0 hx1
  have hp0 : (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (160 + m.freeStackNeed) ∗ (⌜rb0.x0.toNat + 368 ≤ 2 ^ 64⌝ ∗ RustVecVecU8Own m.Block rb0.x0 .full prev ∗ OptSessionStructureOwn m.Block (rb0.x0 + 0x18#64) .full curr) ∗ SessionStructureOwn m.Block rb0.x1 .full newSd ∗ m.Heap physAvail slotsAvail) =
      (⌜rb0.x0.toNat + 368 ≤ 2 ^ 64⌝ ∗ (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (160 + m.freeStackNeed) ∗ OptSessionStructureOwn m.Block (rb0.x0 + 0x18#64) .full curr ∗ SessionStructureOwn m.Block rb0.x1 .full newSd ∗ RustVecVecU8Own m.Block rb0.x0 .full prev ∗ m.Heap physAvail slotsAvail)) := by sep_perm
  rw [hp0]; refine Reaches.pure_left fun hrec368 => ?_
  have hdst344 : (rb0.x0 + 0x18#64).toNat + 344 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (0x18#64 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hsrc344_ent : SessionStructureOwn m.Block rb0.x1 .full newSd ⊢ ⌜rb0.x1.toNat + 344 ≤ 2 ^ 64⌝ := by dsimp only [SessionStructureOwn]; exact pure_sepConj_elim_left fun h => pure_intro h
  apply Reaches.assert_pure (φ := rb0.x1.toNat + 344 ≤ 2 ^ 64) (by refine Entails.trans (by sep_cancel) hsrc344_ent); intro hsrc344
  have hreloc := reloc_sessionStructure m.Block .full newSd rb0.x1 (rb0.x0 + 0x18#64) hdst344
  dsimp only at hreloc; sep_rw [hreloc]; rw [sepExists_sepConj_left]; refine Reaches.exists_left fun raw => ?_
  have hp_raw : ((⌜raw.length = 344⌝ ∗ ptsTo rb0.x1 .full raw ∗ (ptsTo (rb0.x0 + 0x18#64) .full raw -∗ SessionStructureOwn m.Block (rb0.x0 + 0x18#64) .full newSd)) ∗ ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (160 + m.freeStackNeed) ∗ OptSessionStructureOwn m.Block (rb0.x0 + 0x18#64) .full curr ∗ RustVecVecU8Own m.Block rb0.x0 .full prev ∗ m.Heap physAvail slotsAvail) =
      (⌜raw.length = 344⌝ ∗ (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (160 + m.freeStackNeed) ∗ OptSessionStructureOwn m.Block (rb0.x0 + 0x18#64) .full curr ∗ ptsTo rb0.x1 .full raw ∗ (ptsTo (rb0.x0 + 0x18#64) .full raw -∗ SessionStructureOwn m.Block (rb0.x0 + 0x18#64) .full newSd) ∗ RustVecVecU8Own m.Block rb0.x0 .full prev ∗ m.Heap physAvail slotsAvail)) := by sep_perm
  rw [hp_raw]; refine Reaches.pure_left fun hraw344 => ?_
  have hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full raw) := AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)) (memcpy_uninit_sym_ok .full raw hpl.runtime.sym_memcpy)
  have htail_mc : ∀ (rb1 : MachineRegs), rb1.sp = rb0.sp → rb1.x30 = rb0.x30 → rb1.x0 = rb0.x0 + 0x18#64 → rb1.x1 = rb0.x1 → CalleeSavedPreserved rb0 rb1 →
      Reaches onExit (pl.atomAddr setSessionStateAtom.id + 0x34#64)
        (ctx ∗ regsOwn rb1 ∗ StackBelow rb0.sp (160 + m.freeStackNeed) ∗ ptsToUninit (rb0.x0 + 0x18#64) 344 ∗ ptsTo rb0.x1 .full raw ∗ (ptsTo (rb0.x0 + 0x18#64) .full raw -∗ SessionStructureOwn m.Block (rb0.x0 + 0x18#64) .full newSd) ∗ RustVecVecU8Own m.Block rb0.x0 .full prev ∗ m.Heap physAvail slotsAvail)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (160 + m.freeStackNeed) ∗ ((⌜rb0.x0.toNat + 368 ≤ 2 ^ 64⌝ ∗ RustVecVecU8Own m.Block rb0.x0 .full prev ∗ OptSessionStructureOwn m.Block (rb0.x0 + 0x18#64) .full (some newSd)) ∗ ptsToUninit rb0.x1 344 ∗ m.Heap physAvail slotsAvail)) := by
    intro rb1 hsp1 hx30_1 hx0_1 hx1_1 hcs01
    have hr1 : rb1 = { rb1 with sp := rb0.sp, x30 := rb0.x30, x0 := rb0.x0 + 0x18#64, x1 := rb0.x1 } := by cases rb1; dsimp only at hsp1 hx30_1 hx0_1 hx1_1 ⊢; rw [hsp1, hx30_1, hx0_1, hx1_1]
    rw [hr1]; sym_steps to 0x38; sym_bind_regs rbTail
    let Frame := (ptsTo (rb0.x0 + 0x18#64) .full raw -∗ SessionStructureOwn m.Block (rb0.x0 + 0x18#64) .full newSd) ∗ RustVecVecU8Own m.Block rb0.x0 .full prev ∗ m.Heap physAvail slotsAvail
    have hcall := (hmemcpy.frame Frame) rbTail (160 + m.freeStackNeed) hsp0 (Nat.zero_le _); dsimp only [AbiSpec.frame, memcpyUninitSpec, rbTail] at hcall
    have hpure_mc : raw.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat ∧ (rb0.x0 + 0x18#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat ≤ 2 ^ 64 ∧ rb0.x1.toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat ≤ 2 ^ 64 := ⟨hraw344, hdst344, hsrc344⟩
    sym_step; rw [pure_eq_emp hpure_mc, emp_sepConj, show (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat = 344 from rfl] at hcall
    refine Reaches.bupd_post (Reaches.mono_pre (by dsimp only [rbTail, Frame]; sep_frame) (Reaches.mono_post ?_ hcall))
    intro pc'; dsimp only [Frame, OptSessionStructureOwn]
    have hbupd_ex : ∀ (Φ : MachineRegs → SepProp), (∃ₛ r, |==> Φ r) ⊢ |==> (∃ₛ r, Φ r) := fun Φ => sepExists_elim fun r => bupd_mono (sepExists_intro Φ r)
    refine Entails.trans (sepConj_mono_right _ (Entails.trans (sepExists_mono fun rb2 => ?_) (hbupd_ex _))) (bupd_frame_l _ _); refine pure_sepConj_elim_left fun hcs12 => ?_
    have hcs02 : CalleeSavedPreserved rb0 rb2 := CalleeSavedPreserved.trans hcs01 (CalleeSavedPreserved.trans (b := rbTail) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsp1.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hcs12)
    rw [pure_eq_emp hcs02, pure_eq_emp hrec368, emp_sepConj, emp_sepConj]
    refine Entails.trans (by sep_frame : _ ⊢ ⌜rb2.x0 = rb0.x0 + 0x18#64⌝ ∗ (regsOwn rb2 ∗ StackBelow rb0.sp (160 + m.freeStackNeed) ∗ (ptsTo (rb0.x0 + 0x18#64) .full raw ∗ (ptsTo (rb0.x0 + 0x18#64) .full raw -∗ SessionStructureOwn m.Block (rb0.x0 + 0x18#64) .full newSd)) ∗ ptsTo rb0.x1 .full raw ∗ RustVecVecU8Own m.Block rb0.x0 .full prev ∗ m.Heap physAvail slotsAvail)) (pure_sepConj_elim_left fun _ => ?_)
    have hwand : (ptsTo (rb0.x0 + 0x18#64) .full raw ∗ (ptsTo (rb0.x0 + 0x18#64) .full raw -∗ SessionStructureOwn m.Block (rb0.x0 + 0x18#64) .full newSd)) ⊢ SessionStructureOwn m.Block (rb0.x0 + 0x18#64) .full newSd := sepImp_mp_symm _ _
    have huninit : ptsTo rb0.x1 .full raw ⊢ |==> ptsToUninit rb0.x1 344 := hraw344 ▸ ptsTo_uninit_of_full rb0.x1 raw
    sep_rw [hwand]
    refine Entails.trans (by sep_frame : _ ⊢ ptsTo rb0.x1 .full raw ∗ (regsOwn rb2 ∗ StackBelow rb0.sp (160 + m.freeStackNeed) ∗ ((RustVecVecU8Own m.Block rb0.x0 .full prev ∗ SessionStructureOwn m.Block (rb0.x0 + 0x18#64) .full newSd) ∗ m.Heap physAvail slotsAvail))) ?_
    refine Entails.trans (Entails.trans (sepConj_mono_left _ huninit) (bupd_frame_r _ _)) (bupd_mono ?_); sep_frame
  cases curr with
  | none =>
    dsimp only [OptSessionStructureOwn]; sym_open_inv as ⟨tail, _, htail⟩; sym_steps to 0x08; sym_branch heq
    refine reaches_forget_ptsTo (rb0.x0 + 0x18#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
    refine reaches_forget_ptsTo ((rb0.x0 + 0x18#64) + 8#64) 336 (by sep_frame; exact Entails.rfl) htail ?_
    refine reaches_merge_uninit (rb0.x0 + 0x18#64) 8 336 (by decide) (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rb1; exact Reaches.mono_pre (by sep_frame) (htail_mc rb1 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  | some oldSd =>
    dsimp only [OptSessionStructureOwn]
    let OldTail := RustVecU8Own m.Block ((rb0.x0 + 0x18#64) + 0x18#64) .full oldSd.remoteIdentityPublic ∗ RustVecU8Own m.Block ((rb0.x0 + 0x18#64) + 0x30#64) .full oldSd.rootKey ∗ VecProtoChainOwn m.Block ((rb0.x0 + 0x18#64) + 0x48#64) .full oldSd.receiverChains ∗ RustVecU8Own m.Block ((rb0.x0 + 0x18#64) + 0x60#64) .full oldSd.aliceBaseKey ∗ RustVecU8Own m.Block ((rb0.x0 + 0x18#64) + 0x78#64) .full oldSd.pqRatchetState ∗ OptProtoChainOwn m.Block ((rb0.x0 + 0x18#64) + 0x90#64) .full oldSd.senderChain ∗ OptPendingPreKeyOwn m.Block ((rb0.x0 + 0x18#64) + 0xf8#64) .full oldSd.pendingPreKey ∗ OptPendingKyberOwn m.Block ((rb0.x0 + 0x18#64) + 0x128#64) .full oldSd.pendingKyberPreKey ∗ ptsToU32 ((rb0.x0 + 0x18#64) + 0x148#64) .full oldSd.sessionVersion ∗ ptsToU32 ((rb0.x0 + 0x18#64) + 0x14c#64) .full oldSd.previousCounter ∗ ptsToU32 ((rb0.x0 + 0x18#64) + 0x150#64) .full oldSd.remoteRegistrationId ∗ ptsToU32 ((rb0.x0 + 0x18#64) + 0x154#64) .full oldSd.localRegistrationId
    have hsplit_old : SessionStructureOwn m.Block (rb0.x0 + 0x18#64) .full oldSd = (⌜(rb0.x0 + 0x18#64).toNat + 344 ≤ 2 ^ 64⌝ ∗ RustVecU8Own m.Block (rb0.x0 + 0x18#64) .full oldSd.localIdentityPublic ∗ OldTail) := rfl
    rw [hsplit_old]
    have hp_sd : (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (160 + m.freeStackNeed) ∗ (⌜(rb0.x0 + 0x18#64).toNat + 344 ≤ 2 ^ 64⌝ ∗ RustVecU8Own m.Block (rb0.x0 + 0x18#64) .full oldSd.localIdentityPublic ∗ OldTail) ∗ ptsTo rb0.x1 .full raw ∗ (ptsTo (rb0.x0 + 0x18#64) .full raw -∗ SessionStructureOwn m.Block (rb0.x0 + 0x18#64) .full newSd) ∗ RustVecVecU8Own m.Block rb0.x0 .full prev ∗ m.Heap physAvail slotsAvail) =
        (⌜(rb0.x0 + 0x18#64).toNat + 344 ≤ 2 ^ 64⌝ ∗ (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (160 + m.freeStackNeed) ∗ RustVecU8Own m.Block (rb0.x0 + 0x18#64) .full oldSd.localIdentityPublic ∗ (OldTail ∗ ptsTo rb0.x1 .full raw ∗ (ptsTo (rb0.x0 + 0x18#64) .full raw -∗ SessionStructureOwn m.Block (rb0.x0 + 0x18#64) .full newSd) ∗ RustVecVecU8Own m.Block rb0.x0 .full prev ∗ m.Heap physAvail slotsAvail))) := by sep_perm
    rw [hp_sd]; refine Reaches.pure_left fun _ => ?_; dsimp only [RustVecU8Own]; sym_open_inv as ⟨cap, bufPtr, hs24, hle, hc63, hne, hbnd⟩; sym_steps to 0x08; sym_branch heq
    · exfalso; rw [ofNat64_add_one_ne_zero hc63] at heq; cases heq
    · have hpack_sd : ((ptsToU64 (rb0.x0 + 0x18#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 ((rb0.x0 + 0x18#64) + 8#64) .full bufPtr ∗ ptsToU64 ((rb0.x0 + 0x18#64) + 16#64) .full (BitVec.ofNat 64 oldSd.localIdentityPublic.length) ∗ if cap = 0 then emp else ptsTo bufPtr .full oldSd.localIdentityPublic ∗ if Dfrac.full = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 oldSd.localIdentityPublic.length) (cap - oldSd.localIdentityPublic.length) ∗ m.Block bufPtr cap else emp) ∗ OldTail) ⊢ SessionStructureOwn m.Block (rb0.x0 + 0x18#64) .full oldSd := by
        dsimp only [SessionStructureOwn, RustVecU8Own, OldTail]; rw [pure_eq_emp hdst344, emp_sepConj]; refine sepConj_mono_left _ ?_
        refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
        rw [pure_eq_emp ⟨hs24, hle, hc63, hne, hbnd⟩, emp_sepConj]; sep_frame
      refine Reaches.mono_pre (P' := ctx ∗ regsOwn _ ∗ StackBelow rb0.sp (160 + m.freeStackNeed) ∗ SessionStructureOwn m.Block (rb0.x0 + 0x18#64) .full oldSd ∗ ptsTo rb0.x1 .full raw ∗ (ptsTo (rb0.x0 + 0x18#64) .full raw -∗ SessionStructureOwn m.Block (rb0.x0 + 0x18#64) .full newSd) ∗ RustVecVecU8Own m.Block rb0.x0 .full prev ∗ m.Heap physAvail slotsAvail) (by sep_rw [hpack_sd]; sep_frame) ?_
      sym_stack_alloc 32; rw [show 160 + m.freeStackNeed - 32 = 128 + m.freeStackNeed by omega]; sym_steps to 0x20
      sym_call (drop_glue_session_structure_atom_ok m (rb0.x0 + 0x18#64) oldSd physAvail slotsAvail hpl halloc hrt hm); have hcs := ‹CalleeSavedPreserved _ rb_ret›
      rcases hcs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
      dsimp only at hd8 hd9 hd10 hd11 hd12 hd13 hd14 hd15
      sym_steps to 0x34; sym_stack_free; sym_bind_regs rb1
      exact Reaches.mono_pre (by rw [show 128 + m.freeStackNeed + 32 = 160 + m.freeStackNeed by omega]; sep_frame)
        (htail_mc rb1 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩)
theorem set_session_state_raw_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (recPtr srcStatePtr : BitVec 64) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (newSd : ProtoSessionData) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hsess : ctx ⊢ ProtocolSessionCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr setSessionStateSym) ctx (setSessionStateRawSpec m.Heap m.Block recPtr srcStatePtr prev curr newSd physAvail slotsAvail m.freeStackNeed) := by
  unfold setSessionStateSym; rw [hpl.sym_31]; exact set_session_state_raw_atom_ok m recPtr srcStatePtr prev curr newSd physAvail slotsAvail hpl halloc hsess hrt hm

@[expose] def setSessionStateSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (recPtr srcStatePtr : BitVec 64) (rec : SessionRecord (List (BitVec 8))) (newSess : Session (List (BitVec 8))) (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec :=
  setSessionStateRawSpec heap block recPtr srcStatePtr [] (rec.currentSession.map .ofSession) (.ofSession newSess) physAvail slotsAvail freeStackNeed
theorem setSessionStateSpec_frameX16 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (recPtr srcStatePtr : BitVec 64) (rec : SessionRecord (List (BitVec 8))) (newSess : Session (List (BitVec 8))) (pa sa fn : Nat) : (setSessionStateSpec heap block recPtr srcStatePtr rec newSess pa sa fn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem setSessionStateSpec_frameX30 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (recPtr srcStatePtr : BitVec 64) (rec : SessionRecord (List (BitVec 8))) (newSess : Session (List (BitVec 8))) (pa sa fn : Nat) : (setSessionStateSpec heap block recPtr srcStatePtr rec newSess pa sa fn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem set_session_state_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (recPtr srcStatePtr : BitVec 64) (rec : SessionRecord (List (BitVec 8))) (newSess : Session (List (BitVec 8))) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hsess : ctx ⊢ ProtocolSessionCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr setSessionStateAtom.id) ctx (setSessionStateSpec m.Heap m.Block recPtr srcStatePtr rec newSess physAvail slotsAvail m.freeStackNeed) :=
  set_session_state_raw_atom_ok m recPtr srcStatePtr [] (rec.currentSession.map .ofSession) (.ofSession newSess) physAvail slotsAvail hpl halloc hsess hrt hm
theorem set_session_state_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (recPtr srcStatePtr : BitVec 64) (rec : SessionRecord (List (BitVec 8))) (newSess : Session (List (BitVec 8))) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hsess : ctx ⊢ ProtocolSessionCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr setSessionStateSym) ctx (setSessionStateSpec m.Heap m.Block recPtr srcStatePtr rec newSess physAvail slotsAvail m.freeStackNeed) := by
  unfold setSessionStateSym; rw [hpl.sym_31]; exact set_session_state_atom_ok m recPtr srcStatePtr rec newSess physAvail slotsAvail hpl halloc hsess hrt hm

/-! ## 6. `ChainKey::to_pb` (`chainKeyToPbAtom`) -/

@[expose] def chainKeyToPbSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (sretPtr ckPtr : BitVec 64) (dq : Dfrac) (ck : ChainKey) (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec :=
  { stackNeed := 48 + allocStackNeed
    pre := fun rb => ⌜rb.x8 = sretPtr ∧ rb.x0 = ckPtr ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 ∧ mallocPhysCost 32 ≤ physAvail ∧ mallocSlotsCost 32 ≤ slotsAvail⌝ ∗ ptsToUninit sretPtr 32 ∗ ChainKeyAt ckPtr dq ck ∗ heap physAvail slotsAvail
    post := fun _ _ => OptProtoChainKeyOwn block sretPtr .full (some (.ofChainKey ck)) ∗ ChainKeyAt ckPtr dq ck ∗ heap (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32) }
theorem chainKeyToPbSpec_frameX16 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (sretPtr ckPtr : BitVec 64) (dq : Dfrac) (ck : ChainKey) (pa sa sn : Nat) : (chainKeyToPbSpec heap block sretPtr ckPtr dq ck pa sa sn).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem chainKeyToPbSpec_frameX30 (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (sretPtr ckPtr : BitVec 64) (dq : Dfrac) (ck : ChainKey) (pa sa sn : Nat) : (chainKeyToPbSpec heap block sretPtr ckPtr dq ck pa sa sn).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem chain_key_to_pb_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (sretPtr ckPtr : BitVec 64) (dq : Dfrac) (ck : ChainKey) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolRatchetPqxdhCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr chainKeyToPbAtom.id) ctx (chainKeyToPbSpec m.Heap m.Block sretPtr ckPtr dq ck physAvail slotsAvail m.mallocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded chainKeyToPbAtom pl := Entails.trans hctx (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have hven_shim := hpl.no_veneers chainKeyToPbAtom.id 0x1c; have hven_alloc := hpl.no_veneers chainKeyToPbAtom.id 0x28
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have halloc := rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hrt hm
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [chainKeyToPbSpec, ChainKeyAt]; refine reaches_pure_4th fun ⟨hx8, hx0, hsret32, hpa, hsa⟩ => ?_; subst hx8 hx0
  have hperm_ck : (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (48 + m.mallocStackNeed) ∗ ptsToUninit rb0.x8 32 ∗ (⌜rb0.x0.toNat + 36 ≤ 2 ^ 64⌝ ∗ ptsTo rb0.x0 dq (keyToBytes32 ck.key) ∗ ptsToU32 (rb0.x0 + 0x20#64) dq ck.index) ∗ m.Heap physAvail slotsAvail) =
      (⌜rb0.x0.toNat + 36 ≤ 2 ^ 64⌝ ∗ (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (48 + m.mallocStackNeed) ∗ ptsToUninit rb0.x8 32 ∗ ptsTo rb0.x0 dq (keyToBytes32 ck.key) ∗ ptsToU32 (rb0.x0 + 0x20#64) dq ck.index ∗ m.Heap physAvail slotsAvail)) := by sep_perm
  rw [hperm_ck]; refine Reaches.pure_left fun _ => ?_
  have hkey32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  sym_stack_alloc 48; sym_steps; sym_call hshim; have hs1 := simdCsEq_step (simdCsEq_refl rb0) ‹CalleeSavedPreserved _ _›; sym_steps
  have ha1 : 1 ≤ (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat := by decide
  have ha2 : (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat ≤ MAX_MALLOC_REQ := by decide
  have ha3 : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 := by decide
  have ha4 : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat := by decide
  sym_call halloc; have hs2 := simdCsEq_step hs1 ‹CalleeSavedPreserved _ _›; sym_branch hbr_oom
  · simp only [beq_iff_eq] at hbr_oom; simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]; exact reaches_contradict_false (by sep_cancel)
  · let newBuf := rb_ret.x0
    rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat = 32 from rfl]
    refine reaches_strip_alloc_pure (o := newBuf) (n := 32) (by sep_frame; exact Entails.rfl) fun hnewNe _ hnewBnd => ?_
    sym_steps; sym_stack_free
    rw [leBytes128_pair_of_len32 hkey32, ← ptsToU64_pair_eq]
    refine reaches_mat_uninit (rb0.x8 + 28#64) 4 (by sep_frame; exact Entails.rfl) fun pad hpad => ?_
    obtain ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ := hs2; sym_ret
    have hpack : (ptsToU64 rb0.x8 .full 32#64 ∗ ptsToU64 (rb0.x8 + 8#64) .full newBuf ∗ ptsTo (rb0.x8 + 16#64) .full (leBytes64 32#64) ∗ ptsTo (rb0.x8 + 24#64) .full (leBytes32 ck.index) ∗ ptsTo (rb0.x8 + 28#64) .full pad ∗ ptsTo newBuf .full (keyToBytes32 ck.key) ∗ m.Block newBuf 32) ⊢ OptProtoChainKeyOwn m.Block rb0.x8 .full (some (.ofChainKey ck)) := by
      dsimp only [OptProtoChainKeyOwn, ProtoChainKeyData.ofChainKey, RustVecU8Own]; refine Entails.trans ?_ (sepExists_intro _ pad); rw [pure_eq_emp ⟨hsret32, hpad⟩, emp_sepConj]
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro (fun c => ∃ₛ b, _) 32)); refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ newBuf))
      have h32z : (32 = 0) = False := by decide
      rw [pure_eq_emp ⟨by omega, by simp [hkey32], by decide, hnewNe, hnewBnd⟩, emp_sepConj, hkey32]; simp only [h32z, ↓reduceIte, Nat.sub_self, ptsToUninit_zero, emp_sepConj]; sep_frame
    rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = 32#64 from rfl]
    sep_rw [hpack]; sep_frame
theorem chain_key_to_pb_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (sretPtr ckPtr : BitVec 64) (dq : Dfrac) (ck : ChainKey) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolRatchetPqxdhCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr chainKeyToPbSym) ctx (chainKeyToPbSpec m.Heap m.Block sretPtr ckPtr dq ck physAvail slotsAvail m.mallocStackNeed) := by
  unfold chainKeyToPbSym; rw [hpl.sym_04]; exact chain_key_to_pb_atom_ok m sretPtr ckPtr dq ck physAvail slotsAvail hpl hctx hrt hm


end LibsignalBinary.Proofs.Protocol.SessionMutators1
