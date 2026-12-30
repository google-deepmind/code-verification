/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AllocGrow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DropGlue -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.SessionClone0
import ProofLib.Arm64.V5
import GeneratedLean.VDec.ProtoV5SpqrChainParamsDecomp
import GeneratedLean.VDec.ProtoV5SetUnackKyberIdDecomp
import GeneratedLean.VDec.ProtoV5SetKyberCtDecomp
import GeneratedLean.VDec.ProtoV5ClearUnackPkmDecomp
import GeneratedLean.VDec.ProtoV5SetSessionStateDecomp
import GeneratedLean.VDec.ProtoV5ChainKeyToPbDecomp

/-! # `SessionState`, `SessionRecord`, & Ratchet Mutators (`Protocol.SessionMutators1`) — `0-sorry` ProofLib V5 `AbiCallOk` contracts (`_atom_ok` and `_sym_ok`) and `.FrameX16` / `.FrameX30` -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionMutators1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk Dfrac MachineRegs SepProp SepPersistent Entails Reaches ReachesAt emp ptsTo ptsToU32 ptsToU64 ptsToUninit ptsToUninit_zero ptsTo_uninit_of_full sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_left sepImp_mp_symm pure_intro pure_sepConj_elim_left sepConj_assoc emp_sepConj sepConj_emp sepConj_mono_left sepConj_mono_right bupd_mono bupd_frame_r conditionHolds_CS_addPState)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noVeneers atomVeneersLoaded_of_noRelocs)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (ChainKey)
open CryptoGames.LibsignalSessionApi (Session SessionRecord)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpy_uninit_sym_ok)
open VerifiedLibraries.RustStd (rustDeallocSym rustAllocSym rustNoAllocShimSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx ProtocolSessionCoreCtx ProtocolSessionCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (ProtocolRatchetCoreCtx ProtocolSetSessionStateCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own RustVecVecU8Own ProtoChainKeyData OptProtoChainKeyOwn VecProtoChainOwn OptProtoChainOwn ProtoPendingPreKeyData OptPendingPreKeyOwn ProtoPendingKyberData OptPendingKyberOwn ProtoSessionData SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn ChainKeyAt)
open LibsignalBinary.Proofs.Protocol.AllocGrow (BoxSliceRetOwn)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec dropGlueSessionStructureAtom dropGlueSessionStructureSpec drop_glue_session_structure_atom_ok)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp reaches_pure_4th reaches_forget_ptsTo reaches_merge_uninit ofNat64_add_one_ne_zero reloc_ppk_tail reloc_sessionStructure)
open LibsignalBinary.Generated.Protocol (rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet17spqr_chain_paramsAtom rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState35set_unacknowledged_kyber_pre_key_idAtom rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState20set_kyber_ciphertextAtom rNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState36clear_unacknowledged_pre_key_messageAtom rNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord17set_session_stateAtom rNvMs0_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtNtNtB7_7ratchet4keys8ChainKey5to_pbAtom)
open ProofLib.V4 (Val W V4CallSpec)
open ProofLib.Arm64.V4 (Arm64EnvCtx arm64V4Arch AtomLiveVeneersLoaded atomLiveVeneersLoaded_of_relocs arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg)
open ProofLib.Arm64.V5 (Arm64ExtSound arm64ExtSound_empty arm64ExtSound_withCall_abiCallOk_gpr arm64ProgLinked_single abiCallOk_of_wpProgCall_gpr abiCallOk_of_wpProgCall aapcs64GprVals)
open GeneratedLean.VDec.ProtoV5SpqrChainParamsDecomp (protoSpqrChainParams_cc protoSpqrChainParams_ccTable protoSpqrChainParams_l2 protoSpqrChainParams_lowerSound)
open GeneratedLean.VDec.ProtoV5SetUnackKyberIdDecomp (protoSetUnackKyberId_cc protoSetUnackKyberId_ccTable protoSetUnackKyberId_hints protoSetUnackKyberId_l1 protoSetUnackKyberId_atom_ok)
open GeneratedLean.VDec.ProtoV5SetKyberCtDecomp (protoSetKyberCt_cc protoSetKyberCt_ccTable protoSetKyberCt_hints protoSetKyberCt_l2 protoSetKyberCt_lowerSoundWith)
open GeneratedLean.VDec.ProtoV5ClearUnackPkmDecomp (protoClearUnackPkm_cc protoClearUnackPkm_ccTable protoClearUnackPkm_hints protoClearUnackPkm_l2 protoClearUnackPkm_lowerSoundWith)
open GeneratedLean.VDec.ProtoV5SetSessionStateDecomp (protoSetSessionState_cc protoSetSessionState_ccTable protoSetSessionState_hints protoSetSessionState_l2 protoSetSessionState_lowerSoundWith)
open GeneratedLean.VDec.ProtoV5ChainKeyToPbDecomp (protoChainKeyToPb_cc protoChainKeyToPb_ccTable protoChainKeyToPb_hints protoChainKeyToPb_l2 protoChainKeyToPb_lowerSoundWith)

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
theorem cmn3_hi_false {cap : Nat} (h1 : 1 ≤ cap) (h63 : cap < 2 ^ 63) : ConditionHolds .HI (AtomSep.addPState (BitVec.ofNat 64 cap - 1#64) 3#64) = false := by
  have hsub_tn : (BitVec.ofNat 64 cap - 1#64).toNat = cap - 1 := by rw [ofNat64_sub_one h1 h63, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcs : (AtomSep.addPState (BitVec.ofNat 64 cap - 1#64) 3#64).c = false := by
    change ConditionHolds .CS (AtomSep.addPState (BitVec.ofNat 64 cap - 1#64) 3#64) = false
    rw [conditionHolds_CS_addPState, hsub_tn, show (3#64 : BitVec 64).toNat = 3 from rfl]; exact decide_eq_false (by omega)
  simp [ConditionHolds, hcs]
theorem leBytes128_pair_of_len32 {bs : List (BitVec 8)} (h : bs.length = 32) : leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) = bs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega), AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 16) (by omega)]
  have ht : (bs.drop 16).take 16 = bs.drop 16 := List.take_of_length_le (by simp [h])
  rw [List.drop_zero, ht, List.take_append_drop]
theorem leBytes128_readSlice32 {bs : List (BitVec 8)} (h : bs.length = 32) :
    leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 0 16) 0) ++ leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs 16 16) 0) = bs := by
  dsimp only [AtomSep.Pure.readSlice]
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := (bs.drop 0).take 16) (off := 0) (by simp [h]), AtomSep.Pure.leBytes128_word128OfBytesLE (xs := (bs.drop 16).take 16) (off := 0) (by simp [h])]
  have ht : (bs.drop 16).take 16 = bs.drop 16 := List.take_of_length_le (by simp [h])
  simp only [List.drop_zero, List.take_take, Nat.min_self, ht, List.take_append_drop]
theorem leBytes128_pair64 (w0 w1 : BitVec 64) : leBytes128 (word128OfBytesLE (leBytes64 w0 ++ leBytes64 w1) 0) = leBytes64 w0 ++ leBytes64 w1 := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := leBytes64 w0 ++ leBytes64 w1) (off := 0) (by simp)]
  exact List.take_of_length_le (by simp)

@[expose] def SessionCoreFrame (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (sd : ProtoSessionData) : SepProp :=
  ⌜p.toNat + 344 ≤ 2 ^ 64⌝ ∗ RustVecU8Own block p .full sd.localIdentityPublic ∗
  RustVecU8Own block (p + 0x18#64) .full sd.remoteIdentityPublic ∗ RustVecU8Own block (p + 0x30#64) .full sd.rootKey ∗
  VecProtoChainOwn block (p + 0x48#64) .full sd.receiverChains ∗ RustVecU8Own block (p + 0x60#64) .full sd.aliceBaseKey ∗
  ptsToU32 (p + 0x148#64) .full sd.sessionVersion ∗ ptsToU32 (p + 0x14c#64) .full sd.previousCounter ∗
  ptsToU32 (p + 0x150#64) .full sd.remoteRegistrationId ∗ ptsToU32 (p + 0x154#64) .full sd.localRegistrationId

/-! ### Private V5 Helpers (Dealloc, BitVec, & Pure Byte Splits/Collapses) -/

private theorem drop_ctx_pure {ctx : SepProp} [SepPersistent ctx] {P : Prop} {Q R : SepProp} (h : P → Q ⊢ R) : (ctx ∗ ⌜P⌝ ∗ Q) ⊢ R :=
  Entails.trans (by sep_cancel : ctx ∗ ⌜P⌝ ∗ Q ⊢ ⌜P⌝ ∗ Q) (pure_sepConj_elim_left h)
private theorem slt_one_eq_false {cap : Nat} (h63 : cap < 2 ^ 63) (hc0 : cap ≠ 0) : BitVec.slt (BitVec.ofNat 64 cap) 1#64 = false := by
  cases h : BitVec.slt (BitVec.ofNat 64 cap) 1#64
  · rfl
  · exact absurd ((slt_one_eq_true_iff h63).mp h) hc0
private theorem ptsTo_vec_to_uninit (bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) (hle : bs.length ≤ cap) (hbnd : cap ≤ 2 ^ 64) :
    (ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢ |==> ptsToUninit bufPtr cap := by
  refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full bufPtr bs)) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
  have hm := (AtomSep.ptsToUninit_split bufPtr bs.length (cap - bs.length) (by omega)).symm
  rw [show bs.length + (cap - bs.length) = cap by omega] at hm; rw [hm]; exact Entails.rfl
private def deallocAnyAbiSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (pa sa fn : Nat) : AbiSpec :=
  { stackNeed := fn, pre := fun rb => ∃ₛ req : Nat, (freeBlockNoRefundSpec heap block rb.x0 req pa sa fn).pre rb, post := fun _ _ => heap pa sa }
private theorem dealloc_any_abi_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pa sa : Nat) (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (deallocAnyAbiSpec m.Heap m.Block pa sa m.freeStackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [deallocAnyAbiSpec]
  refine Reaches.mono_pre (by sep_frame : _ ⊢ (∃ₛ req : Nat, (freeBlockNoRefundSpec m.Heap m.Block rb.x0 req pa sa m.freeStackNeed).pre rb) ∗ (ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp m.freeStackNeed)) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun req => ?_
  exact Reaches.mono_pre (by sep_frame) (dealloc_no_refund_in_runtime_ctx m rb.x0 req pa sa hpl hrt hm rb m.freeStackNeed hsp (Nat.le_refl _))
private def deallocAnyPre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) (pa sa : Nat) : List (BitVec 64) → SepProp
  | [ptr, _, _] => ∃ₛ req : Nat, ⌜ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap pa sa
  | _ => ⌜False⌝
private theorem deallocAnyPre_entails_abi {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) (pa sa : Nat) (rb : MachineRegs) :
    deallocAnyPre m pa sa (aapcs64GprVals 3 rb) ⊢ (deallocAnyAbiSpec m.Heap m.Block pa sa m.freeStackNeed).pre rb := by
  dsimp only [deallocAnyPre, aapcs64GprVals, deallocAnyAbiSpec, freeBlockNoRefundSpec]
  refine sepExists_mono fun req => pure_sepConj_elim_left fun hne => by rw [pure_eq_emp ⟨rfl, hne⟩, emp_sepConj]; exact Entails.rfl
private theorem dealloc_vec_bupd_ent {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) (pa sa : Nat) (bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) (hle : bs.length ≤ cap) (hc63 : cap < 2 ^ 63) (hne : bufPtr ≠ 0#64) (F : SepProp) :
    ((ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ∗ m.Block bufPtr cap ∗ m.Heap pa sa ∗ F) ⊢
      |==> (deallocAnyPre m pa sa [bufPtr, BitVec.ofNat 64 cap, 1#64] ∗ F) := by
  refine Entails.trans (sepConj_mono_left _ (ptsTo_vec_to_uninit bufPtr cap bs hle (by omega))) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
  dsimp only [deallocAnyPre]; refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ cap)); rw [pure_eq_emp hne, emp_sepConj]; sep_frame
private theorem ptsTo_24_split_kyber (p : BitVec 64) (tail : List (BitVec 8)) (htail : tail.length = 24) :
    ptsTo (p + 8#64) .full tail ⊢ ptsToU64 (p + 8#64) .full (word64OfBytesLE tail 0) ∗ ptsToU64 (p + 16#64) .full (word64OfBytesLE tail 8) ∗ ptsToU32 (p + 24#64) .full (word32OfBytesLE tail 16) ∗ ptsTo (p + 28#64) .full (tail.drop 20) := by
  have h1 : tail = (tail.take 8) ++ (tail.drop 8) := (List.take_append_drop 8 tail).symm
  have h2 : tail.drop 8 = ((tail.drop 8).take 8) ++ (tail.drop 16) := by simpa [List.drop_drop] using (List.take_append_drop 8 (tail.drop 8)).symm
  have h3 : tail.drop 16 = ((tail.drop 16).take 4) ++ (tail.drop 20) := by simpa [List.drop_drop] using (List.take_append_drop 4 (tail.drop 16)).symm
  have hw0 : tail.take 8 = leBytes64 (word64OfBytesLE tail 0) := by simpa using (AtomSep.Pure.leBytes64_word64OfBytesLE (xs := tail) (off := 0) (by omega)).symm
  have hw1 : (tail.drop 8).take 8 = leBytes64 (word64OfBytesLE tail 8) := (AtomSep.Pure.leBytes64_word64OfBytesLE (xs := tail) (off := 8) (by omega)).symm
  have hw2 : (tail.drop 16).take 4 = leBytes32 (word32OfBytesLE tail 16) := (AtomSep.Pure.leBytes32_word32OfBytesLE (xs := tail) (off := 16) (by omega)).symm
  conv_lhs => rw [h1, h2, h3, hw0, hw1, hw2]
  rw [AtomSep.ptsTo_append (by simp [htail]), AtomSep.ptsTo_append (by simp [htail]), AtomSep.ptsTo_append (by simp [htail])]
  simp only [ProofLib.Core.V5.leBytes64_len, ProofLib.Core.V5.leBytes32_len]
  rw [show (p + 8#64) + BitVec.ofNat 64 8 = p + 16#64 by bv_omega, show (p + 16#64) + BitVec.ofNat 64 8 = p + 24#64 by bv_omega, show (p + 24#64) + BitVec.ofNat 64 4 = p + 28#64 by bv_omega]
  dsimp only [ptsToU64, ptsToU32]; sep_frame
private theorem pkp_tail24_collapse (p w1 w2 : BitVec 64) (w3 : BitVec 32) (pad : List (BitVec 8)) (hpad : pad.length = 4) :
    (ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2 ∗ ptsToU32 (p + 24#64) .full w3 ∗ ptsTo (p + 28#64) .full pad) ⊢ ∃ₛ tail : List (BitVec 8), ⌜tail.length = 24⌝ ∗ ptsTo (p + 8#64) .full tail := by
  let tail := leBytes64 w1 ++ leBytes64 w2 ++ leBytes32 w3 ++ pad
  have hlen : tail.length = 24 := by simp [tail, hpad]
  refine Entails.trans ?_ (sepExists_intro _ tail); rw [pure_eq_emp hlen, emp_sepConj]; dsimp only [tail, ptsToU64, ptsToU32]
  rw [AtomSep.ptsTo_append (by simp [hpad]), AtomSep.ptsTo_append (by simp), AtomSep.ptsTo_append (by simp)]
  simp only [List.length_append, ProofLib.Core.V5.leBytes64_len, ProofLib.Core.V5.leBytes32_len]
  rw [show (p + 8#64) + BitVec.ofNat 64 8 = p + 16#64 by bv_omega, show (p + 8#64) + BitVec.ofNat 64 (8 + 8) = p + 24#64 by bv_omega, show (p + 8#64) + BitVec.ofNat 64 (8 + 8 + 4) = p + 28#64 by bv_omega]
  sep_frame
private theorem ppk_tail40_collapse (p w1 w2 : BitVec 64) (ppk : ProtoPendingPreKeyData) (padEnd : List (BitVec 8)) (hpadEnd : padEnd.length = 4) (hp48 : p.toNat + 48 ≤ 2 ^ 64) :
    (ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2 ∗ (match ppk.preKeyId with | none => ∃ₛ padId, ⌜padId.length = 4⌝ ∗ ptsToU32 (p + 24#64) .full 0#32 ∗ ptsTo (p + 28#64) .full padId | some pkid => ptsToU32 (p + 24#64) .full 1#32 ∗ ptsToU32 (p + 28#64) .full pkid) ∗ ptsToU64 (p + 32#64) .full ppk.timestamp ∗ ptsToU32 (p + 40#64) .full ppk.signedPreKeyId ∗ ptsTo (p + 44#64) .full padEnd) ⊢
      ∃ₛ tail : List (BitVec 8), ⌜tail.length = 40⌝ ∗ ptsTo (p + 8#64) .full tail := by
  have hp24 : (p + 24#64).toNat + 24 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hrel' : ((match ppk.preKeyId with | none => ∃ₛ padId, ⌜padId.length = 4⌝ ∗ ptsToU32 (p + 24#64) .full 0#32 ∗ ptsTo (p + 28#64) .full padId | some pkid => ptsToU32 (p + 24#64) .full 1#32 ∗ ptsToU32 (p + 28#64) .full pkid) ∗ ptsToU64 (p + 32#64) .full ppk.timestamp ∗ ptsToU32 (p + 40#64) .full ppk.signedPreKeyId ∗ ptsTo (p + 44#64) .full padEnd) ⊢ ∃ₛ bs : List (BitVec 8), ⌜bs.length = 24⌝ ∗ ptsTo (p + 24#64) .full bs := by
    refine Entails.trans ?_ (Entails.trans (reloc_ppk_tail .full ppk padEnd hpadEnd (p + 24#64) (p + 24#64) hp24) (sepExists_mono fun bs => sepConj_mono_right _ (by sep_cancel)))
    cases ppk.preKeyId <;> (dsimp only; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame)
  refine Entails.trans (Entails.trans (by sep_frame) (sepConj_mono_right (ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) hrel')) ?_
  rw [AtomSep.sepConj_comm, sepExists_sepConj_left]; refine sepExists_elim fun bs => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hbs => ?_
  let tail := leBytes64 w1 ++ leBytes64 w2 ++ bs
  have hlen : tail.length = 40 := by simp [tail, hbs]
  refine Entails.trans ?_ (sepExists_intro _ tail); rw [pure_eq_emp hlen, emp_sepConj]; dsimp only [tail, ptsToU64]
  rw [AtomSep.ptsTo_append (by simp [hbs]), AtomSep.ptsTo_append (by simp)]
  simp only [List.length_append, ProofLib.Core.V5.leBytes64_len]
  rw [show (p + 8#64) + BitVec.ofNat 64 8 = p + 16#64 by bv_omega, show (p + 8#64) + BitVec.ofNat 64 (8 + 8) = p + 24#64 by bv_omega]; sep_frame

/-! ## 1. `libsignal_protocol::ratchet::spqr_chain_params` (`spqrChainParamsAtom`) -/

@[expose] def spqrChainParamsSpec (selfConn : Bool) : AbiSpec :=
  { stackNeed := 0, pre := fun rb => ⌜(rb.x0.truncate 32 != 0#32) = selfConn⌝, post := fun _ rb' => ⌜rb'.x0 = (if selfConn then 0xffffffff#64 else 25000#64) ∧ rb'.x1 = 2000#64⌝ }
#derive_abi_frames spqrChainParamsSpec
theorem spqr_chain_params_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (selfConn : Bool) (hctx : ctx ⊢ ProtocolRatchetCoreCtx pl) : AbiCallOk onExit (pl.atomAddr spqrChainParamsAtom.id) ctx (spqrChainParamsSpec selfConn) := by
  have hcode : ctx ⊢ CodeAtomLoaded spqrChainParamsAtom pl := Entails.trans hctx (by unfold ProtocolRatchetCoreCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded spqrChainParamsAtom pl := Entails.trans (by sep_cancel : ctx ⊢ emp) (atomVeneersLoaded_of_noRelocs rfl)
  let ext := Arm64EnvCtx.empty (fun _ => pl.atomAddr spqrChainParamsAtom.id) protoSpqrChainParams_ccTable
  have hLinked := arm64ProgLinked_single (onExit := onExit) (ctx := ctx) (ext := ext) (stackOf := fun _ => 0) (sym := 0) (ccId := 0) (cc := protoSpqrChainParams_cc) (fn := protoSpqrChainParams_l2) (flavor := .sysv) (arm64ExtSound_empty _ _ _) rfl (fun envCtx _ _ _ _ => protoSpqrChainParams_lowerSound onExit pl ctx envCtx hcode hven)
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 0) (ccId := 0) (nArgs := 1) (nRets := 2) hLinked rfl (Nat.le_refl _)
    (fun xs => match xs with | [x0] => ⌜(x0.truncate 32 != 0#32) = selfConn⌝ | _ => ⌜False⌝)
    (fun _ rs => match rs with | [r0, r1] => ⌜r0 = (if selfConn then 0xffffffff#64 else 25000#64) ∧ r1 = 2000#64⌝ | _ => ⌜False⌝)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (fun xs hlen => ?_)
  rcases xs with _ | ⟨x0, _ | _⟩ <;> simp at hlen
  refine Entails.trans (by sep_frame : ctx ∗ ⌜(x0.truncate 32 != 0#32) = selfConn⌝ ⊢ ⌜(x0.truncate 32 != 0#32) = selfConn⌝ ∗ emp) (pure_sepConj_elim_left fun hsc => ?_)
  prog_inline; intro ab _; wp_erased_enter_l2; prog_steps_block
  dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]; subst hsc
  by_cases hz : x0.truncate 32 = 0#32 <;> simp [BitVec.truncate, hz] <;> exact Entails.rfl
theorem spqr_chain_params_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (selfConn : Bool) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolRatchetCoreCtx pl) : AbiCallOk onExit (pl.symAddr spqrChainParamsSym) ctx (spqrChainParamsSpec selfConn) := by
  unfold spqrChainParamsSym; rw [hpl.sym_49]; exact spqr_chain_params_atom_ok selfConn hctx

/-! ## 2. `SessionState::set_unacknowledged_kyber_pre_key_id` (`setUnackKyberPreKeyIdAtom`) -/

@[expose] def setUnackKyberPreKeyIdSpec (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (sd : ProtoSessionData) (p : ProtoPendingKyberData) (preKeyId : BitVec 32) : AbiSpec :=
  { stackNeed := 0
    pre := fun rb => ⌜rb.x0 = selfPtr ∧ rb.x1.truncate 32 = preKeyId ∧ sd.pendingKyberPreKey = some p⌝ ∗ SessionStructureOwn block selfPtr .full sd
    post := fun _ _ => SessionStructureOwn block selfPtr .full { sd with pendingKyberPreKey := some { p with preKeyId := preKeyId } } }
#derive_abi_frames setUnackKyberPreKeyIdSpec
private def setUnackFieldSpec (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (p : ProtoPendingKyberData) (preKeyId : BitVec 32) : AbiSpec :=
  { stackNeed := 0, pre := fun rb => ⌜rb.x0 = selfPtr ∧ rb.x1.truncate 32 = preKeyId ∧ selfPtr.toNat + 344 ≤ 2 ^ 64⌝ ∗ OptPendingKyberOwn block (selfPtr + 0x128#64) .full (some p), post := fun _ _ => OptPendingKyberOwn block (selfPtr + 0x128#64) .full (some { p with preKeyId := preKeyId }) }
private theorem set_unack_no_live_call_relocs : ∀ r ∈ setUnackKyberPreKeyIdAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) → ¬ ProofLib.Arm64.V4.isLiveAtomOffset protoSetUnackKyberId_hints r.offset := by
  unfold ProofLib.Arm64.V4.isLiveAtomOffset; decide
private theorem set_unack_field_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (p : ProtoPendingKyberData) (preKeyId : BitVec 32) (hctx : ctx ⊢ ProtocolSessionCtx pl) : AbiCallOk onExit (pl.atomAddr setUnackKyberPreKeyIdAtom.id) ctx (setUnackFieldSpec block selfPtr p preKeyId) := by
  have hcode : ctx ⊢ CodeAtomLoaded setUnackKyberPreKeyIdAtom pl := Entails.trans hctx (by unfold ProtocolSessionCtx; sep_cancel)
  have hven : ctx ⊢ AtomLiveVeneersLoaded setUnackKyberPreKeyIdAtom protoSetUnackKyberId_hints pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (atomLiveVeneersLoaded_of_relocs (fun r hr hk hlive => absurd hlive (set_unack_no_live_call_relocs r hr hk)))
  let ext := Arm64EnvCtx.empty (fun _ => pl.atomAddr setUnackKyberPreKeyIdAtom.id) protoSetUnackKyberId_ccTable
  have hLinked := arm64ProgLinked_single (onExit := onExit) (ctx := ctx) (ext := ext) (stackOf := fun _ => 0) (sym := 0) (ccId := 0) (cc := protoSetUnackKyberId_cc) (fn := protoSetUnackKyberId_l1) (flavor := .sysv) (arm64ExtSound_empty _ _ _) rfl (fun envCtx _ _ _ _ =>
    (arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit setUnackKyberPreKeyIdAtom pl ctx protoSetUnackKyberId_ccTable protoSetUnackKyberId_cc protoSetUnackKyberId_hints protoSetUnackKyberId_l1 envCtx 0 (fun _ => 0) rfl (fun _ h => h) rfl hcode hven protoSetUnackKyberId_atom_ok (fun _ hmem => by simp [protoSetUnackKyberId_hints] at hmem) (fun _ _ _ _ hmem => by simp [protoSetUnackKyberId_hints] at hmem)).forget)
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 0) (ccId := 0) (nArgs := 2) (nRets := 0) hLinked rfl (Nat.le_refl _)
    (fun xs => match xs with | [x0, x1] => ⌜x0 = selfPtr ∧ x1.truncate 32 = preKeyId ∧ selfPtr.toNat + 344 ≤ 2 ^ 64⌝ ∗ OptPendingKyberOwn block (selfPtr + 0x128#64) .full (some p) | _ => ⌜False⌝)
    (fun _ _ => OptPendingKyberOwn block (selfPtr + 0x128#64) .full (some { p with preKeyId := preKeyId }))
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (fun xs hlen => ?_)
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hlen
  refine drop_ctx_pure fun ⟨hx0, hx1, _⟩ => ?_; subst hx0 hx1
  dsimp only [OptPendingKyberOwn, RustVecU8Own]
  refine sepExists_elim fun pad => pure_sepConj_elim_left fun ⟨hp32, hpad⟩ => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun cap => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun bufPtr => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hp24, hle, hc63, hne, hbb⟩ => ?_
  have h140 : (x0 + 0x128#64) + 24#64 = x0 + 0x140#64 := by bv_omega
  rw [h140]; prog_inline; intro ab _; prog_enter; prog_steps_block
  rw [ofNat64_add_one_ne_zero hc63]; simp only [Bool.false_eq_true, ↓reduceIte]; prog_enter; prog_steps_block
  dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, Val.encodeLE, OptPendingKyberOwn, RustVecU8Own, ptsToU32]; rw [← h140]
  refine Entails.trans ?_ (sepExists_intro _ pad); rw [pure_eq_emp ⟨hp32, hpad⟩, emp_sepConj]
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro (fun c => ∃ₛ b, _) cap))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ bufPtr)); rw [pure_eq_emp ⟨hp24, hle, hc63, hne, hbb⟩, emp_sepConj]; sep_frame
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
#derive_abi_frames setKyberCiphertextSpec
private def setKyberFieldSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (oldOpt : Option ProtoPendingKyberData) (ct : List (BitVec 8)) (pa sa fn : Nat) : AbiSpec :=
  { stackNeed := 48 + fn
    pre := fun rb => ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 344 ≤ 2 ^ 64⌝ ∗ OptPendingKyberOwn block (selfPtr + 0x128#64) .full oldOpt ∗ BoxSliceRetOwn block rb.x1 rb.x2 ct ∗ heap pa sa
    post := fun _ _ => OptPendingKyberOwn block (selfPtr + 0x128#64) .full (some { ciphertext := ct, preKeyId := 0xffffffff#32 }) ∗ heap pa sa }
private theorem set_kyber_field_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (oldOpt : Option ProtoPendingKyberData) (ct : List (BitVec 8)) (pa sa : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr setKyberCiphertextAtom.id) ctx (setKyberFieldSpec m.Heap m.Block selfPtr oldOpt ct pa sa m.freeStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded setKyberCiphertextAtom pl := Entails.trans hctx (by unfold ProtocolSessionCoreCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded setKyberCiphertextAtom pl := Entails.trans (by sep_cancel : ctx ⊢ emp) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers _))
  let symAddr : ProofLib.V4.SymId → BitVec 64 | 0 => pl.symAddr rustDeallocSym | _ => pl.atomAddr setKyberCiphertextAtom.id
  let stackOf : ProofLib.V4.SymId → Nat | 0 => m.freeStackNeed | _ => 48 + m.freeStackNeed
  let ext0 := Arm64EnvCtx.empty symAddr protoSetKyberCt_ccTable
  let ext := ext0.withCall 0 1 (mkV4GprSpec 1 3 0 (deallocAnyPre m pa sa) (fun _ _ => m.Heap pa sa))
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (arm64ExtSound_empty symAddr protoSetKyberCt_ccTable stackOf) rfl (Nat.le_refl _) (deallocAnyPre_entails_abi m pa sa) (fun _ _ => Entails.rfl) (dealloc_any_abi_ok m pa sa hpl hrt hm)
  have hLinked := arm64ProgLinked_single (onExit := onExit) (ctx := ctx) (ext := ext) (stackOf := stackOf) (sym := 1) (ccId := 0) (cc := protoSetKyberCt_cc) (fn := protoSetKyberCt_l2) (flavor := .sysv) hExt rfl (fun envCtx _ _ _ hCalls =>
    (protoSetKyberCt_lowerSoundWith onExit pl ctx envCtx m.freeStackNeed (fun _ => m.freeStackNeed) hcode hven (fun _ _ => Nat.le_refl _) (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [protoSetKyberCt_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
      have hfn := hCalls 0 1 calleeCc sig spec hcc hsig hcall
      exact ⟨rfl, by convert hfn using 2; simp [AtomSep.ObjLink.LinkPlacement.resolveTarget]; rfl⟩)).forget)
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 1) (ccId := 0) (nArgs := 3) (nRets := 0) hLinked rfl (Nat.le_refl _)
    (fun xs => match xs with | [x0, x1, x2] => ⌜x0 = selfPtr ∧ selfPtr.toNat + 344 ≤ 2 ^ 64⌝ ∗ OptPendingKyberOwn m.Block (selfPtr + 0x128#64) .full oldOpt ∗ BoxSliceRetOwn m.Block x1 x2 ct ∗ m.Heap pa sa | _ => ⌜False⌝)
    (fun _ _ => OptPendingKyberOwn m.Block (selfPtr + 0x128#64) .full (some { ciphertext := ct, preKeyId := 0xffffffff#32 }) ∗ m.Heap pa sa)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (fun xs hlen => ?_)
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hlen
  refine drop_ctx_pure fun ⟨hx0, hbnd344⟩ => ?_; subst hx0; dsimp only [BoxSliceRetOwn]
  refine Entails.trans (by sep_frame : _ ⊢ ⌜ct.length < 2 ^ 63 ∧ x1 ≠ 0#64 ∧ x1.toNat + ct.length ≤ 2 ^ 64 ∧ x2 = BitVec.ofNat 64 ct.length⌝ ∗ (OptPendingKyberOwn m.Block (x0 + 0x128#64) .full oldOpt ∗ (if ct.length = 0 then emp else ptsTo x1 .full ct ∗ m.Block x1 ct.length) ∗ m.Heap pa sa)) (pure_sepConj_elim_left fun ⟨hct63, hctNe, hctBnd, hx2⟩ => ?_)
  have hp32 : (x0 + 0x128#64).toNat + 32 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (0x128#64 : BitVec 64).toNat = 296 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hp24 : (x0 + 0x128#64).toNat + 24 ≤ 2 ^ 64 := by omega
  have h130 : (x0 + 0x128#64) + 8#64 = x0 + 0x130#64 := by bv_omega
  have h138 : (x0 + 0x128#64) + 16#64 = x0 + 0x138#64 := by bv_omega
  have h140 : (x0 + 0x128#64) + 24#64 = x0 + 0x140#64 := by bv_omega
  let P := MidProg.add MidProg.empty 1 { fn := protoSetKyberCt_l2, cc := 0 }
  let post : List Val → SepProp := fun rets => ProofLib.Arm64.V4.Bridges.matchGprList 0 rets fun _ => OptPendingKyberOwn m.Block (x0 + 0x128#64) .full (some { ciphertext := ct, preKeyId := 0xffffffff#32 }) ∗ m.Heap pa sa
  have hblk2 : ∀ (ab : ProofLib.V4.AllocaId → BitVec 64) (w0 w1 w2 : BitVec 64) (w3 : BitVec 32) (pad : List (BitVec 8)), pad.length = 4 →
      (ptsToU64 (x0 + 0x128#64) .full w0 ∗ ptsToU64 (x0 + 0x130#64) .full w1 ∗ ptsToU64 (x0 + 0x138#64) .full w2 ∗ ptsToU32 (x0 + 0x140#64) .full w3 ∗ ptsTo ((x0 + 0x128#64) + 28#64) .full pad ∗ (if ct.length = 0 then emp else ptsTo x1 .full ct ∗ m.Block x1 ct.length) ∗ m.Heap pa sa) ⊢
      ProofLib.V4.wpBlockTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o)) .erased ext { tlsBase := 0#64 } protoSetKyberCt_l2 ab post post (fun o _ => onExit o) 2 [.int .w64 x0, .int .w64 x2, .int .w64 x1] := by
    intro ab w0 w1 w2 w3 pad hpad; wp_erased_enter_l2; prog_steps_block
    dsimp only [post, ProofLib.Arm64.V4.Bridges.matchGprList, Val.encodeLE, Val.asInt, Val.as64, OptPendingKyberOwn, RustVecU8Own, ptsToU64, ptsToU32]; rw [← h130, ← h138, ← h140, hx2]
    refine Entails.trans (by sep_frame : _ ⊢ ((ptsTo (x0 + 0x128#64) .full (leBytes64 (BitVec.ofNat 64 ct.length)) ∗ ptsTo ((x0 + 0x128#64) + 8#64) .full (leBytes64 x1) ∗ ptsTo ((x0 + 0x128#64) + 16#64) .full (leBytes64 (BitVec.ofNat 64 ct.length)) ∗ (if ct.length = 0 then emp else ptsTo x1 .full ct ∗ m.Block x1 ct.length)) ∗ ptsTo ((x0 + 0x128#64) + 24#64) .full (leBytes32 0xffffffff#32) ∗ ptsTo ((x0 + 0x128#64) + 28#64) .full pad) ∗ m.Heap pa sa) (sepConj_mono_left _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ pad); rw [pure_eq_emp ⟨hp32, hpad⟩, emp_sepConj]
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro (fun c => ∃ₛ b, _) ct.length))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ x1)); rw [pure_eq_emp ⟨hp24, Nat.le_refl _, hct63, hctNe, hctBnd⟩, emp_sepConj]
    by_cases hct0 : ct.length = 0 <;> simp only [hct0, ↓reduceIte, Nat.sub_self, ptsToUninit_zero, emp_sepConj, sepConj_emp] <;> sep_frame
  cases oldOpt with
  | none =>
    conv_lhs => dsimp only [OptPendingKyberOwn]
    rw [sepExists_sepConj_left]; refine sepExists_elim fun tail => ?_; rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, htail⟩ => ?_
    prog_inline; intro ab _; wp_erased_enter_l2; prog_steps_block
    simp only [vecNoneNicheWord, show BitVec.slt 0xffffffffffffffff#64 1#64 = true by decide, ↓reduceIte]
    refine Entails.trans (by sep_rw [ptsTo_24_split_kyber (x0 + 0x128#64) tail htail]; rw [h130, h138, h140]; sep_frame) (hblk2 ab _ _ _ _ (tail.drop 20) (by simp [htail]))
  | some oldP =>
    conv_lhs => dsimp only [OptPendingKyberOwn, RustVecU8Own]
    rw [sepExists_sepConj_left]; refine sepExists_elim fun pad => ?_; rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hpad⟩ => ?_
    rw [sepExists_sepConj_left, sepExists_sepConj_left]; refine sepExists_elim fun cap => ?_
    rw [sepExists_sepConj_left, sepExists_sepConj_left]; refine sepExists_elim fun bufPtr => ?_
    rw [sepConj_assoc, sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hle, hc63, hne, _⟩ => ?_
    rw [h130, h138, h140]; prog_inline; intro ab _; wp_erased_enter_l2; prog_steps_block
    by_cases hc0 : cap = 0
    · subst hc0; simp only [↓reduceIte, show BitVec.slt (BitVec.ofNat 64 0) 1#64 = true by decide]
      refine Entails.trans ?_ (hblk2 ab 0#64 bufPtr (BitVec.ofNat 64 oldP.ciphertext.length) oldP.preKeyId pad hpad); sep_frame
    · simp only [hc0, ↓reduceIte, slt_one_eq_false hc63 hc0, Bool.false_eq_true]; wp_erased_enter_l2; prog_steps_block
      let Fs := ptsToU64 (x0 + 0x128#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (x0 + 0x130#64) .full bufPtr ∗ ptsToU64 (x0 + 0x138#64) .full (BitVec.ofNat 64 oldP.ciphertext.length) ∗ ptsToU32 (x0 + 0x140#64) .full oldP.preKeyId ∗ ptsTo ((x0 + 0x128#64) + 28#64) .full pad ∗ (if ct.length = 0 then emp else ptsTo x1 .full ct ∗ m.Block x1 ct.length)
      refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := P) (ext := ext) (sym := 0) (cc := 1) (nArgs := 3) (xs := [bufPtr, BitVec.ofNat 64 cap, 1#64]) (F := Fs) rfl (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self ext0 _ _ _) rfl rfl ?_ ?_
      · exact Entails.trans (by dsimp only [Fs]; sep_frame) (dealloc_vec_bupd_ent m pa sa bufPtr cap oldP.ciphertext hle hc63 hne Fs)
      · dsimp only [Fs]; prog_steps 1; refine Entails.trans ?_ (hblk2 ab (BitVec.ofNat 64 cap) bufPtr (BitVec.ofNat 64 oldP.ciphertext.length) oldP.preKeyId pad hpad); sep_frame
theorem set_kyber_ciphertext_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (sd : ProtoSessionData) (ct : List (BitVec 8)) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr setKyberCiphertextAtom.id) ctx (setKyberCiphertextSpec m.Heap m.Block selfPtr sd ct physAvail slotsAvail m.freeStackNeed) := by
  let R := SessionCoreFrame m.Block selfPtr sd ∗ RustVecU8Own m.Block (selfPtr + 0x78#64) .full sd.pqRatchetState ∗ OptProtoChainOwn m.Block (selfPtr + 0x90#64) .full sd.senderChain ∗ OptPendingPreKeyOwn m.Block (selfPtr + 0xf8#64) .full sd.pendingPreKey
  refine AbiCallOk.conseq (spec := (setKyberFieldSpec m.Heap m.Block selfPtr sd.pendingKyberPreKey ct physAvail slotsAvail m.freeStackNeed).frame R) (Nat.le_refl _) (fun rb => ?_) (fun _ _ => ?_) ((set_kyber_field_ok m selfPtr sd.pendingKyberPreKey ct physAvail slotsAvail hpl hctx hrt hm).frame R)
  · dsimp only [setKyberCiphertextSpec, setKyberFieldSpec, AbiSpec.frame, SessionStructureOwn, R, SessionCoreFrame]
    simp only [sepConj_assoc]; refine pure_sepConj_elim_left fun hx0 => pure_sepConj_elim_left fun hbnd => ?_
    rw [pure_eq_emp ⟨hx0, hbnd⟩, pure_eq_emp hbnd, emp_sepConj]; sep_frame
  · dsimp only [setKyberCiphertextSpec, setKyberFieldSpec, AbiSpec.frame, SessionStructureOwn, R, SessionCoreFrame]; sep_frame
theorem set_kyber_ciphertext_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (sd : ProtoSessionData) (ct : List (BitVec 8)) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr setKyberCiphertextSym) ctx (setKyberCiphertextSpec m.Heap m.Block selfPtr sd ct physAvail slotsAvail m.freeStackNeed) := by
  unfold setKyberCiphertextSym; rw [hpl.sym_11]; exact set_kyber_ciphertext_atom_ok m selfPtr sd ct physAvail slotsAvail hpl hctx hrt hm

/-! ## 4. `SessionState::clear_unacknowledged_pre_key_message` (`clearUnackPreKeyMsgAtom`) -/

@[expose] def clearUnackPreKeyMsgSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (sd : ProtoSessionData) (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec :=
  { stackNeed := 32 + freeStackNeed
    pre := fun rb => ⌜rb.x0 = selfPtr⌝ ∗ SessionStructureOwn block selfPtr .full sd ∗ heap physAvail slotsAvail
    post := fun _ _ => SessionStructureOwn block selfPtr .full { sd with pendingPreKey := none, pendingKyberPreKey := none } ∗ heap physAvail slotsAvail }
#derive_abi_frames clearUnackPreKeyMsgSpec
private def clearUnackFieldSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (oldPpk : Option ProtoPendingPreKeyData) (oldPkp : Option ProtoPendingKyberData) (pa sa fn : Nat) : AbiSpec :=
  { stackNeed := 32 + fn
    pre := fun rb => ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 344 ≤ 2 ^ 64⌝ ∗ OptPendingPreKeyOwn block (selfPtr + 0xf8#64) .full oldPpk ∗ OptPendingKyberOwn block (selfPtr + 0x128#64) .full oldPkp ∗ heap pa sa
    post := fun _ _ => OptPendingPreKeyOwn block (selfPtr + 0xf8#64) .full none ∗ OptPendingKyberOwn block (selfPtr + 0x128#64) .full none ∗ heap pa sa }
private theorem clear_unack_field_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (oldPpk : Option ProtoPendingPreKeyData) (oldPkp : Option ProtoPendingKyberData) (pa sa : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr clearUnackPreKeyMsgAtom.id) ctx (clearUnackFieldSpec m.Heap m.Block selfPtr oldPpk oldPkp pa sa m.freeStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded clearUnackPreKeyMsgAtom pl := Entails.trans hctx (by unfold ProtocolSessionCoreCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded clearUnackPreKeyMsgAtom pl := Entails.trans (by sep_cancel : ctx ⊢ emp) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers _))
  let symAddr : ProofLib.V4.SymId → BitVec 64 | 0 => pl.symAddr rustDeallocSym | _ => pl.atomAddr clearUnackPreKeyMsgAtom.id
  let stackOf : ProofLib.V4.SymId → Nat | 0 => m.freeStackNeed | _ => 32 + m.freeStackNeed
  let ext0 := Arm64EnvCtx.empty symAddr protoClearUnackPkm_ccTable
  let ext := ext0.withCall 0 1 (mkV4GprSpec 1 3 0 (deallocAnyPre m pa sa) (fun _ _ => m.Heap pa sa))
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (arm64ExtSound_empty symAddr protoClearUnackPkm_ccTable stackOf) rfl (Nat.le_refl _) (deallocAnyPre_entails_abi m pa sa) (fun _ _ => Entails.rfl) (dealloc_any_abi_ok m pa sa hpl hrt hm)
  have hLinked := arm64ProgLinked_single (onExit := onExit) (ctx := ctx) (ext := ext) (stackOf := stackOf) (sym := 1) (ccId := 0) (cc := protoClearUnackPkm_cc) (fn := protoClearUnackPkm_l2) (flavor := .sysv) hExt rfl (fun envCtx _ _ _ hCalls =>
    (protoClearUnackPkm_lowerSoundWith onExit pl ctx envCtx m.freeStackNeed (fun _ => m.freeStackNeed) hcode hven (fun _ _ => Nat.le_refl _) (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [protoClearUnackPkm_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
      have hfn := hCalls 0 1 calleeCc sig spec hcc hsig hcall
      exact ⟨rfl, by convert hfn using 2; simp [AtomSep.ObjLink.LinkPlacement.resolveTarget]; rfl⟩)).forget)
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 1) (ccId := 0) (nArgs := 1) (nRets := 0) hLinked rfl (Nat.le_refl _)
    (fun xs => match xs with | [x0] => ⌜x0 = selfPtr ∧ selfPtr.toNat + 344 ≤ 2 ^ 64⌝ ∗ OptPendingPreKeyOwn m.Block (selfPtr + 0xf8#64) .full oldPpk ∗ OptPendingKyberOwn m.Block (selfPtr + 0x128#64) .full oldPkp ∗ m.Heap pa sa | _ => ⌜False⌝)
    (fun _ _ => OptPendingPreKeyOwn m.Block (selfPtr + 0xf8#64) .full none ∗ OptPendingKyberOwn m.Block (selfPtr + 0x128#64) .full none ∗ m.Heap pa sa)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (fun xs hlen => ?_)
  rcases xs with _ | ⟨x0, _ | _⟩ <;> simp at hlen
  refine drop_ctx_pure fun ⟨hx0, hbnd344⟩ => ?_; subst hx0
  have hp48 : (x0 + 0xf8#64).toNat + 48 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (0xf8#64 : BitVec 64).toNat = 248 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hq32 : (x0 + 0x128#64).toNat + 32 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (0x128#64 : BitVec 64).toNat = 296 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have h100 : (x0 + 0xf8#64) + 8#64 = x0 + 0x100#64 := by bv_omega
  have h130 : (x0 + 0x128#64) + 8#64 = x0 + 0x130#64 := by bv_omega
  let P := MidProg.add MidProg.empty 1 { fn := protoClearUnackPkm_l2, cc := 0 }
  let post : List Val → SepProp := fun rets => ProofLib.Arm64.V4.Bridges.matchGprList 0 rets fun _ => OptPendingPreKeyOwn m.Block (x0 + 0xf8#64) .full none ∗ OptPendingKyberOwn m.Block (x0 + 0x128#64) .full none ∗ m.Heap pa sa
  have hblk4 : ∀ (ab : ProofLib.V4.AllocaId → BitVec 64) (w0 : BitVec 64) (tail24 : List (BitVec 8)), tail24.length = 24 →
      (OptPendingPreKeyOwn m.Block (x0 + 0xf8#64) .full none ∗ ptsToU64 (x0 + 0x128#64) .full w0 ∗ ptsTo ((x0 + 0x128#64) + 8#64) .full tail24 ∗ m.Heap pa sa) ⊢
      ProofLib.V4.wpBlockTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o)) .erased ext { tlsBase := 0#64 } protoClearUnackPkm_l2 ab post post (fun o _ => onExit o) 4 [.int .w64 x0, .int .w64 vecNoneNicheWord] := by
    intro ab w0 tail24 ht24; wp_erased_enter_l2; prog_steps_block
    dsimp only [post, ProofLib.Arm64.V4.Bridges.matchGprList, Val.encodeLE, Val.as64, OptPendingKyberOwn, ptsToU64, vecNoneNicheWord]
    refine Entails.trans (by sep_frame : _ ⊢ OptPendingPreKeyOwn m.Block (x0 + 0xf8#64) .full none ∗ (ptsTo (x0 + 0x128#64) .full (leBytes64 0xffffffffffffffff#64) ∗ ptsTo ((x0 + 0x128#64) + 8#64) .full tail24) ∗ m.Heap pa sa) (sepConj_mono_right _ (sepConj_mono_left _ ?_))
    refine Entails.trans ?_ (sepExists_intro _ tail24); rw [pure_eq_emp ⟨hq32, ht24⟩, emp_sepConj]; exact Entails.rfl
  have hblk2 : ∀ (ab : ProofLib.V4.AllocaId → BitVec 64) (w0 : BitVec 64) (tail40 : List (BitVec 8)), tail40.length = 40 →
      (ptsToU64 (x0 + 0xf8#64) .full w0 ∗ ptsTo ((x0 + 0xf8#64) + 8#64) .full tail40 ∗ OptPendingKyberOwn m.Block (x0 + 0x128#64) .full oldPkp ∗ m.Heap pa sa) ⊢
      ProofLib.V4.wpBlockTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o)) .erased ext { tlsBase := 0#64 } protoClearUnackPkm_l2 ab post post (fun o _ => onExit o) 2 [.int .w64 x0] := by
    intro ab w0 tail40 ht40
    have hpackPpk : (ptsTo (x0 + 0xf8#64) .full (Val.encodeLE .w64 (.int .w64 0xffffffffffffffff#64)) ∗ ptsTo ((x0 + 0xf8#64) + 8#64) .full tail40) ⊢ OptPendingPreKeyOwn m.Block (x0 + 0xf8#64) .full none := by
      dsimp only [OptPendingPreKeyOwn, Val.encodeLE, Val.as64, ptsToU64, vecNoneNicheWord]
      refine Entails.trans ?_ (sepExists_intro _ tail40); rw [pure_eq_emp ⟨hp48, ht40⟩, emp_sepConj]; exact Entails.rfl
    cases oldPkp with
    | none =>
      conv_lhs => dsimp only [OptPendingKyberOwn]
      refine Entails.trans (by sep_frame : _ ⊢ (∃ₛ tail, ⌜(x0 + 0x128#64).toNat + 32 ≤ 2 ^ 64 ∧ tail.length = 24⌝ ∗ ptsToU64 (x0 + 0x128#64) .full vecNoneNicheWord ∗ ptsTo ((x0 + 0x128#64) + 8#64) .full tail) ∗ (ptsToU64 (x0 + 0xf8#64) .full w0 ∗ ptsTo ((x0 + 0xf8#64) + 8#64) .full tail40 ∗ m.Heap pa sa)) ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun tail24 => ?_; rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, ht24⟩ => ?_
      wp_erased_enter_l2; prog_steps_block
      simp only [vecNoneNicheWord, show BitVec.slt 0xffffffffffffffff#64 1#64 = true by decide, ↓reduceIte]
      exact Entails.trans (by sep_rw [hpackPpk]; sep_frame) (hblk4 ab _ tail24 ht24)
    | some pkp =>
      conv_lhs => dsimp only [OptPendingKyberOwn, RustVecU8Own]
      refine Entails.trans (by sep_frame : _ ⊢ (∃ₛ pad, ⌜(x0 + 0x128#64).toNat + 32 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗ (∃ₛ cap, ∃ₛ bufPtr, ⌜(x0 + 0x128#64).toNat + 24 ≤ 2 ^ 64 ∧ pkp.ciphertext.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗ ptsToU64 (x0 + 0x128#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 ((x0 + 0x128#64) + 8#64) .full bufPtr ∗ ptsToU64 ((x0 + 0x128#64) + 16#64) .full (BitVec.ofNat 64 pkp.ciphertext.length) ∗ (if cap = 0 then emp else ptsTo bufPtr .full pkp.ciphertext ∗ (if Dfrac.full = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 pkp.ciphertext.length) (cap - pkp.ciphertext.length) ∗ m.Block bufPtr cap else emp))) ∗ ptsToU32 ((x0 + 0x128#64) + 24#64) .full pkp.preKeyId ∗ ptsTo ((x0 + 0x128#64) + 28#64) .full pad) ∗ (ptsToU64 (x0 + 0xf8#64) .full w0 ∗ ptsTo ((x0 + 0xf8#64) + 8#64) .full tail40 ∗ m.Heap pa sa)) ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun pad => ?_; rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hpad⟩ => ?_
      rw [sepExists_sepConj_left, sepExists_sepConj_left]; refine sepExists_elim fun cap => ?_
      rw [sepExists_sepConj_left, sepExists_sepConj_left]; refine sepExists_elim fun bufPtr => ?_
      rw [sepConj_assoc, sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hle, hc63, hne, _⟩ => ?_
      wp_erased_enter_l2; prog_steps_block
      by_cases hc0 : cap = 0
      · subst hc0; simp only [↓reduceIte, show BitVec.slt (BitVec.ofNat 64 0) 1#64 = true by decide]
        refine Entails.trans (by sep_rw [hpackPpk, pkp_tail24_collapse (x0 + 0x128#64) bufPtr (BitVec.ofNat 64 pkp.ciphertext.length) pkp.preKeyId pad hpad]; sep_frame : _ ⊢ (∃ₛ tail24, ⌜tail24.length = 24⌝ ∗ ptsTo ((x0 + 0x128#64) + 8#64) .full tail24) ∗ (OptPendingPreKeyOwn m.Block (x0 + 0xf8#64) .full none ∗ ptsToU64 (x0 + 0x128#64) .full 0#64 ∗ m.Heap pa sa)) ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun tail24 => ?_; rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ht24 => ?_
        refine Entails.trans ?_ (hblk4 ab 0#64 tail24 ht24); sep_frame
      · simp only [hc0, ↓reduceIte, slt_one_eq_false hc63 hc0, Bool.false_eq_true]; rw [h130]; wp_erased_enter_l2; prog_steps_block
        let Fk := ptsTo (x0 + 0xf8#64) .full (Val.encodeLE .w64 (.int .w64 0xffffffffffffffff#64)) ∗ ptsTo ((x0 + 0xf8#64) + 8#64) .full tail40 ∗ ptsToU64 (x0 + 0x128#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (x0 + 0x130#64) .full bufPtr ∗ ptsToU64 ((x0 + 0x128#64) + 16#64) .full (BitVec.ofNat 64 pkp.ciphertext.length) ∗ ptsToU32 ((x0 + 0x128#64) + 24#64) .full pkp.preKeyId ∗ ptsTo ((x0 + 0x128#64) + 28#64) .full pad
        refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := P) (ext := ext) (sym := 0) (cc := 1) (nArgs := 3) (xs := [bufPtr, BitVec.ofNat 64 cap, 1#64]) (F := Fk) rfl (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self ext0 _ _ _) rfl rfl ?_ ?_
        · exact Entails.trans (by dsimp only [Fk]; sep_frame) (dealloc_vec_bupd_ent m pa sa bufPtr cap pkp.ciphertext hle hc63 hne Fk)
        · dsimp only [Fk]; prog_steps 1; rw [← h130]
          refine Entails.trans (by sep_rw [hpackPpk, pkp_tail24_collapse (x0 + 0x128#64) bufPtr (BitVec.ofNat 64 pkp.ciphertext.length) pkp.preKeyId pad hpad]; sep_frame : _ ⊢ (∃ₛ tail24, ⌜tail24.length = 24⌝ ∗ ptsTo ((x0 + 0x128#64) + 8#64) .full tail24) ∗ (OptPendingPreKeyOwn m.Block (x0 + 0xf8#64) .full none ∗ ptsToU64 (x0 + 0x128#64) .full (BitVec.ofNat 64 cap) ∗ m.Heap pa sa)) ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun tail24 => ?_; rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ht24 => ?_
          refine Entails.trans ?_ (hblk4 ab (BitVec.ofNat 64 cap) tail24 ht24); sep_frame
  cases oldPpk with
  | none =>
    conv_lhs => dsimp only [OptPendingPreKeyOwn]
    rw [sepExists_sepConj_left]; refine sepExists_elim fun tail40 => ?_; rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, ht40⟩ => ?_
    prog_inline; intro ab _; wp_erased_enter_l2; prog_steps_block
    simp only [vecNoneNicheWord, show BitVec.slt 0xffffffffffffffff#64 1#64 = true by decide, ↓reduceIte]
    refine Entails.trans ?_ (hblk2 ab vecNoneNicheWord tail40 ht40); sep_frame
  | some ppk =>
    conv_lhs => dsimp only [OptPendingPreKeyOwn, RustVecU8Own]
    rw [sepExists_sepConj_left]; refine sepExists_elim fun padEnd => ?_; rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hpadEnd⟩ => ?_
    rw [sepExists_sepConj_left, sepExists_sepConj_left]; refine sepExists_elim fun cap => ?_
    rw [sepExists_sepConj_left, sepExists_sepConj_left]; refine sepExists_elim fun bufPtr => ?_
    rw [sepConj_assoc, sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hle, hc63, hne, _⟩ => ?_
    prog_inline; intro ab _; wp_erased_enter_l2; prog_steps_block
    by_cases hc0 : cap = 0
    · subst hc0; simp only [↓reduceIte, show BitVec.slt (BitVec.ofNat 64 0) 1#64 = true by decide]
      refine Entails.trans (Entails.trans ?_ (sepConj_mono_left (ptsToU64 (x0 + 0xf8#64) .full 0#64 ∗ OptPendingKyberOwn m.Block (x0 + 0x128#64) .full oldPkp ∗ m.Heap pa sa) (ppk_tail40_collapse (x0 + 0xf8#64) bufPtr (BitVec.ofNat 64 ppk.baseKey.length) ppk padEnd hpadEnd hp48))) ?_
      · sep_frame; exact Entails.rfl
      rw [sepExists_sepConj_left]; refine sepExists_elim fun tail40 => ?_; rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ht40 => ?_
      refine Entails.trans ?_ (hblk2 ab 0#64 tail40 ht40); sep_frame
    · simp only [hc0, ↓reduceIte, slt_one_eq_false hc63 hc0, Bool.false_eq_true]; rw [h100]; wp_erased_enter_l2; prog_steps_block
      let Fp := ptsToU64 (x0 + 0xf8#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (x0 + 0x100#64) .full bufPtr ∗ ptsToU64 ((x0 + 0xf8#64) + 16#64) .full (BitVec.ofNat 64 ppk.baseKey.length) ∗ (match ppk.preKeyId with | none => ∃ₛ padId, ⌜padId.length = 4⌝ ∗ ptsToU32 ((x0 + 0xf8#64) + 24#64) .full 0#32 ∗ ptsTo ((x0 + 0xf8#64) + 28#64) .full padId | some id => ptsToU32 ((x0 + 0xf8#64) + 24#64) .full 1#32 ∗ ptsToU32 ((x0 + 0xf8#64) + 28#64) .full id) ∗ ptsToU64 ((x0 + 0xf8#64) + 32#64) .full ppk.timestamp ∗ ptsToU32 ((x0 + 0xf8#64) + 40#64) .full ppk.signedPreKeyId ∗ ptsTo ((x0 + 0xf8#64) + 44#64) .full padEnd ∗ OptPendingKyberOwn m.Block (x0 + 0x128#64) .full oldPkp
      refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := P) (ext := ext) (sym := 0) (cc := 1) (nArgs := 3) (xs := [bufPtr, BitVec.ofNat 64 cap, 1#64]) (F := Fp) rfl (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self ext0 _ _ _) rfl rfl ?_ ?_
      · exact Entails.trans (by dsimp only [Fp]; sep_frame; exact Entails.rfl) (dealloc_vec_bupd_ent m pa sa bufPtr cap ppk.baseKey hle hc63 hne Fp)
      · dsimp only [Fp]; prog_steps 1; rw [← h100]
        refine Entails.trans (Entails.trans ?_ (sepConj_mono_left (ptsToU64 (x0 + 0xf8#64) .full (BitVec.ofNat 64 cap) ∗ OptPendingKyberOwn m.Block (x0 + 0x128#64) .full oldPkp ∗ m.Heap pa sa) (ppk_tail40_collapse (x0 + 0xf8#64) bufPtr (BitVec.ofNat 64 ppk.baseKey.length) ppk padEnd hpadEnd hp48))) ?_
        · sep_frame
        rw [sepExists_sepConj_left]; refine sepExists_elim fun tail40 => ?_; rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ht40 => ?_
        refine Entails.trans ?_ (hblk2 ab (BitVec.ofNat 64 cap) tail40 ht40); sep_frame
theorem clear_unack_pre_key_msg_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (sd : ProtoSessionData) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr clearUnackPreKeyMsgAtom.id) ctx (clearUnackPreKeyMsgSpec m.Heap m.Block selfPtr sd physAvail slotsAvail m.freeStackNeed) := by
  let R := SessionCoreFrame m.Block selfPtr sd ∗ RustVecU8Own m.Block (selfPtr + 0x78#64) .full sd.pqRatchetState ∗ OptProtoChainOwn m.Block (selfPtr + 0x90#64) .full sd.senderChain
  refine AbiCallOk.conseq (spec := (clearUnackFieldSpec m.Heap m.Block selfPtr sd.pendingPreKey sd.pendingKyberPreKey physAvail slotsAvail m.freeStackNeed).frame R) (Nat.le_refl _) (fun rb => ?_) (fun _ _ => ?_) ((clear_unack_field_ok m selfPtr sd.pendingPreKey sd.pendingKyberPreKey physAvail slotsAvail hpl hctx hrt hm).frame R)
  · dsimp only [clearUnackPreKeyMsgSpec, clearUnackFieldSpec, AbiSpec.frame, SessionStructureOwn, R, SessionCoreFrame]
    simp only [sepConj_assoc]; refine pure_sepConj_elim_left fun hx0 => pure_sepConj_elim_left fun hbnd => ?_
    rw [pure_eq_emp ⟨hx0, hbnd⟩, pure_eq_emp hbnd, emp_sepConj]; sep_frame
  · dsimp only [clearUnackPreKeyMsgSpec, clearUnackFieldSpec, AbiSpec.frame, SessionStructureOwn, R, SessionCoreFrame]; sep_frame
theorem clear_unack_pre_key_msg_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (sd : ProtoSessionData) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr clearUnackPreKeyMsgSym) ctx (clearUnackPreKeyMsgSpec m.Heap m.Block selfPtr sd physAvail slotsAvail m.freeStackNeed) := by
  unfold clearUnackPreKeyMsgSym; rw [hpl.sym_14]; exact clear_unack_pre_key_msg_atom_ok m selfPtr sd physAvail slotsAvail hpl hctx hrt hm

/-! ## 5. `SessionRecord::set_session_state` (`setSessionStateAtom`) -/

private def setSessionStateBytesSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (recPtr srcStatePtr : BitVec 64) (curr : Option ProtoSessionData) (raw : List (BitVec 8)) (pa sa fn : Nat) : AbiSpec :=
  { stackNeed := 160 + fn
    pre := fun rb => ⌜rb.x0 = recPtr ∧ rb.x1 = srcStatePtr ∧ recPtr.toNat + 368 ≤ 2 ^ 64 ∧ srcStatePtr.toNat + 344 ≤ 2 ^ 64⌝ ∗ OptSessionStructureOwn block (recPtr + 0x18#64) .full curr ∗ ptsTo srcStatePtr .full raw ∗ heap pa sa
    post := fun _ _ => ptsTo (recPtr + 0x18#64) .full raw ∗ ptsTo srcStatePtr .full raw ∗ heap pa sa }
private theorem set_session_state_bytes_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (recPtr srcStatePtr : BitVec 64) (curr : Option ProtoSessionData) (raw : List (BitVec 8)) (hraw : raw.length = 344) (pa sa : Nat) (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hset : ctx ⊢ ProtocolSetSessionStateCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr setSessionStateAtom.id) ctx (setSessionStateBytesSpec m.Heap m.Block recPtr srcStatePtr curr raw pa sa m.freeStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded setSessionStateAtom pl := hset
  have hven : ctx ⊢ AtomVeneersLoaded setSessionStateAtom pl := Entails.trans (by sep_cancel : ctx ⊢ emp) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers _))
  have hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full raw) :=
    AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)) (memcpy_uninit_sym_ok .full raw hpl.runtime.sym_memcpy)
  let symAddr : ProofLib.V4.SymId → BitVec 64 | 0 => pl.atomAddr dropGlueSessionStructureAtom.id | 1 => pl.symAddr "memcpy" | _ => pl.atomAddr setSessionStateAtom.id
  let stackOf : ProofLib.V4.SymId → Nat | 0 => 128 + m.freeStackNeed | 1 => 0 | _ => 160 + m.freeStackNeed
  let mcPre : List (BitVec 64) → SepProp | [dst, src, n] => ⌜raw.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit dst n.toNat ∗ ptsTo src .full raw | _ => ⌜False⌝
  let mcPost : List (BitVec 64) → List (BitVec 64) → SepProp | [dst, src, _], [r0] => ⌜r0 = dst⌝ ∗ ptsTo dst .full raw ∗ ptsTo src .full raw | _, _ => ⌜False⌝
  let ext0 := Arm64EnvCtx.empty symAddr protoSetSessionState_ccTable
  let ext1 := ext0.withCall 1 2 (mkV4GprSpec 2 3 1 mcPre mcPost)
  have hExt1 : Arm64ExtSound onExit ctx ext1 stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (arm64ExtSound_empty symAddr protoSetSessionState_ccTable stackOf) rfl (Nat.le_refl _) (fun _ => by simp only [mcPre, aapcs64GprVals, memcpyUninitSpec]; sep_frame) (fun _ _ => by simp only [mcPost, aapcs64GprVals, memcpyUninitSpec]; sep_frame) hmemcpy
  let dropPre (oldSd : ProtoSessionData) : List (BitVec 64) → SepProp | [p] => ⌜p = recPtr + 0x18#64⌝ ∗ SessionStructureOwn m.Block (recPtr + 0x18#64) .full oldSd ∗ m.Heap pa sa | _ => ⌜False⌝
  let dropPost : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ => ptsToUninit (recPtr + 0x18#64) 344 ∗ m.Heap pa sa
  let ext := match curr with | none => ext1 | some oldSd => ext1.withCall 0 1 (mkV4GprSpec 1 1 0 (dropPre oldSd) dropPost)
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    cases curr with
    | none => exact hExt1
    | some oldSd => exact arm64ExtSound_withCall_abiCallOk_gpr hExt1 rfl (Nat.le_refl _) (fun _ => by simp only [dropPre, aapcs64GprVals, dropGlueSessionStructureSpec]; sep_frame) (fun _ _ => by simp only [dropPost, aapcs64GprVals, dropGlueSessionStructureSpec]; sep_frame) (drop_glue_session_structure_atom_ok m (recPtr + 0x18#64) oldSd pa sa hpl halloc hrt hm)
  have hSymExt : ext.symAddr = symAddr := by cases curr <;> rfl
  have hConvExt : ext.callConvs = protoSetSessionState_ccTable := by cases curr <;> rfl
  have hLinked := arm64ProgLinked_single (onExit := onExit) (ctx := ctx) (ext := ext) (stackOf := stackOf) (sym := 2) (ccId := 0) (cc := protoSetSessionState_cc) (fn := protoSetSessionState_l2) (flavor := .sysv) hExt (by rw [hConvExt]; rfl) (fun envCtx _ _ _ hCalls => by
    rw [hSymExt, show stackOf 2 = protoSetSessionState_hints.frameSize + (128 + m.freeStackNeed) by change 160 + m.freeStackNeed = 32 + (128 + m.freeStackNeed); omega]
    exact (protoSetSessionState_lowerSoundWith onExit pl ctx envCtx (128 + m.freeStackNeed) (fun d => if d.sym == 0 then 128 + m.freeStackNeed else 0) hcode hven
      (fun d hmem => by simp only [protoSetSessionState_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with rfl | rfl <;> simp)
      (fun desc calleeCc sig spec hmem hcc hsig hcall => by
        simp only [protoSetSessionState_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · have hfn := hCalls 0 1 calleeCc sig spec (by rw [hConvExt]; exact hcc) hsig hcall; rw [hSymExt] at hfn
          exact ⟨rfl, by convert hfn using 2; simp [AtomSep.ObjLink.LinkPlacement.resolveTarget]; rfl⟩
        · have hfn := hCalls 1 2 calleeCc sig spec (by rw [hConvExt]; exact hcc) hsig hcall; rw [hSymExt] at hfn
          exact ⟨rfl, by convert hfn using 2; simp [AtomSep.ObjLink.LinkPlacement.resolveTarget]; rfl⟩)).forget)
  have hExt_mc : ext.calls 1 2 (mkV4GprSpec 2 3 1 mcPre mcPost) := by
    cases curr with
    | none => exact ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self ext0 _ _ _
    | some _ => exact ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self ext0 _ _ _)
  have hOk : AbiCallOk onExit (ext.symAddr 2) ctx (setSessionStateBytesSpec m.Heap m.Block recPtr srcStatePtr curr raw pa sa m.freeStackNeed) := by
    refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 2) (ccId := 0) (nArgs := 2) (nRets := 1) hLinked (by rw [hConvExt]; rfl) (Nat.le_refl _)
      (fun xs => match xs with | [x0, x1] => ⌜x0 = recPtr ∧ x1 = srcStatePtr ∧ recPtr.toNat + 368 ≤ 2 ^ 64 ∧ srcStatePtr.toNat + 344 ≤ 2 ^ 64⌝ ∗ OptSessionStructureOwn m.Block (recPtr + 0x18#64) .full curr ∗ ptsTo srcStatePtr .full raw ∗ m.Heap pa sa | _ => ⌜False⌝)
      (fun _ _ => ptsTo (recPtr + 0x18#64) .full raw ∗ ptsTo srcStatePtr .full raw ∗ m.Heap pa sa)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (fun xs hlen => ?_)
    rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hlen
    refine drop_ctx_pure fun ⟨hx0, hx1, hrec368, hsrc344⟩ => ?_; subst hx0 hx1
    have hdst344 : (x0 + 0x18#64).toNat + 344 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (0x18#64 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
    let P := MidProg.add MidProg.empty 2 { fn := protoSetSessionState_l2, cc := 0 }
    let post : List Val → SepProp := fun rets => ProofLib.Arm64.V4.Bridges.matchGprList 1 rets fun _ => ptsTo (x0 + 0x18#64) .full raw ∗ ptsTo x1 .full raw ∗ m.Heap pa sa
    have hblk2 : ∀ (ab : ProofLib.V4.AllocaId → BitVec 64), (ptsToUninit (x0 + 0x18#64) 344 ∗ ptsTo x1 .full raw ∗ m.Heap pa sa) ⊢
        ProofLib.V4.wpBlockTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o)) .erased ext { tlsBase := 0#64 } protoSetSessionState_l2 ab post post (fun o _ => onExit o) 2 [.int .w64 (x0 + 0x18#64), .int .w64 x1] := by
      intro ab; wp_erased_enter_l2; prog_steps_block
      refine ProofLib.Arm64.V5.wpProgTerm_tailCall_ext_gpr1 (P := P) (ext := ext) (sym := 1) (cc := 2) (nArgs := 3) (xs := [x0 + 0x18#64, x1, 0x158#64]) (F := m.Heap pa sa) rfl hExt_mc rfl rfl ?_ ?_
      · dsimp only [mcPre]; rw [pure_eq_emp ⟨hraw, hdst344, hsrc344⟩, emp_sepConj]; sep_frame
      · intro r0; dsimp only [mcPost, post, ProofLib.Arm64.V4.Bridges.matchGprList]; sep_cancel
    cases curr with
    | none =>
      dsimp only [OptSessionStructureOwn]; rw [sepExists_sepConj_left]; refine sepExists_elim fun tail => ?_; rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, htail⟩ => ?_
      prog_inline; intro ab _; wp_erased_enter_l2; prog_steps_block
      simp only [vecNoneNicheWord, show (0xffffffffffffffff#64 + 1#64 == 0#64) = true by decide, ↓reduceIte]; wp_erased_enter_l2; prog_steps_block
      refine ProofLib.Arm64.V5.wpProgTerm_tailCall_ext_gpr1_bupd (P := P) (ext := ext) (sym := 1) (cc := 2) (nArgs := 3) (xs := [x0 + 0x18#64, x1, 0x158#64]) (F := m.Heap pa sa) rfl hExt_mc rfl rfl ?_ ?_
      · have hun : (ptsToU64 (x0 + 0x18#64) .full 0xffffffffffffffff#64 ∗ ptsTo ((x0 + 0x18#64) + 8#64) .full tail) ⊢ |==> ptsToUninit (x0 + 0x18#64) 344 := by
          dsimp only [ptsToU64]; refine Entails.trans (AtomSep.bupd_sep_pair (ptsTo_uninit_of_full _ _) (ptsTo_uninit_of_full _ _)) (bupd_mono ?_)
          rw [ProofLib.Core.V5.leBytes64_len, htail, ← AtomSep.ptsToUninit_split (x0 + 0x18#64) 8 336 (by decide)]; exact Entails.rfl
        refine Entails.trans (by sep_frame : _ ⊢ (ptsToU64 (x0 + 0x18#64) .full 0xffffffffffffffff#64 ∗ ptsTo ((x0 + 0x18#64) + 8#64) .full tail) ∗ (ptsTo x1 .full raw ∗ m.Heap pa sa)) (Entails.trans (sepConj_mono_left _ hun) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
        dsimp only [mcPre]; rw [pure_eq_emp ⟨hraw, hdst344, hsrc344⟩, emp_sepConj]; sep_frame
      · intro r0; dsimp only [mcPost, post, ProofLib.Arm64.V4.Bridges.matchGprList]; sep_cancel
    | some oldSd =>
      dsimp only [OptSessionStructureOwn]
      let OldTail := RustVecU8Own m.Block ((x0 + 0x18#64) + 0x18#64) .full oldSd.remoteIdentityPublic ∗ RustVecU8Own m.Block ((x0 + 0x18#64) + 0x30#64) .full oldSd.rootKey ∗ VecProtoChainOwn m.Block ((x0 + 0x18#64) + 0x48#64) .full oldSd.receiverChains ∗ RustVecU8Own m.Block ((x0 + 0x18#64) + 0x60#64) .full oldSd.aliceBaseKey ∗ RustVecU8Own m.Block ((x0 + 0x18#64) + 0x78#64) .full oldSd.pqRatchetState ∗ OptProtoChainOwn m.Block ((x0 + 0x18#64) + 0x90#64) .full oldSd.senderChain ∗ OptPendingPreKeyOwn m.Block ((x0 + 0x18#64) + 0xf8#64) .full oldSd.pendingPreKey ∗ OptPendingKyberOwn m.Block ((x0 + 0x18#64) + 0x128#64) .full oldSd.pendingKyberPreKey ∗ ptsToU32 ((x0 + 0x18#64) + 0x148#64) .full oldSd.sessionVersion ∗ ptsToU32 ((x0 + 0x18#64) + 0x14c#64) .full oldSd.previousCounter ∗ ptsToU32 ((x0 + 0x18#64) + 0x150#64) .full oldSd.remoteRegistrationId ∗ ptsToU32 ((x0 + 0x18#64) + 0x154#64) .full oldSd.localRegistrationId
      have hsplit : SessionStructureOwn m.Block (x0 + 0x18#64) .full oldSd = (⌜(x0 + 0x18#64).toNat + 344 ≤ 2 ^ 64⌝ ∗ RustVecU8Own m.Block (x0 + 0x18#64) .full oldSd.localIdentityPublic ∗ OldTail) := rfl
      rw [hsplit, sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_; dsimp only [RustVecU8Own]
      rw [sepExists_sepConj_left, sepExists_sepConj_left]; refine sepExists_elim fun cap => ?_
      rw [sepExists_sepConj_left, sepExists_sepConj_left]; refine sepExists_elim fun bufPtr => ?_
      rw [sepConj_assoc, sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hs24, hle, hc63, hne, hbnd⟩ => ?_
      prog_inline; intro ab _; wp_erased_enter_l2; prog_steps_block
      rw [ofNat64_add_one_ne_zero hc63]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hpack_sd : ((ptsToU64 (x0 + 0x18#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 ((x0 + 0x18#64) + 8#64) .full bufPtr ∗ ptsToU64 ((x0 + 0x18#64) + 16#64) .full (BitVec.ofNat 64 oldSd.localIdentityPublic.length) ∗ (if cap = 0 then emp else ptsTo bufPtr .full oldSd.localIdentityPublic ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 oldSd.localIdentityPublic.length) (cap - oldSd.localIdentityPublic.length) ∗ m.Block bufPtr cap)) ∗ OldTail) ⊢ SessionStructureOwn m.Block (x0 + 0x18#64) .full oldSd := by
        dsimp only [SessionStructureOwn, RustVecU8Own, OldTail]; rw [pure_eq_emp hdst344, emp_sepConj]; refine sepConj_mono_left _ ?_
        refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
        rw [pure_eq_emp ⟨hs24, hle, hc63, hne, hbnd⟩, emp_sepConj]; simp only [↓reduceIte]; sep_frame
      refine Entails.trans (by sep_rw [hpack_sd]; sep_frame : _ ⊢ SessionStructureOwn m.Block (x0 + 0x18#64) .full oldSd ∗ ptsTo x1 .full raw ∗ m.Heap pa sa) ?_
      wp_erased_enter_l2; prog_steps_block
      refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 (P := P) (ext := ext) (sym := 0) (cc := 1) (nArgs := 1) (xs := [x0 + 0x18#64]) (F := ptsTo x1 .full raw) rfl (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self ext1 _ _ _) rfl rfl ?_ ?_
      · dsimp only [dropPre]; rw [pure_eq_emp rfl, emp_sepConj]; sep_frame
      · dsimp only [dropPost]; prog_steps 2; refine Entails.trans ?_ (hblk2 ab); sep_frame
  rwa [hSymExt] at hOk

@[expose] def setSessionStateRawSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (recPtr srcStatePtr : BitVec 64) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (newSd : ProtoSessionData) (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec :=
  { stackNeed := 160 + freeStackNeed
    pre := fun rb => ⌜rb.x0 = recPtr ∧ rb.x1 = srcStatePtr⌝ ∗ SessionRecordRawOwn block recPtr .full prev curr ∗ SessionStructureOwn block srcStatePtr .full newSd ∗ heap physAvail slotsAvail
    post := fun _ _ => SessionRecordRawOwn block recPtr .full prev (some newSd) ∗ ptsToUninit srcStatePtr 344 ∗ heap physAvail slotsAvail }
#derive_abi_frames setSessionStateRawSpec
theorem set_session_state_raw_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (recPtr srcStatePtr : BitVec 64) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (newSd : ProtoSessionData) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hset : ctx ⊢ ProtocolSetSessionStateCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr setSessionStateAtom.id) ctx (setSessionStateRawSpec m.Heap m.Block recPtr srcStatePtr prev curr newSd physAvail slotsAvail m.freeStackNeed) := by
  have h_exists : ∀ (raw : List (BitVec 8)), AbiCallOk onExit (pl.atomAddr setSessionStateAtom.id) ctx
      { stackNeed := 160 + m.freeStackNeed
        pre := fun rb => ⌜rb.x0 = recPtr ∧ rb.x1 = srcStatePtr ∧ recPtr.toNat + 368 ≤ 2 ^ 64 ∧ srcStatePtr.toNat + 344 ≤ 2 ^ 64 ∧ raw.length = 344⌝ ∗ OptSessionStructureOwn m.Block (recPtr + 0x18#64) .full curr ∗ ptsTo srcStatePtr .full raw ∗ (ptsTo (recPtr + 0x18#64) .full raw -∗ SessionStructureOwn m.Block (recPtr + 0x18#64) .full newSd) ∗ RustVecVecU8Own m.Block recPtr .full prev ∗ m.Heap physAvail slotsAvail
        post := fun _ _ => SessionRecordRawOwn m.Block recPtr .full prev (some newSd) ∗ ptsToUninit srcStatePtr 344 ∗ m.Heap physAvail slotsAvail } := by
    intro raw; by_cases hraw : raw.length = 344
    · let Frame := (ptsTo (recPtr + 0x18#64) .full raw -∗ SessionStructureOwn m.Block (recPtr + 0x18#64) .full newSd) ∗ RustVecVecU8Own m.Block recPtr .full prev ∗ ⌜recPtr.toNat + 368 ≤ 2 ^ 64⌝
      refine AbiCallOk.elim_post_bupd (AbiCallOk.conseq (spec := (setSessionStateBytesSpec m.Heap m.Block recPtr srcStatePtr curr raw physAvail slotsAvail m.freeStackNeed).frame Frame) (Nat.le_refl _) (fun rb => ?_) (fun _ _ => ?_) ((set_session_state_bytes_ok m recPtr srcStatePtr curr raw hraw physAvail slotsAvail hpl halloc hset hrt hm).frame Frame))
      · dsimp only [AbiSpec.frame, setSessionStateBytesSpec, Frame]; refine pure_sepConj_elim_left fun ⟨hx0, hx1, h368, h344, _⟩ => ?_
        rw [pure_eq_emp ⟨hx0, hx1, h368, h344⟩, pure_eq_emp h368, emp_sepConj]; sep_frame
      · dsimp only [AbiSpec.frame, setSessionStateBytesSpec, Frame, SessionRecordRawOwn, OptSessionStructureOwn]
        have hwand : (ptsTo (recPtr + 0x18#64) .full raw ∗ (ptsTo (recPtr + 0x18#64) .full raw -∗ SessionStructureOwn m.Block (recPtr + 0x18#64) .full newSd)) ⊢ SessionStructureOwn m.Block (recPtr + 0x18#64) .full newSd := sepImp_mp_symm _ _
        have hun : ptsTo srcStatePtr .full raw ⊢ |==> ptsToUninit srcStatePtr 344 := hraw ▸ ptsTo_uninit_of_full srcStatePtr raw
        sep_rw [hwand]
        refine Entails.trans (by sep_frame : _ ⊢ ptsTo srcStatePtr .full raw ∗ ((⌜recPtr.toNat + 368 ≤ 2 ^ 64⌝ ∗ RustVecVecU8Own m.Block recPtr .full prev ∗ SessionStructureOwn m.Block (recPtr + 0x18#64) .full newSd) ∗ m.Heap physAvail slotsAvail)) (Entails.trans (sepConj_mono_left _ hun) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))); sep_frame
    · apply AbiCallOk.of_exact_stack; intro rb _; dsimp only; exact reaches_pure_4th fun h => absurd h.2.2.2.2 hraw
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [setSessionStateRawSpec, SessionRecordRawOwn]
  refine reaches_pure_4th fun ⟨hx0, hx1⟩ => ?_
  refine Reaches.mono_pre (by sep_frame : _ ⊢ ⌜recPtr.toNat + 368 ≤ 2 ^ 64⌝ ∗ (ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp (160 + m.freeStackNeed) ∗ RustVecVecU8Own m.Block recPtr .full prev ∗ OptSessionStructureOwn m.Block (recPtr + 0x18#64) .full curr ∗ SessionStructureOwn m.Block srcStatePtr .full newSd ∗ m.Heap physAvail slotsAvail)) (Reaches.pure_left fun hrec368 => ?_)
  have hdst344 : (recPtr + 0x18#64).toNat + 344 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, show (0x18#64 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hsrc344_ent : SessionStructureOwn m.Block srcStatePtr .full newSd ⊢ ⌜srcStatePtr.toNat + 344 ≤ 2 ^ 64⌝ := by dsimp only [SessionStructureOwn]; exact pure_sepConj_elim_left fun h => pure_intro h
  apply Reaches.assert_pure (φ := srcStatePtr.toNat + 344 ≤ 2 ^ 64) (Entails.trans (by sep_cancel) hsrc344_ent); intro hsrc344
  have hreloc := reloc_sessionStructure m.Block .full newSd srcStatePtr (recPtr + 0x18#64) hdst344; dsimp only at hreloc
  refine Reaches.mono_pre (by sep_rw [hreloc]; sep_frame : _ ⊢ (∃ₛ raw, ⌜raw.length = 344⌝ ∗ ptsTo srcStatePtr .full raw ∗ (ptsTo (recPtr + 0x18#64) .full raw -∗ SessionStructureOwn m.Block (recPtr + 0x18#64) .full newSd)) ∗ (ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp (160 + m.freeStackNeed) ∗ RustVecVecU8Own m.Block recPtr .full prev ∗ OptSessionStructureOwn m.Block (recPtr + 0x18#64) .full curr ∗ m.Heap physAvail slotsAvail)) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun raw => ?_; rw [sepConj_assoc]; refine Reaches.pure_left fun hraw => ?_
  have hstep := h_exists raw rb (160 + m.freeStackNeed) hsp (Nat.le_refl _); dsimp only at hstep
  rw [pure_eq_emp ⟨hx0, hx1, hrec368, hsrc344, hraw⟩, emp_sepConj] at hstep; exact Reaches.mono_pre (by sep_frame) hstep
theorem set_session_state_raw_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (recPtr srcStatePtr : BitVec 64) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (newSd : ProtoSessionData) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hset : ctx ⊢ ProtocolSetSessionStateCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr setSessionStateSym) ctx (setSessionStateRawSpec m.Heap m.Block recPtr srcStatePtr prev curr newSd physAvail slotsAvail m.freeStackNeed) := by
  unfold setSessionStateSym; rw [hpl.sym_31]; exact set_session_state_raw_atom_ok m recPtr srcStatePtr prev curr newSd physAvail slotsAvail hpl halloc hset hrt hm

@[expose] def setSessionStateSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (recPtr srcStatePtr : BitVec 64) (rec : SessionRecord (List (BitVec 8))) (newSess : Session (List (BitVec 8))) (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec :=
  setSessionStateRawSpec heap block recPtr srcStatePtr [] (rec.currentSession.map .ofSession) (.ofSession newSess) physAvail slotsAvail freeStackNeed
#derive_abi_frames setSessionStateSpec
theorem set_session_state_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (recPtr srcStatePtr : BitVec 64) (rec : SessionRecord (List (BitVec 8))) (newSess : Session (List (BitVec 8))) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hset : ctx ⊢ ProtocolSetSessionStateCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr setSessionStateAtom.id) ctx (setSessionStateSpec m.Heap m.Block recPtr srcStatePtr rec newSess physAvail slotsAvail m.freeStackNeed) :=
  set_session_state_raw_atom_ok m recPtr srcStatePtr [] (rec.currentSession.map .ofSession) (.ofSession newSess) physAvail slotsAvail hpl halloc hset hrt hm
theorem set_session_state_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (recPtr srcStatePtr : BitVec 64) (rec : SessionRecord (List (BitVec 8))) (newSess : Session (List (BitVec 8))) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hset : ctx ⊢ ProtocolSetSessionStateCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr setSessionStateSym) ctx (setSessionStateSpec m.Heap m.Block recPtr srcStatePtr rec newSess physAvail slotsAvail m.freeStackNeed) := by
  unfold setSessionStateSym; rw [hpl.sym_31]; exact set_session_state_atom_ok m recPtr srcStatePtr rec newSess physAvail slotsAvail hpl halloc hset hrt hm

/-! ## 6. `ChainKey::to_pb` (`chainKeyToPbAtom`) -/

@[expose] def chainKeyToPbSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (sretPtr ckPtr : BitVec 64) (dq : Dfrac) (ck : ChainKey) (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec :=
  { stackNeed := 48 + allocStackNeed
    pre := fun rb => ⌜rb.x8 = sretPtr ∧ rb.x0 = ckPtr ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 ∧ mallocPhysCost 32 ≤ physAvail ∧ mallocSlotsCost 32 ≤ slotsAvail⌝ ∗ ptsToUninit sretPtr 32 ∗ ChainKeyAt ckPtr dq ck ∗ heap physAvail slotsAvail
    post := fun _ _ => OptProtoChainKeyOwn block sretPtr .full (some (.ofChainKey ck)) ∗ ChainKeyAt ckPtr dq ck ∗ heap (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32) }
#derive_abi_frames chainKeyToPbSpec
theorem chain_key_to_pb_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (sretPtr ckPtr : BitVec 64) (dq : Dfrac) (ck : ChainKey) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolRatchetCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.atomAddr chainKeyToPbAtom.id) ctx (chainKeyToPbSpec m.Heap m.Block sretPtr ckPtr dq ck physAvail slotsAvail m.mallocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded chainKeyToPbAtom pl := Entails.trans hctx (by unfold ProtocolRatchetCoreCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded chainKeyToPbAtom pl := Entails.trans (by sep_cancel : ctx ⊢ emp) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers _))
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  have halloc := rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hrt hm
  let symAddr : ProofLib.V4.SymId → BitVec 64 | 0 => pl.symAddr rustNoAllocShimSym | 1 => pl.symAddr rustAllocSym | _ => pl.atomAddr chainKeyToPbAtom.id
  let stackOf : ProofLib.V4.SymId → Nat | 0 => 0 | 1 => m.mallocStackNeed | _ => 48 + m.mallocStackNeed
  let allocPre : List (BitVec 64) → SepProp | [sz, al] => ⌜1 ≤ sz.toNat ∧ sz.toNat ≤ MAX_MALLOC_REQ ∧ 1 ≤ al.toNat ∧ al.toNat ≤ 16 ∧ al.toNat ≤ sz.toNat ∧ mallocPhysCost sz.toNat ≤ physAvail ∧ mallocSlotsCost sz.toNat ≤ slotsAvail⌝ ∗ m.Heap physAvail slotsAvail | _ => ⌜False⌝
  let allocPost : List (BitVec 64) → List (BitVec 64) → SepProp | [sz, _], [o] => ⌜o ≠ 0#64 ∧ o.toNat + sz.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit o sz.toNat ∗ m.Block o sz.toNat ∗ m.Heap (physAvail - mallocPhysCost sz.toNat) (slotsAvail - mallocSlotsCost sz.toNat) | _, _ => ⌜False⌝
  let ext0 := Arm64EnvCtx.empty symAddr protoChainKeyToPb_ccTable
  let ext1 := ext0.withCall 0 1 (mkV4GprSpec 1 0 0 (fun _ => emp) (fun _ _ => emp))
  let ext := ext1.withCall 1 2 (mkV4GprSpec 2 2 1 allocPre allocPost)
  have hExt1 : Arm64ExtSound onExit ctx ext1 stackOf .sysv := arm64ExtSound_withCall_abiCallOk_gpr (arm64ExtSound_empty symAddr protoChainKeyToPb_ccTable stackOf) rfl (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hshim
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr hExt1 rfl (Nat.le_refl _)
      (fun _ => by simp only [allocPre, aapcs64GprVals, VerifiedLibraries.RustStd.rdlAllocSpec]; refine pure_sepConj_elim_left fun ⟨h1, h2, _, h4, h5, h6, h7⟩ => by rw [pure_eq_emp ⟨h1, h2, h4, h5, h6, h7⟩, emp_sepConj]; exact Entails.rfl)
      (fun _ _ => by simp only [allocPost, aapcs64GprVals, VerifiedLibraries.RustStd.rdlAllocSpec]; refine pure_sepConj_elim_left fun ⟨h1, _, _, h4⟩ => by rw [pure_eq_emp ⟨h1, h4⟩, emp_sepConj]; exact Entails.rfl) halloc
  have hLinked := arm64ProgLinked_single (onExit := onExit) (ctx := ctx) (ext := ext) (stackOf := stackOf) (sym := 2) (ccId := 0) (cc := protoChainKeyToPb_cc) (fn := protoChainKeyToPb_l2) (flavor := .sysv) hExt rfl (fun envCtx _ _ _ hCalls =>
    (protoChainKeyToPb_lowerSoundWith onExit pl ctx envCtx m.mallocStackNeed (fun d => if d.sym == 0 then 0 else m.mallocStackNeed) hcode hven
      (fun d hmem => by simp only [protoChainKeyToPb_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with rfl | rfl <;> simp)
      (fun desc calleeCc sig spec hmem hcc hsig hcall => by
        simp only [protoChainKeyToPb_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · have hfn := hCalls 0 1 calleeCc sig spec hcc hsig hcall; exact ⟨rfl, by convert hfn using 2; simp [AtomSep.ObjLink.LinkPlacement.resolveTarget]; rfl⟩
        · have hfn := hCalls 1 2 calleeCc sig spec hcc hsig hcall; exact ⟨rfl, by convert hfn using 2; simp [AtomSep.ObjLink.LinkPlacement.resolveTarget]; rfl⟩)).forget)
  let ckSpec : V4CallSpec SepProp :=
    { cc := 0
      pre := fun args => match args with | [.int .w64 x8, .int .w64 x0] => ⌜x8 = sretPtr ∧ x0 = ckPtr ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 ∧ mallocPhysCost 32 ≤ physAvail ∧ mallocSlotsCost 32 ≤ slotsAvail⌝ ∗ ptsToUninit sretPtr 32 ∗ ChainKeyAt ckPtr dq ck ∗ m.Heap physAvail slotsAvail | _ => ⌜False⌝
      post := fun _ _ => OptProtoChainKeyOwn m.Block sretPtr .full (some (.ofChainKey ck)) ∗ ChainKeyAt ckPtr dq ck ∗ m.Heap (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32) }
  have hOk : AbiCallOk onExit (pl.atomAddr chainKeyToPbAtom.id) ctx (ProofLib.Arm64.V4.V4CallSpec.toAbiSpec protoChainKeyToPb_cc (48 + m.mallocStackNeed) ckSpec) := by
    refine abiCallOk_of_wpProgCall (tp := 0#64) (onExit := onExit) (ctx := ctx) (P := MidProg.add MidProg.empty 2 { fn := protoChainKeyToPb_l2, cc := 0 }) (ext := ext) (stackOf := stackOf) (flavor := .sysv) (sym := 2) (ccId := 0) (cc := protoChainKeyToPb_cc) (sig := { argLocs := [.sret, .x 0], retLocs := [], stackNeed := 48 + m.mallocStackNeed, flavor := .sysv }) (spec := ckSpec) hLinked rfl rfl (fun args => ?_)
    dsimp only [ckSpec]; split
    · rename_i x8 x0
      refine pure_sepConj_elim_left fun ⟨hx8, hx0, hsret32, hpa, hsa⟩ => ?_
      rw [show x8 = sretPtr from hx8, show x0 = ckPtr from hx0]; dsimp only [ChainKeyAt]
      refine Entails.trans (by sep_frame : ptsToUninit sretPtr 32 ∗ (⌜ckPtr.toNat + 36 ≤ 2 ^ 64⌝ ∗ ptsTo ckPtr dq (keyToBytes32 ck.key) ∗ ptsToU32 (ckPtr + 0x20#64) dq ck.index) ∗ m.Heap physAvail slotsAvail ⊢ ⌜ckPtr.toNat + 36 ≤ 2 ^ 64⌝ ∗ (ptsToUninit sretPtr 32 ∗ ptsTo ckPtr dq (keyToBytes32 ck.key) ∗ ptsToU32 (ckPtr + 0x20#64) dq ck.index ∗ m.Heap physAvail slotsAvail)) (pure_sepConj_elim_left fun hck36 => ?_)
      have hkey32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
      have hsplitSret : ptsToUninit sretPtr 32 = (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗ ptsToUninit (sretPtr + 0x10#64) 8 ∗ ptsToUninit (sretPtr + 0x18#64) 4 ∗ ptsToUninit (sretPtr + 28#64) 4) := by
        rw [show (32 : Nat) = 8 + (8 + (8 + (4 + 4))) by rfl]
        rw [AtomSep.ptsToUninit_split sretPtr 8 _ (by decide), AtomSep.ptsToUninit_split (sretPtr + 8#64) 8 _ (by decide), show (sretPtr + 8#64) + BitVec.ofNat 64 8 = sretPtr + 0x10#64 by bv_omega, AtomSep.ptsToUninit_split (sretPtr + 0x10#64) 8 _ (by decide), show (sretPtr + 0x10#64) + BitVec.ofNat 64 8 = sretPtr + 0x18#64 by bv_omega, AtomSep.ptsToUninit_split (sretPtr + 0x18#64) 4 4 (by decide), show (sretPtr + 0x18#64) + BitVec.ofNat 64 4 = sretPtr + 28#64 by bv_omega]
      rw [hsplitSret]; prog_materialize (sretPtr + 28#64); intro pad hpad
      let P := MidProg.add MidProg.empty 2 { fn := protoChainKeyToPb_l2, cc := 0 }
      prog_inline; intro ab _; wp_erased_enter_l2; prog_steps_block
      refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 (P := P) (ext := ext) (sym := 0) (cc := 1) (nArgs := 0) (xs := []) rfl (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self ext0 _ _ _)) rfl rfl (by rw [emp_sepConj]; exact Entails.rfl) ?_
      rw [emp_sepConj]; prog_steps_block
      let Fc := ptsTo (sretPtr + 28#64) .full pad ∗ ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗ ptsToUninit (sretPtr + 0x10#64) 8 ∗ ptsToUninit (sretPtr + 0x18#64) 4 ∗ ptsTo ckPtr dq (keyToBytes32 ck.key) ∗ ptsToU32 (ckPtr + 0x20#64) dq ck.index
      refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 (P := P) (ext := ext) (sym := 1) (cc := 2) (nArgs := 2) (xs := [32#64, 1#64]) (F := Fc) rfl (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self ext1 _ _ _) rfl rfl ?_ ?_
      · dsimp only [allocPre, Fc]; rw [pure_eq_emp ⟨by decide, by decide, by decide, by decide, by decide, hpa, hsa⟩, emp_sepConj]; sep_frame
      · intro newBuf; dsimp only [allocPost, Fc]; rw [show (32#64 : BitVec 64).toNat = 32 from rfl, sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hnewNe, hnewBnd⟩ => ?_
        prog_steps_block; simp only [beq_false_of_ne hnewNe, Bool.false_eq_true, ↓reduceIte]
        have hkeySplit : keyToBytes32 ck.key = (keyToBytes32 ck.key).take 16 ++ (keyToBytes32 ck.key).drop 16 := (List.take_append_drop 16 _).symm
        have hkeyLen1 : ((keyToBytes32 ck.key).take 16).length = 16 := by simp [hkey32]
        have hkeyLen2 : ((keyToBytes32 ck.key).drop 16).length = 16 := by simp [hkey32]
        have hsplitKey : ptsTo ckPtr dq (keyToBytes32 ck.key) = (ptsTo ckPtr dq ((keyToBytes32 ck.key).take 16) ∗ ptsTo (ckPtr + 0x10#64) dq ((keyToBytes32 ck.key).drop 16)) := by conv_lhs => rw [hkeySplit]; rw [AtomSep.ptsTo_append (by simp [hkeyLen1, hkeyLen2]), hkeyLen1]
        have hsplitNew : ptsToUninit newBuf 32 = (ptsToUninit newBuf 16 ∗ ptsToUninit (newBuf + 0x10#64) 16) := by simpa using AtomSep.ptsToUninit_split newBuf 16 16 (by decide)
        conv_lhs => rw [hsplitKey, hsplitNew]
        wp_erased_enter_l2; prog_steps_block; dsimp only [Val.encodeLE, Val.as64, Val.asInt]
        have hmergeNew : (ptsTo newBuf .full (leBytes128 (word128OfBytesLE ((keyToBytes32 ck.key).take 16) 0)) ∗ ptsTo (newBuf + 0x10#64) .full (leBytes128 (word128OfBytesLE ((keyToBytes32 ck.key).drop 16) 0))) ⊢ ptsTo newBuf .full (keyToBytes32 ck.key) := by
          rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hkeyLen1]), AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hkeyLen2])]
          simp only [List.drop_zero, List.take_of_length_le (Nat.le_of_eq hkeyLen1), List.take_of_length_le (Nat.le_of_eq hkeyLen2)]
          conv_rhs => rw [hkeySplit]; rw [AtomSep.ptsTo_append (by simp [hkeyLen1, hkeyLen2]), hkeyLen1]
          exact Entails.rfl
        have hckRejoin : (ptsTo ckPtr dq ((keyToBytes32 ck.key).take 16) ∗ ptsTo (ckPtr + 0x10#64) dq ((keyToBytes32 ck.key).drop 16)) ⊢ ptsTo ckPtr dq (keyToBytes32 ck.key) := by rw [hsplitKey]; exact Entails.rfl
        dsimp only [OptProtoChainKeyOwn, ProtoChainKeyData.ofChainKey, RustVecU8Own, ChainKeyAt, ptsToU64, ptsToU32]
        refine Entails.trans (by sep_rw [hmergeNew, hckRejoin]; sep_frame : _ ⊢ (ptsTo sretPtr .full (leBytes64 32#64) ∗ ptsTo (sretPtr + 8#64) .full (leBytes64 newBuf) ∗ ptsTo (sretPtr + 16#64) .full (leBytes64 32#64) ∗ ptsTo (sretPtr + 24#64) .full (leBytes32 ck.index) ∗ ptsTo (sretPtr + 28#64) .full pad ∗ ptsTo newBuf .full (keyToBytes32 ck.key) ∗ m.Block newBuf 32) ∗ ((ptsTo ckPtr dq (keyToBytes32 ck.key) ∗ ptsTo (ckPtr + 0x20#64) dq (leBytes32 ck.index)) ∗ m.Heap (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32))) ?_
        refine AtomSep.sepConj_mono ?_ (sepConj_mono_left _ (by rw [pure_eq_emp hck36, emp_sepConj]; exact Entails.rfl))
        refine Entails.trans ?_ (sepExists_intro _ pad); rw [pure_eq_emp ⟨hsret32, hpad⟩, emp_sepConj]
        refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro (fun c => ∃ₛ b, _) 32))
        refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ newBuf))
        have h32z : (32 = 0) = False := by decide
        rw [pure_eq_emp ⟨by omega, by simp [hkey32], by decide, hnewNe, hnewBnd⟩, emp_sepConj, hkey32]
        simp only [h32z, ↓reduceIte, Nat.sub_self, ptsToUninit_zero, emp_sepConj]; sep_frame
    · exact AtomSep.pure_elim False.elim
  refine AbiCallOk.conseq (spec := ProofLib.Arm64.V4.V4CallSpec.toAbiSpec protoChainKeyToPb_cc (48 + m.mallocStackNeed) ckSpec) (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hOk
theorem chain_key_to_pb_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (sretPtr ckPtr : BitVec 64) (dq : Dfrac) (ck : ChainKey) (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolRatchetCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : AbiCallOk onExit (pl.symAddr chainKeyToPbSym) ctx (chainKeyToPbSpec m.Heap m.Block sretPtr ckPtr dq ck physAvail slotsAvail m.mallocStackNeed) := by
  unfold chainKeyToPbSym; rw [hpl.sym_04]; exact chain_key_to_pb_atom_ok m sretPtr ckPtr dq ck physAvail slotsAvail hpl hctx hrt hm

end LibsignalBinary.Proofs.Protocol.SessionMutators1
