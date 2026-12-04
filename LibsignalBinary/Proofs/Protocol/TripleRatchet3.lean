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
public import LibsignalBinary.Proofs.Protocol.TripleRatchet1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import LibsignalBinary.Proofs.Protocol.TripleRatchet2

/-!
# `TripleRatchet::apply_to_session_state` Top-Level Contracts (`Protocol.TripleRatchet3`, `P119`)

Completes the `0-sorry` `AbiCallOk` verification (`_atom_ok` and `_sym_ok`) of `P119`
(`TripleRatchet::apply_to_session_state`, `0x268f60`, `rfl`-identical to
`Cli.ExtDepsProtocol3.trApplyToSessionStateSpec`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.TripleRatchet3

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp
  SepPersistent Entails Reaches ReachesAt regsOwn emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add ptsToUninit_zero sepExists_intro sepExists_mono
  sepExists_sepConj_left pure_sepConj_elim_left sepConj_assoc emp_sepConj sepConj_mono_left
  sepConj_mono_right bupd_frame_r)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (SenderChain TripleRatchet)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx
  rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolCoreCtx
  ProtocolAllocDropCtx ProtocolSessionCtx ProtocolRatchetPqxdhCtx ro_alias_cst16_off3b0)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own
  VecProtoChainOwn OptProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn
  ProtoSessionData SessionStructureOwn KeyPairAt IdentityKeyAt ChainKeyAt OptSenderChainAt
  RatchetStateOwn TripleRatchetOwn)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec_frameX16
  freeBlockNoRefundSpec_frameX30)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp reaches_contradict_false
  reaches_forget_ptsTo reaches_merge_uninit reaches_strip_alloc_pure
  ofNat64_eq_zero_iff SimdCsEq simdCsEq_refl simdCsEq_v8_15 simdCsEq_step)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (reaches_bind_framed reaches_forget_vec_data
  dealloc_no_refund_in_runtime_ctx leBytes128_pair_of_len32)
open LibsignalBinary.Proofs.Protocol.TripleRatchet1 (trApplyToSessionStateAtom
  trApplyToSessionStateSym applyTrProto trApplyPhysNeed trApplySlotsNeed trApplyStackNeed
  trApplyToSessionStateSpec cst16_off3b0_extract tr_forget_iks tr_forget_rs_tail
  join_copy104_ptsTo someScBytes someScBytes_len optSenderChain_some_eq TrSavedStack NewScWords
  tr_apply_tail_120)
open LibsignalBinary.Proofs.Protocol.TripleRatchet2 (tr_apply_drop_old_sc tr_apply_some_sc)
open LibsignalBinary.Generated.Protocol (cst16_off170Atom cst16_off3b0AtomId)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

/-- Invariant fields of `SessionStructureOwn` untouched by `TripleRatchet::apply_to_session_state`. -/
private def TrSessionFrame (block : BitVec 64 → Nat → SepProp) (statePtr : BitVec 64)
    (sd : ProtoSessionData) : SepProp :=
  RustVecU8Own block statePtr .full sd.localIdentityPublic ∗
  RustVecU8Own block (statePtr + 0x18#64) .full sd.remoteIdentityPublic ∗
  RustVecU8Own block (statePtr + 0x60#64) .full sd.aliceBaseKey ∗
  OptPendingPreKeyOwn block (statePtr + 0xf8#64) .full sd.pendingPreKey ∗
  OptPendingKyberOwn block (statePtr + 0x128#64) .full sd.pendingKyberPreKey ∗
  ptsToU32 (statePtr + 0x148#64) .full sd.sessionVersion ∗
  ptsToU32 (statePtr + 0x150#64) .full sd.remoteRegistrationId ∗
  ptsToU32 (statePtr + 0x154#64) .full sd.localRegistrationId

private theorem pack_none_sc_words {block : BitVec 64 → Nat → SepProp}
    {statePtr w22 w23 w24 w25 : BitVec 64} {w28 : BitVec 32} {ckPad : List (BitVec 8)}
    (hst344 : statePtr.toNat + 344 ≤ 2 ^ 64) (hckPad : ckPad.length = 4) :
    (emp ∗ NewScWords statePtr vecNoneNicheWord w22 w23 w24 w25 w28 ckPad) ⊢
      OptProtoChainOwn block (statePtr + 0x90#64) .full none := by
  rw [emp_sepConj]
  dsimp only [NewScWords, OptProtoChainOwn, ptsToU64, ptsToU32]
  have h90_104 : (statePtr + 0x90#64).toNat + 104 ≤ 2 ^ 64 := by bv_omega
  let tailBs : List (BitVec 8) :=
    leBytes64 w22 ++ (leBytes64 vecNoneNicheWord ++ (leBytes64 w23 ++ (leBytes64 w24 ++
    (leBytes64 w23 ++ (leBytes64 0#64 ++ (leBytes64 8#64 ++ (leBytes64 0#64 ++
    (leBytes64 32#64 ++ (leBytes64 w25 ++ (leBytes64 32#64 ++ (leBytes32 w28 ++ ckPad)))))))))))
  have htail_len : tailBs.length = 96 := by simp [tailBs, hckPad]
  refine Entails.trans ?_ (sepExists_intro _ tailBs)
  rw [pure_eq_emp ⟨h90_104, htail_len⟩, emp_sepConj]
  dsimp only [tailBs]
  repeat rw [ptsTo_append (by simp [hckPad])]
  simp only [show ∀ w, (leBytes64 w).length = 8 from fun _ => by simp,
    show ∀ w, (leBytes32 w).length = 4 from fun _ => by simp,
    BitVec.add_assoc, BitVec.reduceAdd]
  sep_frame

private theorem split_someScBytes {p : BitVec 64} (sc : SenderChain)
    (hp : p.toNat + 104 ≤ 2 ^ 64) :
    ptsTo p .full (someScBytes sc) =
      (ptsTo p .full (leBytes32 1#32 ++
          (sc.ratchetKey.publicKey.bytes.toList ++ sc.ratchetKey.privateKey.bytes.toList)) ∗
        ptsTo (p + 0x44#64) .full (keyToBytes32 sc.chainKey.key) ∗
        ptsTo (p + 0x64#64) .full (leBytes32 sc.chainKey.index)) := by
  have l68 : (leBytes32 1#32 ++
      (sc.ratchetKey.publicKey.bytes.toList ++ sc.ratchetKey.privateKey.bytes.toList)).length = 68 := by
    simp [sc.ratchetKey.publicKey.bytes.toList_length, sc.ratchetKey.privateKey.bytes.toList_length]
  have l32 : (keyToBytes32 sc.chainKey.key).length = 32 := by simp [keyToBytes32]
  have heq : someScBytes sc =
      (leBytes32 1#32 ++
        (sc.ratchetKey.publicKey.bytes.toList ++ sc.ratchetKey.privateKey.bytes.toList)) ++
      (keyToBytes32 sc.chainKey.key ++ leBytes32 sc.chainKey.index) := by
    simp [someScBytes, List.append_assoc]
  have h1 := hp
  rw [heq, ptsTo_append (addr := p) (dq := .full)
        (bs1 := leBytes32 1#32 ++ (sc.ratchetKey.publicKey.bytes.toList ++ sc.ratchetKey.privateKey.bytes.toList))
        (bs2 := keyToBytes32 sc.chainKey.key ++ leBytes32 sc.chainKey.index)
        (by simp [l68, l32]), l68,
      ptsTo_append (addr := p + 68#64) (dq := .full)
        (bs1 := keyToBytes32 sc.chainKey.key) (bs2 := leBytes32 sc.chainKey.index)
        (by simp [l32]), l32]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem leBytes128_readSlice {bs : List (BitVec 8)} {k : Nat} (hk : k + 16 ≤ bs.length) :
    leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice bs k 16) 0) =
      leBytes128 (word128OfBytesLE bs k) := by
  have hl : (Carbon.Pure.readSlice bs k 16).length = 16 := Carbon.Pure.readSlice_length hk
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega), Carbon.Pure.leBytes128_word128OfBytesLE hk]
  simp [Carbon.Pure.readSlice]

private theorem leBytes64_readSlice {bs : List (BitVec 8)} {k : Nat} (hk : k + 8 ≤ bs.length) :
    leBytes64 (word64OfBytesLE (Carbon.Pure.readSlice bs k 8) 0) =
      leBytes64 (word64OfBytesLE bs k) := by
  have hl : (Carbon.Pure.readSlice bs k 8).length = 8 := Carbon.Pure.readSlice_length hk
  rw [Carbon.Pure.leBytes64_word64OfBytesLE (by omega), Carbon.Pure.leBytes64_word64OfBytesLE hk]
  simp [Carbon.Pure.readSlice]

set_option maxHeartbeats 400000 in
theorem tr_apply_to_session_state_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (trPtr statePtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (sd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hphys : trApplyPhysNeed ≤ physNeed := by omega)
    (hslots : trApplySlotsNeed ≤ slotsNeed := by omega)
    (hstack : trApplyStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.atomAddr trApplyToSessionStateAtom.id) ctx
      (trApplyToSessionStateSpec m.Heap m.Block trPtr statePtr tr sd
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded trApplyToSessionStateAtom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have hro170 : ctx ⊢ RODataAtomLoaded cst16_off170Atom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCtx; sep_cancel)
  have hcst3b0 : ctx ⊢ ptsTo (pl.atomAddr cst16_off3b0AtomId) .discarded
      LibsignalBinary.Generated.Protocol.cst16_off3b0Atom.bytes :=
    Entails.trans (Entails.trans hro170 (ro_alias_cst16_off3b0 hpl)) (cst16_off3b0_extract pl)
  have hv_sh0 := hpl.no_veneers trApplyToSessionStateAtom.id 0x058
  have hv_al0 := hpl.no_veneers trApplyToSessionStateAtom.id 0x064
  have hv_fr0 := hpl.no_veneers trApplyToSessionStateAtom.id 0x088
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.runtime hrt
  intro rb0 reqStack hsp0 hstack_ge
  dsimp only [trApplyToSessionStateSpec] at hstack_ge
  dsimp only [trApplyPhysNeed, trApplySlotsNeed, trApplyStackNeed] at hphys hslots hstack
  have hstack_req : 224 + max (32 + m.mallocStackNeed) (96 + m.freeStackNeed) ≤ reqStack :=
    Nat.le_trans hstack hstack_ge
  dsimp only [trApplyToSessionStateSpec, TripleRatchetOwn, RatchetStateOwn, SessionStructureOwn]
  sym_open_inv as ⟨padRs, hx0, hx1, hpAvail, hsAvail, htr264, htr176, hpadRs4, hst344⟩
  subst hx0 hx1
  refine Reaches.bupd_left (Entails.trans
    (by sep_frame; exact Entails.rfl : _ ⊢
      (IdentityKeyAt (rb0.x0 + 0xc8#64) .full tr.localIdentityKey ∗
        IdentityKeyAt (rb0.x0 + 0xe8#64) .full tr.remoteIdentityKey) ∗ _)
    (Entails.trans (sepConj_mono_left _ (tr_forget_iks tr htr264)) (bupd_frame_r _ _))) ?_
  sym_stack_alloc 224
  let spFrame := rb0.sp - 224#64
  let stackRem := reqStack - 224
  have hsp_bound : 224 ≤ rb0.sp.toNat := by omega
  have hsp_al : spFrame.toNat % 16 = 0 := by
    dsimp only [spFrame]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)]
    change (rb0.sp.toNat - 224) % 16 = 0; omega
  have hsp104_bnd : spFrame.toNat + 104 ≤ 2 ^ 64 := by
    dsimp only [spFrame]; bv_omega
  have htr18_104 : (rb0.x0 + 0x18#64).toNat + 104 ≤ 2 ^ 64 := by bv_omega
  have hrk32 : (keyToBytes32 tr.ratchet.rootKey).length = 32 := by simp [keyToBytes32]
  have hsplit_sp : ptsToUninit spFrame 224 =
      (ptsToUninit spFrame 104 ∗ ptsToUninit (spFrame + 0x68#64) 24 ∗
        ptsToUninit (spFrame + 0x80#64) 96) := by
    rw [ptsToUninit_add (addr := spFrame) (m := 104) (n := 120) (by decide),
        ptsToUninit_add (addr := spFrame + 104#64) (m := 24) (n := 96) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [Entails.of_eq hsplit_sp]
  have hsplit_sp104 : ptsToUninit spFrame 104 =
      (ptsToUninit spFrame 32 ∗ ptsToUninit (spFrame + 0x20#64) 32 ∗
        ptsToUninit (spFrame + 0x40#64) 32 ∗ ptsToUninit (spFrame + 0x60#64) 8) := by
    rw [ptsToUninit_add (addr := spFrame) (m := 32) (n := 72) (by decide),
        ptsToUninit_add (addr := spFrame + 32#64) (m := 32) (n := 40) (by decide),
        ptsToUninit_add (addr := spFrame + 32#64 + 32#64) (m := 32) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [Entails.of_eq hsplit_sp104]
  have hcopy_and_rk : ∀ (scBs : List (BitVec 8)), scBs.length = 104 →
      (ptsTo spFrame .full scBs ⊢ OptSenderChainAt spFrame .full tr.ratchet.senderChain) →
      (∀ sc, tr.ratchet.senderChain = some sc → scBs = someScBytes sc) →
      Reaches onExit (pl.atomAddr trApplyToSessionStateAtom.id)
        (ctx ∗ regsOwn rb0 ∗ StackBelow spFrame stackRem ∗
          ptsToUninit spFrame 32 ∗ ptsToUninit (spFrame + 0x20#64) 32 ∗
          ptsToUninit (spFrame + 0x40#64) 32 ∗ ptsToUninit (spFrame + 0x60#64) 8 ∗
          ptsToUninit (spFrame + 0x68#64) 24 ∗ ptsToUninit (spFrame + 0x80#64) 96 ∗
          VecProtoChainOwn m.Block rb0.x0 .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
          ptsTo (rb0.x0 + 0x18#64) .full scBs ∗
          ptsTo (rb0.x0 + 0x80#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
          ptsToU64 (rb0.x0 + 0xa0#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
          ptsToU32 (rb0.x0 + 0xa8#64) .full tr.ratchet.previousCounter ∗
          ptsTo (rb0.x0 + 0xac#64) .full padRs ∗
          RustVecU8Own m.Block (rb0.x0 + 0xb0#64) .full tr.pqrState ∗
          ptsToUninit (rb0.x0 + 0xc8#64) 64 ∗
          RustVecU8Own m.Block (rb0.x1 + 0x30#64) .full sd.rootKey ∗
          VecProtoChainOwn m.Block (rb0.x1 + 0x48#64) .full sd.receiverChains ∗
          RustVecU8Own m.Block (rb0.x1 + 0x78#64) .full sd.pqRatchetState ∗
          OptProtoChainOwn m.Block (rb0.x1 + 0x90#64) .full sd.senderChain ∗
          ptsToU32 (rb0.x1 + 0x14c#64) .full sd.previousCounter ∗
          TrSessionFrame m.Block rb0.x1 sd ∗
          m.Heap physAvail slotsAvail)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp reqStack ∗
          (∃ₛ pa sa : Nat,
            ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
            ptsToUninit rb0.x0 264 ∗
            (⌜rb0.x1.toNat + 344 ≤ 2 ^ 64⌝ ∗
              RustVecU8Own m.Block rb0.x1 .full (applyTrProto tr sd).localIdentityPublic ∗
              RustVecU8Own m.Block (rb0.x1 + 0x18#64) .full (applyTrProto tr sd).remoteIdentityPublic ∗
              RustVecU8Own m.Block (rb0.x1 + 0x30#64) .full (applyTrProto tr sd).rootKey ∗
              VecProtoChainOwn m.Block (rb0.x1 + 0x48#64) .full (applyTrProto tr sd).receiverChains ∗
              RustVecU8Own m.Block (rb0.x1 + 0x60#64) .full (applyTrProto tr sd).aliceBaseKey ∗
              RustVecU8Own m.Block (rb0.x1 + 0x78#64) .full (applyTrProto tr sd).pqRatchetState ∗
              OptProtoChainOwn m.Block (rb0.x1 + 0x90#64) .full (applyTrProto tr sd).senderChain ∗
              OptPendingPreKeyOwn m.Block (rb0.x1 + 0xf8#64) .full (applyTrProto tr sd).pendingPreKey ∗
              OptPendingKyberOwn m.Block (rb0.x1 + 0x128#64) .full (applyTrProto tr sd).pendingKyberPreKey ∗
              ptsToU32 (rb0.x1 + 0x148#64) .full (applyTrProto tr sd).sessionVersion ∗
              ptsToU32 (rb0.x1 + 0x14c#64) .full (applyTrProto tr sd).previousCounter ∗
              ptsToU32 (rb0.x1 + 0x150#64) .full (applyTrProto tr sd).remoteRegistrationId ∗
              ptsToU32 (rb0.x1 + 0x154#64) .full (applyTrProto tr sd).localRegistrationId) ∗
            m.Heap pa sa)) := by
    intro scBs hscBs hscStack hscSomeEq
    dsimp only [spFrame] at *
    sym_steps to 0x058
    rw [leBytes128_readSlice (bs := scBs) (k := 0) (by omega),
        leBytes128_readSlice (bs := scBs) (k := 16) (by omega),
        leBytes128_readSlice (bs := scBs) (k := 32) (by omega),
        leBytes128_readSlice (bs := scBs) (k := 48) (by omega),
        leBytes128_readSlice (bs := scBs) (k := 64) (by omega),
        leBytes128_readSlice (bs := scBs) (k := 80) (by omega),
        leBytes64_readSlice (bs := scBs) (k := 96) (by omega)]
    have hj104 := join_copy104_ptsTo (p := rb0.sp - 224#64) (bs := scBs) hsp104_bnd hscBs
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hj104 ⊢
    sep_rw [Entails.of_eq hj104]
    sep_rw [hscStack]
    refine Reaches.bupd_left (Entails.trans
      (by sep_frame; exact Entails.rfl : _ ⊢
        (ptsToU64 (rb0.x0 + 0xa0#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
          ptsToU32 (rb0.x0 + 0xa8#64) .full tr.ratchet.previousCounter ∗
          ptsTo (rb0.x0 + 0xac#64) .full padRs) ∗ _)
      (Entails.trans (sepConj_mono_left _ (tr_forget_rs_tail tr.ratchet padRs htr264 hpadRs4))
        (bupd_frame_r _ _))) ?_
    sym_bind_regs rS0; have hsS0 : SimdCsEq rb0 rS0 := simdCsEq_v8_15 (simdCsEq_refl rb0)
    sym_call hshim
    have hsimd1 := simdCsEq_step hsS0 ‹CalleeSavedPreserved _ _›
    sym_steps to 0x064
    have hp_rk : 1 ≤ (32#64 : BitVec 64).toNat ∧ (32#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
        (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (32#64 : BitVec 64).toNat ∧
        mallocPhysCost (32#64 : BitVec 64).toNat ≤ physAvail ∧
        mallocSlotsCost (32#64 : BitVec 64).toNat ≤ slotsAvail := by
      change 1 ≤ 32 ∧ 32 ≤ MAX_MALLOC_REQ ∧ 1 ≤ 16 ∧ 1 ≤ 32 ∧
        mallocPhysCost 32 ≤ physAvail ∧ mallocSlotsCost 32 ≤ slotsAvail
      exact ⟨by decide, by decide, by decide, by decide, by omega, by omega⟩
    sym_bind_regs rA0; have hsA0 : SimdCsEq rb0 rA0 := simdCsEq_v8_15 hsimd1
    sym_call (rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hrt hm)
    have hsimd2 := simdCsEq_step hsA0 ‹CalleeSavedPreserved _ _›
    let pa1 := physAvail - mallocPhysCost 32
    let sa1 := slotsAvail - mallocSlotsCost 32
    sym_branch hoom0
    · simp only [beq_iff_eq] at hoom0; simp only [hoom0, ne_eq, not_true_eq_false, false_and]
      exact reaches_contradict_false (by sep_cancel)
    · let newRkBuf := rb_ret.x0
      refine reaches_strip_alloc_pure (o := newRkBuf) (n := 32)
        (by sep_frame; exact Entails.rfl) fun hnewRkNe _ hnewRkBnd => ?_
      conv in (RustVecU8Own m.Block (rb0.x1 + 0x30#64) .full sd.rootKey) => dsimp only [RustVecU8Own]
      sym_open_inv as ⟨oldRkCap, oldRkBuf, hrkState24, holdRkLe, holdRk63, holdRkNe, holdRkBnd⟩
      sym_steps to 0x07c
      rw [leBytes128_pair_of_len32 hrk32]
      refine reaches_forget_ptsTo (rb0.x0 + 0x80#64) 32 (by sep_frame; exact Entails.rfl) hrk32 ?_
      refine reaches_merge_uninit (rb0.x0 + 0x80#64) 32 16 (by decide)
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      have hafter_rk : ∀ (rbRk : MachineRegs),
          rbRk.sp = rb0.sp - 224#64 → rbRk.x29 = (rb0.sp - 224#64) + 128#64 →
          rbRk.x19 = rb0.x0 → rbRk.x20 = rb0.x1 → rbRk.x21 = newRkBuf →
          rbRk.x22 = BitVec.zeroExtend 64 tr.ratchet.previousCounter →
          SimdCsEq rb0 rbRk →
          Reaches onExit (pl.atomAddr trApplyToSessionStateAtom.id + 0x08c#64)
            (ctx ∗ regsOwn rbRk ∗ StackBelow (rb0.sp - 224#64) stackRem ∗
              OptSenderChainAt (rb0.sp - 224#64) .full tr.ratchet.senderChain ∗
              ptsToUninit ((rb0.sp - 224#64) + 0x68#64) 24 ∗
              TrSavedStack (rb0.sp - 224#64) rb0 ∗
              VecProtoChainOwn m.Block rb0.x0 .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
              ptsTo (rb0.x0 + 0x18#64) .full scBs ∗
              ptsToUninit (rb0.x0 + 0x80#64) 48 ∗
              RustVecU8Own m.Block (rb0.x0 + 0xb0#64) .full tr.pqrState ∗
              ptsToUninit (rb0.x0 + 0xc8#64) 64 ∗
              ptsTo newRkBuf .full (keyToBytes32 tr.ratchet.rootKey) ∗ m.Block newRkBuf 32 ∗
              ptsToU64 (rb0.x1 + 0x30#64) .full (BitVec.ofNat 64 oldRkCap) ∗
              ptsToU64 (rb0.x1 + 0x38#64) .full oldRkBuf ∗
              ptsToU64 (rb0.x1 + 0x40#64) .full (BitVec.ofNat 64 sd.rootKey.length) ∗
              VecProtoChainOwn m.Block (rb0.x1 + 0x48#64) .full sd.receiverChains ∗
              OptProtoChainOwn m.Block (rb0.x1 + 0x90#64) .full sd.senderChain ∗
              RustVecU8Own m.Block (rb0.x1 + 0x78#64) .full sd.pqRatchetState ∗
              ptsToU32 (rb0.x1 + 0x14c#64) .full sd.previousCounter ∗
              TrSessionFrame m.Block rb0.x1 sd ∗
              m.Heap pa1 sa1)
            (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp reqStack ∗
              (∃ₛ pa sa : Nat,
                ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
                ptsToUninit rb0.x0 264 ∗
                (⌜rb0.x1.toNat + 344 ≤ 2 ^ 64⌝ ∗
                  RustVecU8Own m.Block rb0.x1 .full (applyTrProto tr sd).localIdentityPublic ∗
                  RustVecU8Own m.Block (rb0.x1 + 0x18#64) .full (applyTrProto tr sd).remoteIdentityPublic ∗
                  RustVecU8Own m.Block (rb0.x1 + 0x30#64) .full (applyTrProto tr sd).rootKey ∗
                  VecProtoChainOwn m.Block (rb0.x1 + 0x48#64) .full (applyTrProto tr sd).receiverChains ∗
                  RustVecU8Own m.Block (rb0.x1 + 0x60#64) .full (applyTrProto tr sd).aliceBaseKey ∗
                  RustVecU8Own m.Block (rb0.x1 + 0x78#64) .full (applyTrProto tr sd).pqRatchetState ∗
                  OptProtoChainOwn m.Block (rb0.x1 + 0x90#64) .full (applyTrProto tr sd).senderChain ∗
                  OptPendingPreKeyOwn m.Block (rb0.x1 + 0xf8#64) .full (applyTrProto tr sd).pendingPreKey ∗
                  OptPendingKyberOwn m.Block (rb0.x1 + 0x128#64) .full (applyTrProto tr sd).pendingKyberPreKey ∗
                  ptsToU32 (rb0.x1 + 0x148#64) .full (applyTrProto tr sd).sessionVersion ∗
                  ptsToU32 (rb0.x1 + 0x14c#64) .full (applyTrProto tr sd).previousCounter ∗
                  ptsToU32 (rb0.x1 + 0x150#64) .full (applyTrProto tr sd).remoteRegistrationId ∗
                  ptsToU32 (rb0.x1 + 0x154#64) .full (applyTrProto tr sd).localRegistrationId) ∗
                m.Heap pa sa)) := by
        intro rbRk r_sp r_29 r_19 r_20 r_21 r_22 hsimdRk
        have hrRk : rbRk =
            { rbRk with sp := rb0.sp - 224#64, x29 := (rb0.sp - 224#64) + 128#64,
                        x19 := rb0.x0, x20 := rb0.x1, x21 := newRkBuf,
                        x22 := BitVec.zeroExtend 64 tr.ratchet.previousCounter } := by
          cases rbRk; dsimp only at r_sp r_29 r_19 r_20 r_21 r_22 ⊢
          rw [r_sp, r_29, r_19, r_20, r_21, r_22]
        rw [hrRk]
        have hpack_newRk :
            (ptsToU64 (rb0.x1 + 0x30#64) .full 32#64 ∗
              ptsToU64 (rb0.x1 + 0x38#64) .full newRkBuf ∗
              ptsToU64 (rb0.x1 + 0x40#64) .full 32#64 ∗
              ptsTo newRkBuf .full (keyToBytes32 tr.ratchet.rootKey) ∗ m.Block newRkBuf 32) ⊢
            RustVecU8Own m.Block (rb0.x1 + 0x30#64) .full (keyToBytes32 tr.ratchet.rootKey) := by
          dsimp only [RustVecU8Own]
          refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) 32)
          refine Entails.trans ?_ (sepExists_intro _ newRkBuf)
          rw [pure_eq_emp ⟨hrkState24, by simp [hrk32], by decide, hnewRkNe, hnewRkBnd⟩,
            emp_sepConj, hrk32]
          simp only [BitVec.add_assoc, BitVec.reduceAdd, show ¬(32 = 0) by decide, ↓reduceIte,
            Nat.sub_self, ptsToUninit_zero, emp_sepConj]; sep_frame
        have hreq_add : 224 + stackRem = reqStack := by dsimp [stackRem]; omega
        let TailFrame : SepProp :=
          RustVecU8Own m.Block (rb0.x1 + 0x30#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
          ptsToU32 (rb0.x1 + 0x14c#64) .full tr.ratchet.previousCounter ∗
          TrSessionFrame m.Block rb0.x1 sd
        cases hsc_case : tr.ratchet.senderChain with
        | none =>
          dsimp only [OptSenderChainAt]
          sym_open_inv as ⟨scTail, _, hscTail100⟩
          sym_steps to 0x0d0
          sep_rw [hpack_newRk]
          refine reaches_forget_ptsTo (rb0.x0 + 0x18#64) 104
            (by sep_frame; exact Entails.rfl) hscBs ?_
          refine reaches_merge_uninit (rb0.x0 + 0x18#64) 104 48 (by decide)
            (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_ptsTo (rb0.sp - 224#64) 4
            (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) (by simp) ?_
          refine reaches_forget_ptsTo ((rb0.sp - 224#64) + 4#64) 100
            (by sep_frame; exact Entails.rfl) hscTail100 ?_
          refine reaches_merge_uninit (rb0.sp - 224#64) 4 100 (by decide)
            (by sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit (rb0.sp - 224#64) 104 24 (by decide)
            (by sep_frame; exact Entails.rfl) ?_
          sym_bind_regs rbAtD0
          have hdrop_sc := tr_apply_drop_old_sc m sd.senderChain (rb0.sp - 224#64) stackRem
            rb0 rbAtD0 pa1 sa1 vecNoneNicheWord rbAtD0.x22 rbAtD0.x23 rbAtD0.x24 rbAtD0.x25 rbAtD0.x28
            hpl hcode hdrop hrt hm hst344 hsp_al (by omega)
            rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimdRk)
          refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hdrop_sc ?_
          sym_open_inv as ⟨rbAt120, t_sp, t_29, t_19, t_20, t_21, t_22, t_23, t_24, t_25, t_28, hsimd120⟩
          have hwand_none : ∀ ckPad : List (BitVec 8), ckPad.length = 4 →
              (emp ∗ NewScWords rb0.x1 vecNoneNicheWord rbAtD0.x22 rbAtD0.x23 rbAtD0.x24 rbAtD0.x25
                (BitVec.truncate 32 rbAtD0.x28) ckPad) ⊢
              OptProtoChainOwn m.Block (rb0.x1 + 0x90#64) .full
                (tr.ratchet.senderChain.map .ofSenderChain) := by
            intro ckPad hckPad
            rw [hsc_case]; exact pack_none_sc_words hst344 hckPad
          have htail := tr_apply_tail_120 m tr sd.receiverChains sd.pqRatchetState
            (rb0.sp - 224#64) stackRem rb0 rbAt120 pa1 sa1
            vecNoneNicheWord rbAtD0.x22 rbAtD0.x23 rbAtD0.x24 rbAtD0.x25 rbAtD0.x28 emp
            hpl hcode hcst3b0 hdrop hrt hm hst344 rfl hsp_bound hsp_al (by omega) hwand_none
            t_sp t_29 t_19 t_20 t_21 t_22 t_23 t_24 t_25 t_28 hsimd120
          rw [hreq_add] at htail
          have htailF : Reaches onExit (pl.atomAddr trApplyToSessionStateAtom.id + 0x120#64) _ _ :=
            ReachesAt.frame TailFrame htail
          refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ htailF)
          · dsimp only [TailFrame, ptsToU32]; sep_frame
          · intro pc'
            refine sepConj_mono_right _ ?_
            rw [sepExists_sepConj_left]
            refine sepExists_mono fun rb' => ?_
            simp only [sepConj_assoc]
            refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
            refine Entails.trans ?_ (sepExists_intro (fun pa => ∃ₛ sa, _) pa1)
            refine Entails.trans ?_ (sepExists_intro _ sa1)
            rw [pure_eq_emp ⟨by dsimp [pa1]; omega, by dsimp [sa1]; omega⟩, emp_sepConj,
              pure_eq_emp hst344, emp_sepConj]
            dsimp only [TailFrame, TrSessionFrame, applyTrProto]; rw [hsc_case]; sep_frame
        | some sc =>
          dsimp only [OptSenderChainAt]
          sym_open_inv as ⟨_⟩
          sym_steps to 0x0a8
          sep_rw [hpack_newRk]
          rw [hscSomeEq sc hsc_case, split_someScBytes sc htr18_104]
          refine reaches_forget_ptsTo (rb0.x0 + 0x18#64) 68
            (by sep_frame; exact Entails.rfl)
            (by simp [sc.ratchetKey.publicKey.bytes.toList_length,
                  sc.ratchetKey.privateKey.bytes.toList_length]) ?_
          refine reaches_forget_ptsTo ((rb0.x0 + 0x18#64) + 0x64#64) 4
            (by sep_frame; exact Entails.rfl) (by simp) ?_
          refine reaches_merge_uninit (rb0.x0 + 0x7c#64) 4 48 (by decide)
            (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          have hpack_sp_sc :
              (ptsToU32 (rb0.sp - 224#64) .full 1#32 ∗
                KeyPairAt ((rb0.sp - 224#64) + 4#64) .full sc.ratchetKey ∗
                ChainKeyAt ((rb0.sp - 224#64) + 0x44#64) .full sc.chainKey) ⊢
              OptSenderChainAt (rb0.sp - 224#64) .full (some sc) := by
            dsimp only [OptSenderChainAt]
            rw [pure_eq_emp hsp104_bnd, emp_sepConj]; sep_frame
          sep_rw [hpack_sp_sc]
          sym_bind_regs rbAtA8
          have hsome := tr_apply_some_sc m tr sc sd.senderChain sd.receiverChains sd.pqRatchetState
            (rb0.sp - 224#64) stackRem rb0 rbAtA8 pa1 sa1 hsc_case
            hpl rt hcode hcst3b0 hcore hdrop hrt hm htr264 hst344 rfl hsp_bound hsp_al
            (by omega) (by omega) (by dsimp [pa1]; omega) (by dsimp [sa1]; omega)
            rfl rfl rfl rfl (simdCsEq_v8_15 hsimdRk)
          rw [hreq_add] at hsome
          have hsomeF : Reaches onExit (pl.atomAddr trApplyToSessionStateAtom.id + 0x0a8#64) _ _ :=
            ReachesAt.frame TailFrame hsome
          refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hsomeF)
          · dsimp only [TailFrame, ptsToU32]; sep_frame
          · intro pc'
            refine sepConj_mono_right _ ?_
            rw [sepExists_sepConj_left]
            refine sepExists_mono fun rb' => ?_
            simp only [sepConj_assoc]
            refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
            rw [sepExists_sepConj_left]
            refine sepExists_mono fun pa' => ?_
            rw [sepExists_sepConj_left]
            refine sepExists_mono fun sa' => ?_
            simp only [sepConj_assoc]
            refine pure_sepConj_elim_left fun ⟨hpa', hsa'⟩ => ?_
            rw [pure_eq_emp ⟨by dsimp [pa1] at hpa'; omega, by dsimp [sa1] at hsa'; omega⟩,
              emp_sepConj, pure_eq_emp hst344, emp_sepConj]
            dsimp only [TailFrame, TrSessionFrame, applyTrProto]; rw [hsc_case]; sep_frame
      by_cases holdRk0 : oldRkCap = 0
      · subst holdRk0; simp only [↓reduceIte]
        sym_branch hrk_br
        sym_bind_regs rbRk
        exact Reaches.mono_pre (by dsimp only [TrSavedStack, ptsToU64]; sep_frame)
          (hafter_rk rbRk rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd2))
      · simp only [holdRk0, ↓reduceIte]
        sym_branch hrk_br
        · exfalso; exact holdRk0 ((ofNat64_eq_zero_iff (by omega)).mp hrk_br)
        · refine reaches_forget_vec_data oldRkBuf oldRkCap sd.rootKey holdRkLe (by omega)
            (by sep_frame; exact Entails.rfl) ?_
          sym_steps
          sym_bind_regs rF0; have hsF0 : SimdCsEq rb0 rF0 := simdCsEq_v8_15 hsimd2
          sym_call (dealloc_no_refund_in_runtime_ctx m oldRkBuf oldRkCap pa1 sa1 hpl hrt hm)
          have hcs0 := ‹CalleeSavedPreserved _ _›
          have hsimd3 := simdCsEq_step hsF0 hcs0
          sym_bind_regs rbRk
          exact Reaches.mono_pre (by dsimp only [TrSavedStack, ptsToU64]; sep_frame)
            (hafter_rk rbRk rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd3))
  cases hsc_init : tr.ratchet.senderChain with
  | none =>
    conv in (OptSenderChainAt (rb0.x0 + 0x18#64) .full _) => dsimp only [OptSenderChainAt]
    sym_open_inv as ⟨tailInit, _, htailInit⟩
    have hjoin_none : (ptsToU32 (rb0.x0 + 0x18#64) .full 0#32 ∗
        ptsTo ((rb0.x0 + 0x18#64) + 4#64) .full tailInit) =
        ptsTo (rb0.x0 + 0x18#64) .full (leBytes32 0#32 ++ tailInit) := by
      dsimp only [ptsToU32]
      have hm_app := (ptsTo_append (addr := rb0.x0 + 0x18#64) (dq := .full)
        (bs1 := leBytes32 0#32) (bs2 := tailInit) (by simp [htailInit])).symm
      simpa using hm_app
    sep_rw [Entails.of_eq hjoin_none]
    have hsc_sp : ptsTo spFrame .full (leBytes32 0#32 ++ tailInit) ⊢
        OptSenderChainAt spFrame .full tr.ratchet.senderChain := by
      rw [hsc_init]; dsimp only [OptSenderChainAt, ptsToU32]
      rw [ptsTo_append (addr := spFrame) (dq := .full) (bs1 := leBytes32 0#32) (bs2 := tailInit)
        (by simp [htailInit])]
      simp only [show (leBytes32 0#32).length = 4 by simp]
      refine Entails.trans ?_ (sepExists_intro _ tailInit)
      rw [pure_eq_emp ⟨hsp104_bnd, htailInit⟩, emp_sepConj]; sep_frame
    refine Reaches.mono_pre (by dsimp only [TrSessionFrame]; sep_frame)
      (hcopy_and_rk (leBytes32 0#32 ++ tailInit) (by simp [htailInit])
        hsc_sp (fun sc h => by rw [hsc_init] at h; cases h))
  | some sc =>
    conv in (OptSenderChainAt (rb0.x0 + 0x18#64) .full _) =>
      rw [optSenderChain_some_eq sc htr18_104]
    have hsc_sp : ptsTo spFrame .full (someScBytes sc) ⊢
        OptSenderChainAt spFrame .full tr.ratchet.senderChain := by
      rw [hsc_init, optSenderChain_some_eq sc hsp104_bnd]
      exact Entails.rfl
    refine Reaches.mono_pre (by dsimp only [TrSessionFrame]; sep_frame)
      (hcopy_and_rk (someScBytes sc) (someScBytes_len sc)
        hsc_sp (fun sc' h => by rw [hsc_init] at h; injection h with h'; subst h'; rfl))

theorem tr_apply_to_session_state_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (trPtr statePtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (sd : ProtoSessionData)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl) (rt : RuntimeSatisfiesModule pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hphys : trApplyPhysNeed ≤ physNeed := by omega)
    (hslots : trApplySlotsNeed ≤ slotsNeed := by omega)
    (hstack : trApplyStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.symAddr trApplyToSessionStateSym) ctx
      (trApplyToSessionStateSpec m.Heap m.Block trPtr statePtr tr sd
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  dsimp only [trApplyToSessionStateSym]
  rw [hpl.sym_39]
  exact tr_apply_to_session_state_atom_ok m trPtr statePtr tr sd
    physAvail slotsAvail physNeed slotsNeed stackNeed hpl rt hcore hsess hrat hdrop hrt hm
    hphys hslots hstack

end LibsignalBinary.Proofs.Protocol.TripleRatchet3
