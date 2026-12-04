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
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet4 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet7 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet10a -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionBuild1
import LibsignalBinary.Proofs.Protocol.SessionBuild3
import LibsignalBinary.Proofs.Protocol.TripleRatchet6
import LibsignalBinary.Proofs.Protocol.TripleRatchet10
import LibsignalBinary.Proofs.Protocol.TripleRatchet11a
import LibsignalBinary.Proofs.Protocol.TripleRatchet11d
import LibsignalBinary.Proofs.Protocol.TripleRatchet11e1
import LibsignalBinary.Proofs.Protocol.TripleRatchet11e

/-!
# `TripleRatchet::from_session_state` Entry & Top-Level Contracts (`Protocol.TripleRatchet11`, `P117`)

Completes `0-sorry` verification of `P117` (`TripleRatchet::from_session_state`, `0x268954`,
`hpl.sym_38`) across entry validation (`+0x000 .. +0x108`) and top-level `AbiCallOk` contracts
(`tr_from_session_state_of_exact_remote_ik_atom_ok`, `tr_from_session_state_atom_ok`,
`tr_from_session_state_sym_ok`, `tr_from_session_state_of_remote_ik_spec_sym_ok`), and re-exports
the pure models, soundness lemmas, and canonical `AbiSpec` from `TripleRatchet10a` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.TripleRatchet11

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp
  SepPersistent Entails Reaches regsOwn emp ptsTo ptsToU8 ptsToU64 ptsToUninit
  ptsToUninit_add sepExists_intro emp_sepConj)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.LibsignalSession (ReceiverChain TripleRatchet SignalProtocolError)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym ProtocolPlacementCore
  ProtocolCoreCtx ProtocolAllocDropCtx ProtocolSessionCtx ProtocolRatchetPqxdhCtx
  ProtocolMergedRoCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own
  VecProtoMessageKeyOwn OptProtoChainKeyOwn ProtoChainOwn VecProtoChainOwn
  OptProtoChainOwn ProtoSessionData SessionStructureOwn PublicKeyAt
  OptSenderChainAt TripleRatchetResultOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (decodeIdentityKey RemoteIkResultOwn
  sessionStateRemoteIkSpec)
open LibsignalBinary.Proofs.Protocol.CoreCurve (curveKeyPairDecode CurvePubKeyResultOwn
  publicKeyDeserializeSpec_frameX16 publicKeyDeserializeSpec_frameX30
  public_key_deserialize_sym_ok)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp reaches_forget_ptsTo
  reaches_mat_uninit reaches_merge_uninit ptsToU64_pair_eq
  SimdCsEq simdCsEq_refl simdCsEq_v8_15 simdCsEq_step)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (list_len32_expand
  zext64_trunc8 trunc32_zext64 le32_w32 le64_w64 deser_cases vec_slice_borrow)
open LibsignalBinary.Proofs.Protocol.SessionBuild3 (session_state_remote_ik_exact_sym_ok)
open LibsignalBinary.Proofs.Protocol.TripleRatchet1 (trFromSessionStateAtom
  trFromSessionStateSym)
open LibsignalBinary.Proofs.Protocol.TripleRatchet4 (protoSenderChainDecode protoRemoteIkDecode
  RemoteIkExactResultOwn sessionStateRemoteIkExactSpec reaches_forget_ptsTo_merge)
open LibsignalBinary.Proofs.Protocol.TripleRatchet6 (join_pts)
open LibsignalBinary.Proofs.Protocol.TripleRatchet7 (sessionStateRemoteIkSym)
open LibsignalBinary.Proofs.Protocol.TripleRatchet10a (protoReceiverChainDecode?
  ProtoReceiverChainsWf protoOptSenderChainDecode trMaxForwardJumps trExtract trSessionAfter
  trFromPhysNeed trFromSlotsNeed trFromStackNeed trFromSessionStateSpec
  cst16_off3a0_ptsTo TrFromSavedStack pack_empty_vec_chain)
open LibsignalBinary.Proofs.Protocol.TripleRatchet10 (tr_err_pre_pq_0cc)
open LibsignalBinary.Proofs.Protocol.TripleRatchet11a (VecProtoChainHeap)
open LibsignalBinary.Proofs.Protocol.TripleRatchet11d (assembledSc104 pack_sc_none)
open LibsignalBinary.Proofs.Protocol.TripleRatchet11e1 (TrEntrySessRest
  tr_entry_sess_open tr_entry_sess_close pack_vec_chain_sp repack_vec_u8_hdr tr_join_common_108)
open LibsignalBinary.Proofs.Protocol.TripleRatchet11e (tr_sender_some_268)
open LibsignalBinary.Generated.Protocol (cst16_off120Atom cst16_off3a0AtomId)

-- Re-export `TripleRatchet10a` pure models, soundness lemmas, budgets, & canonical `AbiSpec`
export LibsignalBinary.Proofs.Protocol.TripleRatchet10a (
  protoMessageKeyDecode? protoMessageKeyDecode_ofGenerator
  protoReceiverChainDecode? protoReceiverChainDecode_ofReceiverChain
  filterMap_protoReceiverChainDecode_ofReceiverChain
)
export LibsignalBinary.Proofs.Protocol.TripleRatchet10a (
  ProtoReceiverChainsWf map_ofReceiverChain_filterMap protoReceiverChainsWf_ofSession
  protoOptSenderChainDecode protoOptSenderChainDecode_ofSenderChain
)
export LibsignalBinary.Proofs.Protocol.TripleRatchet10a (
  trMaxForwardJumps trExtract trSessionAfter tr_session_after_eq
  trExtract_ofSession
)
export LibsignalBinary.Proofs.Protocol.TripleRatchet10a (
  trSessionAfter_ofSession trExtract_maxForwardJumps trExtract_chainsOk
  trFromPhysNeed trFromSlotsNeed
)
export LibsignalBinary.Proofs.Protocol.TripleRatchet10a (
  trFromStackNeed trFromSessionStateSpec
  trFromSessionStateSpec_frameX16 trFromSessionStateSpec_frameX30
)

@[simp] theorem protoReceiverChainsWf_nil : ProtoReceiverChainsWf [] :=
  ⟨[], rfl⟩

@[simp] theorem protoReceiverChainsWf_map_ofReceiverChain (rcs : List ReceiverChain) :
    ProtoReceiverChainsWf (rcs.map .ofReceiverChain) :=
  ⟨rcs, rfl⟩

attribute [local simp]
  publicKeyDeserializeSpec_frameX16 publicKeyDeserializeSpec_frameX30

local macro "forget_ptsTo_merge" p:term:max p2:term:max m:term:max n:term:max : tactic =>
  `(tactic|
    refine reaches_forget_ptsTo_merge $p $p2 $m $n (by bv_omega) (by decide) ?_
      (by sep_frame; exact Entails.rfl) ?_ <;> [simp; skip])

local macro "merge_uninit_at" p:term:max p2:term:max m:term:max n:term:max : tactic =>
  `(tactic|
    refine reaches_merge_uninit $p $m $n (by decide)
      (by rw [show $p + BitVec.ofNat 64 $m = $p2 by bv_omega]; sep_frame; exact Entails.rfl) ?_)

private theorem le128_append64 (hi lo : BitVec 64) :
    leBytes128 (hi ++ lo) = leBytes64 lo ++ leBytes64 hi := by
  have hlo : BitVec.extractLsb' 0 64 (hi ++ lo) = lo := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    simp [-BitVec.getLsbD_eq_getElem, hi']; rw [BitVec.getLsbD_append]; simp [hi']
  have hhi : BitVec.extractLsb' 64 64 (hi ++ lo) = hi := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    simp [-BitVec.getLsbD_eq_getElem, hi']; rw [BitVec.getLsbD_append]
    simp [show ¬(64 + i < 64) by omega]
  dsimp only [leBytes128]; rw [hlo, hhi]

set_option maxHeartbeats 280000 in
private theorem tr_step_050_to_088 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (sp statePtr sretPtr bufRk scHeadWord : BitVec 64) (rkKey : List (BitVec 8))
    (selfSession : Bool) (dead : SepProp) (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded trFromSessionStateAtom pl)
    (hrk32 : rkKey.length = 32) (hbufRk_bnd : bufRk.toNat + 32 ≤ 2 ^ 64)
    (hsp_al : sp.toNat % 16 = 0) (hsp_top : sp.toNat + 496 ≤ 2 ^ 64)
    (e_sp : rb.sp = sp) (e_29 : rb.x29 = sp + 0x190#64) (e_0 : rb.x0 = statePtr)
    (e_1 : (rb.x1.truncate 32 != 0#32) = selfSession)
    (e_19 : rb.x19 = sretPtr) (e_23 : rb.x23 = sp + 0x138#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r88 : MachineRegs,
      r88 = { r88 with
        sp := sp, x29 := sp + 0x190#64, x0 := statePtr, x19 := sretPtr
        x20 := sp + 0x28#64, x23 := sp + 0x138#64
        pstate := Carbon.addPState scHeadWord 1#64 } →
      (r88.x1.truncate 32 != 0#32) = selfSession →
      leBytes64 r88.x21 = (rkKey.drop 15 |>.take 8) →
      leBytes64 r88.x22 = (rkKey.drop 7 |>.take 8) →
      SimdCsEq rb0 r88 →
      Reaches onExit (pl.atomAddr trFromSessionStateAtom.id + 0x88#64)
        (ctx ∗ regsOwn r88 ∗
          ptsTo (sp + 0x108#64) .full (rkKey.drop 23 |>.take 8) ∗
          ptsTo (sp + 0x110#64) .full (rkKey.drop 31 |>.take 1) ∗
          ptsTo (sp + 0x118#64) .full (rkKey.take 7) ∗
          ptsTo (statePtr + 0x38#64) .full (leBytes64 bufRk) ∗
          ptsTo (statePtr + 0x90#64) .full (leBytes64 scHeadWord) ∗
          ptsTo bufRk .full rkKey ∗ dead) post) :
    Reaches onExit (pl.atomAddr trFromSessionStateAtom.id + 0x50#64)
      (ctx ∗ regsOwn rb ∗
        ptsToUninit (sp + 0x108#64) 8 ∗ ptsToUninit (sp + 0x110#64) 1 ∗ ptsToUninit (sp + 0x118#64) 7 ∗
        ptsTo (statePtr + 0x38#64) .full (leBytes64 bufRk) ∗
        ptsTo (statePtr + 0x90#64) .full (leBytes64 scHeadWord) ∗
        ptsTo bufRk .full rkKey ∗ dead) post := by
  have _ := hbufRk_bnd; have _ := hsp_al; have _ := hsp_top
  rcases list_len32_expand hrk32 with
    ⟨rk0, rk1, rk2, rk3, rk4, rk5, rk6, rk7, rk8, rk9, rk10, rk11, rk12, rk13, rk14, rk15,
     rk16, rk17, rk18, rk19, rk20, rk21, rk22, rk23, rk24, rk25, rk26, rk27, rk28, rk29, rk30, rk31, hrk_eq⟩
  refine reaches_mat_uninit (sp + 0x118#64) 7 (by sep_frame; exact Entails.rfl) fun u118 hu118 => ?_
  rcases u118 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> simp at hu118
  have hr : rb = { rb with sp := sp, x29 := sp + 0x190#64, x0 := statePtr, x19 := sretPtr, x23 := sp + 0x138#64 } := by
    cases rb; dsimp only at e_sp e_29 e_0 e_19 e_23 ⊢; rw [e_sp, e_29, e_0, e_19, e_23]
  rw [hr]; conv in (ptsTo bufRk .full _) => rw [hrk_eq]
  sym_steps to 0x78
  conv in (ptsTo (sp + 0x118#64) .full _) =>
    arg 3; dsimp only [Carbon.Pure.readSlice, List.drop, List.take]
    simp only [trunc32_zext64, le32_w32]
    dsimp only [Carbon.Pure.writeSlice, List.length_cons, List.length_nil,
      List.drop, List.take, List.cons_append, List.nil_append]
  sym_steps to 0x88
  conv in (ptsTo (sp + 0x118#64) .full _) =>
    arg 3; dsimp only [Carbon.Pure.readSlice, List.drop, List.take]
    simp only [trunc32_zext64, le32_w32]
    dsimp only [Carbon.Pure.writeSlice, List.length_cons, List.length_nil,
      List.drop, List.take, List.cons_append, List.nil_append]
  conv in (ptsTo (sp + 0x108#64) .full _) =>
    (try dsimp only [Carbon.Pure.readSlice, List.drop, List.take]); rw [le64_w64]
  conv in (ptsTo (sp + 0x110#64) .full _) => simp only [zext64_trunc8]
  conv in (ptsTo bufRk .full _) => rw [← hrk_eq]
  have h108_eq : [rk23, rk24, rk25, rk26, rk27, rk28, rk29, rk30] = (rkKey.drop 23 |>.take 8) := by rw [hrk_eq]; rfl
  have h110_eq : ([rk31] : List (BitVec 8)) = (rkKey.drop 31 |>.take 1) := by rw [hrk_eq]; rfl
  have h118_eq : [rk0, rk1, rk2, rk3, rk4, rk5, rk6] = (rkKey.take 7) := by rw [hrk_eq]; rfl
  conv in (ptsTo (sp + 0x108#64) .full _) => rw [h108_eq]
  conv in (ptsTo (sp + 0x110#64) .full _) => rw [h110_eq]
  conv in (ptsTo (sp + 0x118#64) .full _) => rw [h118_eq]
  sym_bind_regs r88
  exact Reaches.mono_pre (by sep_frame)
    (hk r88 rfl e_1
      (by dsimp only [r88, Carbon.Pure.readSlice, List.drop, List.take]; rw [le64_w64, hrk_eq]; rfl)
      (by dsimp only [r88, Carbon.Pure.readSlice, List.drop, List.take]; rw [le64_w64, hrk_eq]; rfl)
      (simdCsEq_v8_15 hsimd))

/-! ## 1. Post-`deserialize` Error Exit `+0x0a4 .. +0x0bc -> +0x0cc` -/

private theorem tr_deser_err_0a4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sd : ProtoSessionData)
    (rcCap : Nat) (rcBuf : BitVec 64)
    (reqStack physAvail slotsAvail physNeed slotsNeed : Nat)
    (rb0 rb : MachineRegs)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded trFromSessionStateAtom pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcst3a0 : ctx ⊢ ptsTo (pl.atomAddr cst16_off3a0AtomId) .discarded cst16_off120Atom.bytes)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsret_al : rb0.x8.toNat % 8 = 0) (hsret264 : rb0.x8.toNat + 264 ≤ 2 ^ 64)
    (hrk32 : sd.rootKey.length = 32)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bound : 496 ≤ rb0.sp.toNat)
    (hstack_req : trFromStackNeed m ≤ reqStack)
    (e_sp : rb.sp = rb0.sp - 496#64) (e_29 : rb.x29 = rb0.sp - 496#64 + 0x190#64)
    (e_19 : rb.x19 = rb0.x8) (hsimd : SimdCsEq rb0 rb) :
    let sp := rb0.sp - 496#64
    Reaches onExit (pl.atomAddr trFromSessionStateAtom.id + 0xa4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp (reqStack - 496) ∗
        ptsToUninit sp 40 ∗ ptsTo (sp + 0x28#64) .full [1#8] ∗
        ptsToUninit (sp + 0x29#64) 39 ∗ ptsToUninit (sp + 0x50#64) 184 ∗
        ptsTo (sp + 0x108#64) .full (sd.rootKey.drop 23 |>.take 8) ∗
        ptsTo (sp + 0x110#64) .full (sd.rootKey.drop 31 |>.take 1) ∗
        ptsToUninit (sp + 0x111#64) 7 ∗
        ptsTo (sp + 0x118#64) .full (sd.rootKey.take 7) ∗
        ptsToUninit (sp + 0x11f#64) 49 ∗
        ptsTo (sp + 0x150#64) .full (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf) ∗
        ptsTo (sp + 0x160#64) .full (leBytes64 (BitVec.ofNat 64 sd.receiverChains.length)) ∗
        ptsToUninit (sp + 0x168#64) 40 ∗
        VecProtoChainHeap m.Block rcCap rcBuf sd.receiverChains ∗
        TrFromSavedStack sp rb0 ∗ ptsToUninit rb0.x8 264 ∗
        SessionStructureOwn m.Block rb0.x0 .full { sd with receiverChains := [] } ∗
        m.Heap physAvail slotsAvail)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp reqStack ∗
        (∃ₛ pa sa : Nat,
          ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
          TripleRatchetResultOwn m.Block rb0.x8 .full
            (.error (.invalidSessionStructure .missingSenderChain)) ∗
          SessionStructureOwn m.Block rb0.x0 .full { sd with receiverChains := [] } ∗
          m.Heap pa sa)) := by
  intro sp
  have hsp16 : sp.toNat % 16 = 0 := by dsimp only [sp]; bv_omega
  have hsp_top : sp.toNat + 496 ≤ 2 ^ 64 := by dsimp only [sp]; bv_omega
  have _ := hsp_top
  have hr : rb = { rb with sp := sp, x29 := sp + 0x190#64, x19 := rb0.x8 } := by
    cases rb; dsimp only at e_sp e_29 e_19 ⊢; rw [e_sp, e_29, e_19]
  rw [hr]
  sym_steps to 0xac; sym_branch _hne_des; sym_steps to 0xcc
  have hp150 := pack_vec_chain_sp m.Block sp 0x150#64 rcCap rcBuf sd.receiverChains (by bv_omega)
  rw [show sp + 0x150#64 + 0x10#64 = sp + 0x160#64 by bv_omega] at hp150
  sep_rw [hp150]
  forget_ptsTo_merge (sp + 0x28#64) (sp + 0x29#64) 1 39
  merge_uninit_at (sp + 0x28#64) (sp + 0x50#64) 40 184
  refine reaches_forget_ptsTo (sp + 0x118#64) 7 (by sep_frame; exact Entails.rfl) (by simp [hrk32]) ?_
  merge_uninit_at (sp + 0x118#64) (sp + 0x11f#64) 7 49
  merge_uninit_at (sp + 0x111#64) (sp + 0x118#64) 7 56
  refine reaches_forget_ptsTo (sp + 0x110#64) 1 (by sep_frame; exact Entails.rfl) (by simp [hrk32]) ?_
  merge_uninit_at (sp + 0x110#64) (sp + 0x111#64) 1 63
  refine reaches_forget_ptsTo (sp + 0x108#64) 8 (by sep_frame; exact Entails.rfl) (by simp [hrk32]) ?_
  merge_uninit_at (sp + 0x108#64) (sp + 0x110#64) 8 64
  merge_uninit_at (sp + 0x28#64) (sp + 0x108#64) 224 72
  merge_uninit_at sp (sp + 0x28#64) 40 296
  sym_bind_regs rErr
  exact Reaches.mono_pre (by sep_frame)
    (tr_err_pre_pq_0cc m { sd with receiverChains := [] } sd.receiverChains .missingSenderChain
      reqStack physAvail slotsAvail physNeed slotsNeed rb0 rErr
      hpl hcode hdrop hcst3a0 hrt hm hsret_al hsret264 hsp_al hsp_bound
      (by unfold trFromStackNeed at hstack_req; omega) rfl rfl rfl (simdCsEq_v8_15 hsimd))

/-! ## 2. Entry `+0x000 .. +0x108` & Top-Level `AbiCallOk` Contracts (`P117`) -/

set_option maxHeartbeats 380000 in
/-- Entry `+0x000 .. +0x108` & full `AbiCallOk` for `P117` (`trFromSessionStateAtom`) parameterized
by exact `SessionState::remote_identity_key`. -/
theorem tr_from_session_state_of_exact_remote_ik_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr statePtr : BitVec 64)
    (sd : ProtoSessionData) (selfSession : Bool)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl) (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hRemoteIk : ∀ remSret : BitVec 64,
      AbiCallOk onExit (pl.symAddr sessionStateRemoteIkSym) ctx
        (sessionStateRemoteIkExactSpec pl m.Block remSret statePtr .full (trSessionAfter sd) 176))
    (hrcs : (∃ tr, trExtract sd selfSession = .ok tr) → ProtoReceiverChainsWf sd.receiverChains := by
      intro _; simp)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide)
    (hphys : trFromPhysNeed ≤ physNeed := by omega)
    (hslots : trFromSlotsNeed ≤ slotsNeed := by omega)
    (hstack : trFromStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.atomAddr trFromSessionStateAtom.id) ctx
      (trFromSessionStateSpec m.Heap m.Block trExtract trSessionAfter
        sretPtr statePtr sd selfSession physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  have _ := hphys; have _ := hslots
  have hcode : ctx ⊢ CodeAtomLoaded trFromSessionStateAtom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have hcst3a0 : ctx ⊢ ptsTo (pl.atomAddr cst16_off3a0AtomId) .discarded cst16_off120Atom.bytes :=
    Entails.trans hro (Entails.trans (by unfold ProtocolMergedRoCtx; sep_cancel) (cst16_off3a0_ptsTo hpl))
  have hv0a0 := hpl.no_veneers trFromSessionStateAtom.id 0xa0
  intro rb0 reqStack hsp_al hstack_req
  have hstack_need : trFromStackNeed m ≤ reqStack := Nat.le_trans hstack hstack_req
  have hreq496 : 496 ≤ reqStack := by unfold trFromStackNeed at hstack_need; omega
  have _ := hreq496
  dsimp only [trFromSessionStateSpec]
  sym_open_inv as ⟨hx8, hx0, hself, hsret_al, hsret264, _hpn, _hsln⟩
  subst hx8 hx0
  sep_rw [tr_entry_sess_open m.Block rb0.x0 sd]
  sym_open_inv as ⟨hsd344⟩
  sym_stack_alloc 496
  have hsp_bound : 496 ≤ rb0.sp.toNat := ‹496 ≤ rb0.sp.toNat›
  sym_steps to 0x4
  set sp := rb0.sp - 496#64
  have hsp16 : sp.toNat % 16 = 0 := by dsimp only [sp]; bv_omega
  have hsp_top : sp.toNat + 496 ≤ 2 ^ 64 := by dsimp only [sp]; bv_omega
  have _ := hsp_top
  stack_frame split sp [336, 16, 8, 40, 16, 16, 16, 16, 16, 16]
  conv in (RustVecU8Own m.Block (rb0.x0 + 0x30#64) .full _) => dsimp only [RustVecU8Own]
  sym_open_inv as ⟨capRk, bufRk, hrkHdr24, hrkLe, hrk63, hrkNe, hrkBnd⟩
  have hrep_rk := repack_vec_u8_hdr m.Block (rb0.x0 + 0x30#64) bufRk capRk sd.rootKey
    hrkHdr24 hrkLe hrk63 hrkNe hrkBnd
  conv in (VecProtoChainOwn m.Block (rb0.x0 + 0x48#64) .full _) => dsimp only [VecProtoChainOwn]
  sym_open_inv as ⟨rcCap, rcBuf, hrcHdr24, hrcLe, hrc63, hrc104_63, hrcNe, hrcAl, hrcBnd⟩
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (rb0.x0 + 0x48#64) (BitVec.ofNat 64 rcCap) rcBuf)]
  have hrc_heap :
      (if rcCap = 0 then emp
       else DefsLayout.ProtoChainSliceOwn m.Block rcBuf .full sd.receiverChains ∗
         (if (Dfrac.full : Dfrac) = .full then
            ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * sd.receiverChains.length))
              (104 * (rcCap - sd.receiverChains.length)) ∗ m.Block rcBuf (104 * rcCap)
          else emp)) ⊢
      VecProtoChainHeap m.Block rcCap rcBuf sd.receiverChains := by
    dsimp only [VecProtoChainHeap]
    rw [pure_eq_emp ⟨hrcLe, hrc63, hrc104_63, hrcNe, hrcAl, hrcBnd⟩, emp_sepConj]
    simp only [↓reduceIte]; sep_frame
  sep_rw [hrc_heap]
  rw [show (rb0.x0 + 0x30#64) + 8#64 = rb0.x0 + 0x38#64 by bv_omega,
      show (rb0.x0 + 0x30#64) + 16#64 = rb0.x0 + 0x40#64 by bv_omega] at hrep_rk ⊢
  rw [show (rb0.x0 + 0x48#64) + 16#64 = rb0.x0 + 0x58#64 by bv_omega]
  conv => arg 3; dsimp only [ptsToU64]; simp only [↓reduceIte]
  sym_steps to 0x4c
  simp only [le128_append64,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 from rfl]
  have hsaved :
      (ptsTo (sp + 400#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp + 416#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
        ptsTo (sp + 432#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
        ptsTo (sp + 448#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
        ptsTo (sp + 464#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
        ptsTo (sp + 480#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ⊢
      TrFromSavedStack sp rb0 := Entails.rfl
  sep_rw [hsaved]
  have hrc_empty := pack_empty_vec_chain m.Block (rb0.x0 + 0x48#64) hrcHdr24
  rw [show (rb0.x0 + 0x48#64) + 0x10#64 = rb0.x0 + 0x58#64 by bv_omega] at hrc_empty
  sep_rw [hrc_empty]
  rw [show sp + 336#64 = sp + 0x150#64 by bv_omega,
      show sp + 352#64 = sp + 0x160#64 by bv_omega,
      show sp + 360#64 = sp + 0x168#64 by bv_omega]
  by_cases hrk32 : sd.rootKey.length = 32
  · sym_branch hne_rk
    · exfalso; rw [hrk32] at hne_rk; exact absurd hne_rk (by decide)
    · obtain ⟨hbufRk_eq, hbufRk_bnd⟩ := vec_slice_borrow (block := m.Block) (dq := .full) hrkLe hrkBnd
      simp only [↓reduceIte] at hbufRk_eq
      conv => arg 3; rw [hbufRk_eq]
      rw [hrk32] at hbufRk_bnd
      stack_frame split sp [40, 40, 184, 8, 1, 7, 7, 49]
      rw [hbufRk_eq] at hrep_rk
      have hrk_beq : (sd.rootKey.length == 32) = true := beq_iff_eq.mpr hrk32
      sym_bind_regs r50
      cases hsc_eq : sd.senderChain with
      | none =>
        conv in (OptProtoChainOwn m.Block (rb0.x0 + 0x90#64) .full _) =>
          dsimp only [OptProtoChainOwn, ptsToU64]
        sym_open_inv as ⟨tail96, hsc104, htail96⟩
        refine Reaches.mono_pre ?h50n
          (tr_step_050_to_088 sp rb0.x0 rb0.x8 bufRk vecNoneNicheWord sd.rootKey
            selfSession ?dead50n rb0 r50 hcode hrk32 hbufRk_bnd hsp16 hsp_top
            rfl rfl rfl hself rfl (by dsimp only [r50]; bv_omega) (simdCsEq_refl rb0)
            fun r88 hr88 c_1 c_21 c_22 hsimd88 => ?_)
        case h50n => sep_frame; exact Entails.rfl
        refine Reaches.mono_pre (Carbon.sepConj_elim_right ctx _) ?_
        rw [hr88]; sep_rw [hrep_rk]
        have hrep_sc_none :
            (ptsTo (rb0.x0 + 0x90#64) .full (leBytes64 vecNoneNicheWord) ∗
              ptsTo ((rb0.x0 + 0x90#64) + 8#64) .full tail96) ⊢
            OptProtoChainOwn m.Block (rb0.x0 + 0x90#64) .full sd.senderChain := by
          rw [hsc_eq]; dsimp only [OptProtoChainOwn, ptsToU64]
          refine Entails.trans ?_ (sepExists_intro _ tail96)
          rw [pure_eq_emp ⟨hsc104, htail96⟩, emp_sepConj]; sep_frame
        sep_rw [hrep_sc_none]; sep_rw [tr_entry_sess_close m.Block rb0.x0 sd hsd344]
        sym_branch _heq_sc; sym_steps to 0x108
        merge_uninit_at (sp + 0x28#64) (sp + 0x50#64) 40 184
        merge_uninit_at sp (sp + 0x28#64) 40 224
        rw [ptsToUninit_add (addr := sp) (m := 240) (n := 24) (by decide),
            ptsToUninit_add (addr := sp + 0x11f#64) (m := 1) (n := 48) (by decide),
            ptsToUninit_add (m := 8) (n := 40) (by decide),
            ptsToUninit_add (m := 1) (n := 39) (by decide),
            ptsToUninit_add (m := 7) (n := 32) (by decide),
            ptsToUninit_add (m := 4) (n := 28) (by decide),
            ptsToUninit_add (m := 2) (n := 26) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        refine reaches_mat_uninit (sp + 0x120#64) 8 (by sep_frame; exact Entails.rfl) fun s120 hs120 => ?_
        refine reaches_mat_uninit (sp + 0x128#64) 1 (by sep_frame; exact Entails.rfl) fun s128 hs128 => ?_
        rcases s128 with _ | ⟨b128, _ | _⟩ <;> simp at hs128
        refine reaches_mat_uninit (sp + 0x130#64) 4 (by sep_frame; exact Entails.rfl) fun s130 hs130 => ?_
        refine reaches_mat_uninit (sp + 0x134#64) 2 (by sep_frame; exact Entails.rfl) fun s134 hs134 => ?_
        have hextr : trExtract sd selfSession =
            (match decodeIdentityKey sd.localIdentityPublic with
             | .error _ => .error (.invalidSessionStructure .missingSenderChain)
             | .ok localIk =>
               match protoRemoteIkDecode sd.remoteIdentityPublic with
               | .error _ => .error (.invalidSessionStructure .missingRemoteIdentity)
               | .ok none => .error (.invalidSessionStructure .missingRemoteIdentity)
               | .ok (some remoteIk) =>
                 .ok ⟨⟨bytesToKey32 sd.rootKey, none,
                       sd.receiverChains.filterMap protoReceiverChainDecode?,
                       sd.previousCounter, trMaxForwardJumps selfSession⟩,
                      sd.pqRatchetState, localIk, remoteIk⟩ :
              Except SignalProtocolError (TripleRatchet (List (BitVec 8)))) := by
          unfold trExtract; simp only [hrk_beq, ↓reduceIte, hsc_eq, protoOptSenderChainDecode]
          cases decodeIdentityKey sd.localIdentityPublic <;> [rfl; skip]
          cases protoRemoteIkDecode sd.remoteIdentityPublic with
          | error _ => rfl
          | ok o => cases o <;> rfl
        have hafter : trSessionAfter sd = { sd with receiverChains := [], pqRatchetState := [] } := by
          unfold trSessionAfter; simp only [hrk_beq, ↓reduceIte, hsc_eq, protoOptSenderChainDecode]
        rw [hextr, hafter]; rw [hafter] at hRemoteIk
        sym_bind_regs r108
        have hpack_none : ptsTo (rb0.x8 + 0x18#64) .full
            (assembledSc104 r108.x2 r108.x3 r108.x4 r108.x17 (r108.x8.truncate 32)
              (r108.x18.truncate 8) s130 s134 r108.x9 r108.simd.v0 (r108.x12.truncate 8)
              (r108.x15.truncate 32) r108.x16 (r108.x14.truncate 32) r108.x11
              (r108.x13.truncate 32) s120 b128 (r108.x10.truncate 32)) ⊢
            OptSenderChainAt (rb0.x8 + 0x18#64) .full none :=
          pack_sc_none (rb0.x8 + 0x18#64) r108.x3 r108.x4 r108.x17 (r108.x8.truncate 32)
            (r108.x18.truncate 8) r108.x9 r108.simd.v0 (r108.x12.truncate 8)
            (r108.x15.truncate 32) r108.x16 (r108.x14.truncate 32) r108.x11
            (r108.x13.truncate 32) b128 (r108.x10.truncate 32) (by bv_omega) hs130 hs134 hs120
        exact Reaches.mono_pre (by sep_frame)
          (tr_join_common_108 m { sd with receiverChains := [] } sd.receiverChains rcCap rcBuf
            none sd.rootKey selfSession s120 s130 s134 b128
            reqStack physAvail slotsAvail physNeed slotsNeed rb0 r108
            hpl hcode hcore hdrop hlog hcst3a0 hrt hm hRemoteIk hlog_align hlog_bnd
            hsret_al hsret264 (fun htr => hrcs (by rwa [hextr])) hpack_none
            hrc63 hrk32 hs120 hs130 hs134 c_1 hsp_al hsp_bound
            (by unfold trFromStackNeed at hstack_need; omega)
            rfl rfl rfl rfl rfl c_21 c_22 rfl (simdCsEq_v8_15 hsimd88))
      | some ch =>
        conv in (OptProtoChainOwn m.Block (rb0.x0 + 0x90#64) .full _) =>
          dsimp only [OptProtoChainOwn, ProtoChainOwn]
        sym_open_inv as ⟨hsc104⟩
        conv in (RustVecU8Own m.Block (rb0.x0 + 0x90#64) .full _) => dsimp only [RustVecU8Own]
        sym_open_inv as ⟨capSr, bufSr, hsrHdr24, hsrLe, hsr63, hsrNe, hsrBnd⟩
        have hrep_sr := repack_vec_u8_hdr m.Block (rb0.x0 + 0x90#64) bufSr capSr ch.senderRatchetKey
          hsrHdr24 hsrLe hsr63 hsrNe hsrBnd
        obtain ⟨hbufSr_eq, hbufSr_bnd⟩ := vec_slice_borrow (block := m.Block) (dq := .full) hsrLe hsrBnd
        simp only [↓reduceIte] at hbufSr_eq
        conv => arg 3; simp only [↓reduceIte]; rw [hbufSr_eq]
        rw [hbufSr_eq] at hrep_sr
        rw [show (rb0.x0 + 0x90#64) + 8#64 = rb0.x0 + 0x98#64 by bv_omega,
            show (rb0.x0 + 0x90#64) + 16#64 = rb0.x0 + 0xa0#64 by bv_omega] at hrep_sr ⊢
        rw [show (rb0.x0 + 0x90#64) + 24#64 = rb0.x0 + 0xa8#64 by bv_omega,
            show (rb0.x0 + 0x90#64) + 48#64 = rb0.x0 + 0xc0#64 by bv_omega,
            show (rb0.x0 + 0x90#64) + 72#64 = rb0.x0 + 0xd8#64 by bv_omega]
        conv => arg 3; dsimp only [ptsToU64]
        refine Reaches.mono_pre ?h50s
          (tr_step_050_to_088 sp rb0.x0 rb0.x8 bufRk (BitVec.ofNat 64 capSr) sd.rootKey
            selfSession ?dead50s rb0 r50 hcode hrk32 hbufRk_bnd hsp16 hsp_top
            rfl rfl rfl hself rfl (by dsimp only [r50]; bv_omega) (simdCsEq_refl rb0)
            fun r88 hr88 c_1 c_21 c_22 hsimd88 => ?_)
        case h50s => sep_frame; exact Entails.rfl
        refine Reaches.mono_pre (Carbon.sepConj_elim_right ctx _) ?_
        rw [hr88]; sep_rw [hrep_rk]
        sym_branch heq_sc
        · exfalso; have hz : BitVec.ofNat 64 capSr + 1#64 = 0#64 := beq_iff_eq.mp heq_sc; bv_omega
        · sym_steps to 0xa0
          have hsret40 : (sp + 0x28#64).toNat % 8 = 0 ∧ (sp + 0x28#64).toNat + 40 ≤ 2 ^ 64 :=
            ⟨by dsimp only [sp]; bv_omega, by dsimp only [sp]; bv_omega⟩
          have hlenSr63 : ch.senderRatchetKey.length < 2 ^ 63 := by omega
          sym_bind_regs rPreDes
          have hsPreDes : SimdCsEq rb0 rPreDes := simdCsEq_v8_15 hsimd88
          sym_call (public_key_deserialize_sym_ok (sp + 0x28#64) bufSr .full
            ch.senderRatchetKey hpl hcore hlog hlog_align hlog_bnd)
          have hcs_des := ‹CalleeSavedPreserved _ _›
          have hsimd_des := simdCsEq_step hsPreDes hcs_des
          sep_rw [hrep_sr]
          have hrep_sess_err :
              (RustVecU8Own m.Block (rb0.x0 + 0x30#64) .full sd.rootKey ∗
                VecProtoChainOwn m.Block (rb0.x0 + 0x48#64) .full [] ∗
                RustVecU8Own m.Block (rb0.x0 + 0x90#64) .full ch.senderRatchetKey ∗
                RustVecU8Own m.Block (rb0.x0 + 0xa8#64) .full ch.senderRatchetKeyPrivate ∗
                VecProtoMessageKeyOwn m.Block (rb0.x0 + 0xc0#64) .full ch.messageKeys ∗
                OptProtoChainKeyOwn m.Block (rb0.x0 + 0xd8#64) .full ch.chainKey ∗
                TrEntrySessRest m.Block rb0.x0 sd) ⊢
              SessionStructureOwn m.Block rb0.x0 .full { sd with receiverChains := [] } := by
            refine Entails.trans ?_ (tr_entry_sess_close m.Block rb0.x0 sd hsd344)
            rw [hsc_eq]; dsimp only [OptProtoChainOwn, ProtoChainOwn]
            rw [pure_eq_emp hsc104, emp_sepConj]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame
          rcases deser_cases ch.senderRatchetKey with ⟨srPk, hdes⟩ | hdes | ⟨t, hdes⟩ | ⟨n, hdes⟩
          · -- `.ok srPk`
            rw [hdes]; conv => arg 3; dsimp only [CurvePubKeyResultOwn, PublicKeyAt, ptsToU8]
            sym_open_inv as ⟨pad7_sr, _, hpad7_sr, _⟩
            sym_steps to 0xac; sym_branch _hne_des
            refine reaches_forget_ptsTo ((sp + 0x28#64) + 33#64) 7
              (by sep_frame; exact Entails.rfl) hpad7_sr ?_
            rw [show (sp + 0x28#64) + 33#64 = sp + 0x49#64 by bv_omega,
                show (sp + 0x28#64) + 1#64 = sp + 0x29#64 by bv_omega]
            merge_uninit_at (sp + 0x49#64) (sp + 0x50#64) 7 184
            sep_rw [Entails.of_eq (join_pts (sp + 0x28#64) (sp + 0x29#64) [0#8] srPk.bytes.toList
              (by dsimp only [List.length_cons, List.length_nil]; bv_omega)
              (by simp [srPk.bytes.toList_length]))]
            rw [ptsToUninit_add (addr := sp + 0x11f#64) (m := 25) (n := 24) (by decide),
                show (sp + 0x11f#64) + 25#64 = sp + 0x138#64 by bv_omega]
            sym_bind_regs r268
            exact Reaches.mono_pre (by sep_frame)
              (tr_sender_some_268 m sd ch srPk rcCap rcBuf selfSession
                reqStack physAvail slotsAvail physNeed slotsNeed rb0 r268
                hpl hcode hcore hdrop hlog hcst3a0 hrt hm hRemoteIk hlog_align hlog_bnd
                hsret_al hsret264 hsd344 hrk32 hsc_eq hdes hrc63 hrcs
                hsp_al hsp_bound hstack_need
                rfl rfl rfl rfl c_21 c_22 rfl
                (by rw [show r268.x24.truncate 32 = r88.x1.truncate 32 by dsimp only [r268]; ext i hi; simp]; exact c_1)
                rfl (simdCsEq_v8_15 hsimd_des))
          · -- `.error .noKeyTypeIdentifier`
            have hdec_err : protoOptSenderChainDecode sd.senderChain =
                .error (.invalidSessionStructure .missingSenderChain) := by
              simp [hsc_eq, protoOptSenderChainDecode, protoSenderChainDecode, curveKeyPairDecode, hdes]
            rw [show trExtract sd selfSession = .error (.invalidSessionStructure .missingSenderChain) by
                  unfold trExtract; simp only [hrk_beq, ↓reduceIte, hdec_err],
                show trSessionAfter sd = { sd with receiverChains := [] } by
                  unfold trSessionAfter; simp only [hrk_beq, ↓reduceIte, hdec_err], hdes]
            conv => arg 3; dsimp only [CurvePubKeyResultOwn, ptsToU8, ptsToU64]
            sym_open_inv as ⟨pad7, tail24, _, hpad7, htail24⟩
            sep_rw [hrep_sess_err]
            refine reaches_forget_ptsTo ((sp + 0x28#64) + 16#64) 24 (by sep_frame; exact Entails.rfl) htail24 ?_
            refine reaches_forget_ptsTo ((sp + 0x28#64) + 8#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
            refine reaches_forget_ptsTo ((sp + 0x28#64) + 1#64) 7 (by sep_frame; exact Entails.rfl) hpad7 ?_
            merge_uninit_at ((sp + 0x28#64) + 8#64) ((sp + 0x28#64) + 16#64) 8 24
            merge_uninit_at ((sp + 0x28#64) + 1#64) ((sp + 0x28#64) + 8#64) 7 32
            rw [show (sp + 0x28#64) + 1#64 = sp + 0x29#64 by bv_omega]
            sym_bind_regs rA4
            exact Reaches.mono_pre (by sep_frame)
              (tr_deser_err_0a4 m sd rcCap rcBuf reqStack physAvail slotsAvail physNeed slotsNeed rb0 rA4
                hpl hcode hdrop hcst3a0 hrt hm hsret_al hsret264 hrk32 hsp_al hsp_bound hstack_need
                rfl rfl rfl (simdCsEq_v8_15 hsimd_des))
          · -- `.error (.badKeyType t)`
            have hdec_err : protoOptSenderChainDecode sd.senderChain =
                .error (.invalidSessionStructure .missingSenderChain) := by
              simp [hsc_eq, protoOptSenderChainDecode, protoSenderChainDecode, curveKeyPairDecode, hdes]
            rw [show trExtract sd selfSession = .error (.invalidSessionStructure .missingSenderChain) by
                  unfold trExtract; simp only [hrk_beq, ↓reduceIte, hdec_err],
                show trSessionAfter sd = { sd with receiverChains := [] } by
                  unfold trSessionAfter; simp only [hrk_beq, ↓reduceIte, hdec_err], hdes]
            conv => arg 3; dsimp only [CurvePubKeyResultOwn, ptsToU8]
            sym_open_inv as ⟨pad7, tail30, _, hpad7, htail30⟩
            sep_rw [hrep_sess_err]
            refine reaches_forget_ptsTo ((sp + 0x28#64) + 10#64) 30 (by sep_frame; exact Entails.rfl) htail30 ?_
            refine reaches_forget_ptsTo ((sp + 0x28#64) + 8#64) 2 (by sep_frame; exact Entails.rfl) rfl ?_
            refine reaches_forget_ptsTo ((sp + 0x28#64) + 1#64) 7 (by sep_frame; exact Entails.rfl) hpad7 ?_
            merge_uninit_at ((sp + 0x28#64) + 8#64) ((sp + 0x28#64) + 10#64) 2 30
            merge_uninit_at ((sp + 0x28#64) + 1#64) ((sp + 0x28#64) + 8#64) 7 32
            rw [show (sp + 0x28#64) + 1#64 = sp + 0x29#64 by bv_omega]
            sym_bind_regs rA4
            exact Reaches.mono_pre (by sep_frame)
              (tr_deser_err_0a4 m sd rcCap rcBuf reqStack physAvail slotsAvail physNeed slotsNeed rb0 rA4
                hpl hcode hdrop hcst3a0 hrt hm hsret_al hsret264 hrk32 hsp_al hsp_bound hstack_need
                rfl rfl rfl (simdCsEq_v8_15 hsimd_des))
          · -- `.error (.badKeyLength n)`
            have hdec_err : protoOptSenderChainDecode sd.senderChain =
                .error (.invalidSessionStructure .missingSenderChain) := by
              simp [hsc_eq, protoOptSenderChainDecode, protoSenderChainDecode, curveKeyPairDecode, hdes]
            rw [show trExtract sd selfSession = .error (.invalidSessionStructure .missingSenderChain) by
                  unfold trExtract; simp only [hrk_beq, ↓reduceIte, hdec_err],
                show trSessionAfter sd = { sd with receiverChains := [] } by
                  unfold trSessionAfter; simp only [hrk_beq, ↓reduceIte, hdec_err], hdes]
            conv => arg 3; dsimp only [CurvePubKeyResultOwn, ptsToU8, ptsToU64]
            sym_open_inv as ⟨pad7, tail16, _, hpad7, htail16⟩
            sep_rw [hrep_sess_err]
            refine reaches_forget_ptsTo ((sp + 0x28#64) + 24#64) 16 (by sep_frame; exact Entails.rfl) htail16 ?_
            refine reaches_forget_ptsTo ((sp + 0x28#64) + 16#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
            refine reaches_forget_ptsTo ((sp + 0x28#64) + 8#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
            refine reaches_forget_ptsTo ((sp + 0x28#64) + 1#64) 7 (by sep_frame; exact Entails.rfl) hpad7 ?_
            merge_uninit_at ((sp + 0x28#64) + 16#64) ((sp + 0x28#64) + 24#64) 8 16
            merge_uninit_at ((sp + 0x28#64) + 8#64) ((sp + 0x28#64) + 16#64) 8 24
            merge_uninit_at ((sp + 0x28#64) + 1#64) ((sp + 0x28#64) + 8#64) 7 32
            rw [show (sp + 0x28#64) + 1#64 = sp + 0x29#64 by bv_omega]
            sym_bind_regs rA4
            exact Reaches.mono_pre (by sep_frame)
              (tr_deser_err_0a4 m sd rcCap rcBuf reqStack physAvail slotsAvail physNeed slotsNeed rb0 rA4
                hpl hcode hdrop hcst3a0 hrt hm hsret_al hsret264 hrk32 hsp_al hsp_bound hstack_need
                rfl rfl rfl (simdCsEq_v8_15 hsimd_des))
  · -- `sd.rootKey.length ≠ 32` (`+0x04c -> +0x0c0 .. +0x0cc`)
    have hrk_bne : (sd.rootKey.length == 32) = false := beq_eq_false_iff_ne.mpr hrk32
    rw [show trExtract sd selfSession = .error (.invalidSessionStructure .missingSenderChain) by
          unfold trExtract; simp only [hrk_bne, Bool.false_eq_true, ↓reduceIte],
        show trSessionAfter sd = { sd with receiverChains := [] } by
          unfold trSessionAfter; simp only [hrk_bne, Bool.false_eq_true, ↓reduceIte]]
    sym_branch hne_rk
    · sym_steps to 0xcc
      sep_rw [hrep_rk]; sep_rw [tr_entry_sess_close m.Block rb0.x0 sd hsd344]
      have hp150 := pack_vec_chain_sp m.Block sp 0x150#64 rcCap rcBuf sd.receiverChains (by bv_omega)
      rw [show sp + 0x150#64 + 0x10#64 = sp + 0x160#64 by bv_omega] at hp150
      sep_rw [hp150]
      sym_bind_regs r0cc
      exact Reaches.mono_pre (by sep_frame)
        (tr_err_pre_pq_0cc m { sd with receiverChains := [] } sd.receiverChains .missingSenderChain
          reqStack physAvail slotsAvail physNeed slotsNeed rb0 r0cc
          hpl hcode hdrop hcst3a0 hrt hm hsret_al hsret264 hsp_al hsp_bound
          (by unfold trFromStackNeed at hstack_need; omega) rfl rfl rfl (simdCsEq_refl rb0))
    · exfalso
      have heq32 : BitVec.ofNat 64 sd.rootKey.length = 32#64 := by simpa [bne_iff_ne] using hne_rk
      bv_omega

/-- Self-contained `AbiCallOk` for `P117` (`trFromSessionStateAtom`) discharging
`SessionState::remote_identity_key` via `Protocol.SessionBuild3`. -/
theorem tr_from_session_state_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr statePtr : BitVec 64)
    (sd : ProtoSessionData) (selfSession : Bool)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl) (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrcs : (∃ tr, trExtract sd selfSession = .ok tr) → ProtoReceiverChainsWf sd.receiverChains := by
      intro _; simp)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide)
    (hphys : trFromPhysNeed ≤ physNeed := by omega)
    (hslots : trFromSlotsNeed ≤ slotsNeed := by omega)
    (hstack : trFromStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.atomAddr trFromSessionStateAtom.id) ctx
      (trFromSessionStateSpec m.Heap m.Block trExtract trSessionAfter
        sretPtr statePtr sd selfSession physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  tr_from_session_state_of_exact_remote_ik_atom_ok m sretPtr statePtr sd selfSession
    physAvail slotsAvail physNeed slotsNeed stackNeed hpl hcore hrat hdrop hro hlog hrt hm
    (fun remSret => session_state_remote_ik_exact_sym_ok m.Block remSret statePtr .full
      (trSessionAfter sd) 176 hpl hcore hsess hdrop hlog (by omega) hlog_align hlog_bnd)
    hrcs hlog_align hlog_bnd hphys hslots hstack

/-- Symbol-level `AbiCallOk` for `P117` (`trFromSessionStateSym`, `hpl.sym_38`). -/
theorem tr_from_session_state_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr statePtr : BitVec 64)
    (sd : ProtoSessionData) (selfSession : Bool)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl) (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrcs : (∃ tr, trExtract sd selfSession = .ok tr) → ProtoReceiverChainsWf sd.receiverChains := by
      intro _; simp)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide)
    (hphys : trFromPhysNeed ≤ physNeed := by omega)
    (hslots : trFromSlotsNeed ≤ slotsNeed := by omega)
    (hstack : trFromStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.symAddr trFromSessionStateSym) ctx
      (trFromSessionStateSpec m.Heap m.Block trExtract trSessionAfter
        sretPtr statePtr sd selfSession physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [show pl.symAddr trFromSessionStateSym = _ from hpl.sym_38]
  exact tr_from_session_state_atom_ok m sretPtr statePtr sd selfSession
    physAvail slotsAvail physNeed slotsNeed stackNeed
    hpl hcore hsess hrat hdrop hro hlog hrt hm hrcs hlog_align hlog_bnd hphys hslots hstack

/-- Lifts `DefsSpecsHkdf.sessionStateRemoteIkSpec` (when `sd.remoteIdentityPublic` is valid or
empty) to `trFromSessionStateSpec` without requiring `ProtocolSessionCtx`. -/
theorem tr_from_session_state_of_remote_ik_spec_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr statePtr : BitVec 64)
    (sd : ProtoSessionData) (selfSession : Bool)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hok : sd.remoteIdentityPublic.isEmpty = true ∨
      ∃ ik, decodeIdentityKey sd.remoteIdentityPublic = .ok ik)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl) (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hRemoteIkSpec : ∀ remSret : BitVec 64,
      AbiCallOk onExit (pl.symAddr sessionStateRemoteIkSym) ctx
        (sessionStateRemoteIkSpec m.Block remSret statePtr .full (trSessionAfter sd) 176))
    (hrcs : (∃ tr, trExtract sd selfSession = .ok tr) → ProtoReceiverChainsWf sd.receiverChains := by
      intro _; simp)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide)
    (hphys : trFromPhysNeed ≤ physNeed := by omega)
    (hslots : trFromSlotsNeed ≤ slotsNeed := by omega)
    (hstack : trFromStackNeed m ≤ stackNeed := by omega) :
    AbiCallOk onExit (pl.symAddr trFromSessionStateSym) ctx
      (trFromSessionStateSpec m.Heap m.Block trExtract trSessionAfter
        sretPtr statePtr sd selfSession physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [show pl.symAddr trFromSessionStateSym = _ from hpl.sym_38]
  have hrem_eq : (trSessionAfter sd).remoteIdentityPublic = sd.remoteIdentityPublic := by
    rcases TripleRatchet10a.tr_session_after_eq sd with h | h <;> rw [h]
  refine tr_from_session_state_of_exact_remote_ik_atom_ok m sretPtr statePtr sd selfSession
    physAvail slotsAvail physNeed slotsNeed stackNeed hpl hcore hrat hdrop hro hlog hrt hm
    (fun remSret rb cap hsp hcap => ?_) hrcs hlog_align hlog_bnd hphys hslots hstack
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ (hRemoteIkSpec remSret rb cap hsp hcap))
  · dsimp only [sessionStateRemoteIkSpec, sessionStateRemoteIkExactSpec]
    sep_cancel; rcases ‹_ ∧ _› with ⟨h1, h2, _, h4, h5⟩; exact ⟨h1, h2, h4, h5⟩
  · intro pc'; dsimp only [sessionStateRemoteIkSpec, sessionStateRemoteIkExactSpec]
    rw [hrem_eq]
    rcases hok with hemp | ⟨ik, hik⟩
    · simp only [hemp, ↓reduceIte]; dsimp only [RemoteIkExactResultOwn, RemoteIkResultOwn]
      exact Entails.rfl
    · cases hemp : sd.remoteIdentityPublic.isEmpty
      · simp only [Bool.false_eq_true, ↓reduceIte, hik, Except.map]
        dsimp only [RemoteIkExactResultOwn, RemoteIkResultOwn]; exact Entails.rfl
      · simp only [↓reduceIte]; dsimp only [RemoteIkExactResultOwn, RemoteIkResultOwn]
        exact Entails.rfl

end LibsignalBinary.Proofs.Protocol.TripleRatchet11
