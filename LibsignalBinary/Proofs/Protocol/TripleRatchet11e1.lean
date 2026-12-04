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
public import LibsignalBinary.Proofs.Protocol.TripleRatchet11a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet11d -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionBuild1
import LibsignalBinary.Proofs.Protocol.TripleRatchet11c

/-!
# `TripleRatchet::from_session_state` `+0x108` Shared Join (`Protocol.TripleRatchet11e1`, `P117`)

Proves session framing helpers and the shared parametric join `tr_join_common_108`
(`+0x108 .. +0x23c -> tr_post_try_from_240`) for `P117`
(`TripleRatchet::from_session_state`, `0x268954`, `hpl.sym_38`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.TripleRatchet11e1

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp
  SepPersistent Entails Reaches regsOwn emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsToUninit_add sepExists_intro emp_sepConj)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.LibsignalSession (SenderChain RatchetState
  TripleRatchet SignalProtocolError)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym ProtocolPlacementCore
  ProtocolCoreCtx ProtocolAllocDropCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own ProtoChainData
  VecProtoChainOwn OptProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn
  ProtoSessionData SessionStructureOwn OptSenderChainAt TripleRatchetResultOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (decodeIdentityKey)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  publicKeyDeserializeSpec_frameX16 publicKeyDeserializeSpec_frameX30
  public_key_try_from_sym_ok)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp reaches_mat_uninit
  ptsToU64_pair_eq SimdCsEq simdCsEq_v8_15 simdCsEq_step)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (list_len32_expand vec_slice_borrow)
open LibsignalBinary.Proofs.Protocol.TripleRatchet1 (trFromSessionStateAtom)
open LibsignalBinary.Proofs.Protocol.TripleRatchet4 (protoRemoteIkDecode
  sessionStateRemoteIkExactSpec)
open LibsignalBinary.Proofs.Protocol.TripleRatchet7 (sessionStateRemoteIkSym)
open LibsignalBinary.Proofs.Protocol.TripleRatchet10a (protoReceiverChainDecode?
  ProtoReceiverChainsWf trMaxForwardJumps TrFromSavedStack pack_empty_vec_u8)
open LibsignalBinary.Proofs.Protocol.TripleRatchet11a (VecProtoChainHeap)
open LibsignalBinary.Proofs.Protocol.TripleRatchet11c (tr_post_try_from_240)
open LibsignalBinary.Proofs.Protocol.TripleRatchet11d (assembledSc104 assembledSc104_length
  tr_step_108_to_16c tr_step_16c_to_1dc tr_step_1dc_to_23c join_rsTail152)
open LibsignalBinary.Generated.Protocol (cst16_off120Atom cst16_off3a0AtomId)

attribute [local simp]
  publicKeyDeserializeSpec_frameX16 publicKeyDeserializeSpec_frameX30

private theorem collapse_23c_scratch_stack (sp : BitVec 64)
    (b0f0 b0f4 b0f8 b100 b108 b110 b118 b120 b128 b130 b134 b138 b140 b150 b160 :
      List (BitVec 8))
    (h0f0 : b0f0.length = 4) (h0f4 : b0f4.length = 2) (h0f8 : b0f8.length = 1)
    (h100 : b100.length = 7) (h108 : b108.length = 8) (h110 : b110.length = 1)
    (h118 : b118.length = 7) (h120 : b120.length = 8) (h128 : b128.length = 1)
    (h130 : b130.length = 4) (h134 : b134.length = 2) (h138 : b138.length = 8)
    (h140 : b140.length = 1) (h150 : b150.length = 16) (h160 : b160.length = 8) :
    (ptsToUninit (sp + 0xd8#64) 24 ∗
      ptsTo (sp + 0xf0#64) .full b0f0 ∗ ptsTo (sp + 0xf4#64) .full b0f4 ∗
      ptsToUninit (sp + 0xf6#64) 2 ∗ ptsTo (sp + 0xf8#64) .full b0f8 ∗
      ptsToUninit (sp + 0xf9#64) 7 ∗ ptsTo (sp + 0x100#64) .full b100 ∗
      ptsToUninit (sp + 0x107#64) 1 ∗ ptsTo (sp + 0x108#64) .full b108 ∗
      ptsTo (sp + 0x110#64) .full b110 ∗ ptsToUninit (sp + 0x111#64) 7 ∗
      ptsTo (sp + 0x118#64) .full b118 ∗ ptsToUninit (sp + 0x11f#64) 1 ∗
      ptsTo (sp + 0x120#64) .full b120 ∗ ptsTo (sp + 0x128#64) .full b128 ∗
      ptsToUninit (sp + 0x129#64) 7 ∗ ptsTo (sp + 0x130#64) .full b130 ∗
      ptsTo (sp + 0x134#64) .full b134 ∗ ptsToUninit (sp + 0x136#64) 2 ∗
      ptsTo (sp + 0x138#64) .full b138 ∗ ptsTo (sp + 0x140#64) .full b140 ∗
      ptsToUninit (sp + 0x141#64) 15 ∗ ptsTo (sp + 0x150#64) .full b150 ∗
      ptsTo (sp + 0x160#64) .full b160 ∗ ptsToUninit (sp + 0x168#64) 40) ⊢
    |==> (ptsToUninit (sp + 0xd8#64) 120 ∗
      ptsToUninit (sp + 0x150#64) 40 ∗
      ptsToUninit (sp + 0x178#64) 24) := by
  sep_rw [Carbon.ptsTo_uninit_of_full (sp + 0xf0#64) b0f0]
  sep_rw [Carbon.ptsTo_uninit_of_full (sp + 0xf4#64) b0f4]
  sep_rw [Carbon.ptsTo_uninit_of_full (sp + 0xf8#64) b0f8]
  sep_rw [Carbon.ptsTo_uninit_of_full (sp + 0x100#64) b100]
  sep_rw [Carbon.ptsTo_uninit_of_full (sp + 0x108#64) b108]
  sep_rw [Carbon.ptsTo_uninit_of_full (sp + 0x110#64) b110]
  sep_rw [Carbon.ptsTo_uninit_of_full (sp + 0x118#64) b118]
  sep_rw [Carbon.ptsTo_uninit_of_full (sp + 0x120#64) b120]
  sep_rw [Carbon.ptsTo_uninit_of_full (sp + 0x128#64) b128]
  sep_rw [Carbon.ptsTo_uninit_of_full (sp + 0x130#64) b130]
  sep_rw [Carbon.ptsTo_uninit_of_full (sp + 0x134#64) b134]
  sep_rw [Carbon.ptsTo_uninit_of_full (sp + 0x138#64) b138]
  sep_rw [Carbon.ptsTo_uninit_of_full (sp + 0x140#64) b140]
  sep_rw [Carbon.ptsTo_uninit_of_full (sp + 0x150#64) b150]
  sep_rw [Carbon.ptsTo_uninit_of_full (sp + 0x160#64) b160]
  rw [h0f0, h0f4, h0f8, h100, h108, h110, h118, h120, h128, h130, h134, h138, h140, h150, h160,
      ptsToUninit_add (addr := sp + 0x168#64) (m := 16) (n := 24) (by decide)]
  conv =>
    rhs; arg 1
    rw [ptsToUninit_add (addr := sp + 0xd8#64) (m := 24) (n := 96) (by decide),
        ptsToUninit_add (m := 4) (n := 92) (by decide),
        ptsToUninit_add (m := 2) (n := 90) (by decide),
        ptsToUninit_add (m := 2) (n := 88) (by decide),
        ptsToUninit_add (m := 1) (n := 87) (by decide),
        ptsToUninit_add (m := 7) (n := 80) (by decide),
        ptsToUninit_add (m := 7) (n := 73) (by decide),
        ptsToUninit_add (m := 1) (n := 72) (by decide),
        ptsToUninit_add (m := 8) (n := 64) (by decide),
        ptsToUninit_add (m := 1) (n := 63) (by decide),
        ptsToUninit_add (m := 7) (n := 56) (by decide),
        ptsToUninit_add (m := 7) (n := 49) (by decide),
        ptsToUninit_add (m := 1) (n := 48) (by decide),
        ptsToUninit_add (m := 8) (n := 40) (by decide),
        ptsToUninit_add (m := 1) (n := 39) (by decide),
        ptsToUninit_add (m := 7) (n := 32) (by decide),
        ptsToUninit_add (m := 4) (n := 28) (by decide),
        ptsToUninit_add (m := 2) (n := 26) (by decide),
        ptsToUninit_add (m := 2) (n := 24) (by decide),
        ptsToUninit_add (m := 8) (n := 16) (by decide),
        ptsToUninit_add (m := 1) (n := 15) (by decide),
        ptsToUninit_add (addr := sp + 0x150#64) (m := 16) (n := 24) (by decide),
        ptsToUninit_add (addr := sp + 0x150#64 + 16#64) (m := 8) (n := 16) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans ?_ (Carbon.bupd_intro _); sep_frame
  rw [ptsToUninit_add (addr := sp + 312#64) (m := 8) (n := 16) (by decide),
      ptsToUninit_add (addr := sp + 312#64 + 8#64) (m := 1) (n := 15) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

private def TrJoinSessRest (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (sd : ProtoSessionData) : SepProp :=
  RustVecU8Own block (ptr + 0x18#64) .full sd.remoteIdentityPublic ∗
  RustVecU8Own block (ptr + 0x30#64) .full sd.rootKey ∗
  VecProtoChainOwn block (ptr + 0x48#64) .full sd.receiverChains ∗
  RustVecU8Own block (ptr + 0x60#64) .full sd.aliceBaseKey ∗
  OptProtoChainOwn block (ptr + 0x90#64) .full sd.senderChain ∗
  OptPendingPreKeyOwn block (ptr + 0xf8#64) .full sd.pendingPreKey ∗
  OptPendingKyberOwn block (ptr + 0x128#64) .full sd.pendingKyberPreKey ∗
  ptsToU32 (ptr + 0x148#64) .full sd.sessionVersion ∗
  ptsToU32 (ptr + 0x150#64) .full sd.remoteRegistrationId ∗
  ptsToU32 (ptr + 0x154#64) .full sd.localRegistrationId

private theorem tr_join_sess_open (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (sd : ProtoSessionData) :
    SessionStructureOwn block ptr .full sd ⊢
      ⌜ptr.toNat + 344 ≤ 2 ^ 64⌝ ∗
      RustVecU8Own block ptr .full sd.localIdentityPublic ∗
      RustVecU8Own block (ptr + 0x78#64) .full sd.pqRatchetState ∗
      ptsToU32 (ptr + 0x14c#64) .full sd.previousCounter ∗
      TrJoinSessRest block ptr sd := by
  dsimp only [SessionStructureOwn, TrJoinSessRest]; sep_frame

private theorem tr_join_sess_close (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (sd : ProtoSessionData) (hsd344 : ptr.toNat + 344 ≤ 2 ^ 64) :
    (RustVecU8Own block ptr .full sd.localIdentityPublic ∗
      RustVecU8Own block (ptr + 0x78#64) .full [] ∗
      ptsToU32 (ptr + 0x14c#64) .full sd.previousCounter ∗
      TrJoinSessRest block ptr sd) ⊢
    SessionStructureOwn block ptr .full { sd with pqRatchetState := [] } := by
  dsimp only [SessionStructureOwn, TrJoinSessRest]
  rw [pure_eq_emp hsd344, emp_sepConj]; sep_frame

@[expose] def TrEntrySessRest (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (sd : ProtoSessionData) : SepProp :=
  RustVecU8Own block ptr .full sd.localIdentityPublic ∗
  RustVecU8Own block (ptr + 0x18#64) .full sd.remoteIdentityPublic ∗
  RustVecU8Own block (ptr + 0x60#64) .full sd.aliceBaseKey ∗
  RustVecU8Own block (ptr + 0x78#64) .full sd.pqRatchetState ∗
  OptPendingPreKeyOwn block (ptr + 0xf8#64) .full sd.pendingPreKey ∗
  OptPendingKyberOwn block (ptr + 0x128#64) .full sd.pendingKyberPreKey ∗
  ptsToU32 (ptr + 0x148#64) .full sd.sessionVersion ∗
  ptsToU32 (ptr + 0x14c#64) .full sd.previousCounter ∗
  ptsToU32 (ptr + 0x150#64) .full sd.remoteRegistrationId ∗
  ptsToU32 (ptr + 0x154#64) .full sd.localRegistrationId

theorem tr_entry_sess_open (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (sd : ProtoSessionData) :
    SessionStructureOwn block ptr .full sd ⊢
      ⌜ptr.toNat + 344 ≤ 2 ^ 64⌝ ∗
      RustVecU8Own block (ptr + 0x30#64) .full sd.rootKey ∗
      VecProtoChainOwn block (ptr + 0x48#64) .full sd.receiverChains ∗
      OptProtoChainOwn block (ptr + 0x90#64) .full sd.senderChain ∗
      TrEntrySessRest block ptr sd := by
  dsimp only [SessionStructureOwn, TrEntrySessRest]; sep_frame

theorem tr_entry_sess_close (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (sd : ProtoSessionData) (hsd344 : ptr.toNat + 344 ≤ 2 ^ 64) :
    (RustVecU8Own block (ptr + 0x30#64) .full sd.rootKey ∗
      VecProtoChainOwn block (ptr + 0x48#64) .full [] ∗
      OptProtoChainOwn block (ptr + 0x90#64) .full sd.senderChain ∗
      TrEntrySessRest block ptr sd) ⊢
    SessionStructureOwn block ptr .full { sd with receiverChains := [] } := by
  dsimp only [SessionStructureOwn, TrEntrySessRest]
  rw [pure_eq_emp hsd344, emp_sepConj]; sep_frame

theorem pack_vec_chain_sp (block : BitVec 64 → Nat → SepProp) (sp : BitVec 64)
    (off : BitVec 64) (rcCap : Nat) (rcBuf : BitVec 64) (chs : List ProtoChainData)
    (hhdr24 : (sp + off).toNat + 24 ≤ 2 ^ 64) :
    (ptsTo (sp + off) .full (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf) ∗
      ptsTo (sp + off + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 chs.length)) ∗
      VecProtoChainHeap block rcCap rcBuf chs) ⊢
    VecProtoChainOwn block (sp + off) .full chs := by
  rw [← ptsToU64_pair_eq (sp + off)]
  dsimp only [VecProtoChainOwn, VecProtoChainHeap, ptsToU64]
  refine Entails.trans ?_ (sepExists_intro _ rcCap)
  refine Entails.trans ?_ (sepExists_intro _ rcBuf)
  simp only [hhdr24, true_and, ↓reduceIte]
  sep_frame

theorem repack_vec_u8_hdr (block : BitVec 64 → Nat → SepProp) (hdrPtr bufPtr : BitVec 64)
    (cap : Nat) (bs : List (BitVec 8))
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hle : bs.length ≤ cap) (h63 : cap < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsTo hdrPtr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
      ptsTo (hdrPtr + 8#64) .full (leBytes64 bufPtr) ∗
      ptsTo (hdrPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
      (if cap = 0 then emp
       else ptsTo bufPtr .full bs ∗
         (ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap))) ⊢
    RustVecU8Own block hdrPtr .full bs := by
  dsimp only [RustVecU8Own, ptsToU64]
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [↓reduceIte]
  rw [pure_eq_emp ⟨hhdr, hle, h63, hne, hbnd⟩, emp_sepConj]; sep_frame

set_option maxHeartbeats 360000 in
theorem tr_join_common_108 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sdMid : ProtoSessionData)
    (chs : List ProtoChainData) (rcCap : Nat) (rcBuf : BitVec 64)
    (optSc : Option SenderChain) (rkBytes : List (BitVec 8))
    (selfSession : Bool)
    (s120 s130 s134 : List (BitVec 8)) (b128 : BitVec 8)
    (reqStack physAvail slotsAvail physNeed slotsNeed : Nat)
    (rb0 rb : MachineRegs)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded trFromSessionStateAtom pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hcst3a0 : ctx ⊢ ptsTo (pl.atomAddr cst16_off3a0AtomId) .discarded cst16_off120Atom.bytes)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hRemoteIk : ∀ sretPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr sessionStateRemoteIkSym) ctx
        (sessionStateRemoteIkExactSpec pl m.Block sretPtr rb0.x0 .full
          { sdMid with pqRatchetState := [] } 176))
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hsret_al : rb0.x8.toNat % 8 = 0) (hsret264 : rb0.x8.toNat + 264 ≤ 2 ^ 64)
    (hrcs_cond : (∃ tr, ((match decodeIdentityKey sdMid.localIdentityPublic with
      | .error _ => .error (.invalidSessionStructure .missingSenderChain)
      | .ok localIk =>
        match protoRemoteIkDecode sdMid.remoteIdentityPublic with
        | .error _ => .error (.invalidSessionStructure .missingRemoteIdentity)
        | .ok none => .error (.invalidSessionStructure .missingRemoteIdentity)
        | .ok (some remoteIk) =>
          .ok ⟨⟨bytesToKey32 rkBytes, optSc, chs.filterMap protoReceiverChainDecode?,
                sdMid.previousCounter, trMaxForwardJumps selfSession⟩,
               sdMid.pqRatchetState, localIk, remoteIk⟩ :
        Except SignalProtocolError (TripleRatchet (List (BitVec 8))))) = .ok tr) →
      ProtoReceiverChainsWf chs)
    (hpack_sc : ptsTo (rb0.x8 + 0x18#64) .full
      (assembledSc104 rb.x2 rb.x3 rb.x4 rb.x17 (rb.x8.truncate 32)
        (rb.x18.truncate 8) s130 s134 rb.x9 rb.simd.v0 (rb.x12.truncate 8)
        (rb.x15.truncate 32) rb.x16 (rb.x14.truncate 32) rb.x11 (rb.x13.truncate 32)
        s120 b128 (rb.x10.truncate 32)) ⊢
      OptSenderChainAt (rb0.x8 + 0x18#64) .full optSc)
    (hrc63 : rcCap < 2 ^ 63) (hrk32 : rkBytes.length = 32)
    (hs120 : s120.length = 8) (hs130 : s130.length = 4) (hs134 : s134.length = 2)
    (hself : (rb.x1.truncate 32 != 0#32) = selfSession)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bound : 496 ≤ rb0.sp.toNat)
    (hstack_req : 496 + max 176 (96 + m.freeStackNeed) ≤ reqStack)
    (e_sp : rb.sp = rb0.sp - 496#64) (e_29 : rb.x29 = rb0.sp - 496#64 + 0x190#64)
    (e_19 : rb.x19 = rb0.x8) (e_20 : rb.x20 = rb0.sp - 496#64 + 0x28#64)
    (e_0 : rb.x0 = rb0.x0)
    (e_21 : leBytes64 rb.x21 = (rkBytes.drop 15 |>.take 8))
    (e_22 : leBytes64 rb.x22 = (rkBytes.drop 7 |>.take 8))
    (e_23 : rb.x23 = rb0.sp - 496#64 + 0x138#64)
    (hsimd : SimdCsEq rb0 rb) :
    let sp := rb0.sp - 496#64
    let rs : RatchetState :=
      ⟨bytesToKey32 rkBytes, optSc, chs.filterMap protoReceiverChainDecode?,
        sdMid.previousCounter, trMaxForwardJumps selfSession⟩
    let res : Except SignalProtocolError (TripleRatchet (List (BitVec 8))) :=
      match decodeIdentityKey sdMid.localIdentityPublic with
      | .error _ => .error (.invalidSessionStructure .missingSenderChain)
      | .ok localIk =>
        match protoRemoteIkDecode sdMid.remoteIdentityPublic with
        | .error _ => .error (.invalidSessionStructure .missingRemoteIdentity)
        | .ok none => .error (.invalidSessionStructure .missingRemoteIdentity)
        | .ok (some remoteIk) => .ok ⟨rs, sdMid.pqRatchetState, localIk, remoteIk⟩
    Reaches onExit (pl.atomAddr trFromSessionStateAtom.id + 0x108#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp (reqStack - 496) ∗
        ptsToUninit sp 240 ∗ ptsToUninit (sp + 0xf0#64) 24 ∗
        ptsTo (sp + 0x108#64) .full (rkBytes.drop 23 |>.take 8) ∗
        ptsTo (sp + 0x110#64) .full (rkBytes.drop 31 |>.take 1) ∗
        ptsToUninit (sp + 0x111#64) 7 ∗
        ptsTo (sp + 0x118#64) .full (rkBytes.take 7) ∗
        ptsToUninit (sp + 0x11f#64) 1 ∗
        ptsTo (sp + 0x120#64) .full s120 ∗
        ptsTo (sp + 0x128#64) .full [b128] ∗
        ptsToUninit (sp + 0x129#64) 7 ∗
        ptsTo (sp + 0x130#64) .full s130 ∗
        ptsTo (sp + 0x134#64) .full s134 ∗
        ptsToUninit (sp + 0x136#64) 26 ∗
        ptsTo (sp + 0x150#64) .full (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf) ∗
        ptsTo (sp + 0x160#64) .full (leBytes64 (BitVec.ofNat 64 chs.length)) ∗
        ptsToUninit (sp + 0x168#64) 40 ∗
        VecProtoChainHeap m.Block rcCap rcBuf chs ∗
        TrFromSavedStack sp rb0 ∗
        ptsToUninit rb0.x8 264 ∗
        SessionStructureOwn m.Block rb0.x0 .full sdMid ∗
        m.Heap physAvail slotsAvail)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp reqStack ∗
        (∃ₛ pa sa : Nat,
          ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
          TripleRatchetResultOwn m.Block rb0.x8 .full res ∗
          SessionStructureOwn m.Block rb0.x0 .full { sdMid with pqRatchetState := [] } ∗
          m.Heap pa sa)) := by
  intro sp rs res
  have hv23c := hpl.no_veneers trFromSessionStateAtom.id 0x23c
  rcases list_len32_expand hrk32 with
    ⟨rk0, rk1, rk2, rk3, rk4, rk5, rk6, rk7, rk8, rk9, rk10, rk11, rk12, rk13, rk14, rk15,
     rk16, rk17, rk18, rk19, rk20, rk21, rk22, rk23, rk24, rk25, rk26, rk27, rk28, rk29, rk30, rk31, hrk_eq⟩
  sep_rw [tr_join_sess_open m.Block rb0.x0 sdMid]
  sym_open_inv as ⟨hsd344⟩
  conv in (RustVecU8Own m.Block rb0.x0 .full _) => dsimp only [RustVecU8Own]
  sym_open_inv as ⟨capL, bufL, hhL24, hleL, hc63L, hneL, hbndL⟩
  conv in (RustVecU8Own m.Block (rb0.x0 + 0x78#64) .full _) => dsimp only [RustVecU8Own]
  sym_open_inv as ⟨pqCap, pqBuf, hpq24, hpqLe, hpq63, hpqNe, hpqBnd⟩
  obtain ⟨hbufL_eq, _⟩ := vec_slice_borrow (block := m.Block) (dq := .full) hleL hbndL
  simp only [↓reduceIte] at hbufL_eq
  conv => arg 3; simp only [↓reduceIte]; rw [hbufL_eq]
  have hpairL := ptsToU64_pair_eq (rb0.x0 + 8#64) bufL (BitVec.ofNat 64 sdMid.localIdentityPublic.length)
  rw [show (rb0.x0 + 8#64) + 8#64 = rb0.x0 + 16#64 by bv_omega] at hpairL
  sep_rw [Entails.of_eq hpairL]
  have hpairPq := ptsToU64_pair_eq (rb0.x0 + 0x78#64) (BitVec.ofNat 64 pqCap) pqBuf
  rw [show (rb0.x0 + 0x78#64) + 8#64 = rb0.x0 + 0x80#64 by bv_omega,
      show (rb0.x0 + 0x78#64) + 16#64 = rb0.x0 + 0x88#64 by bv_omega]
  rw [show (rb0.x0 + 0x78#64) + 8#64 = rb0.x0 + 0x80#64 by bv_omega] at hpairPq
  sep_rw [Entails.of_eq hpairPq]
  stack_frame split sp
    [40, 16, 16, 16, 8, 4, 1, 4, 2, 8, 16, 1, 4, 8, 2, 1, 4, 1, 2, 1, 8, 1, 4, 7, 8, 8, 8, 1, 8, 4, 4, 24]
  have hsplit_f0 : ptsToUninit (sp + 0xf0#64) 24 =
      (ptsToUninit (sp + 0xf0#64) 8 ∗ ptsToUninit (sp + 0xf8#64) 1 ∗
        ptsToUninit (sp + 0xf9#64) 7 ∗ ptsToUninit (sp + 0x100#64) 7 ∗
        ptsToUninit (sp + 0x107#64) 1) := by
    rw [ptsToUninit_add (addr := sp + 0xf0#64) (m := 8) (n := 16) (by decide),
        ptsToUninit_add (addr := sp + 0xf0#64 + 8#64) (m := 1) (n := 15) (by decide),
        ptsToUninit_add (addr := sp + 0xf0#64 + 8#64 + 1#64) (m := 7) (n := 8) (by decide),
        ptsToUninit_add (addr := sp + 0xf0#64 + 8#64 + 1#64 + 7#64) (m := 7) (n := 1) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hsplit_136 : ptsToUninit (sp + 0x136#64) 26 =
      (ptsToUninit (sp + 0x136#64) 2 ∗ ptsToUninit (sp + 0x138#64) 8 ∗
        ptsToUninit (sp + 0x140#64) 1 ∗ ptsToUninit (sp + 0x141#64) 15) := by
    rw [ptsToUninit_add (addr := sp + 0x136#64) (m := 2) (n := 24) (by decide),
        ptsToUninit_add (addr := sp + 0x136#64 + 2#64) (m := 8) (n := 16) (by decide),
        ptsToUninit_add (addr := sp + 0x136#64 + 2#64 + 8#64) (m := 1) (n := 15) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hsplit_f0, hsplit_136]
  conv in (ptsTo (sp + 0x108#64) .full _) => rw [hrk_eq]; dsimp only [List.drop, List.take]
  conv in (ptsTo (sp + 0x110#64) .full _) => rw [hrk_eq]; dsimp only [List.drop, List.take]
  conv in (ptsTo (sp + 0x118#64) .full _) => rw [hrk_eq]; dsimp only [List.drop, List.take]
  refine Reaches.mono_pre ?hA
    (tr_step_108_to_16c sp rb0.x0 rcBuf rcCap chs.length sdMid.previousCounter
      rk0 rk1 rk2 rk3 rk4 rk5 rk6 rk23 rk24 rk25 rk26 rk27 rk28 rk29 rk30 rk31
      s130 s134 ?deadA rb0 rb hcode hrc63 hs130 hs134
      (by dsimp only [sp]; bv_omega) e_sp e_29 e_20 e_0 hsimd
      fun r16c a_sp a_29 a_0 a_2 a_3 a_4 a_5 a_6 a_7 a_9 a_10 a_11 a_12 a_13 a_14 a_15 a_16
          a_17 a_18 a_19 a_20 a_21 a_22 a_23 a_24 a_25 a_26 a_v0 a_pst hsimdA => ?_)
  case hA => sep_frame; exact Entails.rfl
  refine Reaches.mono_pre (Carbon.sepConj_elim_right ctx _) ?_
  refine Reaches.mono_pre ?hB
    (tr_step_16c_to_1dc sp rb0.x0 bufL sdMid.localIdentityPublic.length (rb.x1.truncate 32) selfSession
      rk23 rk24 rk25 rk26 rk27 rk28 rk29 rk30 rk31 s120 s130 s134 b128 ?deadB rb0 r16c
      hcode hself hs120 hs130 hs134 (by dsimp only [sp]; bv_omega)
      a_sp a_29 a_20 a_0 a_7 a_26 a_pst hsimdA
      fun r1dc b_sp b_29 b_0 b_1 b_2 b_3 b_4 b_5 b_6 b_8 b_9 b_11 b_12 b_13 b_14 b_15 b_16
          b_17 b_18 b_19 b_20 b_21 b_22 b_23 b_24 b_25 b_v0 hsimdB => ?_)
  case hB => sep_frame; exact Entails.rfl
  refine Reaches.mono_pre (Carbon.sepConj_elim_right ctx _) ?_
  refine Reaches.mono_pre ?hC
    (tr_step_1dc_to_23c sp rb0.x0 bufL rcBuf pqBuf sdMid.localIdentityPublic.length
      rcCap chs.length pqCap sdMid.pqRatchetState.length sdMid.previousCounter selfSession
      s130 ?deadC rb0 r1dc hcode hs130 (by dsimp only [sp]; bv_omega)
      b_sp b_29 b_20 b_0 b_1 (b_5.trans a_5) (b_6.trans a_6) b_8 b_9 b_17
      (b_24.trans a_24) (b_25.trans a_25) hsimdB
      fun r23c c_sp c_29 c_0 c_1 c_8 c_19 c_20 c_21 c_22 c_23 c_24 hsimdC => ?_)
  case hC => sep_frame; exact Entails.rfl
  refine Reaches.mono_pre (Carbon.sepConj_elim_right ctx _) ?_
  rw [b_2, b_3, b_4, b_18, b_v0, b_12, b_15, b_16, b_14, b_11, b_13, b_22, b_21]
  rw [a_2, a_3, a_4, a_18, a_v0, a_12, a_15, a_16, a_14, a_11, a_13, a_17, a_9, a_10,
      (congrArg leBytes64 a_22).trans e_22,
      (congrArg leBytes64 a_21).trans e_21]
  have ha8_eq : [rk0, rk1, rk2, rk3, rk4, rk5, rk6] = (rkBytes.take 7) := by rw [hrk_eq]; rfl
  have hbf_eq : [rk23, rk24, rk25, rk26, rk27, rk28, rk29, rk30] =
      (rkBytes.drop 23 |>.take 8) := by rw [hrk_eq]; rfl
  have hc7_eq : [rk31] = (rkBytes.drop 31 |>.take 1) := by rw [hrk_eq]; rfl
  rw [ha8_eq, hbf_eq, hc7_eq,
      show rb.x14.truncate 16 = (rb.x14.truncate 32).truncate 16 by bv_omega,
      show rb.x13.truncate 16 = (rb.x13.truncate 32).truncate 16 by bv_omega]
  refine reaches_mat_uninit (sp + 0xd4#64) 4 (by sep_frame; exact Entails.rfl) fun pad4 hpad4 => ?_
  sep_rw [join_rsTail152 sp rb.x2 rb.x3 rb.x4 rb.x17 (rb.x8.truncate 32) (rb.x18.truncate 8)
    s130 s134 rb.x9 rb.simd.v0 (rb.x12.truncate 8) (rb.x15.truncate 32) rb.x16 (rb.x14.truncate 32)
    rb.x11 (rb.x13.truncate 32) s120 b128 (rb.x10.truncate 32)
    rkBytes pad4 selfSession sdMid.previousCounter
    (by dsimp only [sp]; bv_omega) hs130 hs134 hs120 hrk32 hpad4]
  have hp28 := pack_vec_chain_sp m.Block sp 0x28#64 rcCap rcBuf chs (by dsimp only [sp]; bv_omega)
  rw [show sp + 0x28#64 + 0x10#64 = sp + 0x38#64 by bv_omega] at hp28
  sep_rw [hp28]
  refine Reaches.bupd_left
    (by
      sep_rw [collapse_23c_scratch_stack sp s130 s134
        (rkBytes.drop 31 |>.take 1) (rkBytes.take 7)
        (rkBytes.drop 23 |>.take 8) (rkBytes.drop 31 |>.take 1) (rkBytes.take 7)
        s120 [b128] s130 s134 s120 [b128]
        (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf)
        (leBytes64 (BitVec.ofNat 64 chs.length))
        hs130 hs134 (by simp [hrk32]) (by simp [hrk32]) (by simp [hrk32]) (by simp [hrk32])
        (by simp [hrk32]) hs120 rfl hs130 hs134 hs120 rfl rfl rfl]
      exact Carbon.bupd_intro _) ?_
  have hr23c' : r23c =
      { r23c with
        sp := sp, x0 := bufL, x1 := BitVec.ofNat 64 sdMid.localIdentityPublic.length
        x8 := sp + 0x150#64 } := by
    cases r23c; dsimp only at c_sp c_0 c_1 c_8 ⊢; rw [c_sp, c_0, c_1, c_8]
  rw [hr23c']
  have hsp16 : sp.toNat % 16 = 0 := by dsimp only [sp]; bv_omega
  have hsret40 : (sp + 0x150#64).toNat % 8 = 0 ∧ (sp + 0x150#64).toNat + 40 ≤ 2 ^ 64 :=
    ⟨by dsimp only [sp]; bv_omega, by dsimp only [sp]; bv_omega⟩
  have hloc63 : sdMid.localIdentityPublic.length < 2 ^ 63 := by omega
  sym_bind_regs rPreTry
  have hsPreTry : SimdCsEq rb0 rPreTry := simdCsEq_v8_15 hsimdC
  sym_call (public_key_try_from_sym_ok (sp + 0x150#64) bufL .full
    sdMid.localIdentityPublic hpl hcore hlog hlog_align hlog_bnd)
  have hsimd_try := simdCsEq_step hsPreTry ‹CalleeSavedPreserved _ _›
  have hrepack_sess :
      (ptsToU64 rb0.x0 .full (BitVec.ofNat 64 capL) ∗
        ptsTo (rb0.x0 + 8#64) .full
          (leBytes64 bufL ++ leBytes64 (BitVec.ofNat 64 sdMid.localIdentityPublic.length)) ∗
        ptsTo bufL .full sdMid.localIdentityPublic ∗
        (if capL = 0 then emp
         else ptsToUninit (bufL + BitVec.ofNat 64 sdMid.localIdentityPublic.length)
           (capL - sdMid.localIdentityPublic.length) ∗ m.Block bufL capL) ∗
        ptsTo (rb0.x0 + 0x78#64) .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
        ptsTo (rb0.x0 + 0x88#64) .full (leBytes64 0#64) ∗
        ptsToU32 (rb0.x0 + 0x14c#64) .full sdMid.previousCounter ∗
        TrJoinSessRest m.Block rb0.x0 sdMid) ⊢
      SessionStructureOwn m.Block rb0.x0 .full { sdMid with pqRatchetState := [] } := by
    have hvL :
        (ptsToU64 rb0.x0 .full (BitVec.ofNat 64 capL) ∗
          ptsTo (rb0.x0 + 8#64) .full
            (leBytes64 bufL ++ leBytes64 (BitVec.ofNat 64 sdMid.localIdentityPublic.length)) ∗
          ptsTo bufL .full sdMid.localIdentityPublic ∗
          (if capL = 0 then emp
           else ptsToUninit (bufL + BitVec.ofNat 64 sdMid.localIdentityPublic.length)
             (capL - sdMid.localIdentityPublic.length) ∗ m.Block bufL capL)) ⊢
        RustVecU8Own m.Block rb0.x0 .full sdMid.localIdentityPublic := by
      rw [← hpairL]; dsimp only [RustVecU8Own]
      refine Entails.trans ?_ (sepExists_intro _ capL)
      refine Entails.trans ?_ (sepExists_intro _ bufL)
      simp only [↓reduceIte]
      rw [hbufL_eq, pure_eq_emp ⟨hhL24, hleL, hc63L, hneL, hbndL⟩, emp_sepConj]; sep_perm
    have hpq0 := pack_empty_vec_u8 m.Block (rb0.x0 + 0x78#64) hpq24
    rw [show (rb0.x0 + 0x78#64) + 0x10#64 = rb0.x0 + 0x88#64 by bv_omega] at hpq0
    sep_rw [hpq0]; sep_rw [hvL]
    exact tr_join_sess_close m.Block rb0.x0 sdMid hsd344
  sep_rw [hrepack_sess]
  sym_bind_regs r240
  exact Reaches.mono_pre (by sep_frame)
    (tr_post_try_from_240 m { sdMid with pqRatchetState := [] } chs optSc
      (assembledSc104 rb.x2 rb.x3 rb.x4 rb.x17 (rb.x8.truncate 32) (rb.x18.truncate 8)
        s130 s134 rb.x9 rb.simd.v0 (rb.x12.truncate 8) (rb.x15.truncate 32) rb.x16
        (rb.x14.truncate 32) rb.x11 (rb.x13.truncate 32) s120 b128 (rb.x10.truncate 32))
      rkBytes pad4 sdMid.pqRatchetState sdMid.previousCounter selfSession pqCap pqBuf
      reqStack physAvail slotsAvail physNeed slotsNeed rb0 r240
      hpl hcode hdrop hcst3a0 hrt hm hRemoteIk hsret_al hsret264 hrcs_cond
      (assembledSc104_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs130 hs134 hs120)
      hpack_sc hrk32 hpad4 hpqLe hpq63 hpqNe hpqBnd
      hsp_al hsp_bound hstack_req
      rfl c_29 (c_19.trans (b_19.trans (a_19.trans e_19)))
      c_20 c_21 c_22 (c_23.trans (b_23.trans (a_23.trans e_23))) c_24
      (simdCsEq_v8_15 hsimd_try))

end LibsignalBinary.Proofs.Protocol.TripleRatchet11e1
