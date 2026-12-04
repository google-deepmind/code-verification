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
public import LibsignalBinary.Proofs.Protocol.TripleRatchet1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet4 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet7 -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionBuild1
import LibsignalBinary.Proofs.Protocol.TripleRatchet6
import LibsignalBinary.Proofs.Protocol.TripleRatchet8

/-!
# `OutgoingTripleRatchet::from_session_state` `pq_ratchet_state` Take & Version Dispatch (`Protocol.TripleRatchet9a`, `P118`)

Session-framing helpers, pre-take `PublicKey::deserialize` error seam (`+0x044`), and post-`take`
`ckBytes` load / `pq_ratchet_state` `mem::take` / version check (`+0x0f0 .. +0x204`) for `P118`
(`OutgoingTripleRatchet::from_session_state`, `0x263f50`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.TripleRatchet9a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp
  SepPersistent Entails Reaches regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsToUninit_add sepExists_intro emp_sepConj)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.LibsignalSession (PublicKey)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym ProtocolPlacementCore
  ProtocolCoreCtx ProtocolAllocDropCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own
  VecProtoMessageKeyOwn ProtoChainKeyData OptProtoChainKeyOwn ProtoChainData ProtoChainOwn
  VecProtoChainOwn OptProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn ProtoSessionData
  SessionStructureOwn OutgoingTripleRatchetResultOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (decodeIdentityKey)
open LibsignalBinary.Proofs.Protocol.CoreCurve (curveKeyPairDecode)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp reaches_forget_ptsTo
  reaches_merge_uninit ptsToU64_pair_eq SimdCsEq simdCsEq_v8_15)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (list_len32_expand
  zext64_trunc8 trunc32_zext64 trunc16_zext64 le16_w16 le32_w32 le64_w64
  vec_slice_borrow)
open LibsignalBinary.Proofs.Protocol.TripleRatchet1 (otrFromSessionStateAtom)
open LibsignalBinary.Proofs.Protocol.TripleRatchet4 (protoChainKeyDecode protoSenderChainDecode
  protoSessionVersion sessionStateRemoteIkExactSpec
  otrExtract otrSessionAfter otrFromStackNeed OtrSavedStack
  reaches_forget_ptsTo_merge otr_err_tail_19c otr_err_dealloc_50c)
open LibsignalBinary.Proofs.Protocol.TripleRatchet6 (join_pts)
open LibsignalBinary.Proofs.Protocol.TripleRatchet7 (sessionStateRemoteIkSym OtrPostTakeStack)
open LibsignalBinary.Proofs.Protocol.TripleRatchet8 (otr_post_take_204)
open LibsignalBinary.Generated.Protocol (cst16_off120Atom cst16_off120AtomId)

local macro "merge_uninit_at" p:term:max p2:term:max m:term:max n:term:max : tactic =>
  `(tactic|
    refine reaches_merge_uninit $p $m $n (by decide)
      (by rw [show $p + BitVec.ofNat 64 $m = $p2 by bv_omega]; sep_frame; exact Entails.rfl) ?_)

local macro "forget_ptsTo_merge" p:term:max p2:term:max m:term:max n:term:max : tactic =>
  `(tactic|
    refine reaches_forget_ptsTo_merge $p $p2 $m $n (by bv_omega) (by decide) ?_
      (by sep_frame; exact Entails.rfl) ?_ <;> [simp; skip])

/-! ## 1. Session Framing & Pre-Take Error Helpers -/

@[expose] def OtrSessRest (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (sd : ProtoSessionData) : SepProp :=
  RustVecU8Own block ptr .full sd.localIdentityPublic ∗
  RustVecU8Own block (ptr + 0x18#64) .full sd.remoteIdentityPublic ∗
  RustVecU8Own block (ptr + 0x30#64) .full sd.rootKey ∗
  VecProtoChainOwn block (ptr + 0x48#64) .full sd.receiverChains ∗
  RustVecU8Own block (ptr + 0x60#64) .full sd.aliceBaseKey ∗
  OptPendingPreKeyOwn block (ptr + 0xf8#64) .full sd.pendingPreKey ∗
  OptPendingKyberOwn block (ptr + 0x128#64) .full sd.pendingKyberPreKey ∗
  ptsToU32 (ptr + 0x14c#64) .full sd.previousCounter ∗
  ptsToU32 (ptr + 0x150#64) .full sd.remoteRegistrationId ∗
  ptsToU32 (ptr + 0x154#64) .full sd.localRegistrationId

theorem session_otr_open (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (sd : ProtoSessionData) :
    SessionStructureOwn block ptr .full sd ⊢
      ⌜ptr.toNat + 344 ≤ 2 ^ 64⌝ ∗
      RustVecU8Own block (ptr + 0x78#64) .full sd.pqRatchetState ∗
      OptProtoChainOwn block (ptr + 0x90#64) .full sd.senderChain ∗
      ptsToU32 (ptr + 0x148#64) .full sd.sessionVersion ∗
      OtrSessRest block ptr sd := by
  dsimp only [SessionStructureOwn, OtrSessRest]
  sep_frame

theorem session_otr_close (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (sd : ProtoSessionData) (pq' : List (BitVec 8))
    (hsd344 : ptr.toNat + 344 ≤ 2 ^ 64) :
    (RustVecU8Own block (ptr + 0x78#64) .full pq' ∗
      OptProtoChainOwn block (ptr + 0x90#64) .full sd.senderChain ∗
      ptsToU32 (ptr + 0x148#64) .full sd.sessionVersion ∗
      OtrSessRest block ptr sd) ⊢
    SessionStructureOwn block ptr .full { sd with pqRatchetState := pq' } := by
  dsimp only [SessionStructureOwn, OtrSessRest]
  rw [pure_eq_emp hsd344, emp_sepConj]
  sep_frame

theorem pack_empty_vec_u8 (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64)
    (hhdr24 : hdrPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsTo hdrPtr .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
      ptsTo (hdrPtr + 0x10#64) .full (leBytes64 0#64)) ⊢
    RustVecU8Own block hdrPtr .full [] := by
  rw [← ptsToU64_pair_eq hdrPtr]
  dsimp only [RustVecU8Own, ptsToU64, List.length_nil]
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ 1#64)
  simp only [↓reduceIte]
  have hp : hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ 0 ≤ 0 ∧ 0 < 2 ^ 63 ∧
      (1#64 : BitVec 64) ≠ 0#64 ∧ (1#64 : BitVec 64).toNat + 0 ≤ 2 ^ 64 :=
    ⟨hhdr24, by omega, by decide, by decide, by decide⟩
  rw [pure_eq_emp hp, emp_sepConj]
  simp only [BitVec.ofNat, OfNat.ofNat]
  sep_frame

/-- Error exit after `PublicKey::deserialize` returns `Err` (`+0x044 .. +0x05c -> +0x19c`). -/
theorem otr_sr_deser_err_044 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sd : ProtoSessionData)
    (reqStack physAvail slotsAvail physNeed slotsNeed : Nat)
    (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded otrFromSessionStateAtom pl)
    (hcst120 : ctx ⊢ ptsTo (pl.atomAddr cst16_off120AtomId) .discarded cst16_off120Atom.bytes)
    (hsret_al : rb0.x8.toNat % 8 = 0) (hsret200 : rb0.x8.toNat + 200 ≤ 2 ^ 64)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bound : 384 ≤ rb0.sp.toNat) (hstack_req : 384 ≤ reqStack)
    (e_sp : rb.sp = rb0.sp - 384#64) (e_29 : rb.x29 = rb0.sp - 384#64 + 0x120#64)
    (e_19 : rb.x19 = rb0.x8) (hsimd : SimdCsEq rb0 rb) :
    Reaches onExit (pl.atomAddr otrFromSessionStateAtom.id + 0x44#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 384#64) (reqStack - 384) ∗
        ptsToUninit (rb0.sp - 384#64) 232 ∗
        ptsToU8 (rb0.sp - 384#64 + 0xe8#64) .full 1#8 ∗
        ptsToUninit (rb0.sp - 384#64 + 0xe9#64) 55 ∗
        OtrSavedStack (rb0.sp - 384#64) rb0 ∗
        ptsToUninit rb0.x8 200 ∗
        SessionStructureOwn m.Block rb0.x0 .full sd ∗
        m.Heap physAvail slotsAvail)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp reqStack ∗
        (∃ₛ pa sa : Nat,
          ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
          OutgoingTripleRatchetResultOwn m.Block rb0.x8 .full
            (.error (.invalidSessionStructure .missingSenderChain)) ∗
          SessionStructureOwn m.Block rb0.x0 .full sd ∗
          m.Heap pa sa)) := by
  have hr : rb =
      { rb with sp := rb0.sp - 384#64, x29 := rb0.sp - 384#64 + 0x120#64, x19 := rb0.x8 } := by
    cases rb; dsimp only at e_sp e_29 e_19 ⊢; rw [e_sp, e_29, e_19]
  rw [hr]
  dsimp only [ptsToU8]
  sym_steps to 0x19c
  forget_ptsTo_merge (rb0.sp - 384#64 + 0xe8#64) (rb0.sp - 384#64 + 0xe9#64) 1 55
  refine reaches_merge_uninit (rb0.sp - 384#64) 232 56 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs r19c
  exact Reaches.mono_pre (by sep_frame)
    (otr_err_tail_19c m sd .missingSenderChain reqStack physAvail slotsAvail physNeed slotsNeed
      rb0 r19c hcode hcst120 hsret_al hsret200 hsp_al hsp_bound hstack_req rfl rfl hsimd)

/-! ## 2. Post-`take` `+0x0f0 .. +0x204` (`ckBytes` Load, `pq_ratchet_state` Take, Version Check) -/

private def OtrDead0f0 (rest : SepProp) : SepProp := rest

set_option maxHeartbeats 240000 in
private theorem step_0f0_to_154 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (rb0 rb : MachineRegs) (reqStack pqCap pqLen : Nat) (pqBuf bufCk : BitVec 64)
    (ckIdx rawVer : BitVec 32)
    (ck0 ck1 ck2 ck3 ck4 ck5 ck6 ck7 ck8 ck9 ck10 ck11 ck12 ck13 ck14 ck15
      ck16 ck17 ck18 ck19 ck20 ck21 ck22 ck23 ck24 ck25 ck26 ck27 ck28 ck29 ck30 ck31 : BitVec 8)
    (dead : SepProp) (post : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded otrFromSessionStateAtom pl)
    (hsd344 : rb0.x0.toNat + 344 ≤ 2 ^ 64)
    (hck_bnd : bufCk.toNat + 32 ≤ 2 ^ 64)
    (_hsp_al : rb0.sp.toNat % 16 = 0) (_hsp_bound : 384 ≤ rb0.sp.toNat)
    (e_sp : rb.sp = rb0.sp - 384#64) (e_29 : rb.x29 = rb0.sp - 384#64 + 0x120#64)
    (e_19 : rb.x19 = rb0.x8) (e_20 : rb.x20 = rb0.x0)
    (hk : ∀ r154 : MachineRegs,
      r154.sp = rb0.sp - 384#64 → r154.x29 = rb0.sp - 384#64 + 0x120#64 →
      r154.x19 = rb0.x8 → r154.x20 = rb0.x0 →
      r154.x0 = pqBuf → r154.x1 = BitVec.ofNat 64 pqCap →
      r154.x9 = BitVec.zeroExtend 64 (if rawVer = 0#32 then 2#32 else rawVer) →
      r154.x10 = word64OfBytesLE [ck4, ck5, ck6, ck7, ck8, ck9, ck10, ck11, ck12, ck13, ck14] 0 →
      r154.x11 = BitVec.ofNat 64 pqLen →
      r154.x12 = word64OfBytesLE [ck15, ck16, ck17, ck18, ck19, ck20, ck21, ck22, ck23, ck24, ck25, ck26, ck27, ck28, ck29, ck30, ck31] 0 →
      r154.x13 = BitVec.zeroExtend 64 ckIdx →
      r154.x14 = BitVec.zeroExtend 64 (word32OfBytesLE [ck0, ck1, ck2, ck3, ck4, ck5, ck6, ck7, ck8, ck9, ck10, ck11, ck12, ck13, ck14, ck15, ck16, ck17, ck18, ck19, ck20, ck21, ck22, ck23, ck24, ck25, ck26, ck27, ck28, ck29, ck30, ck31] 0) →
      r154.x21 = rb.x21 → r154.x22 = rb.x22 → r154.x23 = rb.x23 → r154.x24 = rb.x24 →
      r154.x25 = word64OfBytesLE [ck7, ck8, ck9, ck10, ck11, ck12, ck13, ck14, ck15, ck16, ck17, ck18, ck19, ck20, ck21, ck22, ck23, ck24, ck25, ck26, ck27, ck28, ck29, ck30, ck31] 0 →
      r154.x26 = rb.x26 → r154.x27 = rb.x27 → r154.x28 = rb.x28 →
      r154.pstate = Carbon.subPState (if rawVer = 0#32 then 2#32 else rawVer) 255#32 →
      r154.simd = rb.simd →
      Reaches onExit (pl.atomAddr otrFromSessionStateAtom.id + 0x154#64)
        (ctx ∗ regsOwn r154 ∗ StackBelow (rb0.sp - 384#64) (reqStack - 384) ∗
          ptsTo (rb0.sp - 384#64 + 0xd8#64) .full [ck23, ck24, ck25, ck26, ck27, ck28, ck29, ck30] ∗
          ptsTo (rb0.sp - 384#64 + 0xe0#64) .full [ck31] ∗
          ptsTo (rb0.sp - 384#64 + 0xe8#64) .full [ck4, ck5, ck6, ck7, ck8, ck9, ck10, ck11, ck12, ck13, ck14] ∗
          ptsTo (rb0.x0 + 0x78#64) .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
          ptsTo (rb0.x0 + 0x88#64) .full (leBytes64 0#64) ∗
          ptsToU64 (rb0.x0 + 0xe0#64) .full bufCk ∗
          ptsToU32 (rb0.x0 + 0xf0#64) .full ckIdx ∗
          ptsToU32 (rb0.x0 + 0x148#64) .full rawVer ∗
          ptsTo bufCk .full
            [ck0, ck1, ck2, ck3, ck4, ck5, ck6, ck7, ck8, ck9, ck10, ck11, ck12, ck13, ck14, ck15,
             ck16, ck17, ck18, ck19, ck20, ck21, ck22, ck23, ck24, ck25, ck26, ck27, ck28, ck29, ck30, ck31] ∗
          dead)
        post) :
    Reaches onExit (pl.atomAddr otrFromSessionStateAtom.id + 0xf0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 384#64) (reqStack - 384) ∗
        ptsToUninit (rb0.sp - 384#64 + 0xd8#64) 8 ∗
        ptsToUninit (rb0.sp - 384#64 + 0xe0#64) 1 ∗
        ptsToUninit (rb0.sp - 384#64 + 0xe8#64) 11 ∗
        ptsTo (rb0.x0 + 0x78#64) .full (leBytes64 (BitVec.ofNat 64 pqCap) ++ leBytes64 pqBuf) ∗
        ptsToU64 (rb0.x0 + 0x88#64) .full (BitVec.ofNat 64 pqLen) ∗
        ptsToU64 (rb0.x0 + 0xe0#64) .full bufCk ∗
        ptsToU32 (rb0.x0 + 0xf0#64) .full ckIdx ∗
        ptsToU32 (rb0.x0 + 0x148#64) .full rawVer ∗
        ptsTo bufCk .full
          [ck0, ck1, ck2, ck3, ck4, ck5, ck6, ck7, ck8, ck9, ck10, ck11, ck12, ck13, ck14, ck15,
           ck16, ck17, ck18, ck19, ck20, ck21, ck22, ck23, ck24, ck25, ck26, ck27, ck28, ck29, ck30, ck31] ∗
        dead)
      post := by
  have _ := hsd344; have _ := hck_bnd
  have hr : rb =
      { rb with sp := rb0.sp - 384#64, x29 := rb0.sp - 384#64 + 0x120#64
                x19 := rb0.x8, x20 := rb0.x0 } := by
    cases rb; dsimp only at e_sp e_29 e_19 e_20 ⊢; rw [e_sp, e_29, e_19, e_20]
  rw [hr]
  conv => arg 3; dsimp only [ptsToU64, ptsToU32]
  sym_steps to 0x134
  dsimp only [Carbon.Pure.readSlice, List.drop, List.take]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, zext64_trunc8, trunc16_zext64, le16_w16, le64_w64]
  have hje8 :
      (ptsTo (rb0.sp - 384#64 + 0xe8#64) .full [ck4, ck5] ∗
        ptsTo (rb0.sp - 384#64 + 0xea#64) .full [ck6] ∗
        ptsTo (rb0.sp - 384#64 + 0xeb#64) .full [ck7, ck8, ck9, ck10, ck11, ck12, ck13, ck14]) ⊢
      ptsTo (rb0.sp - 384#64 + 0xe8#64) .full [ck4, ck5, ck6, ck7, ck8, ck9, ck10, ck11, ck12, ck13, ck14] := by
    rw [join_pts (rb0.sp - 384#64 + 0xea#64) (rb0.sp - 384#64 + 0xeb#64) [ck6]
          [ck7, ck8, ck9, ck10, ck11, ck12, ck13, ck14] (by simp) (by simp),
        join_pts (rb0.sp - 384#64 + 0xe8#64) (rb0.sp - 384#64 + 0xea#64) [ck4, ck5] _
          (by simp) (by simp)]
    exact Entails.rfl
  sep_rw [hje8]
  by_cases hv0 : rawVer = 0#32
  · subst hv0
    sym_steps to 0x154
    dsimp only [Carbon.Pure.readSlice, List.drop, List.take]
    simp only [zext64_trunc8]
    sym_bind_regs r154
    exact Reaches.mono_pre (by sep_frame)
      (hk r154 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  · have hbeqf : (rawVer == 0#32) = false := beq_eq_false_iff_ne.mpr hv0
    sym_steps to 0x154
    dsimp only [Carbon.Pure.readSlice, List.drop, List.take]
    simp only [zext64_trunc8,
      show BitVec.truncate 32 0#64 = 0#32 from rfl, hbeqf, Bool.false_eq_true, ↓reduceIte]
    sym_bind_regs r154
    exact Reaches.mono_pre (by sep_frame)
      (hk r154 rfl rfl rfl rfl rfl rfl
        (by dsimp only [r154]; simp only [hv0, ↓reduceIte])
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by dsimp only [r154]; simp only [show BitVec.truncate 32 255#64 = 255#32 from rfl,
          hv0, ↓reduceIte])
        rfl)

private theorem bls_255_iff (ver : BitVec 32) :
    ConditionHolds .LS (Carbon.subPState ver 255#32) = decide (ver.toNat < 256) := by
  rw [Carbon.conditionHolds_LS_subPState]
  simp only [BitVec.le_def, show (255#32 : BitVec 32).toNat = 255 from rfl]
  by_cases h : ver.toNat < 256
  · have hle : ver.toNat ≤ 255 := by omega
    simp [h, hle]
  · have hnle : ¬(ver.toNat ≤ 255) := by omega
    simp [h, hnle]

set_option maxHeartbeats 240000 in
theorem otr_take_pq_0f0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sd : ProtoSessionData)
    (ch : ProtoChainData) (ckData : ProtoChainKeyData)
    (srPk : PublicKey) (pad9f : BitVec 8)
    (reqStack physAvail slotsAvail physNeed slotsNeed : Nat)
    (rb0 rb : MachineRegs)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded otrFromSessionStateAtom pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hcst120 : ctx ⊢ ptsTo (pl.atomAddr cst16_off120AtomId) .discarded cst16_off120Atom.bytes)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hRemoteIk : ∀ sretPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr sessionStateRemoteIkSym) ctx
        (sessionStateRemoteIkExactSpec pl m.Block sretPtr rb0.x0 .full
          { sd with pqRatchetState := [] } 176))
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hsret_al : rb0.x8.toNat % 8 = 0) (hsret200 : rb0.x8.toNat + 200 ≤ 2 ^ 64)
    (hsd344 : rb0.x0.toNat + 344 ≤ 2 ^ 64)
    (hsc_eq : sd.senderChain = some ch) (hdes : PublicKey.deserialize ch.senderRatchetKey = .ok srPk)
    (hsk32 : ch.senderRatchetKeyPrivate.length = 32)
    (hck_opt : ch.chainKey = some ckData) (hck32 : ckData.key.length = 32)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bound : 384 ≤ rb0.sp.toNat)
    (hstack_req : otrFromStackNeed m ≤ reqStack)
    (e_sp : rb.sp = rb0.sp - 384#64) (e_29 : rb.x29 = rb0.sp - 384#64 + 0x120#64)
    (e_19 : rb.x19 = rb0.x8) (e_20 : rb.x20 = rb0.x0)
    (e_21 : rb.x21 = BitVec.zeroExtend 64 (ch.senderRatchetKeyPrivate.getD 31 0#8))
    (e_22 : rb.x22 = BitVec.zeroExtend 64 (ch.senderRatchetKeyPrivate.getD 0 0#8))
    (e_23 : rb.x23 = word64OfBytesLE (srPk.bytes.toList.drop 15) 0)
    (e_24 : rb.x24 = word64OfBytesLE (srPk.bytes.toList.drop 7) 0)
    (e_26 : rb.x26 = word64OfBytesLE (ch.senderRatchetKeyPrivate.drop 7) 0)
    (e_27 : rb.x27 = word64OfBytesLE (ch.senderRatchetKeyPrivate.drop 15) 0)
    (e_28 : rb.x28 = word64OfBytesLE (ch.senderRatchetKeyPrivate.drop 23) 0)
    (hsimd : SimdCsEq rb0 rb) :
    let sp := rb0.sp - 384#64
    Reaches onExit (pl.atomAddr otrFromSessionStateAtom.id + 0xf0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp (reqStack - 384) ∗
        ptsToUninit sp 128 ∗
        ptsTo (sp + 0x80#64) .full (ch.senderRatchetKeyPrivate.drop 1 |>.take 4) ∗
        ptsTo (sp + 0x84#64) .full (ch.senderRatchetKeyPrivate.drop 5 |>.take 2) ∗
        ptsToUninit (sp + 0x86#64) 2 ∗
        ptsTo (sp + 0x88#64) .full (srPk.bytes.toList.drop 23 |>.take 8) ∗
        ptsTo (sp + 0x90#64) .full (srPk.bytes.toList.drop 31 |>.take 1) ∗
        ptsToUninit (sp + 0x91#64) 7 ∗
        ptsTo (sp + 0x98#64) .full ((srPk.bytes.toList.take 7) ++ [pad9f]) ∗
        ptsToUninit (sp + 0xa0#64) 128 ∗
        OtrSavedStack sp rb0 ∗
        ptsToUninit rb0.x8 200 ∗
        RustVecU8Own m.Block (rb0.x0 + 0x78#64) .full sd.pqRatchetState ∗
        RustVecU8Own m.Block (rb0.x0 + 0x90#64) .full ch.senderRatchetKey ∗
        RustVecU8Own m.Block (rb0.x0 + 0xa8#64) .full ch.senderRatchetKeyPrivate ∗
        VecProtoMessageKeyOwn m.Block (rb0.x0 + 0xc0#64) .full ch.messageKeys ∗
        OptProtoChainKeyOwn m.Block (rb0.x0 + 0xd8#64) .full (some ckData) ∗
        ptsToU32 (rb0.x0 + 0x148#64) .full sd.sessionVersion ∗
        OtrSessRest m.Block rb0.x0 sd ∗
        m.Heap physAvail slotsAvail)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp reqStack ∗
        (∃ₛ pa sa : Nat,
          ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
          OutgoingTripleRatchetResultOwn m.Block rb0.x8 .full (otrExtract sd) ∗
          SessionStructureOwn m.Block rb0.x0 .full (otrSessionAfter sd) ∗
          m.Heap pa sa)) := by
  intro sp
  have hsc_dec : sd.senderChain.bind protoSenderChainDecode =
      some ⟨⟨srPk, ⟨⟨VerifiedLibraries.Common.clampScalarBytes ch.senderRatchetKeyPrivate,
        by simp [VerifiedLibraries.Common.clampScalarBytes, hsk32]⟩⟩⟩,
       ⟨CryptoGames.HKDF.bytesToKey32 ckData.key, ckData.index⟩⟩ := by
    simp [hsc_eq, protoSenderChainDecode, curveKeyPairDecode, hdes, hsk32,
      hck_opt, protoChainKeyDecode, hck32]
  have hafter : otrSessionAfter sd = { sd with pqRatchetState := [] } := by
    simp [otrSessionAfter, hsc_dec]
  rw [hafter]
  conv in (RustVecU8Own m.Block (rb0.x0 + 0x78#64) .full _) => dsimp only [RustVecU8Own]
  sym_open_inv as ⟨pqCap, pqBuf, hpqHdr24, hpqLe, hpq63, hpqNe, hpqBnd⟩
  conv in (OptProtoChainKeyOwn m.Block (rb0.x0 + 0xd8#64) .full _) =>
    dsimp only [OptProtoChainKeyOwn]
  sym_open_inv as ⟨padCk, hckOpt32, hpadCk⟩
  conv in (RustVecU8Own m.Block (rb0.x0 + 0xd8#64) .full _) => dsimp only [RustVecU8Own]
  sym_open_inv as ⟨capCk, bufCk, hckHdr24, hckLe, hck63, hckNe, hckBnd⟩
  obtain ⟨hbufCk_eq, hbufCk_bnd⟩ := vec_slice_borrow (block := m.Block) (dq := .full) hckLe hckBnd
  simp only [↓reduceIte] at hbufCk_eq
  conv => arg 3; simp only [↓reduceIte]; rw [hbufCk_eq]
  rw [hck32] at hbufCk_bnd
  rcases list_len32_expand hck32 with
    ⟨ck0, ck1, ck2, ck3, ck4, ck5, ck6, ck7, ck8, ck9, ck10, ck11, ck12, ck13, ck14, ck15,
     ck16, ck17, ck18, ck19, ck20, ck21, ck22, ck23, ck24, ck25, ck26, ck27, ck28, ck29, ck30, ck31, hck_eq⟩
  have hpairPq := ptsToU64_pair_eq (rb0.x0 + 0x78#64) (BitVec.ofNat 64 pqCap) pqBuf
  rw [show (rb0.x0 + 0x78#64) + 8#64 = rb0.x0 + 0x80#64 by bv_omega,
      show (rb0.x0 + 0x78#64) + 16#64 = rb0.x0 + 0x88#64 by bv_omega,
      show (rb0.x0 + 0xd8#64) + 8#64 = rb0.x0 + 0xe0#64 by bv_omega,
      show (rb0.x0 + 0xd8#64) + 16#64 = rb0.x0 + 0xe8#64 by bv_omega,
      show (rb0.x0 + 0xd8#64) + 24#64 = rb0.x0 + 0xf0#64 by bv_omega,
      show (rb0.x0 + 0xd8#64) + 28#64 = rb0.x0 + 0xf4#64 by bv_omega]
  rw [show (rb0.x0 + 0x78#64) + 8#64 = rb0.x0 + 0x80#64 by bv_omega] at hpairPq
  sep_rw [Entails.of_eq hpairPq]
  have hsplit128 : ptsToUninit (sp + 0xa0#64) 128 =
      (ptsToUninit (sp + 0xa0#64) 56 ∗ ptsToUninit (sp + 0xd8#64) 8 ∗
        ptsToUninit (sp + 0xe0#64) 1 ∗ ptsToUninit (sp + 0xe1#64) 7 ∗
        ptsToUninit (sp + 0xe8#64) 11 ∗ ptsToUninit (sp + 0xf3#64) 45) := by
    rw [ptsToUninit_add (addr := sp + 0xa0#64) (m := 56) (n := 72) (by decide),
        ptsToUninit_add (addr := sp + 0xa0#64 + 56#64) (m := 8) (n := 64) (by decide),
        ptsToUninit_add (addr := sp + 0xa0#64 + 56#64 + 8#64) (m := 1) (n := 63) (by decide),
        ptsToUninit_add (addr := sp + 0xa0#64 + 56#64 + 8#64 + 1#64) (m := 7) (n := 56) (by decide),
        ptsToUninit_add (addr := sp + 0xa0#64 + 56#64 + 8#64 + 1#64 + 7#64) (m := 11) (n := 45) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hsplit128]
  conv in (ptsTo bufCk .full _) => rw [hck_eq]
  let deadF : SepProp :=
    ptsToUninit sp 128 ∗
    ptsTo (sp + 0x80#64) .full (ch.senderRatchetKeyPrivate.drop 1 |>.take 4) ∗
    ptsTo (sp + 0x84#64) .full (ch.senderRatchetKeyPrivate.drop 5 |>.take 2) ∗
    ptsToUninit (sp + 0x86#64) 2 ∗
    ptsTo (sp + 0x88#64) .full (srPk.bytes.toList.drop 23 |>.take 8) ∗
    ptsTo (sp + 0x90#64) .full (srPk.bytes.toList.drop 31 |>.take 1) ∗
    ptsToUninit (sp + 0x91#64) 7 ∗
    ptsTo (sp + 0x98#64) .full ((srPk.bytes.toList.take 7) ++ [pad9f]) ∗
    ptsToUninit (sp + 0xa0#64) 56 ∗ ptsToUninit (sp + 0xe1#64) 7 ∗
    ptsToUninit (sp + 0xf3#64) 45 ∗
    OtrSavedStack sp rb0 ∗ ptsToUninit rb0.x8 200 ∗
    (if pqCap = 0 then emp
     else ptsTo pqBuf .full sd.pqRatchetState ∗
       (ptsToUninit (pqBuf + BitVec.ofNat 64 sd.pqRatchetState.length)
          (pqCap - sd.pqRatchetState.length) ∗ m.Block pqBuf pqCap)) ∗
    RustVecU8Own m.Block (rb0.x0 + 0x90#64) .full ch.senderRatchetKey ∗
    RustVecU8Own m.Block (rb0.x0 + 0xa8#64) .full ch.senderRatchetKeyPrivate ∗
    VecProtoMessageKeyOwn m.Block (rb0.x0 + 0xc0#64) .full ch.messageKeys ∗
    ptsToU64 (rb0.x0 + 0xd8#64) .full (BitVec.ofNat 64 capCk) ∗
    ptsToU64 (rb0.x0 + 0xe8#64) .full (BitVec.ofNat 64 ckData.key.length) ∗
    (if capCk = 0 then emp
     else ptsToUninit (bufCk + BitVec.ofNat 64 ckData.key.length) (capCk - ckData.key.length) ∗
       m.Block bufCk capCk) ∗
    ptsTo (rb0.x0 + 0xf4#64) .full padCk ∗
    OtrSessRest m.Block rb0.x0 sd ∗ m.Heap physAvail slotsAvail
  refine Reaches.mono_pre (by dsimp only [OtrDead0f0, deadF]; sep_frame)
    (step_0f0_to_154 rb0 rb reqStack pqCap sd.pqRatchetState.length pqBuf bufCk
      ckData.index sd.sessionVersion
      ck0 ck1 ck2 ck3 ck4 ck5 ck6 ck7 ck8 ck9 ck10 ck11 ck12 ck13 ck14 ck15
      ck16 ck17 ck18 ck19 ck20 ck21 ck22 ck23 ck24 ck25 ck26 ck27 ck28 ck29 ck30 ck31
      (OtrDead0f0 deadF) _ hcode hsd344 hbufCk_bnd hsp_al hsp_bound
      e_sp e_29 e_19 e_20
      fun r154 s_sp s_29 s_19 s_20 s_0 s_1 s_9 s_10 s_11 s_12 s_13 s_14
        s_21 s_22 s_23 s_24 s_25 s_26 s_27 s_28 s_pst s_simd => ?_)
  dsimp only [OtrDead0f0, deadF]
  have hsimd154 : SimdCsEq rb0 r154 := by dsimp only [SimdCsEq] at hsimd ⊢; rw [s_simd]; exact hsimd
  rw [← hck_eq]
  have hrepack_after :
      (ptsTo (rb0.x0 + 0x78#64) .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
        ptsTo (rb0.x0 + 0x88#64) .full (leBytes64 0#64) ∗
        RustVecU8Own m.Block (rb0.x0 + 0x90#64) .full ch.senderRatchetKey ∗
        RustVecU8Own m.Block (rb0.x0 + 0xa8#64) .full ch.senderRatchetKeyPrivate ∗
        VecProtoMessageKeyOwn m.Block (rb0.x0 + 0xc0#64) .full ch.messageKeys ∗
        ptsToU64 (rb0.x0 + 0xd8#64) .full (BitVec.ofNat 64 capCk) ∗
        ptsToU64 (rb0.x0 + 0xe0#64) .full bufCk ∗
        ptsToU64 (rb0.x0 + 0xe8#64) .full (BitVec.ofNat 64 ckData.key.length) ∗
        ptsTo bufCk .full ckData.key ∗
        (if capCk = 0 then emp
         else ptsToUninit (bufCk + BitVec.ofNat 64 ckData.key.length) (capCk - ckData.key.length) ∗
           m.Block bufCk capCk) ∗
        ptsToU32 (rb0.x0 + 0xf0#64) .full ckData.index ∗
        ptsTo (rb0.x0 + 0xf4#64) .full padCk ∗
        ptsToU32 (rb0.x0 + 0x148#64) .full sd.sessionVersion ∗
        OtrSessRest m.Block rb0.x0 sd) ⊢
      SessionStructureOwn m.Block rb0.x0 .full { sd with pqRatchetState := [] } := by
    have hpq0 := pack_empty_vec_u8 m.Block (rb0.x0 + 0x78#64) hpqHdr24
    rw [show (rb0.x0 + 0x78#64) + 0x10#64 = rb0.x0 + 0x88#64 by bv_omega] at hpq0
    sep_rw [hpq0]
    refine Entails.trans ?_ (session_otr_close m.Block rb0.x0 sd [] hsd344)
    rw [hsc_eq]
    dsimp only [OptProtoChainOwn, ProtoChainOwn]
    rw [hck_opt]
    dsimp only [OptProtoChainKeyOwn, RustVecU8Own]
    rw [pure_eq_emp (by bv_omega : (rb0.x0 + 0x90#64).toNat + 104 ≤ 2 ^ 64), emp_sepConj]
    have hckPack :
        (ptsToU64 (rb0.x0 + 0xd8#64) .full (BitVec.ofNat 64 capCk) ∗
          ptsToU64 (rb0.x0 + 0xe0#64) .full bufCk ∗
          ptsToU64 (rb0.x0 + 0xe8#64) .full (BitVec.ofNat 64 ckData.key.length) ∗
          ptsTo bufCk .full ckData.key ∗
          (if capCk = 0 then emp
           else ptsToUninit (bufCk + BitVec.ofNat 64 ckData.key.length) (capCk - ckData.key.length) ∗
             m.Block bufCk capCk) ∗
          ptsToU32 (rb0.x0 + 0xf0#64) .full ckData.index ∗
          ptsTo (rb0.x0 + 0xf4#64) .full padCk) ⊢
        (∃ₛ pad : List (BitVec 8),
          ⌜(rb0.x0 + 0x90#64 + 72#64).toNat + 32 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
          (∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
            ⌜(rb0.x0 + 0x90#64 + 72#64).toNat + 24 ≤ 2 ^ 64 ∧
              ckData.key.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧
              bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
            ptsToU64 (rb0.x0 + 0x90#64 + 72#64) .full (BitVec.ofNat 64 cap) ∗
            ptsToU64 (rb0.x0 + 0x90#64 + 72#64 + 8#64) .full bufPtr ∗
            ptsToU64 (rb0.x0 + 0x90#64 + 72#64 + 16#64) .full (BitVec.ofNat 64 ckData.key.length) ∗
            (if cap = 0 then emp
             else ptsTo bufPtr .full ckData.key ∗
               (if Dfrac.full = .full then
                 ptsToUninit (bufPtr + BitVec.ofNat 64 ckData.key.length) (cap - ckData.key.length) ∗
                   m.Block bufPtr cap
                else emp))) ∗
          ptsToU32 (rb0.x0 + 0x90#64 + 72#64 + 24#64) .full ckData.index ∗
          ptsTo (rb0.x0 + 0x90#64 + 72#64 + 28#64) .full pad) := by
      refine Entails.trans ?_ (sepExists_intro _ padCk)
      simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte]
      rw [pure_eq_emp ⟨hckOpt32, hpadCk⟩, emp_sepConj]
      refine Entails.trans ?_
        (Carbon.sepConj_mono_left _ (sepExists_intro _ capCk))
      refine Entails.trans ?_
        (Carbon.sepConj_mono_left _ (sepExists_intro _ bufCk))
      rw [pure_eq_emp ⟨hckHdr24, hckLe, hck63, hckNe, hckBnd⟩, emp_sepConj, hbufCk_eq]
      sep_frame
    sep_rw [hckPack]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sep_frame
  sep_rw [hrepack_after]
  forget_ptsTo_merge (sp + 0xe8#64) (sp + 0xf3#64) 11 45
  have _ := bls_255_iff (protoSessionVersion sd)
  have hpst' : r154.pstate = Carbon.subPState (protoSessionVersion sd) 255#32 := s_pst
  by_cases hv256 : 256 ≤ (protoSessionVersion sd).toNat
  · have hextr : otrExtract sd = .error (.invalidSessionStructure .versionTooLarge) := by
      simp only [otrExtract, hsc_dec, hv256, ↓reduceIte]
    rw [hextr]
    have hr154' : r154 =
        { r154 with
          sp := sp, x19 := rb0.x8, x0 := pqBuf, x1 := BitVec.ofNat 64 pqCap
          pstate := Carbon.subPState (protoSessionVersion sd) 255#32 } := by
      cases r154; dsimp only at s_sp s_19 s_0 s_1 hpst' ⊢; rw [s_sp, s_19, s_0, s_1, hpst']
    rw [hr154']
    sym_branch hls
    · exfalso; rw [decide_eq_true_eq] at hls; omega
    · have hsplit200 : ptsToUninit rb0.x8 200 =
          (ptsToUninit rb0.x8 16 ∗ ptsToUninit (rb0.x8 + 0x10#64) 40 ∗
            ptsToUninit (rb0.x8 + 0x38#64) 144) := by
        rw [ptsToUninit_add (addr := rb0.x8) (m := 16) (n := 184) (by decide),
            ptsToUninit_add (addr := rb0.x8 + 16#64) (m := 40) (n := 144) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [hsplit200]
      sym_steps to 0x178
      apply Carbon.Reaches.with_ctx_ptsTo_discarded hcst120
      sym_step
      apply Carbon.Reaches.drop_discarded_after_regs
      sym_steps to 0x50c
      forget_ptsTo_merge (rb0.x8 + 0x18#64) (rb0.x8 + 0x20#64) 8 24
      forget_ptsTo_merge (rb0.x8 + 0x17#64) (rb0.x8 + 0x18#64) 1 32
      forget_ptsTo_merge (rb0.x8 + 0x15#64) (rb0.x8 + 0x17#64) 2 33
      forget_ptsTo_merge (rb0.x8 + 0x11#64) (rb0.x8 + 0x15#64) 4 35
      forget_ptsTo_merge (rb0.x8 + 0x10#64) (rb0.x8 + 0x11#64) 1 39
      refine reaches_forget_ptsTo (sp + 0xe0#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_
      refine reaches_forget_ptsTo (sp + 0xd8#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
      refine reaches_forget_ptsTo (sp + 0x98#64) 8
        (by sep_frame; exact Entails.rfl) (by simp [srPk.bytes.toList_length]) ?_
      refine reaches_forget_ptsTo (sp + 0x90#64) 1
        (by sep_frame; exact Entails.rfl) (by simp [srPk.bytes.toList_length]) ?_
      refine reaches_forget_ptsTo (sp + 0x88#64) 8
        (by sep_frame; exact Entails.rfl) (by simp [srPk.bytes.toList_length]) ?_
      refine reaches_forget_ptsTo (sp + 0x84#64) 2
        (by sep_frame; exact Entails.rfl) (by simp [hsk32]) ?_
      refine reaches_forget_ptsTo (sp + 0x80#64) 4
        (by sep_frame; exact Entails.rfl) (by simp [hsk32]) ?_
      merge_uninit_at (sp + 0xe1#64) (sp + 0xe8#64) 7 56
      merge_uninit_at (sp + 0xe0#64) (sp + 0xe1#64) 1 63
      merge_uninit_at (sp + 0xd8#64) (sp + 0xe0#64) 8 64
      merge_uninit_at (sp + 0xa0#64) (sp + 0xd8#64) 56 72
      merge_uninit_at (sp + 0x98#64) (sp + 0xa0#64) 8 128
      merge_uninit_at (sp + 0x91#64) (sp + 0x98#64) 7 136
      merge_uninit_at (sp + 0x90#64) (sp + 0x91#64) 1 143
      merge_uninit_at (sp + 0x88#64) (sp + 0x90#64) 8 144
      merge_uninit_at (sp + 0x86#64) (sp + 0x88#64) 2 152
      merge_uninit_at (sp + 0x84#64) (sp + 0x86#64) 2 154
      merge_uninit_at (sp + 0x80#64) (sp + 0x84#64) 4 156
      refine reaches_merge_uninit sp 128 160 (by decide) (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs r50c
      exact Reaches.mono_pre (by sep_frame)
        (otr_err_dealloc_50c m { sd with pqRatchetState := [] } .versionTooLarge
          pqCap pqBuf sd.pqRatchetState reqStack physAvail slotsAvail physNeed slotsNeed
          rb0 r50c hpl hcode hrt hm hsret200 hpqLe hpq63 hpqNe hsp_al hsp_bound
          (by unfold otrFromStackNeed at hstack_req; omega)
          rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd154))
  · have hv_lt : (protoSessionVersion sd).toNat < 256 := by omega
    have hextr : otrExtract sd =
        (match decodeIdentityKey sd.localIdentityPublic with
         | .error _ => .error (.invalidSessionStructure .missingSenderChain)
         | .ok localIk =>
           match TripleRatchet4.protoRemoteIkDecode sd.remoteIdentityPublic with
           | .error _ => .error (.invalidSessionStructure .missingRemoteIdentity)
           | .ok none => .error (.invalidSessionStructure .missingRemoteIdentity)
           | .ok (some remoteIk) =>
             .ok ⟨⟨srPk, ⟨⟨VerifiedLibraries.Common.clampScalarBytes ch.senderRatchetKeyPrivate,
                    by simp [VerifiedLibraries.Common.clampScalarBytes, hsk32]⟩⟩⟩,
                  ⟨CryptoGames.HKDF.bytesToKey32 ckData.key, ckData.index⟩,
                  sd.previousCounter, sd.pqRatchetState,
                  BitVec.ofNat 8 (protoSessionVersion sd).toNat, localIk, remoteIk⟩) := by
      dsimp only [otrExtract]; rw [hsc_dec]; simp only [hv256, ↓reduceIte]; rfl
    rw [hextr]
    have hr154' : r154 =
        { r154 with
          pstate := Carbon.subPState (protoSessionVersion sd) 255#32 } := by
      cases r154; dsimp only at hpst' ⊢; rw [hpst']
    rw [hr154']
    sym_branch hls
    · have hpt_pack :
          (ptsToUninit sp 128 ∗
            ptsTo (sp + 0x80#64) .full (ch.senderRatchetKeyPrivate.drop 1 |>.take 4) ∗
            ptsTo (sp + 0x84#64) .full (ch.senderRatchetKeyPrivate.drop 5 |>.take 2) ∗
            ptsToUninit (sp + 0x86#64) 2 ∗
            ptsTo (sp + 0x88#64) .full (srPk.bytes.toList.drop 23 |>.take 8) ∗
            ptsTo (sp + 0x90#64) .full (srPk.bytes.toList.drop 31 |>.take 1) ∗
            ptsToUninit (sp + 0x91#64) 7 ∗
            ptsTo (sp + 0x98#64) .full ((srPk.bytes.toList.take 7) ++ [pad9f]) ∗
            ptsToUninit (sp + 0xa0#64) 56 ∗
            ptsTo (sp + 0xd8#64) .full [ck23, ck24, ck25, ck26, ck27, ck28, ck29, ck30] ∗
            ptsTo (sp + 0xe0#64) .full [ck31] ∗
            ptsToUninit (sp + 0xe1#64) 7 ∗
            ptsToUninit (sp + 0xe8#64) 56) ⊢
          OtrPostTakeStack sp srPk.bytes.toList ch.senderRatchetKeyPrivate ckData.key pad9f := by
        rw [hck_eq]
        dsimp only [OtrPostTakeStack, List.drop, List.take]
        sep_frame
      sep_rw [hpt_pack]
      have hx10_eq : r154.x10 = word64OfBytesLE (ckData.key.drop 4) 0 := by
        rw [s_10, hck_eq]; rfl
      have hx12_eq : r154.x12 = word64OfBytesLE (ckData.key.drop 15) 0 := by
        rw [s_12, hck_eq]; rfl
      have hx14_eq : r154.x14 = BitVec.zeroExtend 64 (word32OfBytesLE ckData.key 0) := by
        rw [s_14, hck_eq]
      have hx25_eq : r154.x25 = word64OfBytesLE (ckData.key.drop 7) 0 := by
        rw [s_25, hck_eq]; rfl
      sym_bind_regs r204
      exact Reaches.mono_pre (by sep_frame)
        (otr_post_take_204 m { sd with pqRatchetState := [] } srPk
          ch.senderRatchetKeyPrivate ckData.key ckData.index (protoSessionVersion sd)
          pad9f pqCap pqBuf sd.pqRatchetState reqStack physAvail slotsAvail physNeed slotsNeed
          rb0 r204 hpl hcode hcore hdrop hlog hcst120 hrt hm hRemoteIk
          hlog_align hlog_bnd hsret_al hsret200 hsk32 hck32 hv_lt hpqLe hpq63 hpqNe hpqBnd
          hsp_al hsp_bound (by unfold otrFromStackNeed at hstack_req; omega)
          s_sp s_29 s_19 s_20 s_0 s_1 s_9 hx10_eq s_11 hx12_eq s_13 hx14_eq
          (s_21.trans e_21) (s_22.trans e_22) (s_23.trans e_23) (s_24.trans e_24)
          hx25_eq (s_26.trans e_26) (s_27.trans e_27) (s_28.trans e_28) hsimd154)
    · exfalso; rw [decide_eq_false_iff_not] at hls; exact hls hv_lt

end LibsignalBinary.Proofs.Protocol.TripleRatchet9a
