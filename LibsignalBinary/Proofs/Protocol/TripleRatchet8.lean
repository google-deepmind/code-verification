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
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionBuild1
import LibsignalBinary.Proofs.Protocol.TripleRatchet5
import LibsignalBinary.Proofs.Protocol.TripleRatchet8a

/-!
# `OutgoingTripleRatchet::from_session_state` Post-Take Dispatch (`Protocol.TripleRatchet8`, `P118`)

Proves `otr_post_take_204` (`+0x204 .. +0x2d8`, `PublicKey::try_from` + `remote_identity_key`
dispatch across all 4 `PublicKey::deserialize` cases and all 3 `remote_identity_key` cases)
for `P118` (`OutgoingTripleRatchet::from_session_state`, `0x263f50`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.TripleRatchet8

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp
  SepPersistent Entails Reaches regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsToUninit_add ptsTo_append sepExists_intro sepConj_assoc emp_sepConj)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.LibsignalSession (PublicKey SenderChain OutgoingTripleRatchet SignalProtocolError)
open VerifiedLibraries.Common (clampScalarBytes)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym ProtocolPlacementCore
  ProtocolCoreCtx ProtocolAllocDropCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own VecProtoChainOwn OptProtoChainOwn
  OptPendingPreKeyOwn OptPendingKyberOwn ProtoSessionData SessionStructureOwn
  OutgoingTripleRatchetResultOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (decodeIdentityKey)
open LibsignalBinary.Proofs.Protocol.CoreCurve (CurvePubKeyResultOwn
  publicKeyDeserializeSpec_frameX16 publicKeyDeserializeSpec_frameX30
  public_key_try_from_sym_ok)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp
  reaches_forget_ptsTo reaches_merge_uninit ptsToU64_pair_eq
  SimdCsEq simdCsEq_v8_15 simdCsEq_step)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (deser_cases vec_slice_borrow)
open LibsignalBinary.Proofs.Protocol.TripleRatchet1 (otrFromSessionStateAtom)
open LibsignalBinary.Proofs.Protocol.TripleRatchet4 (protoRemoteIkDecode
  sessionStateRemoteIkExactSpec OtrSavedStack)
open LibsignalBinary.Proofs.Protocol.TripleRatchet5 (otr_try_local_err_tail)
open LibsignalBinary.Proofs.Protocol.TripleRatchet7 (sessionStateRemoteIkSym
  OtrPostTakeStack leBytes32_of_lt_256 collapse_post_take_stack_err)
open LibsignalBinary.Proofs.Protocol.TripleRatchet8a (otr_post_take_local_ok)
open LibsignalBinary.Generated.Protocol (cst16_off120Atom cst16_off120AtomId)

attribute [local simp]
  publicKeyDeserializeSpec_frameX16 publicKeyDeserializeSpec_frameX30

local macro "merge_uninit_at" p:term:max p2:term:max m:term:max n:term:max : tactic =>
  `(tactic|
    refine reaches_merge_uninit $p $m $n (by decide)
      (by rw [show $p + BitVec.ofNat 64 $m = $p2 by bv_omega]; sep_frame; exact Entails.rfl) ?_)

/-! ## 1. Post-Take `PublicKey::try_from` & `remote_identity_key` Dispatch (`+0x204 .. +0x2d8`) -/

private def SessTailAfterLocalIk (block : BitVec 64 → Nat → SepProp)
    (statePtr : BitVec 64) (sd : ProtoSessionData) : SepProp :=
  RustVecU8Own block (statePtr + 0x18#64) .full sd.remoteIdentityPublic ∗
  RustVecU8Own block (statePtr + 0x30#64) .full sd.rootKey ∗
  VecProtoChainOwn block (statePtr + 0x48#64) .full sd.receiverChains ∗
  RustVecU8Own block (statePtr + 0x60#64) .full sd.aliceBaseKey ∗
  RustVecU8Own block (statePtr + 0x78#64) .full sd.pqRatchetState ∗
  OptProtoChainOwn block (statePtr + 0x90#64) .full sd.senderChain ∗
  OptPendingPreKeyOwn block (statePtr + 0xf8#64) .full sd.pendingPreKey ∗
  OptPendingKyberOwn block (statePtr + 0x128#64) .full sd.pendingKyberPreKey ∗
  ptsToU32 (statePtr + 0x148#64) .full sd.sessionVersion ∗
  ptsToU32 (statePtr + 0x14c#64) .full sd.previousCounter ∗
  ptsToU32 (statePtr + 0x150#64) .full sd.remoteRegistrationId ∗
  ptsToU32 (statePtr + 0x154#64) .full sd.localRegistrationId

private theorem session_local_ik_eq (block : BitVec 64 → Nat → SepProp)
    (statePtr : BitVec 64) (sd : ProtoSessionData) :
    SessionStructureOwn block statePtr .full sd =
      (⌜statePtr.toNat + 344 ≤ 2 ^ 64⌝ ∗
        RustVecU8Own block statePtr .full sd.localIdentityPublic ∗
        SessTailAfterLocalIk block statePtr sd) := rfl

set_option maxHeartbeats 240000 in
private theorem otr_local_err_4dc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sdAfter : ProtoSessionData)
    (sr sk ck : List (BitVec 8)) (ckIdx : BitVec 32) (verByte pad9f : BitVec 8)
    (tag pqCap : Nat) (pqBuf : BitVec 64) (pqBs pad7 f2_6 mid24 : List (BitVec 8))
    (b0 b1 : BitVec 8)
    (reqStack physAvail slotsAvail physNeed slotsNeed : Nat)
    (rb0 rb : MachineRegs)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded otrFromSessionStateAtom pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcst120 : ctx ⊢ ptsTo (pl.atomAddr cst16_off120AtomId) .discarded cst16_off120Atom.bytes)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsret_al : rb0.x8.toNat % 8 = 0) (hsret200 : rb0.x8.toNat + 200 ≤ 2 ^ 64)
    (hsr32 : sr.length = 32) (hsk32 : sk.length = 32) (hck32 : ck.length = 32)
    (hpqLe : pqBs.length ≤ pqCap) (hpq63 : pqCap < 2 ^ 63) (hpqNe : pqBuf ≠ 0#64)
    (htag : tag ≤ 27 ∧ DefsLayout.isSpeCopyTag tag = true)
    (hpad7 : pad7.length = 7) (hf2 : f2_6.length = 6) (hmid24 : mid24.length = 24)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bound : 384 ≤ rb0.sp.toNat)
    (hstack_req : 384 + max 32 m.freeStackNeed ≤ reqStack)
    (e_sp : rb.sp = rb0.sp - 384#64) (e_29 : rb.x29 = rb0.sp - 384#64 + 0x120#64)
    (e_19 : rb.x19 = rb0.x8) (e_9 : rb.x9 = DefsLayout.speTagBaseWord + BitVec.ofNat 64 tag)
    (hsimd : SimdCsEq rb0 rb) :
    let sp := rb0.sp - 384#64
    Reaches onExit (pl.atomAddr otrFromSessionStateAtom.id + 0x4dc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp (reqStack - 384) ∗
        ptsToUninit sp 72 ∗
        ptsTo (sp + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 pqBs.length)) ∗
        ptsTo (sp + 0x50#64) .full (ck.drop 4 |>.take 8) ∗
        ptsToUninit (sp + 0x58#64) 4 ∗
        ptsTo (sp + 0x5c#64) .full (ck.take 4) ∗
        ptsTo (sp + 0x60#64) .full [verByte, 0#8, 0#8, 0#8] ∗
        ptsTo (sp + 0x64#64) .full (leBytes32 ckIdx) ∗
        ptsTo (sp + 0x68#64) .full (ck.drop 15 |>.take 8) ∗
        ptsTo (sp + 0x70#64) .full (leBytes64 pqBuf ++ leBytes64 (BitVec.ofNat 64 pqCap)) ∗
        ptsTo (sp + 0x80#64) .full (sk.drop 1 |>.take 4) ∗
        ptsTo (sp + 0x84#64) .full (sk.drop 5 |>.take 2) ∗
        ptsToUninit (sp + 0x86#64) 2 ∗
        ptsTo (sp + 0x88#64) .full (sr.drop 23 |>.take 8) ∗
        ptsTo (sp + 0x90#64) .full (sr.drop 31 |>.take 1) ∗
        ptsToUninit (sp + 0x91#64) 7 ∗
        ptsTo (sp + 0x98#64) .full ((sr.take 7) ++ [pad9f]) ∗
        ptsToUninit (sp + 0xa0#64) 56 ∗
        ptsTo (sp + 0xd8#64) .full (ck.drop 23 |>.take 8) ∗
        ptsTo (sp + 0xe0#64) .full (ck.drop 31 |>.take 1) ∗
        ptsToUninit (sp + 0xe1#64) 7 ∗
        ptsToU8 (sp + 0xe8#64) .full 1#8 ∗
        ptsTo (sp + 0xe8#64 + 1#64) .full pad7 ∗
        ptsToU8 (sp + 0xf0#64) .full b0 ∗
        ptsToU8 (sp + 0xf1#64) .full b1 ∗
        ptsTo (sp + 0xf2#64) .full f2_6 ∗
        ptsTo (sp + 0xf8#64) .full mid24 ∗
        ptsToUninit (sp + 0x110#64) 16 ∗
        OtrSavedStack sp rb0 ∗
        ptsToUninit rb0.x8 200 ∗
        (if pqCap = 0 then emp
         else ptsTo pqBuf .full pqBs ∗
           ptsToUninit (pqBuf + BitVec.ofNat 64 pqBs.length) (pqCap - pqBs.length) ∗
           m.Block pqBuf pqCap) ∗
        SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
        m.Heap physAvail slotsAvail)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp reqStack ∗
        (∃ₛ pa sa : Nat,
          ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
          OutgoingTripleRatchetResultOwn m.Block rb0.x8 .full
            (.error (.invalidSessionStructure .missingSenderChain)) ∗
          SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
          m.Heap pa sa)) := by
  intro sp
  refine Reaches.bupd_left
    (Entails.trans (by sep_frame; exact Entails.rfl)
      (Entails.trans (Carbon.sepConj_mono_left _ (collapse_post_take_stack_err sp
        sr sk ck pqBuf pqBs.length pqCap ckIdx verByte pad9f hsr32 hsk32 hck32))
        (Carbon.bupd_frame_r _ _))) ?_
  refine reaches_forget_ptsTo (sp + 0xe8#64) 1 (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (sp + 0xe8#64 + 1#64) 7 (by sep_frame; exact Entails.rfl) hpad7 ?_
  refine reaches_forget_ptsTo (sp + 0xf0#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (sp + 0xf1#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (sp + 0xf2#64) 6 (by sep_frame; exact Entails.rfl) hf2 ?_
  merge_uninit_at (sp + 0xe8#64) (sp + 0xe8#64 + 1#64) 1 7
  merge_uninit_at (sp + 0xe8#64) (sp + 0xf0#64) 8 1
  merge_uninit_at (sp + 0xe8#64) (sp + 0xf1#64) 9 1
  merge_uninit_at (sp + 0xe8#64) (sp + 0xf2#64) 10 6
  exact Reaches.mono_pre (by sep_frame)
    (otr_try_local_err_tail m sdAfter tag pqCap pqBuf pqBs mid24
      reqStack physAvail slotsAvail physNeed slotsNeed rb0 rb
      hpl hcode hdrop hcst120 hrt hm hsret_al hsret200 hpqLe hpq63 hpqNe htag hmid24
      hsp_al hsp_bound hstack_req
      e_sp e_29 e_19 e_9 hsimd)

set_option maxHeartbeats 240000 in
theorem otr_post_take_204 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sdAfter : ProtoSessionData)
    (srPk : PublicKey) (skBytes ckBytes : List (BitVec 8)) (ckIdx ver : BitVec 32)
    (pad9f : BitVec 8) (pqCap : Nat) (pqBuf : BitVec 64) (pqBs : List (BitVec 8))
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
        (sessionStateRemoteIkExactSpec pl m.Block sretPtr rb0.x0 .full sdAfter 176))
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hsret_al : rb0.x8.toNat % 8 = 0) (hsret200 : rb0.x8.toNat + 200 ≤ 2 ^ 64)
    (hsk32 : skBytes.length = 32) (hck32 : ckBytes.length = 32) (hver256 : ver.toNat < 256)
    (hpqLe : pqBs.length ≤ pqCap) (hpq63 : pqCap < 2 ^ 63)
    (hpqNe : pqBuf ≠ 0#64) (hpqBnd : pqBuf.toNat + pqCap ≤ 2 ^ 64)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bound : 384 ≤ rb0.sp.toNat)
    (hstack_req : 384 + max 176 m.freeStackNeed ≤ reqStack)
    (e_sp : rb.sp = rb0.sp - 384#64) (e_29 : rb.x29 = rb0.sp - 384#64 + 0x120#64)
    (e_19 : rb.x19 = rb0.x8) (e_20 : rb.x20 = rb0.x0)
    (e_0 : rb.x0 = pqBuf) (e_1 : rb.x1 = BitVec.ofNat 64 pqCap)
    (e_9 : rb.x9 = BitVec.zeroExtend 64 ver)
    (e_10 : rb.x10 = word64OfBytesLE (ckBytes.drop 4) 0)
    (e_11 : rb.x11 = BitVec.ofNat 64 pqBs.length)
    (e_12 : rb.x12 = word64OfBytesLE (ckBytes.drop 15) 0)
    (e_13 : rb.x13 = BitVec.zeroExtend 64 ckIdx)
    (e_14 : rb.x14 = BitVec.zeroExtend 64 (word32OfBytesLE ckBytes 0))
    (e_21 : rb.x21 = BitVec.zeroExtend 64 (skBytes.getD 31 0#8))
    (e_22 : rb.x22 = BitVec.zeroExtend 64 (skBytes.getD 0 0#8))
    (e_23 : rb.x23 = word64OfBytesLE (srPk.bytes.toList.drop 15) 0)
    (e_24 : rb.x24 = word64OfBytesLE (srPk.bytes.toList.drop 7) 0)
    (e_25 : rb.x25 = word64OfBytesLE (ckBytes.drop 7) 0)
    (e_26 : rb.x26 = word64OfBytesLE (skBytes.drop 7) 0)
    (e_27 : rb.x27 = word64OfBytesLE (skBytes.drop 15) 0)
    (e_28 : rb.x28 = word64OfBytesLE (skBytes.drop 23) 0)
    (hsimd : SimdCsEq rb0 rb) :
    let sc : SenderChain :=
      ⟨⟨srPk, ⟨⟨clampScalarBytes skBytes, by simp [clampScalarBytes, hsk32]⟩⟩⟩,
       ⟨bytesToKey32 ckBytes, ckIdx⟩⟩
    let res : Except SignalProtocolError (OutgoingTripleRatchet (List (BitVec 8))) :=
      match decodeIdentityKey sdAfter.localIdentityPublic with
      | .error _ => .error (.invalidSessionStructure .missingSenderChain)
      | .ok localIk =>
        match protoRemoteIkDecode sdAfter.remoteIdentityPublic with
        | .error _ => .error (.invalidSessionStructure .missingRemoteIdentity)
        | .ok none => .error (.invalidSessionStructure .missingRemoteIdentity)
        | .ok (some remoteIk) =>
          .ok ⟨sc.ratchetKey, sc.chainKey, sdAfter.previousCounter, pqBs,
            BitVec.ofNat 8 ver.toNat, localIk, remoteIk⟩
    Reaches onExit (pl.atomAddr otrFromSessionStateAtom.id + 0x204#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 384#64) (reqStack - 384) ∗
        OtrPostTakeStack (rb0.sp - 384#64) srPk.bytes.toList skBytes ckBytes pad9f ∗
        OtrSavedStack (rb0.sp - 384#64) rb0 ∗
        ptsToUninit rb0.x8 200 ∗
        (if pqCap = 0 then emp
         else ptsTo pqBuf .full pqBs ∗
           ptsToUninit (pqBuf + BitVec.ofNat 64 pqBs.length) (pqCap - pqBs.length) ∗
           m.Block pqBuf pqCap) ∗
        SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
        m.Heap physAvail slotsAvail)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp reqStack ∗
        (∃ₛ pa sa : Nat,
          ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
          OutgoingTripleRatchetResultOwn m.Block rb0.x8 .full res ∗
          SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
          m.Heap pa sa)) := by
  intro sc res
  have hv220 := hpl.no_veneers otrFromSessionStateAtom.id 0x220
  have hsr32 : srPk.bytes.toList.length = 32 := srPk.bytes.toList_length
  have hr : rb =
      { rb with
        sp := rb0.sp - 384#64, x29 := rb0.sp - 384#64 + 0x120#64, x19 := rb0.x8, x20 := rb0.x0
        x0 := pqBuf, x1 := BitVec.ofNat 64 pqCap, x9 := BitVec.zeroExtend 64 ver
        x10 := word64OfBytesLE (ckBytes.drop 4) 0, x11 := BitVec.ofNat 64 pqBs.length
        x12 := word64OfBytesLE (ckBytes.drop 15) 0, x13 := BitVec.zeroExtend 64 ckIdx
        x14 := BitVec.zeroExtend 64 (word32OfBytesLE ckBytes 0) } := by
    cases rb
    dsimp only at e_sp e_29 e_19 e_20 e_0 e_1 e_9 e_10 e_11 e_12 e_13 e_14 ⊢
    rw [e_sp, e_29, e_19, e_20, e_0, e_1, e_9, e_10, e_11, e_12, e_13, e_14]
  rw [hr]
  dsimp only [OtrPostTakeStack]
  sep_rw [Entails.of_eq (session_local_ik_eq m.Block rb0.x0 sdAfter)]
  conv => arg 3; dsimp only [RustVecU8Own]
  sym_open_inv as ⟨capL, bufL, hsd344, hhL24, hleL, hc63L, hneL, hbndL⟩
  have hloc63 : sdAfter.localIdentityPublic.length < 2 ^ 63 := by omega
  obtain ⟨hbufL_eq, hbufL_bnd⟩ := vec_slice_borrow (block := m.Block) (dq := .full) hleL hbndL
  simp only [↓reduceIte] at hbufL_eq
  conv => arg 3; simp only [↓reduceIte]; rw [hbufL_eq]
  have hpairL := ptsToU64_pair_eq (rb0.x0 + 8#64) bufL (BitVec.ofNat 64 sdAfter.localIdentityPublic.length)
  rw [show (rb0.x0 + 8#64) + 8#64 = rb0.x0 + 16#64 by bv_omega] at hpairL
  sep_rw [Entails.of_eq hpairL]
  have hrepack_self :
      (ptsToU64 rb0.x0 .full (BitVec.ofNat 64 capL) ∗
        ptsTo (rb0.x0 + 8#64) .full
          (leBytes64 bufL ++ leBytes64 (BitVec.ofNat 64 sdAfter.localIdentityPublic.length)) ∗
        ptsTo bufL .full sdAfter.localIdentityPublic ∗
        (if capL = 0 then emp
         else ptsToUninit (bufL + BitVec.ofNat 64 sdAfter.localIdentityPublic.length)
           (capL - sdAfter.localIdentityPublic.length) ∗ m.Block bufL capL) ∗
        SessTailAfterLocalIk m.Block rb0.x0 sdAfter) ⊢
      SessionStructureOwn m.Block rb0.x0 .full sdAfter := by
    rw [← hpairL, session_local_ik_eq m.Block rb0.x0 sdAfter, pure_eq_emp hsd344, emp_sepConj]
    have hvL : (ptsToU64 rb0.x0 .full (BitVec.ofNat 64 capL) ∗
        ptsToU64 (rb0.x0 + 8#64) .full bufL ∗
        ptsToU64 (rb0.x0 + 16#64) .full (BitVec.ofNat 64 sdAfter.localIdentityPublic.length) ∗
        ptsTo bufL .full sdAfter.localIdentityPublic ∗
        (if capL = 0 then emp
         else ptsToUninit (bufL + BitVec.ofNat 64 sdAfter.localIdentityPublic.length)
           (capL - sdAfter.localIdentityPublic.length) ∗ m.Block bufL capL)) ⊢
        RustVecU8Own m.Block rb0.x0 .full sdAfter.localIdentityPublic := by
      dsimp only [RustVecU8Own]
      refine Entails.trans ?_ (sepExists_intro _ capL)
      refine Entails.trans ?_ (sepExists_intro _ bufL)
      simp only [↓reduceIte]
      rw [hbufL_eq, pure_eq_emp ⟨hhL24, hleL, hc63L, hneL, hbndL⟩, emp_sepConj]; sep_perm
    sep_rw [hvL]; sep_frame
  rw [ptsToUninit_add (addr := rb0.sp - 384#64 + 0xe8#64) (m := 40) (n := 16) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x220
  have hsub38 : rb0.sp - 384#64 + 0x120#64 - 0x38#64 = rb0.sp - 384#64 + 0xe8#64 := by bv_omega
  rw [hsub38]
  have hsret40 : (rb0.sp - 384#64 + 0xe8#64).toNat + 40 ≤ 2 ^ 64 := by bv_omega
  sym_bind_regs rPreTry
  have hsPreTry : SimdCsEq rb0 rPreTry := simdCsEq_v8_15 hsimd
  sym_call (public_key_try_from_sym_ok (rb0.sp - 384#64 + 0xe8#64) bufL .full
    sdAfter.localIdentityPublic hpl hcore hlog hlog_align hlog_bnd)
  have hsimd_try := simdCsEq_step hsPreTry ‹CalleeSavedPreserved _ _›
  sep_rw [hrepack_self]
  have hsplit_48 : ptsTo (rb0.sp - 384#64 + 0x48#64) .full
      (leBytes64 (BitVec.ofNat 64 pqBs.length) ++ leBytes64 (word64OfBytesLE (ckBytes.drop 4) 0)) =
      (ptsTo (rb0.sp - 384#64 + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 pqBs.length)) ∗
        ptsTo (rb0.sp - 384#64 + 0x50#64) .full (ckBytes.drop 4 |>.take 8)) := by
    have hp := ptsTo_append (addr := rb0.sp - 384#64 + 0x48#64) (dq := .full)
      (bs1 := leBytes64 (BitVec.ofNat 64 pqBs.length))
      (bs2 := leBytes64 (word64OfBytesLE (ckBytes.drop 4) 0)) (by simp)
    rw [show (leBytes64 (BitVec.ofNat 64 pqBs.length)).length = 8 from rfl,
      show (rb0.sp - 384#64 + 0x48#64) + BitVec.ofNat 64 8 = rb0.sp - 384#64 + 0x50#64 by bv_omega] at hp
    conv at hp =>
      rhs
      rw [Carbon.Pure.leBytes64_word64OfBytesLE (xs := ckBytes.drop 4) (off := 0) (by simp [hck32]),
        List.drop_zero]
    exact hp
  have hsplit_5c : ptsTo (rb0.sp - 384#64 + 0x5c#64) .full
      (leBytes32 (word32OfBytesLE ckBytes 0) ++ leBytes32 ver) =
      (ptsTo (rb0.sp - 384#64 + 0x5c#64) .full (ckBytes.take 4) ∗
        ptsTo (rb0.sp - 384#64 + 0x60#64) .full [BitVec.ofNat 8 ver.toNat, 0#8, 0#8, 0#8]) := by
    have hp := ptsTo_append (addr := rb0.sp - 384#64 + 0x5c#64) (dq := .full)
      (bs1 := leBytes32 (word32OfBytesLE ckBytes 0)) (bs2 := leBytes32 ver) (by simp)
    rw [show (leBytes32 (word32OfBytesLE ckBytes 0)).length = 4 from rfl,
      show (rb0.sp - 384#64 + 0x5c#64) + BitVec.ofNat 64 4 = rb0.sp - 384#64 + 0x60#64 by bv_omega] at hp
    conv at hp =>
      rhs
      rw [Carbon.Pure.leBytes32_word32OfBytesLE (xs := ckBytes) (off := 0) (by omega),
        List.drop_zero, leBytes32_of_lt_256 hver256]
    exact hp
  have hsplit_68 : (ptsTo (rb0.sp - 384#64 + 0x68#64) .full
      (leBytes64 (word64OfBytesLE (ckBytes.drop 15) 0) ++ leBytes64 pqBuf) ∗
      ptsTo (rb0.sp - 384#64 + 0x78#64) .full (leBytes64 (BitVec.ofNat 64 pqCap))) =
      (ptsTo (rb0.sp - 384#64 + 0x68#64) .full (ckBytes.drop 15 |>.take 8) ∗
        ptsTo (rb0.sp - 384#64 + 0x70#64) .full (leBytes64 pqBuf ++ leBytes64 (BitVec.ofNat 64 pqCap))) := by
    have hp1 := ptsTo_append (addr := rb0.sp - 384#64 + 0x68#64) (dq := .full)
      (bs1 := leBytes64 (word64OfBytesLE (ckBytes.drop 15) 0)) (bs2 := leBytes64 pqBuf) (by simp)
    rw [show (leBytes64 (word64OfBytesLE (ckBytes.drop 15) 0)).length = 8 from rfl,
      show (rb0.sp - 384#64 + 0x68#64) + BitVec.ofNat 64 8 = rb0.sp - 384#64 + 0x70#64 by bv_omega] at hp1
    conv at hp1 =>
      rhs
      rw [Carbon.Pure.leBytes64_word64OfBytesLE (xs := ckBytes.drop 15) (off := 0) (by simp [hck32]),
        List.drop_zero]
    have hp2 := (ptsTo_append (addr := rb0.sp - 384#64 + 0x70#64) (dq := .full)
      (bs1 := leBytes64 pqBuf) (bs2 := leBytes64 (BitVec.ofNat 64 pqCap)) (by simp)).symm
    rw [show (leBytes64 pqBuf).length = 8 from rfl,
      show (rb0.sp - 384#64 + 0x70#64) + BitVec.ofNat 64 8 = rb0.sp - 384#64 + 0x78#64 by bv_omega] at hp2
    rw [hp1, sepConj_assoc, hp2]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hsplit_48, hsplit_5c]
  sep_rw [Entails.of_eq hsplit_68]
  rcases deser_cases sdAfter.localIdentityPublic with ⟨localPk, hdes⟩ | hdes | ⟨t, hdes⟩ | ⟨n, hdes⟩
  · -- `.ok localPk` -> delegate to `otr_post_take_local_ok`
    have hdec_ok : decodeIdentityKey sdAfter.localIdentityPublic = .ok ⟨localPk⟩ := by
      simp [decodeIdentityKey, hdes]; rfl
    have hres_ok : res =
        (match protoRemoteIkDecode sdAfter.remoteIdentityPublic with
         | .error _ => .error (.invalidSessionStructure .missingRemoteIdentity)
         | .ok none => .error (.invalidSessionStructure .missingRemoteIdentity)
         | .ok (some remoteIk) =>
           .ok ⟨sc.ratchetKey, sc.chainKey, sdAfter.previousCounter, pqBs,
             BitVec.ofNat 8 ver.toNat, ⟨localPk⟩, remoteIk⟩) := by
      dsimp only [res]; rw [hdec_ok]
    rw [hres_ok, hdes]
    sym_bind_regs rTryOk
    exact Reaches.mono_pre (by sep_frame)
      (otr_post_take_local_ok m sdAfter srPk localPk skBytes ckBytes ckIdx ver
        pad9f pqCap pqBuf pqBs reqStack physAvail slotsAvail physNeed slotsNeed
        rb0 rTryOk hpl hcode hdrop hcst120 hrt hm hRemoteIk
        hsret_al hsret200 hsd344 hsk32 hck32 hpqLe hpq63 hpqNe hpqBnd
        hsp_al hsp_bound hstack_req
        rfl rfl rfl rfl
        e_21 e_22 e_23 e_24 e_25 e_26 e_27 e_28
        (simdCsEq_v8_15 hsimd_try))
  · -- `.error .noKeyTypeIdentifier` (`tag = 7`)
    have hdec_err : decodeIdentityKey sdAfter.localIdentityPublic = .error .noKeyTypeIdentifier := by
      simp [decodeIdentityKey, hdes]; rfl
    have hres_err : res = .error (.invalidSessionStructure .missingSenderChain) := by
      dsimp only [res]; rw [hdec_err]
    rw [hres_err, hdes]
    conv => arg 3; dsimp only [CurvePubKeyResultOwn]
    sym_open_inv as ⟨pad7, tail24, _, hpad7, htail24⟩
    have hle0 : ptsToU64 (rb0.sp - 384#64 + 0xe8#64 + 8#64) .full 0#64 =
        (ptsToU8 (rb0.sp - 384#64 + 0xf0#64) .full 0#8 ∗
          ptsToU8 (rb0.sp - 384#64 + 0xf1#64) .full 0#8 ∗
          ptsTo (rb0.sp - 384#64 + 0xf2#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) := by
      have h0 : leBytes64 0#64 = [0#8] ++ ([0#8] ++ [0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) := by decide
      dsimp only [ptsToU64, ptsToU8]
      rw [h0, ptsTo_append (by simp), List.length_singleton, ptsTo_append (by simp), List.length_singleton]
      simp [BitVec.add_assoc, BitVec.reduceAdd]
    sep_rw [Entails.of_eq hle0]
    rw [show (rb0.sp - 384#64 + 0xe8#64) + 16#64 = rb0.sp - 384#64 + 0xf8#64 by bv_omega]
    sym_steps to 0x4dc
    sym_bind_regs rErr
    exact Reaches.mono_pre (by sep_frame)
      (otr_local_err_4dc m sdAfter srPk.bytes.toList skBytes ckBytes ckIdx
        (BitVec.ofNat 8 ver.toNat) pad9f 7 pqCap pqBuf pqBs pad7 [0#8, 0#8, 0#8, 0#8, 0#8, 0#8] tail24
        0#8 0#8 reqStack physAvail slotsAvail physNeed slotsNeed rb0 rErr
        hpl hcode hdrop hcst120 hrt hm hsret_al hsret200 hsr32 hsk32 hck32 hpqLe hpq63 hpqNe
        ⟨by decide, by decide⟩ hpad7 rfl htail24 hsp_al hsp_bound (by omega)
        rfl rfl rfl rfl (simdCsEq_v8_15 hsimd_try))
  · -- `.error (.badKeyType t)` (`tag = 8`)
    have hdec_err : decodeIdentityKey sdAfter.localIdentityPublic = .error (.badKeyType t) := by
      simp [decodeIdentityKey, hdes]; rfl
    have hres_err : res = .error (.invalidSessionStructure .missingSenderChain) := by
      dsimp only [res]; rw [hdec_err]
    rw [hres_err, hdes]
    conv => arg 3; dsimp only [CurvePubKeyResultOwn]
    sym_open_inv as ⟨pad7, tail30, _, hpad7, htail30⟩
    have h89 : ptsTo (rb0.sp - 384#64 + 0xe8#64 + 8#64) .full [1#8, t] =
        (ptsToU8 (rb0.sp - 384#64 + 0xf0#64) .full 1#8 ∗
          ptsToU8 (rb0.sp - 384#64 + 0xf1#64) .full t) := by
      change ptsTo _ .full ([1#8] ++ [t]) = _
      rw [ptsTo_append (by simp)]; simp [BitVec.add_assoc, BitVec.reduceAdd]; rfl
    rw [show (rb0.sp - 384#64 + 0xe8#64) + 10#64 = rb0.sp - 384#64 + 0xf2#64 by bv_omega]
    have hsplit30 : ptsTo (rb0.sp - 384#64 + 0xf2#64) .full tail30 =
        (ptsTo (rb0.sp - 384#64 + 0xf2#64) .full (tail30.take 6) ∗
          ptsTo (rb0.sp - 384#64 + 0xf8#64) .full (tail30.drop 6)) := by
      conv => lhs; rw [← List.take_append_drop 6 tail30]
      have h := ptsTo_append (addr := rb0.sp - 384#64 + 0xf2#64) (dq := .full)
        (bs1 := tail30.take 6) (bs2 := tail30.drop 6) (by simp [htail30])
      rwa [show (tail30.take 6).length = 6 by simp [htail30],
        show (rb0.sp - 384#64 + 0xf2#64) + BitVec.ofNat 64 6 = rb0.sp - 384#64 + 0xf8#64 by bv_omega] at h
    sep_rw [Entails.of_eq h89]; sep_rw [Entails.of_eq hsplit30]
    sym_steps to 0x4dc
    sym_bind_regs rErr
    exact Reaches.mono_pre (by sep_frame)
      (otr_local_err_4dc m sdAfter srPk.bytes.toList skBytes ckBytes ckIdx
        (BitVec.ofNat 8 ver.toNat) pad9f 8 pqCap pqBuf pqBs pad7 (tail30.take 6) (tail30.drop 6)
        1#8 t reqStack physAvail slotsAvail physNeed slotsNeed rb0 rErr
        hpl hcode hdrop hcst120 hrt hm hsret_al hsret200 hsr32 hsk32 hck32 hpqLe hpq63 hpqNe
        ⟨by decide, by decide⟩ hpad7 (by simp [htail30]) (by simp [htail30]) hsp_al hsp_bound (by omega)
        rfl rfl rfl rfl (simdCsEq_v8_15 hsimd_try))
  · -- `.error (.badKeyLength n)` (`tag = 9`)
    have hdec_err : decodeIdentityKey sdAfter.localIdentityPublic = .error (.badKeyLength n) := by
      simp [decodeIdentityKey, hdes]; rfl
    have hres_err : res = .error (.invalidSessionStructure .missingSenderChain) := by
      dsimp only [res]; rw [hdec_err]
    rw [hres_err, hdes]
    conv => arg 3; dsimp only [CurvePubKeyResultOwn]
    sym_open_inv as ⟨pad7, tail16, _, hpad7, htail16⟩
    have h2_8 : ptsToU64 (rb0.sp - 384#64 + 0xe8#64 + 8#64) .full 2#64 =
        (ptsToU8 (rb0.sp - 384#64 + 0xf0#64) .full 2#8 ∗
          ptsToU8 (rb0.sp - 384#64 + 0xf1#64) .full 0#8 ∗
          ptsTo (rb0.sp - 384#64 + 0xf2#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) := by
      have h2 : leBytes64 2#64 = [2#8] ++ ([0#8] ++ [0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) := by decide
      dsimp only [ptsToU64, ptsToU8]
      rw [h2, ptsTo_append (by simp), List.length_singleton, ptsTo_append (by simp), List.length_singleton]
      simp [BitVec.add_assoc, BitVec.reduceAdd]
    sep_rw [Entails.of_eq h2_8]
    rw [show (rb0.sp - 384#64 + 0xe8#64) + 16#64 = rb0.sp - 384#64 + 0xf8#64 by bv_omega,
        show (rb0.sp - 384#64 + 0xe8#64) + 24#64 = rb0.sp - 384#64 + 0x100#64 by bv_omega]
    sym_steps to 0x4dc
    have hmid24_eq : (ptsToU64 (rb0.sp - 384#64 + 0xf8#64) .full (BitVec.ofNat 64 n) ∗
        ptsTo (rb0.sp - 384#64 + 0x100#64) .full tail16) =
        ptsTo (rb0.sp - 384#64 + 0xf8#64) .full (leBytes64 (BitVec.ofNat 64 n) ++ tail16) := by
      dsimp only [ptsToU64]
      have h := (ptsTo_append (addr := rb0.sp - 384#64 + 0xf8#64) (dq := .full)
        (bs1 := leBytes64 (BitVec.ofNat 64 n)) (bs2 := tail16) (by simp [htail16])).symm
      rwa [show (leBytes64 (BitVec.ofNat 64 n)).length = 8 from rfl,
        show (rb0.sp - 384#64 + 0xf8#64) + BitVec.ofNat 64 8 = rb0.sp - 384#64 + 0x100#64 by bv_omega] at h
    sep_rw [Entails.of_eq hmid24_eq]
    sym_bind_regs rErr
    exact Reaches.mono_pre (by sep_frame)
      (otr_local_err_4dc m sdAfter srPk.bytes.toList skBytes ckBytes ckIdx
        (BitVec.ofNat 8 ver.toNat) pad9f 9 pqCap pqBuf pqBs pad7 [0#8, 0#8, 0#8, 0#8, 0#8, 0#8]
        (leBytes64 (BitVec.ofNat 64 n) ++ tail16) 2#8 0#8
        reqStack physAvail slotsAvail physNeed slotsNeed rb0 rErr
        hpl hcode hdrop hcst120 hrt hm hsret_al hsret200 hsr32 hsk32 hck32 hpqLe hpq63 hpqNe
        ⟨by decide, by decide⟩ hpad7 rfl (by simp [htail16]) hsp_al hsp_bound (by omega)
        rfl rfl rfl rfl (simdCsEq_v8_15 hsimd_try))

end LibsignalBinary.Proofs.Protocol.TripleRatchet8
