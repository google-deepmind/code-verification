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
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet4 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet7 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet10a -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionBuild1
import LibsignalBinary.Proofs.Protocol.TripleRatchet5
import LibsignalBinary.Proofs.Protocol.TripleRatchet8a
import LibsignalBinary.Proofs.Protocol.TripleRatchet10
import LibsignalBinary.Proofs.Protocol.TripleRatchet11c1

/-!
# `TripleRatchet::from_session_state` Local-IK Dispatch `+0x240 .. +0x3ac` (`Protocol.TripleRatchet11c`, `P117`)

Proves the `+0x240 .. +0x3ac` local-identity dispatch (`tr_post_try_from_240`) for `P117`
(`TripleRatchet::from_session_state`, `0x268954`, `hpl.sym_38`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.TripleRatchet11c

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp
  SepPersistent Entails Reaches regsOwn emp ptsTo ptsToU8 ptsToU64 ptsToUninit
  ptsToUninit_add ptsTo_append)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.LibsignalSession (PublicKey SenderChain RatchetState
  TripleRatchet SignalProtocolError)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (speTagBaseWord isSpeCopyTag
  ProtoChainData VecProtoChainOwn ProtoSessionData SessionStructureOwn
  PublicKeyAt OptSenderChainAt TripleRatchetResultOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (decodeIdentityKey)
open LibsignalBinary.Proofs.Protocol.CoreCurve (CurvePubKeyResultOwn)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  reaches_forget_ptsTo reaches_merge_uninit ptsToU64_pair_eq
  SimdCsEq simdCsEq_v8_15 simdCsEq_step)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (list_len32_expand
  zext64_trunc8 le64_w64 w64_off8 deser_cases)
open LibsignalBinary.Proofs.Protocol.TripleRatchet1 (trFromSessionStateAtom)
open LibsignalBinary.Proofs.Protocol.TripleRatchet4 (protoRemoteIkDecode
  sessionStateRemoteIkExactSpec reaches_forget_ptsTo_merge)
open LibsignalBinary.Proofs.Protocol.TripleRatchet5 (join_ptsTo_u8_u8_tail)
open LibsignalBinary.Proofs.Protocol.TripleRatchet7 (sessionStateRemoteIkSym)
open LibsignalBinary.Proofs.Protocol.TripleRatchet8a (session_remote_len_lt)
open LibsignalBinary.Proofs.Protocol.TripleRatchet10a (protoReceiverChainDecode?
  ProtoReceiverChainsWf trMaxForwardJumps TrFromSavedStack)
open LibsignalBinary.Proofs.Protocol.TripleRatchet10 (tr_try_local_err_578)
open LibsignalBinary.Proofs.Protocol.TripleRatchet11c1 (tr_after_rem_ik_3b0)
open LibsignalBinary.Generated.Protocol (cst16_off120Atom cst16_off3a0AtomId)

local macro "forget_ptsTo_merge" p:term:max p2:term:max m:term:max n:term:max : tactic =>
  `(tactic|
    refine reaches_forget_ptsTo_merge $p $p2 $m $n (by bv_omega) (by decide) ?_
      (by sep_frame; exact Entails.rfl) ?_ <;> [simp; skip])

local macro "merge_uninit_at" p:term:max p2:term:max m:term:max n:term:max : tactic =>
  `(tactic|
    refine reaches_merge_uninit $p $m $n (by decide)
      (by rw [show $p + BitVec.ofNat 64 $m = $p2 by bv_omega]; sep_frame; exact Entails.rfl) ?_)

/-! ## 3. `+0x240 .. +0x3ac` Local-IK Dispatch (`tr_post_try_from_240`) -/

set_option maxHeartbeats 360000 in
private theorem tr_step_240_ok_to_3ac {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (sp statePtr pqBuf : BitVec 64) (pqLen : Nat)
    (lk0 lk1 lk2 lk3 lk4 lk5 lk6 lk7 lk8 lk9 lk10 lk11 lk12 lk13 lk14
     lk15 lk16 lk17 lk18 lk19 lk20 lk21 lk22 lk23 lk24 lk25 lk26 lk27 lk28 lk29 lk30 lk31 : BitVec 8)
    (pad7_try : List (BitVec 8)) (dead : SepProp)
    (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded trFromSessionStateAtom pl)
    (hpad7 : pad7_try.length = 7)
    (hsp_al : sp.toNat % 16 = 0)
    (e_sp : rb.sp = sp) (e_29 : rb.x29 = sp + 0x190#64)
    (e_19 : rb.x19 = rb0.x8) (e_20 : rb.x20 = rb.x20)
    (e_21 : rb.x21 = pqBuf) (e_22 : rb.x22 = statePtr)
    (e_23 : rb.x23 = sp + 0x138#64) (e_24 : rb.x24 = BitVec.ofNat 64 pqLen)
    (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r3ac : MachineRegs,
      r3ac.sp = sp → r3ac.x29 = sp + 0x190#64 →
      r3ac.x0 = statePtr → r3ac.x8 = sp + 0x150#64 →
      r3ac.x19 = rb0.x8 → r3ac.x20 = rb.x20 →
      r3ac.x21 = BitVec.zeroExtend 64 lk7 →
      r3ac.x22 = sp + 0x150#64 → r3ac.x23 = sp + 0x138#64 →
      r3ac.x24 = BitVec.zeroExtend 64 (word16OfBytesLE [lk13, lk14] 0) →
      r3ac.x25 = BitVec.zeroExtend 64 (word32OfBytesLE [lk0, lk1, lk2, lk3] 0) →
      r3ac.x26 = BitVec.zeroExtend 64 lk8 →
      r3ac.x27 = BitVec.zeroExtend 64 (word16OfBytesLE [lk4, lk5] 0) →
      r3ac.x28 = BitVec.zeroExtend 64 (word32OfBytesLE [lk9, lk10, lk11, lk12] 0) →
      SimdCsEq rb0 r3ac →
      Reaches onExit (pl.atomAddr trFromSessionStateAtom.id + 0x3ac#64)
        (ctx ∗ regsOwn r3ac ∗
          ptsToUninit sp 12 ∗
          ptsTo (sp + 0x0c#64) .full [lk6, 0#8, 0#8, 0#8] ∗
          ptsTo (sp + 0x10#64) .full [lk15, lk16, lk17, lk18, lk19, lk20, lk21, lk22] ∗
          ptsTo (sp + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 pqLen) ++ leBytes64 pqBuf) ∗
          ptsTo (sp + 0xd8#64) .full [lk23, lk24, lk25, lk26, lk27, lk28, lk29, lk30] ∗
          ptsTo (sp + 0xe0#64) .full [lk31] ∗
          ptsToUninit (sp + 0xe1#64) 111 ∗
          ptsToUninit (sp + 0x150#64) 56 ∗
          ptsToUninit (sp + 0x188#64) 8 ∗ dead) post) :
    Reaches onExit (pl.atomAddr trFromSessionStateAtom.id + 0x240#64)
      (ctx ∗ regsOwn rb ∗
        ptsToUninit sp 40 ∗
        ptsToUninit (sp + 0xd8#64) 120 ∗
        ptsToU8 (sp + 0x150#64) .full 0#8 ∗
        ptsTo (sp + 0x151#64) .full
          [lk0, lk1, lk2, lk3, lk4, lk5, lk6, lk7, lk8, lk9, lk10, lk11, lk12, lk13, lk14,
           lk15, lk16, lk17, lk18, lk19, lk20, lk21, lk22, lk23, lk24, lk25, lk26, lk27, lk28,
           lk29, lk30, lk31] ∗
        ptsTo (sp + 0x171#64) .full pad7_try ∗
        ptsToUninit (sp + 0x178#64) 24 ∗ dead) post := by
  have _ := e_20
  have hr : rb =
      { rb with
        sp := sp, x29 := sp + 0x190#64, x19 := rb0.x8, x21 := pqBuf
        x22 := statePtr, x23 := sp + 0x138#64, x24 := BitVec.ofNat 64 pqLen } := by
    cases rb; dsimp only at e_sp e_29 e_19 e_21 e_22 e_23 e_24 ⊢
    rw [e_sp, e_29, e_19, e_21, e_22, e_23, e_24]
  rw [hr]
  rw [ptsToUninit_add (addr := sp) (m := 12) (n := 28) (by decide),
      ptsToUninit_add (addr := sp + 12#64) (m := 4) (n := 24) (by decide),
      ptsToUninit_add (addr := sp + 12#64 + 4#64) (m := 8) (n := 16) (by decide),
      ptsToUninit_add (addr := sp + 0xd8#64) (m := 8) (n := 112) (by decide),
      ptsToUninit_add (addr := sp + 0xd8#64 + 8#64) (m := 1) (n := 111) (by decide),
      ptsToUninit_add (addr := sp + 0x178#64) (m := 16) (n := 8) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  conv => arg 3; dsimp only [ptsToU8]
  sym_steps to 0x24c; sym_branch _hb0
  sym_steps to 0x3ac
  conv in (regsOwn _) => dsimp only [Carbon.Pure.readSlice, List.drop, List.take]
  conv in (ptsTo (sp + 16#64) .full _) => dsimp only [Carbon.Pure.readSlice, List.drop, List.take]
  conv in (ptsTo (sp + 0xd8#64) .full _) => dsimp only [Carbon.Pure.readSlice, List.drop, List.take]
  have hle32_u8 : ∀ b : BitVec 8,
      leBytes32 (BitVec.zeroExtend 32 b) = [b, 0#8, 0#8, 0#8] := by
    intro b; revert b; decide
  simp only [zext64_trunc8, hle32_u8, le64_w64, w64_off8]
  refine reaches_forget_ptsTo (sp + 0x171#64) 7 (by sep_frame; exact Entails.rfl) hpad7 ?_
  refine reaches_forget_ptsTo (sp + 0x151#64) 32 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (sp + 0x150#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_
  merge_uninit_at (sp + 0x171#64) (sp + 0x178#64) 7 16
  merge_uninit_at (sp + 0x151#64) (sp + 0x171#64) 32 23
  merge_uninit_at (sp + 0x150#64) (sp + 0x151#64) 1 55
  rw [show sp + 0x190#64 - 0x40#64 = sp + 0x150#64 by bv_omega]
  sym_bind_regs r3ac
  exact Reaches.mono_pre (by sep_frame)
    (hk r3ac rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))

set_option maxHeartbeats 360000 in
private theorem tr_local_err_578_wrap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sdAfter : ProtoSessionData) (chs : List ProtoChainData)
    (rsTail152 : List (BitVec 8))
    (tag pqCap : Nat) (pqBuf : BitVec 64) (pqBs pad7 f2_6 mid24 : List (BitVec 8))
    (b0 b1 : BitVec 8)
    (reqStack physAvail slotsAvail physNeed slotsNeed : Nat)
    (rb0 rb : MachineRegs)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded trFromSessionStateAtom pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcst3a0 : ctx ⊢ ptsTo (pl.atomAddr cst16_off3a0AtomId) .discarded cst16_off120Atom.bytes)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsret_al : rb0.x8.toNat % 8 = 0) (hsret264 : rb0.x8.toNat + 264 ≤ 2 ^ 64)
    (hrs152 : rsTail152.length = 152)
    (hpqLe : pqBs.length ≤ pqCap) (hpq63 : pqCap < 2 ^ 63) (hpqNe : pqBuf ≠ 0#64)
    (htag : tag ≤ 27 ∧ isSpeCopyTag tag = true)
    (hpad7 : pad7.length = 7) (hf2 : f2_6.length = 6) (hmid24 : mid24.length = 24)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bound : 496 ≤ rb0.sp.toNat)
    (hstack_req : 496 + (96 + m.freeStackNeed) ≤ reqStack)
    (e_sp : rb.sp = rb0.sp - 496#64) (e_29 : rb.x29 = rb0.sp - 496#64 + 0x190#64)
    (e_19 : rb.x19 = rb0.x8) (e_20 : rb.x20 = BitVec.ofNat 64 pqCap) (e_21 : rb.x21 = pqBuf)
    (e_9 : rb.x9 = speTagBaseWord + BitVec.ofNat 64 tag)
    (hsimd : SimdCsEq rb0 rb) :
    let sp := rb0.sp - 496#64
    Reaches onExit (pl.atomAddr trFromSessionStateAtom.id + 0x578#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp (reqStack - 496) ∗
        ptsToUninit sp 40 ∗
        VecProtoChainOwn m.Block (sp + 0x28#64) .full chs ∗
        ptsTo (sp + 0x40#64) .full rsTail152 ∗
        ptsToUninit (sp + 0xd8#64) 120 ∗
        ptsToU8 (sp + 0x150#64) .full 1#8 ∗
        ptsTo ((sp + 0x150#64) + 1#64) .full pad7 ∗
        ptsToU8 (sp + 0x158#64) .full b0 ∗
        ptsToU8 (sp + 0x159#64) .full b1 ∗
        ptsTo (sp + 0x15a#64) .full f2_6 ∗
        ptsTo (sp + 0x160#64) .full mid24 ∗
        ptsToUninit (sp + 0x178#64) 24 ∗
        TrFromSavedStack sp rb0 ∗
        ptsToUninit rb0.x8 264 ∗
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
          TripleRatchetResultOwn m.Block rb0.x8 .full
            (.error (.invalidSessionStructure .missingSenderChain)) ∗
          SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
          m.Heap pa sa)) := by
  intro sp
  refine reaches_forget_ptsTo (sp + 0x40#64) 152 (by sep_frame; exact Entails.rfl) hrs152 ?_
  merge_uninit_at (sp + 0x40#64) (sp + 0xd8#64) 152 120
  refine reaches_forget_ptsTo (sp + 0x150#64) 1
    (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo ((sp + 0x150#64) + 1#64) 7 (by sep_frame; exact Entails.rfl) hpad7 ?_
  refine reaches_forget_ptsTo (sp + 0x158#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (sp + 0x159#64) 1 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (sp + 0x15a#64) 6 (by sep_frame; exact Entails.rfl) hf2 ?_
  merge_uninit_at (sp + 0x150#64) ((sp + 0x150#64) + 1#64) 1 7
  merge_uninit_at (sp + 0x150#64) (sp + 0x158#64) 8 1
  merge_uninit_at (sp + 0x150#64) (sp + 0x159#64) 9 1
  merge_uninit_at (sp + 0x150#64) (sp + 0x15a#64) 10 6
  exact Reaches.mono_pre (by sep_frame)
    (tr_try_local_err_578 m sdAfter chs tag pqCap pqBuf pqBs mid24
      reqStack physAvail slotsAvail physNeed slotsNeed rb0 rb
      hpl hcode hdrop hcst3a0 hrt hm hsret_al hsret264 hpqLe hpq63 hpqNe htag hmid24
      hsp_al hsp_bound hstack_req e_sp e_29 e_19 e_20 e_21 e_9 hsimd)

set_option maxHeartbeats 360000 in
theorem tr_post_try_from_240 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sdAfter : ProtoSessionData)
    (chs : List ProtoChainData) (optSc : Option SenderChain)
    (scBytes104 rkBytes pad4 pqBs : List (BitVec 8))
    (prev : BitVec 32) (selfSession : Bool)
    (pqCap : Nat) (pqBuf : BitVec 64)
    (reqStack physAvail slotsAvail physNeed slotsNeed : Nat)
    (rb0 rb : MachineRegs)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded trFromSessionStateAtom pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcst3a0 : ctx ⊢ ptsTo (pl.atomAddr cst16_off3a0AtomId) .discarded cst16_off120Atom.bytes)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hRemoteIk : ∀ sretPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr sessionStateRemoteIkSym) ctx
        (sessionStateRemoteIkExactSpec pl m.Block sretPtr rb0.x0 .full sdAfter 176))
    (hsret_al : rb0.x8.toNat % 8 = 0) (hsret264 : rb0.x8.toNat + 264 ≤ 2 ^ 64)
    (hrcs_cond : (∃ tr, ((match decodeIdentityKey sdAfter.localIdentityPublic with
      | .error _ => .error (.invalidSessionStructure .missingSenderChain)
      | .ok localIk =>
        match protoRemoteIkDecode sdAfter.remoteIdentityPublic with
        | .error _ => .error (.invalidSessionStructure .missingRemoteIdentity)
        | .ok none => .error (.invalidSessionStructure .missingRemoteIdentity)
        | .ok (some remoteIk) =>
          .ok ⟨⟨bytesToKey32 rkBytes, optSc, chs.filterMap protoReceiverChainDecode?, prev,
                trMaxForwardJumps selfSession⟩,
               pqBs, localIk, remoteIk⟩ :
        Except SignalProtocolError (TripleRatchet (List (BitVec 8))))) = .ok tr) →
      ProtoReceiverChainsWf chs)
    (hsc104 : scBytes104.length = 104)
    (hpack_sc : ptsTo (rb0.x8 + 0x18#64) .full scBytes104 ⊢
      OptSenderChainAt (rb0.x8 + 0x18#64) .full optSc)
    (hrk32 : rkBytes.length = 32) (hpad4 : pad4.length = 4)
    (hpqLe : pqBs.length ≤ pqCap) (hpq63 : pqCap < 2 ^ 63)
    (hpqNe : pqBuf ≠ 0#64) (hpqBnd : pqBuf.toNat + pqCap ≤ 2 ^ 64)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bound : 496 ≤ rb0.sp.toNat)
    (hstack_req : 496 + max 176 (96 + m.freeStackNeed) ≤ reqStack)
    (e_sp : rb.sp = rb0.sp - 496#64) (e_29 : rb.x29 = rb0.sp - 496#64 + 0x190#64)
    (e_19 : rb.x19 = rb0.x8) (e_20 : rb.x20 = BitVec.ofNat 64 pqCap)
    (e_21 : rb.x21 = pqBuf) (e_22 : rb.x22 = rb0.x0)
    (e_23 : rb.x23 = rb0.sp - 496#64 + 0x138#64)
    (e_24 : rb.x24 = BitVec.ofNat 64 pqBs.length)
    (hsimd : SimdCsEq rb0 rb) :
    let sp := rb0.sp - 496#64
    let rsTail152 := scBytes104 ++
      (rkBytes ++ (leBytes64 (BitVec.ofNat 64 (trMaxForwardJumps selfSession)) ++
        (leBytes32 prev ++ pad4)))
    let rs : RatchetState :=
      ⟨bytesToKey32 rkBytes, optSc, chs.filterMap protoReceiverChainDecode?, prev,
        trMaxForwardJumps selfSession⟩
    let resLoc : Except SignalProtocolError (TripleRatchet (List (BitVec 8))) :=
      match decodeIdentityKey sdAfter.localIdentityPublic with
      | .error _ => .error (.invalidSessionStructure .missingSenderChain)
      | .ok localIk =>
        match protoRemoteIkDecode sdAfter.remoteIdentityPublic with
        | .error _ => .error (.invalidSessionStructure .missingRemoteIdentity)
        | .ok none => .error (.invalidSessionStructure .missingRemoteIdentity)
        | .ok (some remoteIk) => .ok ⟨rs, pqBs, localIk, remoteIk⟩
    Reaches onExit (pl.atomAddr trFromSessionStateAtom.id + 0x240#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp (reqStack - 496) ∗
        ptsToUninit sp 40 ∗
        VecProtoChainOwn m.Block (sp + 0x28#64) .full chs ∗
        ptsTo (sp + 0x40#64) .full rsTail152 ∗
        ptsToUninit (sp + 0xd8#64) 120 ∗
        CurvePubKeyResultOwn (sp + 0x150#64) .full
          (PublicKey.deserialize sdAfter.localIdentityPublic) ∗
        ptsToUninit (sp + 0x178#64) 24 ∗
        TrFromSavedStack sp rb0 ∗
        ptsToUninit rb0.x8 264 ∗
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
          TripleRatchetResultOwn m.Block rb0.x8 .full resLoc ∗
          SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
          m.Heap pa sa)) := by
  intro sp rsTail152 rs resLoc
  have hrs152 : rsTail152.length = 152 := by simp [rsTail152, hsc104, hrk32, hpad4]
  rcases deser_cases sdAfter.localIdentityPublic with ⟨localPk, hdes⟩ | hdes | ⟨t, hdes⟩ | ⟨n, hdes⟩
  · -- `.ok localPk`
    have hdec_ok : decodeIdentityKey sdAfter.localIdentityPublic = .ok ⟨localPk⟩ := by
      simp [decodeIdentityKey, hdes]; rfl
    have hres_ok : resLoc =
        (match protoRemoteIkDecode sdAfter.remoteIdentityPublic with
         | .error _ => .error (.invalidSessionStructure .missingRemoteIdentity)
         | .ok none => .error (.invalidSessionStructure .missingRemoteIdentity)
         | .ok (some remoteIk) => .ok ⟨rs, pqBs, ⟨localPk⟩, remoteIk⟩) := by
      dsimp only [resLoc]; rw [hdec_ok]
    rw [hres_ok, hdes]
    conv => arg 3; dsimp only [CurvePubKeyResultOwn, PublicKeyAt]
    sym_open_inv as ⟨pad7_try, _, hpad7_try, _⟩
    rcases list_len32_expand localPk.bytes.toList_length with
      ⟨lk0, lk1, lk2, lk3, lk4, lk5, lk6, lk7, lk8, lk9, lk10, lk11, lk12, lk13, lk14, lk15,
       lk16, lk17, lk18, lk19, lk20, lk21, lk22, lk23, lk24, lk25, lk26, lk27, lk28, lk29, lk30, lk31, hlk_eq⟩
    rw [hlk_eq,
        show (sp + 0x150#64) + 1#64 = sp + 0x151#64 by bv_omega,
        show (sp + 0x150#64) + 33#64 = sp + 0x171#64 by bv_omega]
    let dead240 : SepProp :=
      StackBelow sp (reqStack - 496) ∗
      VecProtoChainOwn m.Block (sp + 0x28#64) .full chs ∗
      ptsTo (sp + 0x40#64) .full rsTail152 ∗
      TrFromSavedStack sp rb0 ∗
      ptsToUninit rb0.x8 264 ∗
      (if pqCap = 0 then emp
       else ptsTo pqBuf .full pqBs ∗
         ptsToUninit (pqBuf + BitVec.ofNat 64 pqBs.length) (pqCap - pqBs.length) ∗
         m.Block pqBuf pqCap) ∗
      SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
      m.Heap physAvail slotsAvail
    refine Reaches.mono_pre (by dsimp only [dead240]; sep_frame)
      (tr_step_240_ok_to_3ac sp rb0.x0 pqBuf pqBs.length
        lk0 lk1 lk2 lk3 lk4 lk5 lk6 lk7 lk8 lk9 lk10 lk11 lk12 lk13 lk14
        lk15 lk16 lk17 lk18 lk19 lk20 lk21 lk22 lk23 lk24 lk25 lk26 lk27 lk28 lk29 lk30 lk31
        pad7_try dead240 rb0 rb hcode hpad7_try
        (by dsimp only [sp]; bv_omega)
        e_sp e_29 e_19 rfl e_21 e_22 e_23 e_24 hsimd
        fun r3ac s_sp s_29 s_0 s_8 s_19 s_20 s_21 s_22 s_23 s_24 s_25 s_26 s_27 s_28 hsimd3ac => ?_)
    dsimp only [dead240]
    have hv3ac := hpl.no_veneers trFromSessionStateAtom.id 0x3ac
    sep_rw [session_remote_len_lt]
    refine Reaches.pure_left fun hrem63 => ?_
    have hsp16 : sp.toNat % 16 = 0 := by dsimp only [sp]; bv_omega
    have hsret56 : (sp + 0x150#64).toNat % 8 = 0 ∧ (sp + 0x150#64).toNat + 56 ≤ 2 ^ 64 :=
      ⟨by dsimp only [sp]; bv_omega, by dsimp only [sp]; bv_omega⟩
    have hr3ac' : r3ac = { r3ac with sp := sp, x0 := rb0.x0, x8 := sp + 0x150#64 } := by
      cases r3ac; dsimp only at s_sp s_0 s_8 ⊢; rw [s_sp, s_0, s_8]
    rw [hr3ac']
    sym_bind_regs rPreRem
    have hsPreRem : SimdCsEq rb0 rPreRem := simdCsEq_v8_15 hsimd3ac
    sym_call (hRemoteIk (sp + 0x150#64))
    have hsimd_rem := simdCsEq_step hsPreRem ‹CalleeSavedPreserved _ _›
    have hw16_take : ∀ a b : BitVec 8, ∀ rest : List (BitVec 8),
        word16OfBytesLE (a :: b :: rest) 0 = word16OfBytesLE [a, b] 0 := by
      intro a b rest
      dsimp only [word16OfBytesLE, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ]
    have hw32_take : ∀ a b c d : BitVec 8, ∀ rest : List (BitVec 8),
        word32OfBytesLE (a :: b :: c :: d :: rest) 0 = word32OfBytesLE [a, b, c, d] 0 := by
      intro a b c d rest
      dsimp only [word32OfBytesLE, word16OfBytesLE, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
    have h0c_eq : [lk6, 0#8, 0#8, 0#8] = [localPk.bytes.toList.getD 6 0#8, 0#8, 0#8, 0#8] := by
      rw [hlk_eq]; rfl
    have h10_eq : [lk15, lk16, lk17, lk18, lk19, lk20, lk21, lk22] =
        (localPk.bytes.toList.drop 15 |>.take 8) := by rw [hlk_eq]; rfl
    have hd8_eq : [lk23, lk24, lk25, lk26, lk27, lk28, lk29, lk30] =
        (localPk.bytes.toList.drop 23 |>.take 8) := by rw [hlk_eq]; rfl
    have he0_eq : [lk31] = (localPk.bytes.toList.drop 31 |>.take 1) := by rw [hlk_eq]; rfl
    rw [h0c_eq, h10_eq, hd8_eq, he0_eq]
    sym_bind_regs r3b0
    exact Reaches.mono_pre (by sep_frame)
      (tr_after_rem_ik_3b0 m sdAfter chs optSc scBytes104 rkBytes pad4 pqBs
        prev selfSession pqCap pqBuf localPk
        reqStack physAvail slotsAvail physNeed slotsNeed rb0 r3b0
        hpl hcode hdrop hcst3a0 hrt hm hsret_al hsret264
        (fun hex => hrcs_cond (by rwa [hdec_ok]))
        hsc104 hpack_sc hrk32 hpad4 hpqLe hpq63 hpqNe hpqBnd
        hsp_al hsp_bound (by omega)
        rfl s_29 s_19 (s_20.trans e_20)
        (by dsimp only [r3b0]; rw [s_21, hlk_eq]; rfl)
        s_22 s_23
        (by conv => rhs; rw [hlk_eq]; dsimp only [List.drop]; rw [hw16_take]
            exact s_24)
        (by conv => rhs; rw [hlk_eq]; rw [hw32_take]
            exact s_25)
        (by dsimp only [r3b0]; rw [s_26, hlk_eq]; rfl)
        (by conv => rhs; rw [hlk_eq]; dsimp only [List.drop]; rw [hw16_take]
            exact s_27)
        (by conv => rhs; rw [hlk_eq]; dsimp only [List.drop]; rw [hw32_take]
            exact s_28)
        (simdCsEq_v8_15 hsimd_rem))
  · -- `.error .noKeyTypeIdentifier` (`tag = 7`)
    have hdec_err : decodeIdentityKey sdAfter.localIdentityPublic = .error .noKeyTypeIdentifier := by
      simp [decodeIdentityKey, hdes]; rfl
    have hres_err : resLoc = .error (.invalidSessionStructure .missingSenderChain) := by
      dsimp only [resLoc]; rw [hdec_err]
    rw [hres_err, hdes]
    have hr : rb =
        { rb with sp := sp, x29 := sp + 0x190#64, x19 := rb0.x8, x20 := BitVec.ofNat 64 pqCap
                  x21 := pqBuf } := by
      cases rb; dsimp only at e_sp e_29 e_19 e_20 e_21 ⊢; rw [e_sp, e_29, e_19, e_20, e_21]
    rw [hr]
    conv => arg 3; dsimp only [CurvePubKeyResultOwn]
    sym_open_inv as ⟨pad7, tail24, _, hpad7, htail24⟩
    have hle0 : ptsToU64 ((sp + 0x150#64) + 8#64) .full 0#64 =
        (ptsToU8 (sp + 0x158#64) .full 0#8 ∗
          ptsToU8 (sp + 0x159#64) .full 0#8 ∗
          ptsTo (sp + 0x15a#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) := by
      have h0 : leBytes64 0#64 = [0#8] ++ ([0#8] ++ [0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) := by decide
      dsimp only [ptsToU64, ptsToU8]
      rw [h0, ptsTo_append (by simp), List.length_singleton, ptsTo_append (by simp), List.length_singleton]
      simp [BitVec.add_assoc, BitVec.reduceAdd]
    sep_rw [Entails.of_eq hle0]
    rw [show (sp + 0x150#64) + 16#64 = sp + 0x160#64 by bv_omega]
    sym_steps to 0x24c; sym_branch _hb0
    sym_steps to 0x258; sym_branch _hb1; sym_branch _hb2
    sym_steps to 0x578
    sym_bind_regs rErr
    exact Reaches.mono_pre (by sep_frame)
      (tr_local_err_578_wrap m sdAfter chs rsTail152 7 pqCap pqBuf pqBs
        pad7 [0#8, 0#8, 0#8, 0#8, 0#8, 0#8] tail24 0#8 0#8
        reqStack physAvail slotsAvail physNeed slotsNeed rb0 rErr
        hpl hcode hdrop hcst3a0 hrt hm hsret_al hsret264 hrs152 hpqLe hpq63 hpqNe
        ⟨by decide, by decide⟩ hpad7 rfl htail24 hsp_al hsp_bound (by omega)
        rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))
  · -- `.error (.badKeyType t)` (`tag = 8`)
    have hdec_err : decodeIdentityKey sdAfter.localIdentityPublic = .error (.badKeyType t) := by
      simp [decodeIdentityKey, hdes]; rfl
    have hres_err : resLoc = .error (.invalidSessionStructure .missingSenderChain) := by
      dsimp only [resLoc]; rw [hdec_err]
    rw [hres_err, hdes]
    have hr : rb =
        { rb with sp := sp, x29 := sp + 0x190#64, x19 := rb0.x8, x20 := BitVec.ofNat 64 pqCap
                  x21 := pqBuf } := by
      cases rb; dsimp only at e_sp e_29 e_19 e_20 e_21 ⊢; rw [e_sp, e_29, e_19, e_20, e_21]
    rw [hr]
    conv => arg 3; dsimp only [CurvePubKeyResultOwn]
    sym_open_inv as ⟨pad7, tail30, _, hpad7, htail30⟩
    have h89 : ptsTo ((sp + 0x150#64) + 8#64) .full [1#8, t] =
        (ptsToU8 (sp + 0x158#64) .full 1#8 ∗
          ptsToU8 (sp + 0x159#64) .full t) := by
      change ptsTo _ .full ([1#8] ++ [t]) = _
      rw [ptsTo_append (by simp)]; simp [BitVec.add_assoc, BitVec.reduceAdd]; rfl
    rw [show (sp + 0x150#64) + 10#64 = sp + 0x15a#64 by bv_omega]
    have hsplit30 : ptsTo (sp + 0x15a#64) .full tail30 =
        (ptsTo (sp + 0x15a#64) .full (tail30.take 6) ∗
          ptsTo (sp + 0x160#64) .full (tail30.drop 6)) := by
      conv => lhs; rw [← List.take_append_drop 6 tail30]
      have h := ptsTo_append (addr := sp + 0x15a#64) (dq := .full)
        (bs1 := tail30.take 6) (bs2 := tail30.drop 6) (by simp [htail30])
      rwa [show (tail30.take 6).length = 6 by simp [htail30],
        show (sp + 0x15a#64) + BitVec.ofNat 64 6 = sp + 0x160#64 by bv_omega] at h
    sep_rw [Entails.of_eq h89]; sep_rw [Entails.of_eq hsplit30]
    sym_steps to 0x24c; sym_branch _hb0
    sym_steps to 0x258; sym_branch _hb1; sym_branch _hb2
    sym_steps to 0x578
    sym_bind_regs rErr
    exact Reaches.mono_pre (by sep_frame)
      (tr_local_err_578_wrap m sdAfter chs rsTail152 8 pqCap pqBuf pqBs
        pad7 (tail30.take 6) (tail30.drop 6) 1#8 t
        reqStack physAvail slotsAvail physNeed slotsNeed rb0 rErr
        hpl hcode hdrop hcst3a0 hrt hm hsret_al hsret264 hrs152 hpqLe hpq63 hpqNe
        ⟨by decide, by decide⟩ hpad7 (by simp [htail30]) (by simp [htail30]) hsp_al hsp_bound (by omega)
        rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))
  · -- `.error (.badKeyLength n)` (`tag = 9`)
    have hdec_err : decodeIdentityKey sdAfter.localIdentityPublic = .error (.badKeyLength n) := by
      simp [decodeIdentityKey, hdes]; rfl
    have hres_err : resLoc = .error (.invalidSessionStructure .missingSenderChain) := by
      dsimp only [resLoc]; rw [hdec_err]
    rw [hres_err, hdes]
    have hr : rb =
        { rb with sp := sp, x29 := sp + 0x190#64, x19 := rb0.x8, x20 := BitVec.ofNat 64 pqCap
                  x21 := pqBuf } := by
      cases rb; dsimp only at e_sp e_29 e_19 e_20 e_21 ⊢; rw [e_sp, e_29, e_19, e_20, e_21]
    rw [hr]
    conv => arg 3; dsimp only [CurvePubKeyResultOwn]
    sym_open_inv as ⟨pad7, tail16, _, hpad7, htail16⟩
    have h2_8 : ptsToU64 ((sp + 0x150#64) + 8#64) .full 2#64 =
        (ptsToU8 (sp + 0x158#64) .full 2#8 ∗
          ptsToU8 (sp + 0x159#64) .full 0#8 ∗
          ptsTo (sp + 0x15a#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) := by
      have h2 : leBytes64 2#64 = [2#8] ++ ([0#8] ++ [0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) := by decide
      dsimp only [ptsToU64, ptsToU8]
      rw [h2, ptsTo_append (by simp), List.length_singleton, ptsTo_append (by simp), List.length_singleton]
      simp [BitVec.add_assoc, BitVec.reduceAdd]
    sep_rw [Entails.of_eq h2_8]
    rw [show (sp + 0x150#64) + 16#64 = sp + 0x160#64 by bv_omega,
        show (sp + 0x150#64) + 24#64 = sp + 0x168#64 by bv_omega]
    conv => arg 3; dsimp only [ptsToU64]
    sym_steps to 0x24c; sym_branch _hb0
    sym_steps to 0x258; sym_branch _hb1
    sym_steps to 0x3d4; sym_branch _hb2
    sym_steps to 0x578
    have hmid24_eq : (ptsTo (sp + 0x160#64) .full (leBytes64 (BitVec.ofNat 64 n)) ∗
        ptsTo (sp + 0x168#64) .full tail16) =
        ptsTo (sp + 0x160#64) .full (leBytes64 (BitVec.ofNat 64 n) ++ tail16) := by
      have h := (ptsTo_append (addr := sp + 0x160#64) (dq := .full)
        (bs1 := leBytes64 (BitVec.ofNat 64 n)) (bs2 := tail16) (by simp [htail16])).symm
      rwa [show (leBytes64 (BitVec.ofNat 64 n)).length = 8 from rfl,
        show (sp + 0x160#64) + BitVec.ofNat 64 8 = sp + 0x168#64 by bv_omega] at h
    sep_rw [Entails.of_eq hmid24_eq]
    sym_bind_regs rErr
    exact Reaches.mono_pre (by sep_frame)
      (tr_local_err_578_wrap m sdAfter chs rsTail152 9 pqCap pqBuf pqBs
        pad7 [0#8, 0#8, 0#8, 0#8, 0#8, 0#8]
        (leBytes64 (BitVec.ofNat 64 n) ++ tail16) 2#8 0#8
        reqStack physAvail slotsAvail physNeed slotsNeed rb0 rErr
        hpl hcode hdrop hcst3a0 hrt hm hsret_al hsret264 hrs152 hpqLe hpq63 hpqNe
        ⟨by decide, by decide⟩ hpad7 rfl (by simp [htail16]) hsp_al hsp_bound (by omega)
        rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))

end LibsignalBinary.Proofs.Protocol.TripleRatchet11c
