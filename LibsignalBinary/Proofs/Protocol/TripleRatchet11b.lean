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
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet4 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet10a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionBuild1
import LibsignalBinary.Proofs.Protocol.TripleRatchet5
import LibsignalBinary.Proofs.Protocol.TripleRatchet6
import LibsignalBinary.Proofs.Protocol.TripleRatchet10
import LibsignalBinary.Proofs.Protocol.TripleRatchet11a

/-!
# `TripleRatchet::from_session_state` `Ok(Some(remoteIk))` Tail & Assembly (`Protocol.TripleRatchet11b`, `P117`)

Proves `tr_step_4c4_to_520` (`+0x4c4 .. +0x520 -> +0x0e4`) and combines the 3 framed steps into
`tr_remote_some_3f0` (`+0x3f0 .. +0x520 -> +0x0e4`) for `P117`
(`TripleRatchet::from_session_state`, `0x268954`, `hpl.sym_38`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.TripleRatchet11b

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp
  SepPersistent Entails Reaches regsOwn emp ptsTo ptsToU8 ptsToU64 ptsToUninit
  ptsToUninit_add ptsTo_append sepConj_assoc emp_sepConj)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.LibsignalSession (PublicKey IdentityKey SenderChain RatchetState
  TripleRatchet SignalProtocolError)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoChainData ProtoChainSliceOwn
  VecProtoChainOwn ProtoSessionData SessionStructureOwn PublicKeyAt IdentityKeyAt
  OptSenderChainAt TripleRatchetResultOwn)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp
  reaches_forget_ptsTo reaches_merge_uninit SimdCsEq simdCsEq_v8_15)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (list_len32_expand
  zext64_trunc8 trunc16_zext64 le16_w16 le64_w64)
open LibsignalBinary.Proofs.Protocol.TripleRatchet1 (trFromSessionStateAtom)
open LibsignalBinary.Proofs.Protocol.TripleRatchet4 (RemoteIkExactResultOwn
  reaches_forget_ptsTo_merge)
open LibsignalBinary.Proofs.Protocol.TripleRatchet5 (le16_lsr32_w64 trunc8_lsr48_w64
  join_ptsTo_u8_u8_tail)
open LibsignalBinary.Proofs.Protocol.TripleRatchet6 (join_pts)
open LibsignalBinary.Proofs.Protocol.TripleRatchet10a (protoReceiverChainDecode?
  ProtoReceiverChainsWf trMaxForwardJumps TrFromSavedStack)
open LibsignalBinary.Proofs.Protocol.TripleRatchet10 (tr_epilogue_0e4)
open LibsignalBinary.Proofs.Protocol.TripleRatchet11a (le128_w128_exact
  split_copy176_ptsTo join_copy176_ptsTo VecProtoChainHeap pack_tr_ok
  tr_step_3f0_to_468 tr_step_468_to_4c4)

local macro "forget_ptsTo_merge" p:term:max p2:term:max m:term:max n:term:max : tactic =>
  `(tactic|
    refine reaches_forget_ptsTo_merge $p $p2 $m $n (by bv_omega) (by decide) ?_
      (by sep_frame; exact Entails.rfl) ?_ <;> [simp; skip])

local macro "merge_uninit_at" p:term:max p2:term:max m:term:max n:term:max : tactic =>
  `(tactic|
    refine reaches_merge_uninit $p $m $n (by decide)
      (by rw [show $p + BitVec.ofNat 64 $m = $p2 by bv_omega]; sep_frame; exact Entails.rfl) ?_)

set_option maxHeartbeats 360000 in
private theorem tr_step_4c4_to_520 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (sp sretPtr pqBuf : BitVec 64) (pqCap : Nat)
    (c0 c1 c2 c3 c6 c7 : List (BitVec 8))
    (lk0 lk1 lk2 lk3 lk4 lk5 lk6 lk7 lk8 lk9 lk10 lk11 lk12 lk13 lk14
     lk15 lk16 lk17 lk18 lk19 lk20 lk21 lk22 lk23 lk24 lk25 lk26 lk27 lk28 lk29 lk30 lk31 : BitVec 8)
    (rk6 rk7 rk8 rk9 rk10 rk11 rk12 rk13 rk14 rk15 rk16 rk17 rk18 rk19 rk20 rk21
     rk22 rk23 rk24 rk25 rk26 rk27 rk28 rk29 rk30 rk31 : BitVec 8)
    (dead : SepProp) (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded trFromSessionStateAtom pl)
    (hc0 : c0.length = 16) (hc1 : c1.length = 16) (hc2 : c2.length = 16)
    (hc3 : c3.length = 16) (hc6 : c6.length = 16) (hc7 : c7.length = 16)
    (hsp_al : sp.toNat % 16 = 0) (hsret_al : sretPtr.toNat % 8 = 0)
    (e_sp : rb.sp = sp) (e_29 : rb.x29 = sp + 0x190#64)
    (e_19 : rb.x19 = sretPtr) (e_20 : rb.x20 = BitVec.ofNat 64 pqCap)
    (e_21 : rb.x21 = word64OfBytesLE [rk14, rk15, rk16, rk17, rk18, rk19, rk20, rk21] 0)
    (e_22 : rb.x22 = word64OfBytesLE [rk6, rk7, rk8, rk9, rk10, rk11, rk12, rk13] 0)
    (e_23 : rb.x23 = word64OfBytesLE [lk0, lk1, lk2, lk3, lk4, lk5, lk6, 0#8] 0)
    (e_26 : rb.x26 = word64OfBytesLE [lk7, lk8, lk9, lk10, lk11, lk12, lk13, lk14] 0)
    (e_8 : rb.x8 = pqBuf)
    (e_9 : rb.x9 = (word64OfBytesLE [lk0, lk1, lk2, lk3, lk4, lk5, lk6, 0#8] 0) >>> 32)
    (e_v0 : rb.simd.v0 = word128OfBytesLE c6 0)
    (e_v1 : rb.simd.v1 = word128OfBytesLE c0 0)
    (e_v2 : rb.simd.v2 = word128OfBytesLE c7 0)
    (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r0e4 : MachineRegs,
      r0e4.sp = sp → SimdCsEq rb0 r0e4 →
      Reaches onExit (pl.atomAddr trFromSessionStateAtom.id + 0xe4#64)
        (ctx ∗ regsOwn r0e4 ∗
          ptsTo (sp + 0x10#64) .full [lk15, lk16, lk17, lk18, lk19, lk20, lk21, lk22] ∗
          ptsTo (sp + 0x38#64) .full c1 ∗
          ptsTo (sp + 0x48#64) .full c2 ∗
          ptsTo (sp + 0x58#64) .full c3 ∗
          ptsTo (sp + 0xd8#64) .full [lk23, lk24, lk25, lk26, lk27, lk28, lk29, lk30] ∗
          ptsTo (sp + 0xe0#64) .full [lk31] ∗
          ptsTo (sp + 0x150#64) .full [rk22, rk23, rk24, rk25, rk26, rk27, rk28, rk29] ∗
          ptsTo (sp + 0x158#64) .full [rk30, rk31] ∗
          ptsTo sretPtr .full (c0 ++ c1) ∗
          ptsTo (sretPtr + 0x20#64) .full (c2 ++ c3) ∗
          ptsTo (sretPtr + 0x60#64) .full (c6 ++ c7) ∗
          ptsTo (sretPtr + 0xb0#64) .full (leBytes64 (BitVec.ofNat 64 pqCap) ++ leBytes64 pqBuf) ∗
          ptsTo (sretPtr + 0xcc#64) .full [lk4, lk5] ∗
          ptsTo (sretPtr + 0xce#64) .full [lk6] ∗
          ptsTo (sretPtr + 0xcf#64) .full [lk7, lk8, lk9, lk10, lk11, lk12, lk13, lk14] ∗
          ptsTo (sretPtr + 0xd7#64) .full [lk15, lk16, lk17, lk18, lk19, lk20, lk21, lk22] ∗
          ptsTo (sretPtr + 0xdf#64) .full [lk23, lk24, lk25, lk26, lk27, lk28, lk29, lk30] ∗
          ptsTo (sretPtr + 0xe7#64) .full [lk31] ∗
          ptsTo (sretPtr + 0xee#64) .full [rk6, rk7, rk8, rk9, rk10, rk11, rk12, rk13] ∗
          ptsTo (sretPtr + 0xf6#64) .full [rk14, rk15, rk16, rk17, rk18, rk19, rk20, rk21] ∗
          ptsTo (sretPtr + 0xfe#64) .full [rk22, rk23, rk24, rk25, rk26, rk27, rk28, rk29] ∗
          ptsTo (sretPtr + 0x106#64) .full [rk30, rk31] ∗
          dead) post) :
    Reaches onExit (pl.atomAddr trFromSessionStateAtom.id + 0x4c4#64)
      (ctx ∗ regsOwn rb ∗
        ptsTo (sp + 0x10#64) .full [lk15, lk16, lk17, lk18, lk19, lk20, lk21, lk22] ∗
        ptsTo (sp + 0x38#64) .full c1 ∗
        ptsTo (sp + 0x48#64) .full c2 ∗
        ptsTo (sp + 0x58#64) .full c3 ∗
        ptsTo (sp + 0xd8#64) .full [lk23, lk24, lk25, lk26, lk27, lk28, lk29, lk30] ∗
        ptsTo (sp + 0xe0#64) .full [lk31] ∗
        ptsTo (sp + 0x150#64) .full [rk22, rk23, rk24, rk25, rk26, rk27, rk28, rk29] ∗
        ptsTo (sp + 0x158#64) .full [rk30, rk31] ∗
        ptsToUninit sretPtr 32 ∗
        ptsToUninit (sretPtr + 0x20#64) 32 ∗
        ptsToUninit (sretPtr + 0x60#64) 32 ∗
        ptsToUninit (sretPtr + 0xb0#64) 16 ∗
        ptsToUninit (sretPtr + 0xcc#64) 2 ∗
        ptsToUninit (sretPtr + 0xce#64) 1 ∗
        ptsToUninit (sretPtr + 0xcf#64) 8 ∗
        ptsToUninit (sretPtr + 0xd7#64) 8 ∗
        ptsToUninit (sretPtr + 0xdf#64) 8 ∗
        ptsToUninit (sretPtr + 0xe7#64) 1 ∗
        ptsToUninit (sretPtr + 0xee#64) 8 ∗
        ptsToUninit (sretPtr + 0xf6#64) 8 ∗
        ptsToUninit (sretPtr + 0xfe#64) 8 ∗
        ptsToUninit (sretPtr + 0x106#64) 2 ∗
        dead) post := by
  have _ := hsret_al
  let simd' :=
    { rb.simd with
      v0 := word128OfBytesLE c6 0, v1 := word128OfBytesLE c0 0, v2 := word128OfBytesLE c7 0 }
  have hr : rb =
      { rb with
        sp := sp, x29 := sp + 0x190#64, x19 := sretPtr
        x20 := BitVec.ofNat 64 pqCap
        x21 := word64OfBytesLE [rk14, rk15, rk16, rk17, rk18, rk19, rk20, rk21] 0
        x22 := word64OfBytesLE [rk6, rk7, rk8, rk9, rk10, rk11, rk12, rk13] 0
        x23 := word64OfBytesLE [lk0, lk1, lk2, lk3, lk4, lk5, lk6, 0#8] 0
        x26 := word64OfBytesLE [lk7, lk8, lk9, lk10, lk11, lk12, lk13, lk14] 0
        x8 := pqBuf
        x9 := (word64OfBytesLE [lk0, lk1, lk2, lk3, lk4, lk5, lk6, 0#8] 0) >>> 32
        simd := simd' } := by
    dsimp only [simd']
    cases rb; rename_i simd; cases simd
    dsimp only at e_sp e_29 e_19 e_20 e_21 e_22 e_23 e_26 e_8 e_9 e_v0 e_v1 e_v2 ⊢
    rw [e_sp, e_29, e_19, e_20, e_21, e_22, e_23, e_26, e_8, e_9, e_v0, e_v1, e_v2]
  rw [hr]
  sym_steps
  have hubfm : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := by decide
  simp only [hubfm, ↓reduceIte, zext64_trunc8, trunc16_zext64, le16_w16, le64_w64,
    le16_lsr32_w64, trunc8_lsr48_w64,
    le128_w128_exact hc0, le128_w128_exact hc1, le128_w128_exact hc2,
    le128_w128_exact hc3, le128_w128_exact hc6, le128_w128_exact hc7]
  sym_bind_regs r0e4
  exact Reaches.mono_pre (by sep_frame)
    (hk r0e4 rfl (simdCsEq_v8_15 hsimd))

set_option maxHeartbeats 360000 in
theorem tr_remote_some_3f0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sdAfter : ProtoSessionData)
    (chs : List ProtoChainData) (optSc : Option SenderChain)
    (scBytes104 rkBytes pad4 pqBs : List (BitVec 8))
    (prev : BitVec 32) (selfSession : Bool)
    (pqCap : Nat) (pqBuf : BitVec 64)
    (localPk : PublicKey) (remoteIk : IdentityKey)
    (reqStack physAvail slotsAvail physNeed slotsNeed : Nat)
    (rb0 rb : MachineRegs)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded trFromSessionStateAtom pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hsret_al : rb0.x8.toNat % 8 = 0) (hsret264 : rb0.x8.toNat + 264 ≤ 2 ^ 64)
    (hrcs : ProtoReceiverChainsWf chs)
    (hsc104 : scBytes104.length = 104)
    (hpack_sc : ptsTo (rb0.x8 + 0x18#64) .full scBytes104 ⊢
      OptSenderChainAt (rb0.x8 + 0x18#64) .full optSc)
    (hrk32 : rkBytes.length = 32) (hpad4 : pad4.length = 4)
    (hpqLe : pqBs.length ≤ pqCap) (hpq63 : pqCap < 2 ^ 63)
    (hpqNe : pqBuf ≠ 0#64) (hpqBnd : pqBuf.toNat + pqCap ≤ 2 ^ 64)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bound : 496 ≤ rb0.sp.toNat)
    (hstack_req : 496 + 32 ≤ reqStack)
    (e_sp : rb.sp = rb0.sp - 496#64) (e_29 : rb.x29 = rb0.sp - 496#64 + 0x190#64)
    (e_19 : rb.x19 = rb0.x8) (e_20 : rb.x20 = BitVec.ofNat 64 pqCap)
    (e_21 : rb.x21 = BitVec.zeroExtend 64 (localPk.bytes.toList.getD 7 0#8))
    (e_23 : rb.x23 = rb0.sp - 496#64 + 0x138#64)
    (e_24 : rb.x24 = BitVec.zeroExtend 64 (word16OfBytesLE (localPk.bytes.toList.drop 13) 0))
    (e_25 : rb.x25 = BitVec.zeroExtend 64 (word32OfBytesLE localPk.bytes.toList 0))
    (e_26 : rb.x26 = BitVec.zeroExtend 64 (localPk.bytes.toList.getD 8 0#8))
    (e_27 : rb.x27 = BitVec.zeroExtend 64 (word16OfBytesLE (localPk.bytes.toList.drop 4) 0))
    (e_28 : rb.x28 = BitVec.zeroExtend 64 (word32OfBytesLE (localPk.bytes.toList.drop 9) 0))
    (hsimd : SimdCsEq rb0 rb) :
    let sp := rb0.sp - 496#64
    let rsTail152 := scBytes104 ++
      (rkBytes ++ (leBytes64 (BitVec.ofNat 64 (trMaxForwardJumps selfSession)) ++
        (leBytes32 prev ++ pad4)))
    let rs : RatchetState :=
      ⟨bytesToKey32 rkBytes, optSc, chs.filterMap protoReceiverChainDecode?, prev,
        trMaxForwardJumps selfSession⟩
    Reaches onExit (pl.atomAddr trFromSessionStateAtom.id + 0x3f0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp (reqStack - 496) ∗
        ptsToUninit sp 12 ∗
        ptsTo (sp + 0x0c#64) .full [localPk.bytes.toList.getD 6 0#8, 0#8, 0#8, 0#8] ∗
        ptsTo (sp + 0x10#64) .full (localPk.bytes.toList.drop 15 |>.take 8) ∗
        ptsTo (sp + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 pqBs.length) ++ leBytes64 pqBuf) ∗
        VecProtoChainOwn m.Block (sp + 0x28#64) .full chs ∗
        ptsTo (sp + 0x40#64) .full rsTail152 ∗
        ptsTo (sp + 0xd8#64) .full (localPk.bytes.toList.drop 23 |>.take 8) ∗
        ptsTo (sp + 0xe0#64) .full (localPk.bytes.toList.drop 31 |>.take 1) ∗
        ptsToUninit (sp + 0xe1#64) 111 ∗
        RemoteIkExactResultOwn pl (sp + 0x150#64) .full (.ok (some remoteIk)) ∗
        ptsToUninit (sp + 0x188#64) 8 ∗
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
          TripleRatchetResultOwn m.Block rb0.x8 .full (.ok ⟨rs, pqBs, ⟨localPk⟩, remoteIk⟩) ∗
          SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
          m.Heap pa sa)) := by
  intro sp rsTail152 rs
  rcases list_len32_expand localPk.bytes.toList_length with
    ⟨lk0, lk1, lk2, lk3, lk4, lk5, lk6, lk7, lk8, lk9, lk10, lk11, lk12, lk13, lk14, lk15,
     lk16, lk17, lk18, lk19, lk20, lk21, lk22, lk23, lk24, lk25, lk26, lk27, lk28, lk29, lk30, lk31, hlk_eq⟩
  rcases list_len32_expand remoteIk.publicKey.bytes.toList_length with
    ⟨rk0, rk1, rk2, rk3, rk4, rk5, rk6, rk7, rk8, rk9, rk10, rk11, rk12, rk13, rk14, rk15,
     rk16, rk17, rk18, rk19, rk20, rk21, rk22, rk23, rk24, rk25, rk26, rk27, rk28, rk29, rk30, rk31, hrk_eq⟩
  have hw16_take : ∀ a b : BitVec 8, ∀ rest : List (BitVec 8),
      word16OfBytesLE (a :: b :: rest) 0 = word16OfBytesLE [a, b] 0 := by
    intro a b rest
    dsimp only [word16OfBytesLE, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ]
  have hw32_take : ∀ a b c d : BitVec 8, ∀ rest : List (BitVec 8),
      word32OfBytesLE (a :: b :: c :: d :: rest) 0 = word32OfBytesLE [a, b, c, d] 0 := by
    intro a b c d rest
    dsimp only [word32OfBytesLE, word16OfBytesLE, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
  rw [hlk_eq] at e_21 e_24 e_25 e_26 e_27 e_28 ⊢
  dsimp only [List.drop, List.take, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at e_21 e_24 e_25 e_26 e_27 e_28 ⊢
  rw [hw16_take] at e_24 e_27
  rw [hw32_take] at e_25 e_28
  dsimp only [VecProtoChainOwn, RemoteIkExactResultOwn, IdentityKeyAt, PublicKeyAt, ptsToU64]
  sym_open_inv as ⟨rcCap, rcBuf, pad22, hrc24, hrcLe, hrc63, hrc104, hrcNe, hrcAl, hrcBnd,
    hb56, hpad22, _⟩
  simp only [↓reduceIte]
  rw [hrk_eq]
  have hheap_pack :
      (if rcCap = 0 then emp
       else ProtoChainSliceOwn m.Block rcBuf .full chs ∗
         (ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * chs.length)) (104 * (rcCap - chs.length)) ∗
           m.Block rcBuf (104 * rcCap))) ⊢
      VecProtoChainHeap m.Block rcCap rcBuf chs := by
    dsimp only [VecProtoChainHeap]
    rw [pure_eq_emp ⟨hrcLe, hrc63, hrc104, hrcNe, hrcAl, hrcBnd⟩, emp_sepConj]
    split <;> sep_frame
  sep_rw [hheap_pack]
  let hdr24 := leBytes64 (BitVec.ofNat 64 rcCap) ++
    (leBytes64 rcBuf ++ leBytes64 (BitVec.ofNat 64 chs.length))
  let rs176 := hdr24 ++ rsTail152
  have hrs176 : rs176.length = 176 := by
    simp [rs176, hdr24, rsTail152, hsc104, hrk32, hpad4]
  have hjoin_rs176 :
      (ptsTo (sp + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 rcCap)) ∗
        ptsTo ((sp + 0x28#64) + 8#64) .full (leBytes64 rcBuf) ∗
        ptsTo ((sp + 0x28#64) + 16#64) .full (leBytes64 (BitVec.ofNat 64 chs.length)) ∗
        ptsTo (sp + 0x40#64) .full rsTail152) =
      ptsTo (sp + 0x28#64) .full rs176 := by
    have htail152 : rsTail152.length = 152 := by simp [rsTail152, hsc104, hrk32, hpad4]
    have h2 := (ptsTo_append (addr := (sp + 0x28#64) + 8#64) (dq := .full)
      (bs1 := leBytes64 rcBuf) (bs2 := leBytes64 (BitVec.ofNat 64 chs.length)) (by simp)).symm
    rw [show (leBytes64 rcBuf).length = 8 from rfl,
        show ((sp + 0x28#64) + 8#64) + 8#64 = (sp + 0x28#64) + 16#64 by bv_omega] at h2
    have h1 := (ptsTo_append (addr := sp + 0x28#64) (dq := .full)
      (bs1 := leBytes64 (BitVec.ofNat 64 rcCap))
      (bs2 := leBytes64 rcBuf ++ leBytes64 (BitVec.ofNat 64 chs.length)) (by simp)).symm
    rw [show (leBytes64 (BitVec.ofNat 64 rcCap)).length = 8 from rfl] at h1
    have h0 := (ptsTo_append (addr := sp + 0x28#64) (dq := .full)
      (bs1 := hdr24) (bs2 := rsTail152) (by simp [hdr24, htail152])).symm
    rw [show hdr24.length = 24 by simp [hdr24],
        show (sp + 0x28#64) + 24#64 = sp + 0x40#64 by bv_omega] at h0
    dsimp only [rs176, hdr24] at h0 ⊢
    rw [← sepConj_assoc, ← sepConj_assoc, sepConj_assoc (ptsTo (sp + 0x28#64) .full _), h2, h1, h0]
  sep_rw [Entails.of_eq hjoin_rs176]
  rw [split_copy176_ptsTo (p := sp + 0x28#64) (bs := rs176) (by dsimp only [sp]; bv_omega) hrs176]
  simp only [show (sp + 0x28#64) + 0x10#64 = sp + 0x38#64 by bv_omega,
    show (sp + 0x28#64) + 0x20#64 = sp + 0x48#64 by bv_omega,
    show (sp + 0x28#64) + 0x30#64 = sp + 0x58#64 by bv_omega,
    show (sp + 0x28#64) + 0x40#64 = sp + 0x68#64 by bv_omega,
    show (sp + 0x28#64) + 0x50#64 = sp + 0x78#64 by bv_omega,
    show (sp + 0x28#64) + 0x60#64 = sp + 0x88#64 by bv_omega,
    show (sp + 0x28#64) + 0x70#64 = sp + 0x98#64 by bv_omega,
    show (sp + 0x28#64) + 0x80#64 = sp + 0xa8#64 by bv_omega,
    show (sp + 0x28#64) + 0x90#64 = sp + 0xb8#64 by bv_omega,
    show (sp + 0x28#64) + 0xa0#64 = sp + 0xc8#64 by bv_omega]
  have he1_split : ptsToUninit (sp + 0xe1#64) 111 =
      (ptsToUninit (sp + 0xe1#64) 7 ∗ ptsToUninit (sp + 0xe8#64) 4 ∗
        ptsToUninit (sp + 0xec#64) 2 ∗ ptsToUninit (sp + 0xee#64) 74 ∗
        ptsToUninit (sp + 0x138#64) 8 ∗ ptsToUninit (sp + 0x140#64) 2 ∗
        ptsToUninit (sp + 0x142#64) 14) := by
    rw [ptsToUninit_add (addr := sp + 0xe1#64) (m := 7) (n := 104) (by decide),
        ptsToUninit_add (addr := sp + 0xe1#64 + 7#64) (m := 4) (n := 100) (by decide),
        ptsToUninit_add (addr := sp + 0xe1#64 + 7#64 + 4#64) (m := 2) (n := 98) (by decide),
        ptsToUninit_add (addr := sp + 0xe1#64 + 7#64 + 4#64 + 2#64) (m := 74) (n := 24) (by decide),
        ptsToUninit_add (addr := sp + 0xe1#64 + 7#64 + 4#64 + 2#64 + 74#64) (m := 8) (n := 16) (by decide),
        ptsToUninit_add (addr := sp + 0xe1#64 + 7#64 + 4#64 + 2#64 + 74#64 + 8#64) (m := 2) (n := 14) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hpad_split : ptsTo ((sp + 0x150#64) + 0x22#64) .full pad22 =
      (ptsTo (sp + 0x172#64) .full (pad22.take 14) ∗
        ptsTo (sp + 0x180#64) .full (pad22.drop 14)) := by
    rw [show (sp + 0x150#64) + 0x22#64 = sp + 0x172#64 by bv_omega]
    conv => lhs; rw [← List.take_append_drop 14 pad22]
    rw [ptsTo_append (by simp [hpad22]),
        show (pad22.take 14).length = 14 by simp [hpad22],
        show (sp + 0x172#64) + BitVec.ofNat 64 14 = sp + 0x180#64 by bv_omega]
  have hjoin48 :
      (ptsToU8 (sp + 0x150#64) .full 0#8 ∗
        ptsToU8 ((sp + 0x150#64) + 1#64) .full 1#8 ∗
        ptsTo ((sp + 0x150#64) + 2#64) .full
          [rk0, rk1, rk2, rk3, rk4, rk5, rk6, rk7, rk8, rk9, rk10, rk11, rk12, rk13, rk14, rk15,
           rk16, rk17, rk18, rk19, rk20, rk21, rk22, rk23, rk24, rk25, rk26, rk27, rk28, rk29, rk30, rk31] ∗
        ptsTo (sp + 0x172#64) .full (pad22.take 14)) =
      ptsTo (sp + 0x150#64) .full
        ([0#8, 1#8, rk0, rk1, rk2, rk3, rk4, rk5, rk6, rk7, rk8, rk9, rk10, rk11, rk12, rk13,
          rk14, rk15, rk16, rk17, rk18, rk19, rk20, rk21, rk22, rk23, rk24, rk25, rk26, rk27,
          rk28, rk29, rk30, rk31] ++ pad22.take 14) := by
    have hl14 : (pad22.take 14).length = 14 := by simp [hpad22]
    have h1 := (ptsTo_append (addr := (sp + 0x150#64) + 2#64) (dq := .full)
      (bs1 := [rk0, rk1, rk2, rk3, rk4, rk5, rk6, rk7, rk8, rk9, rk10, rk11, rk12, rk13, rk14, rk15,
        rk16, rk17, rk18, rk19, rk20, rk21, rk22, rk23, rk24, rk25, rk26, rk27, rk28, rk29, rk30, rk31])
      (bs2 := pad22.take 14) (by simp [hl14])).symm
    rw [show ([rk0, rk1, rk2, rk3, rk4, rk5, rk6, rk7, rk8, rk9, rk10, rk11, rk12, rk13, rk14, rk15,
        rk16, rk17, rk18, rk19, rk20, rk21, rk22, rk23, rk24, rk25, rk26, rk27, rk28, rk29, rk30, rk31] :
        List (BitVec 8)).length = 32 from rfl,
      show ((sp + 0x150#64) + 2#64) + BitVec.ofNat 64 32 = sp + 0x172#64 by bv_omega] at h1
    have h0 := join_ptsTo_u8_u8_tail (sp + 0x150#64) 0#8 1#8
      ([rk0, rk1, rk2, rk3, rk4, rk5, rk6, rk7, rk8, rk9, rk10, rk11, rk12, rk13, rk14, rk15,
        rk16, rk17, rk18, rk19, rk20, rk21, rk22, rk23, rk24, rk25, rk26, rk27, rk28, rk29, rk30, rk31] ++
        pad22.take 14) (by dsimp only [sp] at hb56 ⊢; simp [hl14]; bv_omega)
    rw [h1, h0]; rfl
  rw [he1_split, hpad_split]
  sep_rw [Entails.of_eq hjoin48]
  let deadA : SepProp :=
    ptsToUninit sp 12 ∗
    ptsTo (sp + 0x10#64) .full [lk15, lk16, lk17, lk18, lk19, lk20, lk21, lk22] ∗
    ptsTo (sp + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 pqBs.length) ++ leBytes64 pqBuf) ∗
    ptsTo (sp + 0x28#64) .full ((rs176.drop 0).take 16) ∗
    ptsTo (sp + 0x38#64) .full ((rs176.drop 16).take 16) ∗
    ptsTo (sp + 0x48#64) .full ((rs176.drop 32).take 16) ∗
    ptsTo (sp + 0x58#64) .full ((rs176.drop 48).take 16) ∗
    ptsTo (sp + 0x68#64) .full ((rs176.drop 64).take 16) ∗
    ptsTo (sp + 0x78#64) .full ((rs176.drop 80).take 16) ∗
    ptsTo (sp + 0x88#64) .full ((rs176.drop 96).take 16) ∗
    ptsTo (sp + 0x98#64) .full ((rs176.drop 112).take 16) ∗
    ptsTo (sp + 0xa8#64) .full ((rs176.drop 128).take 16) ∗
    ptsTo (sp + 0xb8#64) .full ((rs176.drop 144).take 16) ∗
    ptsTo (sp + 0xc8#64) .full ((rs176.drop 160).take 16) ∗
    VecProtoChainHeap m.Block rcCap rcBuf chs ∗
    ptsTo (sp + 0xd8#64) .full [lk23, lk24, lk25, lk26, lk27, lk28, lk29, lk30] ∗
    ptsTo (sp + 0xe0#64) .full [lk31] ∗
    ptsToUninit (sp + 0xe1#64) 7 ∗
    ptsToUninit (sp + 0xee#64) 74 ∗
    ptsToUninit (sp + 0x142#64) 14 ∗
    ptsTo (sp + 0x180#64) .full (pad22.drop 14) ∗
    ptsToUninit (sp + 0x188#64) 8 ∗
    TrFromSavedStack sp rb0 ∗
    ptsToUninit rb0.x8 264 ∗
    (if pqCap = 0 then emp
     else ptsTo pqBuf .full pqBs ∗
       ptsToUninit (pqBuf + BitVec.ofNat 64 pqBs.length) (pqCap - pqBs.length) ∗
       m.Block pqBuf pqCap) ∗
    SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
    m.Heap physAvail slotsAvail
  refine Reaches.mono_pre (by dsimp only [deadA]; sep_frame)
    (tr_step_3f0_to_468 sp reqStack lk0 lk1 lk2 lk3 lk4 lk5 lk6 lk7 lk8 lk9 lk10 lk11 lk12 lk13 lk14
      rk0 rk1 rk2 rk3 rk4 rk5 rk6 rk7 rk8 rk9 rk10 rk11 rk12 rk13 rk14 rk15
      rk16 rk17 rk18 rk19 rk20 rk21 rk22 rk23 rk24 rk25 rk26 rk27 rk28 rk29 rk30 rk31
      (pad22.take 14) deadA rb0 rb hpl hcode hdrop
      (by dsimp only [sp]; bv_omega) (by dsimp only [sp]; bv_omega) (by omega)
      (by simp [hpad22]) e_sp e_29 e_19 rfl e_21 e_23 e_24 e_25 e_26 e_27 e_28 hsimd
      fun r468 a_sp a_29 a_19 a_20 a_21 a_22 a_23 a_26 hsimdA => ?_)
  dsimp only [deadA]
  have h150_split : ptsToUninit (sp + 0x150#64) 48 =
      (ptsToUninit (sp + 0x150#64) 8 ∗ ptsToUninit (sp + 0x158#64) 2 ∗
        ptsToUninit (sp + 0x15a#64) 38) := by
    rw [ptsToUninit_add (addr := sp + 0x150#64) (m := 8) (n := 40) (by decide),
        ptsToUninit_add (addr := sp + 0x150#64 + 8#64) (m := 2) (n := 38) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hsret_split : ptsToUninit rb0.x8 264 =
      (ptsToUninit rb0.x8 32 ∗ ptsToUninit (rb0.x8 + 0x20#64) 32 ∗
        ptsToUninit (rb0.x8 + 0x40#64) 32 ∗ ptsToUninit (rb0.x8 + 0x60#64) 32 ∗
        ptsToUninit (rb0.x8 + 0x80#64) 32 ∗ ptsToUninit (rb0.x8 + 0xa0#64) 16 ∗
        ptsToUninit (rb0.x8 + 0xb0#64) 16 ∗ ptsToUninit (rb0.x8 + 0xc0#64) 8 ∗
        ptsToUninit (rb0.x8 + 0xc8#64) 4 ∗ ptsToUninit (rb0.x8 + 0xcc#64) 2 ∗
        ptsToUninit (rb0.x8 + 0xce#64) 1 ∗ ptsToUninit (rb0.x8 + 0xcf#64) 8 ∗
        ptsToUninit (rb0.x8 + 0xd7#64) 8 ∗ ptsToUninit (rb0.x8 + 0xdf#64) 8 ∗
        ptsToUninit (rb0.x8 + 0xe7#64) 1 ∗ ptsToUninit (rb0.x8 + 0xe8#64) 4 ∗
        ptsToUninit (rb0.x8 + 0xec#64) 2 ∗ ptsToUninit (rb0.x8 + 0xee#64) 8 ∗
        ptsToUninit (rb0.x8 + 0xf6#64) 8 ∗ ptsToUninit (rb0.x8 + 0xfe#64) 8 ∗
        ptsToUninit (rb0.x8 + 0x106#64) 2) := by
    rw [ptsToUninit_add (addr := rb0.x8) (m := 32) (n := 232) (by decide),
        ptsToUninit_add (addr := rb0.x8 + 32#64) (m := 32) (n := 200) (by decide),
        ptsToUninit_add (addr := rb0.x8 + 32#64 + 32#64) (m := 32) (n := 168) (by decide),
        ptsToUninit_add (addr := rb0.x8 + 32#64 + 32#64 + 32#64) (m := 32) (n := 136) (by decide),
        ptsToUninit_add (addr := rb0.x8 + 32#64 + 32#64 + 32#64 + 32#64) (m := 32) (n := 104) (by decide),
        ptsToUninit_add (addr := rb0.x8 + 32#64 + 32#64 + 32#64 + 32#64 + 32#64) (m := 16) (n := 88) (by decide),
        ptsToUninit_add (addr := rb0.x8 + 32#64 + 32#64 + 32#64 + 32#64 + 32#64 + 16#64) (m := 16) (n := 72) (by decide),
        ptsToUninit_add (addr := rb0.x8 + 32#64 + 32#64 + 32#64 + 32#64 + 32#64 + 16#64 + 16#64) (m := 8) (n := 64) (by decide),
        ptsToUninit_add (addr := rb0.x8 + 32#64 + 32#64 + 32#64 + 32#64 + 32#64 + 16#64 + 16#64 + 8#64) (m := 4) (n := 60) (by decide),
        ptsToUninit_add (addr := rb0.x8 + 32#64 + 32#64 + 32#64 + 32#64 + 32#64 + 16#64 + 16#64 + 8#64 + 4#64) (m := 2) (n := 58) (by decide),
        ptsToUninit_add (addr := rb0.x8 + 32#64 + 32#64 + 32#64 + 32#64 + 32#64 + 16#64 + 16#64 + 8#64 + 4#64 + 2#64) (m := 1) (n := 57) (by decide),
        ptsToUninit_add (addr := rb0.x8 + 32#64 + 32#64 + 32#64 + 32#64 + 32#64 + 16#64 + 16#64 + 8#64 + 4#64 + 2#64 + 1#64) (m := 8) (n := 49) (by decide),
        ptsToUninit_add (addr := rb0.x8 + 32#64 + 32#64 + 32#64 + 32#64 + 32#64 + 16#64 + 16#64 + 8#64 + 4#64 + 2#64 + 1#64 + 8#64) (m := 8) (n := 41) (by decide),
        ptsToUninit_add (addr := rb0.x8 + 32#64 + 32#64 + 32#64 + 32#64 + 32#64 + 16#64 + 16#64 + 8#64 + 4#64 + 2#64 + 1#64 + 8#64 + 8#64) (m := 8) (n := 33) (by decide),
        ptsToUninit_add (addr := rb0.x8 + 32#64 + 32#64 + 32#64 + 32#64 + 32#64 + 16#64 + 16#64 + 8#64 + 4#64 + 2#64 + 1#64 + 8#64 + 8#64 + 8#64) (m := 1) (n := 32) (by decide),
        ptsToUninit_add (addr := rb0.x8 + 32#64 + 32#64 + 32#64 + 32#64 + 32#64 + 16#64 + 16#64 + 8#64 + 4#64 + 2#64 + 1#64 + 8#64 + 8#64 + 8#64 + 1#64) (m := 4) (n := 28) (by decide),
        ptsToUninit_add (addr := rb0.x8 + 32#64 + 32#64 + 32#64 + 32#64 + 32#64 + 16#64 + 16#64 + 8#64 + 4#64 + 2#64 + 1#64 + 8#64 + 8#64 + 8#64 + 1#64 + 4#64) (m := 2) (n := 26) (by decide),
        ptsToUninit_add (addr := rb0.x8 + 32#64 + 32#64 + 32#64 + 32#64 + 32#64 + 16#64 + 16#64 + 8#64 + 4#64 + 2#64 + 1#64 + 8#64 + 8#64 + 8#64 + 1#64 + 4#64 + 2#64) (m := 8) (n := 18) (by decide),
        ptsToUninit_add (addr := rb0.x8 + 32#64 + 32#64 + 32#64 + 32#64 + 32#64 + 16#64 + 16#64 + 8#64 + 4#64 + 2#64 + 1#64 + 8#64 + 8#64 + 8#64 + 1#64 + 4#64 + 2#64 + 8#64) (m := 8) (n := 10) (by decide),
        ptsToUninit_add (addr := rb0.x8 + 32#64 + 32#64 + 32#64 + 32#64 + 32#64 + 16#64 + 16#64 + 8#64 + 4#64 + 2#64 + 1#64 + 8#64 + 8#64 + 8#64 + 1#64 + 4#64 + 2#64 + 8#64 + 8#64) (m := 8) (n := 2) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [h150_split, hsret_split]
  let deadB : SepProp :=
    StackBelow sp (reqStack - 496) ∗
    ptsToUninit sp 12 ∗
    ptsTo (sp + 0x0c#64) .full [lk6, 0#8, 0#8, 0#8] ∗
    ptsTo (sp + 0x10#64) .full [lk15, lk16, lk17, lk18, lk19, lk20, lk21, lk22] ∗
    ptsTo (sp + 0x38#64) .full ((rs176.drop 16).take 16) ∗
    ptsTo (sp + 0x48#64) .full ((rs176.drop 32).take 16) ∗
    ptsTo (sp + 0x58#64) .full ((rs176.drop 48).take 16) ∗
    VecProtoChainHeap m.Block rcCap rcBuf chs ∗
    ptsTo (sp + 0xd8#64) .full [lk23, lk24, lk25, lk26, lk27, lk28, lk29, lk30] ∗
    ptsTo (sp + 0xe0#64) .full [lk31] ∗
    ptsToUninit (sp + 0xe1#64) 7 ∗
    ptsToUninit (sp + 0xee#64) 74 ∗
    ptsToUninit (sp + 0x142#64) 14 ∗
    ptsToUninit (sp + 0x15a#64) 38 ∗
    ptsTo (sp + 0x180#64) .full (pad22.drop 14) ∗
    ptsToUninit (sp + 0x188#64) 8 ∗
    TrFromSavedStack sp rb0 ∗
    ptsToUninit rb0.x8 32 ∗ ptsToUninit (rb0.x8 + 0x20#64) 32 ∗
    ptsToUninit (rb0.x8 + 0x60#64) 32 ∗ ptsToUninit (rb0.x8 + 0xb0#64) 16 ∗
    ptsToUninit (rb0.x8 + 0xcc#64) 2 ∗ ptsToUninit (rb0.x8 + 0xce#64) 1 ∗
    ptsToUninit (rb0.x8 + 0xcf#64) 8 ∗ ptsToUninit (rb0.x8 + 0xd7#64) 8 ∗
    ptsToUninit (rb0.x8 + 0xdf#64) 8 ∗ ptsToUninit (rb0.x8 + 0xe7#64) 1 ∗
    ptsToUninit (rb0.x8 + 0xee#64) 8 ∗ ptsToUninit (rb0.x8 + 0xf6#64) 8 ∗
    ptsToUninit (rb0.x8 + 0xfe#64) 8 ∗ ptsToUninit (rb0.x8 + 0x106#64) 2 ∗
    (if pqCap = 0 then emp
     else ptsTo pqBuf .full pqBs ∗
       ptsToUninit (pqBuf + BitVec.ofNat 64 pqBs.length) (pqCap - pqBs.length) ∗
       m.Block pqBuf pqCap) ∗
    SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
    m.Heap physAvail slotsAvail
  refine Reaches.mono_pre (by dsimp only [deadB]; sep_frame)
    (tr_step_468_to_4c4 sp rb0.x8 pqBuf pqBs.length pqCap
      ((rs176.drop 0).take 16) ((rs176.drop 64).take 16) ((rs176.drop 80).take 16)
      ((rs176.drop 96).take 16) ((rs176.drop 112).take 16) ((rs176.drop 128).take 16)
      ((rs176.drop 144).take 16) ((rs176.drop 160).take 16)
      lk0 lk1 lk2 lk3 lk4 lk5 lk6
      rk0 rk1 rk2 rk3 rk4 rk5 rk22 rk23 rk24 rk25 rk26 rk27 rk28 rk29 rk30 rk31
      deadB rb0 r468 hcode
      (by simp [hrs176]) (by simp [hrs176]) (by simp [hrs176]) (by simp [hrs176])
      (by simp [hrs176]) (by simp [hrs176]) (by simp [hrs176]) (by simp [hrs176])
      (by dsimp only [sp]; bv_omega) hsret_al
      a_sp a_29 a_19 (a_20.trans e_20) a_23 hsimdA
      fun r4c4 b_sp b_29 b_19 b_20 b_21 b_22 b_23 b_26 b_8 b_9 b_v0 b_v1 b_v2 hsimdB => ?_)
  dsimp only [deadB]
  let deadC : SepProp :=
    StackBelow sp (reqStack - 496) ∗
    ptsToUninit sp 12 ∗
    ptsTo (sp + 0x0c#64) .full [lk6, 0#8, 0#8, 0#8] ∗
    ptsTo (sp + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 pqBs.length) ++ leBytes64 pqBuf) ∗
    ptsTo (sp + 0x28#64) .full ((rs176.drop 0).take 16) ∗
    ptsTo (sp + 0x68#64) .full ((rs176.drop 64).take 16) ∗
    ptsTo (sp + 0x78#64) .full ((rs176.drop 80).take 16) ∗
    ptsTo (sp + 0x88#64) .full ((rs176.drop 96).take 16) ∗
    ptsTo (sp + 0x98#64) .full ((rs176.drop 112).take 16) ∗
    ptsTo (sp + 0xa8#64) .full ((rs176.drop 128).take 16) ∗
    ptsTo (sp + 0xb8#64) .full ((rs176.drop 144).take 16) ∗
    ptsTo (sp + 0xc8#64) .full ((rs176.drop 160).take 16) ∗
    VecProtoChainHeap m.Block rcCap rcBuf chs ∗
    ptsToUninit (sp + 0xe1#64) 7 ∗
    ptsTo (sp + 0xe8#64) .full [rk0, rk1, rk2, rk3] ∗
    ptsTo (sp + 0xec#64) .full [rk4, rk5] ∗
    ptsToUninit (sp + 0xee#64) 74 ∗
    ptsTo (sp + 0x138#64) .full [rk22, rk23, rk24, rk25, rk26, rk27, rk28, rk29] ∗
    ptsTo (sp + 0x140#64) .full [rk30, rk31] ∗
    ptsToUninit (sp + 0x142#64) 14 ∗
    ptsToUninit (sp + 0x15a#64) 38 ∗
    ptsTo (sp + 0x180#64) .full (pad22.drop 14) ∗
    ptsToUninit (sp + 0x188#64) 8 ∗
    TrFromSavedStack sp rb0 ∗
    ptsTo (rb0.x8 + 0x40#64) .full (((rs176.drop 64).take 16) ++ ((rs176.drop 80).take 16)) ∗
    ptsTo (rb0.x8 + 0x80#64) .full (((rs176.drop 128).take 16) ++ ((rs176.drop 144).take 16)) ∗
    ptsTo (rb0.x8 + 0xa0#64) .full ((rs176.drop 160).take 16) ∗
    ptsTo (rb0.x8 + 0xc0#64) .full (leBytes64 (BitVec.ofNat 64 pqBs.length)) ∗
    ptsTo (rb0.x8 + 0xc8#64) .full [lk0, lk1, lk2, lk3] ∗
    ptsTo (rb0.x8 + 0xe8#64) .full [rk0, rk1, rk2, rk3] ∗
    ptsTo (rb0.x8 + 0xec#64) .full [rk4, rk5] ∗
    (if pqCap = 0 then emp
     else ptsTo pqBuf .full pqBs ∗
       ptsToUninit (pqBuf + BitVec.ofNat 64 pqBs.length) (pqCap - pqBs.length) ∗
       m.Block pqBuf pqCap) ∗
    SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
    m.Heap physAvail slotsAvail
  refine Reaches.mono_pre (by dsimp only [deadC]; sep_frame)
    (tr_step_4c4_to_520 sp rb0.x8 pqBuf pqCap
      ((rs176.drop 0).take 16) ((rs176.drop 16).take 16) ((rs176.drop 32).take 16)
      ((rs176.drop 48).take 16) ((rs176.drop 96).take 16) ((rs176.drop 112).take 16)
      lk0 lk1 lk2 lk3 lk4 lk5 lk6 lk7 lk8 lk9 lk10 lk11 lk12 lk13 lk14
      lk15 lk16 lk17 lk18 lk19 lk20 lk21 lk22 lk23 lk24 lk25 lk26 lk27 lk28 lk29 lk30 lk31
      rk6 rk7 rk8 rk9 rk10 rk11 rk12 rk13 rk14 rk15 rk16 rk17 rk18 rk19 rk20 rk21
      rk22 rk23 rk24 rk25 rk26 rk27 rk28 rk29 rk30 rk31
      deadC rb0 r4c4 hcode
      (by simp [hrs176]) (by simp [hrs176]) (by simp [hrs176])
      (by simp [hrs176]) (by simp [hrs176]) (by simp [hrs176])
      (by dsimp only [sp]; bv_omega) hsret_al
      b_sp b_29 b_19 b_20 (b_21.trans a_21) (b_22.trans a_22) b_23 (b_26.trans a_26)
      b_8 b_9 b_v0 b_v1 b_v2 hsimdB
      fun r0e4 c_sp hsimdC => ?_)
  dsimp only [deadC]
  have hcopy_join := join_copy176_ptsTo (p := rb0.x8) (bs := rs176) (by omega) hrs176
  sep_rw [Entails.of_eq hcopy_join]
  have hjoin_loc :
      (ptsTo (rb0.x8 + 0xc8#64) .full [lk0, lk1, lk2, lk3] ∗
        ptsTo (rb0.x8 + 0xcc#64) .full [lk4, lk5] ∗
        ptsTo (rb0.x8 + 0xce#64) .full [lk6] ∗
        ptsTo (rb0.x8 + 0xcf#64) .full [lk7, lk8, lk9, lk10, lk11, lk12, lk13, lk14] ∗
        ptsTo (rb0.x8 + 0xd7#64) .full [lk15, lk16, lk17, lk18, lk19, lk20, lk21, lk22] ∗
        ptsTo (rb0.x8 + 0xdf#64) .full [lk23, lk24, lk25, lk26, lk27, lk28, lk29, lk30] ∗
        ptsTo (rb0.x8 + 0xe7#64) .full [lk31]) =
      ptsTo (rb0.x8 + 0xc8#64) .full localPk.bytes.toList := by
    rw [hlk_eq]; simp only [← sepConj_assoc]
    rw [join_pts (rb0.x8 + 0xc8#64) (rb0.x8 + 0xcc#64) _ _ (by simp [BitVec.add_assoc]) (by simp),
        join_pts (rb0.x8 + 0xc8#64) (rb0.x8 + 0xce#64) _ _ (by simp [BitVec.add_assoc]) (by simp),
        join_pts (rb0.x8 + 0xc8#64) (rb0.x8 + 0xcf#64) _ _ (by simp [BitVec.add_assoc]) (by simp),
        join_pts (rb0.x8 + 0xc8#64) (rb0.x8 + 0xd7#64) _ _ (by simp [BitVec.add_assoc]) (by simp),
        join_pts (rb0.x8 + 0xc8#64) (rb0.x8 + 0xdf#64) _ _ (by simp [BitVec.add_assoc]) (by simp),
        join_pts (rb0.x8 + 0xc8#64) (rb0.x8 + 0xe7#64) _ _ (by simp [BitVec.add_assoc]) (by simp)]
    rfl
  have hjoin_rem :
      (ptsTo (rb0.x8 + 0xe8#64) .full [rk0, rk1, rk2, rk3] ∗
        ptsTo (rb0.x8 + 0xec#64) .full [rk4, rk5] ∗
        ptsTo (rb0.x8 + 0xee#64) .full [rk6, rk7, rk8, rk9, rk10, rk11, rk12, rk13] ∗
        ptsTo (rb0.x8 + 0xf6#64) .full [rk14, rk15, rk16, rk17, rk18, rk19, rk20, rk21] ∗
        ptsTo (rb0.x8 + 0xfe#64) .full [rk22, rk23, rk24, rk25, rk26, rk27, rk28, rk29] ∗
        ptsTo (rb0.x8 + 0x106#64) .full [rk30, rk31]) =
      ptsTo (rb0.x8 + 0xe8#64) .full remoteIk.publicKey.bytes.toList := by
    rw [hrk_eq]; simp only [← sepConj_assoc]
    rw [join_pts (rb0.x8 + 0xe8#64) (rb0.x8 + 0xec#64) _ _ (by simp [BitVec.add_assoc]) (by simp),
        join_pts (rb0.x8 + 0xe8#64) (rb0.x8 + 0xee#64) _ _ (by simp [BitVec.add_assoc]) (by simp),
        join_pts (rb0.x8 + 0xe8#64) (rb0.x8 + 0xf6#64) _ _ (by simp [BitVec.add_assoc]) (by simp),
        join_pts (rb0.x8 + 0xe8#64) (rb0.x8 + 0xfe#64) _ _ (by simp [BitVec.add_assoc]) (by simp),
        join_pts (rb0.x8 + 0xe8#64) (rb0.x8 + 0x106#64) _ _ (by simp [BitVec.add_assoc]) (by simp)]
    rfl
  sep_rw [Entails.of_eq hjoin_loc]
  sep_rw [Entails.of_eq hjoin_rem]
  have hpack_tr :
      (ptsTo rb0.x8 .full rs176 ∗
        VecProtoChainHeap m.Block rcCap rcBuf chs ∗
        ptsTo (rb0.x8 + 0xb0#64) .full (leBytes64 (BitVec.ofNat 64 pqCap) ++ leBytes64 pqBuf) ∗
        ptsTo (rb0.x8 + 0xc0#64) .full (leBytes64 (BitVec.ofNat 64 pqBs.length)) ∗
        (if pqCap = 0 then emp
         else ptsTo pqBuf .full pqBs ∗
           ptsToUninit (pqBuf + BitVec.ofNat 64 pqBs.length) (pqCap - pqBs.length) ∗
           m.Block pqBuf pqCap) ∗
        ptsTo (rb0.x8 + 0xc8#64) .full localPk.bytes.toList ∗
        ptsTo (rb0.x8 + 0xe8#64) .full remoteIk.publicKey.bytes.toList) ⊢
      TripleRatchetResultOwn m.Block rb0.x8 .full (.ok ⟨rs, pqBs, ⟨localPk⟩, remoteIk⟩) :=
    pack_tr_ok chs rcCap rcBuf optSc scBytes104 rkBytes pad4 pqBs prev selfSession
      pqCap pqBuf localPk remoteIk hsret264 hrcs hsc104 hpack_sc hrk32 hpad4
      hpqLe hpq63 hpqNe hpqBnd
  sep_rw [hpack_tr]
  have hreclaim_rs176 :
      (ptsTo (sp + 0x28#64) .full ((rs176.drop 0).take 16) ∗
        ptsTo (sp + 0x38#64) .full ((rs176.drop 16).take 16) ∗
        ptsTo (sp + 0x48#64) .full ((rs176.drop 32).take 16) ∗
        ptsTo (sp + 0x58#64) .full ((rs176.drop 48).take 16) ∗
        ptsTo (sp + 0x68#64) .full ((rs176.drop 64).take 16) ∗
        ptsTo (sp + 0x78#64) .full ((rs176.drop 80).take 16) ∗
        ptsTo (sp + 0x88#64) .full ((rs176.drop 96).take 16) ∗
        ptsTo (sp + 0x98#64) .full ((rs176.drop 112).take 16) ∗
        ptsTo (sp + 0xa8#64) .full ((rs176.drop 128).take 16) ∗
        ptsTo (sp + 0xb8#64) .full ((rs176.drop 144).take 16) ∗
        ptsTo (sp + 0xc8#64) .full ((rs176.drop 160).take 16)) =
      ptsTo (sp + 0x28#64) .full rs176 := by
    have hs := (split_copy176_ptsTo (p := sp + 0x28#64) (bs := rs176)
      (by dsimp only [sp]; bv_omega) hrs176).symm
    simpa only [show (sp + 0x28#64) + 0x10#64 = sp + 0x38#64 by bv_omega,
      show (sp + 0x28#64) + 0x20#64 = sp + 0x48#64 by bv_omega,
      show (sp + 0x28#64) + 0x30#64 = sp + 0x58#64 by bv_omega,
      show (sp + 0x28#64) + 0x40#64 = sp + 0x68#64 by bv_omega,
      show (sp + 0x28#64) + 0x50#64 = sp + 0x78#64 by bv_omega,
      show (sp + 0x28#64) + 0x60#64 = sp + 0x88#64 by bv_omega,
      show (sp + 0x28#64) + 0x70#64 = sp + 0x98#64 by bv_omega,
      show (sp + 0x28#64) + 0x80#64 = sp + 0xa8#64 by bv_omega,
      show (sp + 0x28#64) + 0x90#64 = sp + 0xb8#64 by bv_omega,
      show (sp + 0x28#64) + 0xa0#64 = sp + 0xc8#64 by bv_omega] using hs
  sep_rw [Entails.of_eq hreclaim_rs176]
  refine reaches_forget_ptsTo (sp + 0x180#64) 8
    (by sep_frame; exact Entails.rfl) (by simp [hpad22]) ?_
  merge_uninit_at (sp + 0x180#64) (sp + 0x188#64) 8 8
  merge_uninit_at (sp + 0x15a#64) (sp + 0x180#64) 38 16
  forget_ptsTo_merge (sp + 0x158#64) (sp + 0x15a#64) 2 54
  forget_ptsTo_merge (sp + 0x150#64) (sp + 0x158#64) 8 56
  merge_uninit_at (sp + 0x142#64) (sp + 0x150#64) 14 64
  forget_ptsTo_merge (sp + 0x140#64) (sp + 0x142#64) 2 78
  forget_ptsTo_merge (sp + 0x138#64) (sp + 0x140#64) 8 80
  merge_uninit_at (sp + 0xee#64) (sp + 0x138#64) 74 88
  forget_ptsTo_merge (sp + 0xec#64) (sp + 0xee#64) 2 162
  forget_ptsTo_merge (sp + 0xe8#64) (sp + 0xec#64) 4 164
  merge_uninit_at (sp + 0xe1#64) (sp + 0xe8#64) 7 168
  forget_ptsTo_merge (sp + 0xe0#64) (sp + 0xe1#64) 1 175
  forget_ptsTo_merge (sp + 0xd8#64) (sp + 0xe0#64) 8 176
  refine reaches_forget_ptsTo (sp + 0x28#64) 176
    (by sep_frame; exact Entails.rfl) hrs176 ?_
  merge_uninit_at (sp + 0x28#64) (sp + 0xd8#64) 176 184
  forget_ptsTo_merge (sp + 0x18#64) (sp + 0x28#64) 16 360
  forget_ptsTo_merge (sp + 0x10#64) (sp + 0x18#64) 8 376
  forget_ptsTo_merge (sp + 0x0c#64) (sp + 0x10#64) 4 384
  refine reaches_merge_uninit sp 12 388 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by sep_frame)
    (tr_epilogue_0e4 m sdAfter (.ok ⟨rs, pqBs, ⟨localPk⟩, remoteIk⟩)
      reqStack physAvail slotsAvail physNeed slotsNeed rb0 r0e4
      hcode hsp_al hsp_bound (by omega) c_sp hsimdC)

end LibsignalBinary.Proofs.Protocol.TripleRatchet11b
