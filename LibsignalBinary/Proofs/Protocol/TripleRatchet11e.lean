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
public import LibsignalBinary.Proofs.Protocol.TripleRatchet10a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet11a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet11e1 -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionBuild1
import LibsignalBinary.Proofs.Protocol.TripleRatchet5
import LibsignalBinary.Proofs.Protocol.TripleRatchet10
import LibsignalBinary.Proofs.Protocol.TripleRatchet11d

/-!
# `TripleRatchet::from_session_state` `+0x268` Sender-Chain Seam (`Protocol.TripleRatchet11e`, `P117`)

Proves `tr_sender_some_268` (`+0x268 .. +0x35c` / `+0x524 .. +0x554 -> +0x108` / `+0x0cc`) for
`P117` (`TripleRatchet::from_session_state`, `0x268954`, `hpl.sym_38`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.TripleRatchet11e

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp
  SepPersistent Entails Reaches regsOwn ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsToUninit_add sepExists_intro emp_sepConj)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.LibsignalSession (PublicKey SenderChain
  TripleRatchet SignalProtocolError)
open VerifiedLibraries.Common (clampScalarBytes)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym ProtocolPlacementCore
  ProtocolCoreCtx ProtocolAllocDropCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own
  VecProtoMessageKeyOwn OptProtoChainKeyOwn ProtoChainData ProtoChainOwn
  VecProtoChainOwn OptProtoChainOwn
  ProtoSessionData SessionStructureOwn OptSenderChainAt TripleRatchetResultOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (decodeIdentityKey)
open LibsignalBinary.Proofs.Protocol.CoreCurve (curveKeyPairDecode)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp reaches_mat_uninit
  reaches_forget_ptsTo reaches_merge_uninit SimdCsEq simdCsEq_v8_15)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (list_len32_expand
  zext64_trunc8 trunc32_zext64 trunc16_zext64 le16_w16 le32_w32 le64_w64 vec_slice_borrow)
open LibsignalBinary.Proofs.Protocol.TripleRatchet1 (trFromSessionStateAtom)
open LibsignalBinary.Proofs.Protocol.TripleRatchet4 (protoChainKeyDecode protoSenderChainDecode
  protoRemoteIkDecode sessionStateRemoteIkExactSpec)
open LibsignalBinary.Proofs.Protocol.TripleRatchet5 (le32_trunc32_w64 trunc8_lsr32_w64
  le16_lsr40_w64)
open LibsignalBinary.Proofs.Protocol.TripleRatchet7 (sessionStateRemoteIkSym)
open LibsignalBinary.Proofs.Protocol.TripleRatchet10a (protoReceiverChainDecode?
  ProtoReceiverChainsWf protoOptSenderChainDecode trMaxForwardJumps trExtract trSessionAfter
  trFromStackNeed TrFromSavedStack)
open LibsignalBinary.Proofs.Protocol.TripleRatchet10 (tr_err_pre_pq_0cc)
open LibsignalBinary.Proofs.Protocol.TripleRatchet11a (le128_w128_exact VecProtoChainHeap)
open LibsignalBinary.Proofs.Protocol.TripleRatchet11d (assembledSc104 pack_sc_some)
open LibsignalBinary.Proofs.Protocol.TripleRatchet11e1 (TrEntrySessRest tr_entry_sess_close
  pack_vec_chain_sp repack_vec_u8_hdr tr_join_common_108)
open LibsignalBinary.Generated.Protocol (cst16_off120Atom cst16_off3a0AtomId)

local macro "merge_uninit_at" p:term:max p2:term:max m:term:max n:term:max : tactic =>
  `(tactic|
    refine reaches_merge_uninit $p $m $n (by decide)
      (by rw [show $p + BitVec.ofNat 64 $m = $p2 by bv_omega]; sep_frame; exact Entails.rfl) ?_)

local macro "bv8_eq" : tactic => `(tactic| (
  (try dsimp only [word64OfBytesLE, word32OfBytesLE, word16OfBytesLE,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some])
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
    h | h | h | h | h | h | h | h <;> (subst h; clear hi; repeat (first
      | rw [BitVec.getLsbD_append]
      | simp [-BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
          BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
          BitVec.zeroExtend_eq_setWidth, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]))))

private theorem w16_take2 (b0 b1 : BitVec 8) (rest : List (BitVec 8)) :
    word16OfBytesLE (b0 :: b1 :: rest) 0 = word16OfBytesLE [b0, b1] 0 := by
  dsimp only [word16OfBytesLE, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ]

private theorem w32_take4 (b0 b1 b2 b3 : BitVec 8) (rest : List (BitVec 8)) :
    word32OfBytesLE (b0 :: b1 :: b2 :: b3 :: rest) 0 = word32OfBytesLE [b0, b1, b2, b3] 0 := by
  dsimp only [word32OfBytesLE, word16OfBytesLE, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ]

private theorem w64_take8 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (rest : List (BitVec 8)) :
    word64OfBytesLE (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) 0 =
      word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0 := by
  dsimp only [word64OfBytesLE, word32OfBytesLE, word16OfBytesLE, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ]

private theorem w64_off8 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (rest : List (BitVec 8)) :
    word64OfBytesLE (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) 8 = word64OfBytesLE rest 0 := by
  dsimp only [word64OfBytesLE, word32OfBytesLE, word16OfBytesLE, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ]

private theorem trunc32_orr_lsl32 (w : BitVec 32) (b : BitVec 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 w ||| (BitVec.zeroExtend 64 b <<< 32)) = w := by ext i hi; simp

private theorem clamp_sk0_eq (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b &&& 18446744043644780536#64))) =
      (b &&& 0xf8#8) := by revert b; decide

private theorem clamp_sk31_eq (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 64#64) &&& ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1) |||
        BitVec.zeroExtend 64 b &&& BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1)))) =
      ((b &&& 0x7f#8) ||| 0x40#8) := by revert b; decide

private theorem trunc8_lsr16_trunc32_lsr40_w64 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    BitVec.truncate 8 (BitVec.truncate 32 (word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0 >>> 40) >>> 16) =
      b7 := by bv8_eq

private theorem le16_trunc32_lsr40_w64 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    leBytes16 ((BitVec.truncate 32 (word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0 >>> 40)).truncate 16) =
      [b5, b6] := by
  rw [show ∀ x : BitVec 64, (x.truncate 32).truncate 16 = x.truncate 16 from fun _ => by bv_omega]
  exact le16_lsr40_w64 b0 b1 b2 b3 b4 b5 b6 b7 []

private theorem le64_orr_w32_b8 (a b c d e : BitVec 8) :
    leBytes64 (BitVec.zeroExtend 64 (word32OfBytesLE [a, b, c, d] 0) ||| (BitVec.zeroExtend 64 e <<< 32)) =
      [a, b, c, d, e, 0#8, 0#8, 0#8] := by
  dsimp only [leBytes64, word32OfBytesLE, word16OfBytesLE, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  refine congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
    (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
      (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq) rfl)))))))

local macro "norm_ws" p:term:max : tactic => `(tactic|
  conv in (ptsTo $p .full _) =>
    arg 3; dsimp only [Carbon.Pure.readSlice, List.drop, List.take]
    try simp only [w64_off8, w64_take8, w32_take4, w16_take2, trunc32_orr_lsl32, le64_orr_w32_b8,
      zext64_trunc8, trunc32_zext64, trunc16_zext64, le16_w16, le32_w32, le64_w64]
    dsimp only [Carbon.Pure.writeSlice, List.length_cons, List.length_nil, List.drop, List.take, List.cons_append, List.nil_append])

private theorem list_len24_expand {bs : List (BitVec 8)} (h : bs.length = 24) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23,
      bs = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23] := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ |
    ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15, _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | ⟨b22, _ | ⟨b23, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, rfl⟩

private theorem tr_orr_sr0_4 (sr0 sr1 sr2 sr3 : BitVec 8) :
    leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) ||| (BitVec.zeroExtend 64 (word32OfBytesLE [sr0, sr1, sr2, sr3] 0) <<< 32)) =
      leBytes32 1#32 ++ [sr0, sr1, sr2, sr3] := by
  dsimp only [leBytes64, leBytes32, word32OfBytesLE, word16OfBytesLE,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.cons_append, List.nil_append]
  refine congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
    (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
      (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq) rfl)))))))

private theorem tr_extr_sr20_28 (sr15 sr16 sr17 sr18 sr19 sr20 sr21 sr22 sr23 sr24 sr25 sr26 sr27 : BitVec 8) :
    leBytes64 (BitVec.extractLsb' 40 64
      (((BitVec.zeroExtend 64 (word32OfBytesLE [sr23, sr24, sr25, sr26] 0) ||| (BitVec.zeroExtend 64 sr27 <<< 32))) ++
        word64OfBytesLE [sr15, sr16, sr17, sr18, sr19, sr20, sr21, sr22] 0)) =
      [sr20, sr21, sr22, sr23, sr24, sr25, sr26, sr27] := by
  dsimp only [leBytes64, word64OfBytesLE, word32OfBytesLE, word16OfBytesLE, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  refine congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
    (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
      (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq) rfl)))))))

private theorem collapse_268_err_stack (sp : BitVec 64) (rkBytes : List (BitVec 8)) (hrk32 : rkBytes.length = 32) :
    (ptsToUninit sp 40 ∗ ptsToUninit (sp + 0x28#64) 33 ∗ ptsToUninit (sp + 0x49#64) 191 ∗
      ptsTo (sp + 0x108#64) .full (rkBytes.drop 23 |>.take 8) ∗ ptsTo (sp + 0x110#64) .full (rkBytes.drop 31 |>.take 1) ∗
      ptsToUninit (sp + 0x111#64) 7 ∗ ptsTo (sp + 0x118#64) .full (rkBytes.take 7) ∗
      ptsToUninit (sp + 0x11f#64) 25 ∗ ptsToUninit (sp + 0x138#64) 24) ⊢ |==> ptsToUninit sp 336 := by
  sep_rw [Carbon.ptsTo_uninit_of_full (sp + 0x108#64) (rkBytes.drop 23 |>.take 8)]
  sep_rw [Carbon.ptsTo_uninit_of_full (sp + 0x110#64) (rkBytes.drop 31 |>.take 1)]
  sep_rw [Carbon.ptsTo_uninit_of_full (sp + 0x118#64) (rkBytes.take 7)]
  rw [show (rkBytes.drop 23 |>.take 8).length = 8 by simp [hrk32],
      show (rkBytes.drop 31 |>.take 1).length = 1 by simp [hrk32], show (rkBytes.take 7).length = 7 by simp [hrk32]]
  conv => rhs; arg 1; rw [
    ptsToUninit_add (addr := sp) (m := 40) (n := 296) (by decide),
    ptsToUninit_add (addr := sp + 40#64) (m := 33) (n := 263) (by decide),
    ptsToUninit_add (addr := sp + 40#64 + 33#64) (m := 191) (n := 72) (by decide),
    ptsToUninit_add (addr := sp + 40#64 + 33#64 + 191#64) (m := 8) (n := 64) (by decide),
    ptsToUninit_add (addr := sp + 40#64 + 33#64 + 191#64 + 8#64) (m := 1) (n := 63) (by decide),
    ptsToUninit_add (addr := sp + 40#64 + 33#64 + 191#64 + 8#64 + 1#64) (m := 7) (n := 56) (by decide),
    ptsToUninit_add (addr := sp + 40#64 + 33#64 + 191#64 + 8#64 + 1#64 + 7#64) (m := 7) (n := 49) (by decide),
    ptsToUninit_add (addr := sp + 40#64 + 33#64 + 191#64 + 8#64 + 1#64 + 7#64 + 7#64) (m := 25) (n := 24) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans ?_ (Carbon.bupd_intro _); sep_frame

set_option maxHeartbeats 320000 in
private theorem tr_step_268_ok_to_2e0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (sp statePtr sretPtr bufSk bufCk : BitVec 64) (capCk : Nat)
    (sr0 sr1 sr2 sr3 sr4 sr5 sr6 sr7 sr8 sr9 sr10 sr11 sr12 sr13 sr14 sr15
     sr16 sr17 sr18 sr19 sr20 sr21 sr22 sr23 sr24 sr25 sr26 sr27 sr28 sr29 sr30 sr31 : BitVec 8)
    (sk0 sk1 sk2 sk3 sk4 sk5 sk6 sk7 sk8 sk9 sk10 sk11 sk12 sk13 sk14 sk15
     sk16 sk17 sk18 sk19 sk20 sk21 sk22 sk23 sk24 sk25 sk26 sk27 sk28 sk29 sk30 sk31 : BitVec 8)
    (ck0 ck1 ck2 ck3 ck4 ck5 ck6 ck7 ck8 ck9 ck10 ck11 ck12 ck13 ck14 ck15
     ck16 ck17 ck18 ck19 ck20 ck21 ck22 ck23 ck24 ck25 ck26 ck27 ck28 ck29 ck30 ck31 : BitVec 8)
    (dead : SepProp) (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded trFromSessionStateAtom pl)
    (hck63 : capCk < 2 ^ 63) (hsp_al : sp.toNat % 16 = 0) (hsp_top : sp.toNat + 496 ≤ 2 ^ 64)
    (e_sp : rb.sp = sp) (e_29 : rb.x29 = sp + 0x190#64) (e_19 : rb.x19 = sretPtr)
    (e_20 : rb.x20 = sp + 0x28#64) (e_23 : rb.x23 = sp + 0x138#64) (e_25 : rb.x25 = statePtr)
    (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ (r2e0 : MachineRegs)
      (u0 u1 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u23 : BitVec 8),
      r2e0 = { r2e0 with
        sp := sp, x29 := sp + 0x190#64, x0 := statePtr
        x1 := word64OfBytesLE [sr15, sr16, sr17, sr18, sr19, sr20, sr21, sr22] 0
        x2 := BitVec.zeroExtend 64 (word32OfBytesLE [sr23, sr24, sr25, sr26] 0) ||| (BitVec.zeroExtend 64 sr27 <<< 32)
        x3 := BitVec.zeroExtend 64 sr6, x4 := BitVec.zeroExtend 64 (word16OfBytesLE [sr4, sr5] 0)
        x9 := BitVec.zeroExtend 64 sr27, x10 := bufCk
        x11 := word64OfBytesLE [ck23, ck24, ck25, ck26, ck27, ck28, ck29, ck30] 0
        x12 := BitVec.zeroExtend 64 (word16OfBytesLE [ck4, ck5] 0)
        x13 := word64OfBytesLE [ck7, ck8, ck9, ck10, ck11, ck12, ck13, ck14] 0
        x14 := BitVec.zeroExtend 64 sk31
        x16 := word64OfBytesLE [sr7, sr8, sr9, sr10, sr11, sr12, sr13, sr14] 0, x17 := bufSk
        x18 := BitVec.zeroExtend 64 (word32OfBytesLE [sr0, sr1, sr2, sr3] 0)
        x19 := sretPtr, x20 := sp + 0x28#64, x21 := rb.x21, x22 := rb.x22
        x23 := sp + 0x138#64, x24 := rb.x24, x25 := statePtr } →
      SimdCsEq rb0 r2e0 →
      Reaches onExit (pl.atomAddr trFromSessionStateAtom.id + 0x2e0#64)
        (ctx ∗ regsOwn r2e0 ∗
          ptsTo (sp + 0x28#64) .full
            [0#8, sr0, ck6, sr2, sr3, sr4, sr5, sr6, sr7, sr8, sr9, sr10, sr11, sr12, sr13, sr14, sr15, sr16,
             sr17, sr18, sr19, sr20, sr21, sr22, sr23, sr24, sr25, sr26, sr27, sr28, sr29, sr30, sr31] ∗
          ptsTo (sp + 0x138#64) .full
            [u0, u1, sr6, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, sr4, sr5, sr6, u23] ∗
          ptsTo (statePtr + 0xb0#64) .full (leBytes64 bufSk) ∗ ptsTo (statePtr + 0xb8#64) .full (leBytes64 32#64) ∗
          ptsTo (statePtr + 0xd8#64) .full (leBytes64 (BitVec.ofNat 64 capCk)) ∗
          ptsTo (statePtr + 0xe0#64) .full (leBytes64 bufCk) ∗ ptsTo (statePtr + 0xe8#64) .full (leBytes64 32#64) ∗
          ptsTo bufSk .full
            [sk0, sk1, sk2, sk3, sk4, sk5, sk6, sk7, sk8, sk9, sk10, sk11, sk12, sk13, sk14, sk15,
             sk16, sk17, sk18, sk19, sk20, sk21, sk22, sk23, sk24, sk25, sk26, sk27, sk28, sk29, sk30, sk31] ∗
          ptsTo bufCk .full
            [ck0, ck1, ck2, ck3, ck4, ck5, ck6, ck7, ck8, ck9, ck10, ck11, ck12, ck13, ck14, ck15,
             ck16, ck17, ck18, ck19, ck20, ck21, ck22, ck23, ck24, ck25, ck26, ck27, ck28, ck29, ck30, ck31] ∗ dead) post) :
    Reaches onExit (pl.atomAddr trFromSessionStateAtom.id + 0x268#64)
      (ctx ∗ regsOwn rb ∗
        ptsTo (sp + 0x28#64) .full
          [0#8, sr0, sr1, sr2, sr3, sr4, sr5, sr6, sr7, sr8, sr9, sr10, sr11, sr12, sr13, sr14, sr15, sr16,
           sr17, sr18, sr19, sr20, sr21, sr22, sr23, sr24, sr25, sr26, sr27, sr28, sr29, sr30, sr31] ∗
        ptsToUninit (sp + 0x138#64) 24 ∗
        ptsTo (statePtr + 0xb0#64) .full (leBytes64 bufSk) ∗ ptsTo (statePtr + 0xb8#64) .full (leBytes64 32#64) ∗
        ptsTo (statePtr + 0xd8#64) .full (leBytes64 (BitVec.ofNat 64 capCk)) ∗
        ptsTo (statePtr + 0xe0#64) .full (leBytes64 bufCk) ∗ ptsTo (statePtr + 0xe8#64) .full (leBytes64 32#64) ∗
        ptsTo bufSk .full
          [sk0, sk1, sk2, sk3, sk4, sk5, sk6, sk7, sk8, sk9, sk10, sk11, sk12, sk13, sk14, sk15,
           sk16, sk17, sk18, sk19, sk20, sk21, sk22, sk23, sk24, sk25, sk26, sk27, sk28, sk29, sk30, sk31] ∗
        ptsTo bufCk .full
          [ck0, ck1, ck2, ck3, ck4, ck5, ck6, ck7, ck8, ck9, ck10, ck11, ck12, ck13, ck14, ck15,
           ck16, ck17, ck18, ck19, ck20, ck21, ck22, ck23, ck24, ck25, ck26, ck27, ck28, ck29, ck30, ck31] ∗ dead) post := by
  have _ := hsp_top
  refine reaches_mat_uninit (sp + 0x138#64) 24 (by sep_frame; exact Entails.rfl) fun u138 hu138 => ?_
  rcases list_len24_expand hu138 with
    ⟨u0, u1, _, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, _, _, _, u23, rfl⟩
  have hr : rb = { rb with sp := sp, x29 := sp + 0x190#64, x19 := sretPtr,
                           x20 := sp + 0x28#64, x23 := sp + 0x138#64, x25 := statePtr } := by
    cases rb; dsimp only at e_sp e_29 e_19 e_20 e_23 e_25 ⊢; rw [e_sp, e_29, e_19, e_20, e_23, e_25]
  rw [hr]; sym_steps to 0x280; norm_ws (sp + 0x138#64); sym_steps to 0x284; norm_ws (sp + 0x138#64)
  sym_branch _hne_sk; sym_steps to 0x294; sym_branch heq_ck
  · exfalso; have hz : BitVec.ofNat 64 capCk + 1#64 = 0#64 := beq_iff_eq.mp heq_ck; bv_omega
  · sym_steps to 0x2a0; sym_branch _hne_ck
    sym_steps to 0x2d4; norm_ws (sp + 0x28#64); sym_steps to 0x2e0; norm_ws (sp + 0x138#64)
    conv in (regsOwn _) =>
      dsimp only [Carbon.Pure.readSlice, List.drop, List.take]
      simp only [w64_off8, w64_take8, w32_take4, w16_take2, zext64_trunc8]
    sym_bind_regs r2e0
    exact Reaches.mono_pre (by sep_frame)
      (hk r2e0 u0 u1 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u23 rfl (simdCsEq_v8_15 hsimd))

private theorem pack_sc_some_of_parts (ptr : BitVec 64) (srPk : PublicKey)
    (skKey ckKey : List (BitVec 8)) (ckIdx : BitVec 32)
    (sr0 sr1 sr2 sr3 sr4 sr5 sr6 sr7 sr8 sr9 sr10 sr11 sr12 sr13 sr14 sr15
     sr16 sr17 sr18 sr19 sr20 sr21 sr22 sr23 sr24 sr25 sr26 sr27 sr28 sr29 sr30 sr31 : BitVec 8)
    (sk0 sk1 sk2 sk3 sk4 sk5 sk6 sk7 sk8 sk9 sk10 sk11 sk12 sk13 sk14 sk15
     sk16 sk17 sk18 sk19 sk20 sk21 sk22 sk23 sk24 sk25 sk26 sk27 sk28 sk29 sk30 sk31 : BitVec 8)
    (ck0 ck1 ck2 ck3 ck4 ck5 ck6 ck7 ck8 ck9 ck10 ck11 ck12 ck13 ck14 ck15
     ck16 ck17 ck18 ck19 ck20 ck21 ck22 ck23 ck24 ck25 ck26 ck27 ck28 ck29 ck30 ck31 : BitVec 8)
    (x2 x3 x4 x17 : BitVec 64) (w8 : BitVec 32) (b18 : BitVec 8) (x9 : BitVec 64) (q0 : BitVec 128)
    (b12 : BitVec 8) (w15 : BitVec 32) (x16 : BitVec 64) (w14 : BitVec 32)
    (x11 : BitVec 64) (w13 : BitVec 32) (w10 : BitVec 32)
    (hptr104 : ptr.toNat + 104 ≤ 2 ^ 64) (hsk32 : skKey.length = 32) (hck32 : ckKey.length = 32)
    (hsr : srPk.bytes.toList = [sr0, sr1, sr2, sr3, sr4, sr5, sr6, sr7, sr8, sr9, sr10, sr11, sr12, sr13, sr14, sr15,
      sr16, sr17, sr18, sr19, sr20, sr21, sr22, sr23, sr24, sr25, sr26, sr27, sr28, sr29, sr30, sr31])
    (hsk : skKey = [sk0, sk1, sk2, sk3, sk4, sk5, sk6, sk7, sk8, sk9, sk10, sk11, sk12, sk13, sk14, sk15,
      sk16, sk17, sk18, sk19, sk20, sk21, sk22, sk23, sk24, sk25, sk26, sk27, sk28, sk29, sk30, sk31])
    (hck : ckKey = [ck0, ck1, ck2, ck3, ck4, ck5, ck6, ck7, ck8, ck9, ck10, ck11, ck12, ck13, ck14, ck15,
      ck16, ck17, ck18, ck19, ck20, ck21, ck22, ck23, ck24, ck25, ck26, ck27, ck28, ck29, ck30, ck31])
    (e2 : leBytes64 x2 = leBytes32 1#32 ++ [sr0, sr1, sr2, sr3])
    (e3 : leBytes64 x3 = [sr4, sr5, sr6, sr7, sr8, sr9, sr10, sr11])
    (e4 : leBytes64 x4 = [sr12, sr13, sr14, sr15, sr16, sr17, sr18, sr19])
    (e17 : leBytes64 x17 = [sr20, sr21, sr22, sr23, sr24, sr25, sr26, sr27])
    (e8 : leBytes32 w8 = [sr28, sr29, sr30, sr31]) (e18 : b18 = (sk0 &&& 0xf8#8))
    (e9 : leBytes64 x9 = [sk7, sk8, sk9, sk10, sk11, sk12, sk13, sk14])
    (eq0 : leBytes128 q0 = [sk15, sk16, sk17, sk18, sk19, sk20, sk21, sk22, sk23, sk24, sk25, sk26, sk27, sk28, sk29, sk30])
    (e12 : b12 = ((sk31 &&& 0x7f#8) ||| 0x40#8)) (e15 : leBytes32 w15 = [ck0, ck1, ck2, ck3])
    (e16 : leBytes64 x16 = [ck4, ck5, ck6, ck7, ck8, ck9, ck10, ck11])
    (e14a : leBytes16 (w14.truncate 16) = [ck12, ck13]) (e14b : BitVec.truncate 8 (w14 >>> 16) = ck14)
    (e11a : leBytes32 (x11.truncate 32) = [ck15, ck16, ck17, ck18]) (e11b : BitVec.truncate 8 (x11 >>> 32) = ck19)
    (e13a : leBytes16 (w13.truncate 16) = [ck20, ck21]) (e13b : BitVec.truncate 8 (w13 >>> 16) = ck22)
    (e10 : w10 = ckIdx) :
    ptsTo ptr .full
      (assembledSc104 x2 x3 x4 x17 w8 b18 (skKey.drop 1 |>.take 4) (skKey.drop 5 |>.take 2)
        x9 q0 b12 w15 x16 w14 x11 w13 (ckKey.drop 23 |>.take 8) (ckKey.getD 31 0#8) w10) ⊢
      OptSenderChainAt ptr .full
        (some ⟨⟨srPk, ⟨⟨clampScalarBytes skKey, by simp [clampScalarBytes, hsk32]⟩⟩⟩, ⟨bytesToKey32 ckKey, ckIdx⟩⟩) := by
  have hcl : clampScalarBytes skKey =
      [sk0 &&& 0xf8#8, sk1, sk2, sk3, sk4, sk5, sk6, sk7, sk8, sk9, sk10, sk11, sk12, sk13, sk14, sk15,
       sk16, sk17, sk18, sk19, sk20, sk21, sk22, sk23, sk24, sk25, sk26, sk27, sk28, sk29, sk30,
       (sk31 &&& 0x7f#8) ||| 0x40#8] := by rw [hsk]; rfl
  have heq : assembledSc104 x2 x3 x4 x17 w8 b18 (skKey.drop 1 |>.take 4) (skKey.drop 5 |>.take 2)
      x9 q0 b12 w15 x16 w14 x11 w13 (ckKey.drop 23 |>.take 8) (ckKey.getD 31 0#8) w10 =
      leBytes32 1#32 ++ srPk.bytes.toList ++ clampScalarBytes skKey ++ ckKey ++ leBytes32 ckIdx := by
    dsimp only [assembledSc104]
    rw [e2, e3, e4, e17, e8, e18, e9, eq0, e12, e15, e16, e14a, e14b, e11a, e11b, e13a, e13b, e10,
        hcl, hsr, hsk, hck]
    dsimp only [List.drop, List.take, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [heq]
  exact pack_sc_some ptr srPk skKey ckKey ckIdx hptr104 hsk32 hck32

set_option maxHeartbeats 380000 in
private theorem tr_step_268_ok_to_108 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (sp statePtr sretPtr bufSk bufCk : BitVec 64) (capCk : Nat) (ckIdx : BitVec 32)
    (srPk : PublicKey) (skKey ckKey : List (BitVec 8)) (selfSession : Bool) (dead : SepProp) (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded trFromSessionStateAtom pl)
    (hsk32 : skKey.length = 32) (hck32 : ckKey.length = 32) (hck63 : capCk < 2 ^ 63)
    (hbufSk_bnd : bufSk.toNat + 32 ≤ 2 ^ 64) (hbufCk_bnd : bufCk.toNat + 32 ≤ 2 ^ 64)
    (hsret_bnd : (sretPtr + 0x18#64).toNat + 104 ≤ 2 ^ 64)
    (hsp_al : sp.toNat % 16 = 0) (hsp_top : sp.toNat + 496 ≤ 2 ^ 64)
    (e_sp : rb.sp = sp) (e_29 : rb.x29 = sp + 0x190#64) (e_19 : rb.x19 = sretPtr)
    (e_20 : rb.x20 = sp + 0x28#64) (e_23 : rb.x23 = sp + 0x138#64)
    (e_24 : (rb.x24.truncate 32 != 0#32) = selfSession) (e_25 : rb.x25 = statePtr) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r108 : MachineRegs,
      r108.sp = sp → r108.x29 = sp + 0x190#64 → r108.x19 = sretPtr → r108.x20 = sp + 0x28#64 →
      r108.x0 = statePtr → (r108.x1.truncate 32 != 0#32) = selfSession →
      r108.x21 = rb.x21 → r108.x22 = rb.x22 → r108.x23 = sp + 0x138#64 → SimdCsEq rb0 r108 →
      (ptsTo (sretPtr + 0x18#64) .full
        (assembledSc104 r108.x2 r108.x3 r108.x4 r108.x17 (r108.x8.truncate 32)
          (r108.x18.truncate 8) (skKey.drop 1 |>.take 4) (skKey.drop 5 |>.take 2)
          r108.x9 r108.simd.v0 (r108.x12.truncate 8) (r108.x15.truncate 32)
          r108.x16 (r108.x14.truncate 32) r108.x11 (r108.x13.truncate 32)
          (ckKey.drop 23 |>.take 8) (ckKey.getD 31 0#8) (r108.x10.truncate 32)) ⊢
        OptSenderChainAt (sretPtr + 0x18#64) .full
          (some ⟨⟨srPk, ⟨⟨clampScalarBytes skKey, by simp [clampScalarBytes, hsk32]⟩⟩⟩, ⟨bytesToKey32 ckKey, ckIdx⟩⟩)) →
      Reaches onExit (pl.atomAddr trFromSessionStateAtom.id + 0x108#64)
        (ctx ∗ regsOwn r108 ∗ ptsToUninit sp 240 ∗ ptsToUninit (sp + 0xf0#64) 24 ∗ ptsToUninit (sp + 0x11f#64) 1 ∗
          ptsTo (sp + 0x120#64) .full (ckKey.drop 23 |>.take 8) ∗ ptsTo (sp + 0x128#64) .full [ckKey.getD 31 0#8] ∗
          ptsToUninit (sp + 0x129#64) 7 ∗ ptsTo (sp + 0x130#64) .full (skKey.drop 1 |>.take 4) ∗
          ptsTo (sp + 0x134#64) .full (skKey.drop 5 |>.take 2) ∗ ptsToUninit (sp + 0x136#64) 26 ∗
          ptsTo (statePtr + 0xb0#64) .full (leBytes64 bufSk) ∗
          ptsTo (statePtr + 0xb8#64) .full (leBytes64 (BitVec.ofNat 64 skKey.length)) ∗
          ptsTo (statePtr + 0xd8#64) .full (leBytes64 (BitVec.ofNat 64 capCk)) ∗
          ptsTo (statePtr + 0xe0#64) .full (leBytes64 bufCk) ∗
          ptsTo (statePtr + 0xe8#64) .full (leBytes64 (BitVec.ofNat 64 ckKey.length)) ∗
          ptsTo (statePtr + 0xf0#64) .full (leBytes32 ckIdx) ∗
          ptsTo bufSk .full skKey ∗ ptsTo bufCk .full ckKey ∗ dead) post) :
    Reaches onExit (pl.atomAddr trFromSessionStateAtom.id + 0x268#64)
      (ctx ∗ regsOwn rb ∗ ptsToUninit sp 40 ∗ ptsTo (sp + 0x28#64) .full ([0#8] ++ srPk.bytes.toList) ∗
        ptsToUninit (sp + 0x49#64) 191 ∗ ptsToUninit (sp + 0x11f#64) 25 ∗ ptsToUninit (sp + 0x138#64) 24 ∗
        ptsTo (statePtr + 0xb0#64) .full (leBytes64 bufSk) ∗
        ptsTo (statePtr + 0xb8#64) .full (leBytes64 (BitVec.ofNat 64 skKey.length)) ∗
        ptsTo (statePtr + 0xd8#64) .full (leBytes64 (BitVec.ofNat 64 capCk)) ∗
        ptsTo (statePtr + 0xe0#64) .full (leBytes64 bufCk) ∗
        ptsTo (statePtr + 0xe8#64) .full (leBytes64 (BitVec.ofNat 64 ckKey.length)) ∗
        ptsTo (statePtr + 0xf0#64) .full (leBytes32 ckIdx) ∗
        ptsTo bufSk .full skKey ∗ ptsTo bufCk .full ckKey ∗ dead) post := by
  have _ := hbufSk_bnd; have _ := hbufCk_bnd
  rcases list_len32_expand srPk.bytes.toList_length with
    ⟨sr0, sr1, sr2, sr3, sr4, sr5, sr6, sr7, sr8, sr9, sr10, sr11, sr12, sr13, sr14, sr15,
     sr16, sr17, sr18, sr19, sr20, sr21, sr22, sr23, sr24, sr25, sr26, sr27, sr28, sr29, sr30, sr31, hsr_eq⟩
  rcases list_len32_expand hsk32 with
    ⟨sk0, sk1, sk2, sk3, sk4, sk5, sk6, sk7, sk8, sk9, sk10, sk11, sk12, sk13, sk14, sk15,
     sk16, sk17, sk18, sk19, sk20, sk21, sk22, sk23, sk24, sk25, sk26, sk27, sk28, sk29, sk30, sk31, hsk_eq⟩
  rcases list_len32_expand hck32 with
    ⟨ck0, ck1, ck2, ck3, ck4, ck5, ck6, ck7, ck8, ck9, ck10, ck11, ck12, ck13, ck14, ck15,
     ck16, ck17, ck18, ck19, ck20, ck21, ck22, ck23, ck24, ck25, ck26, ck27, ck28, ck29, ck30, ck31, hck_eq⟩
  have hsplit25 : ptsToUninit (sp + 0x11f#64) 25 =
      (ptsToUninit (sp + 0x11f#64) 1 ∗ ptsToUninit (sp + 0x120#64) 8 ∗ ptsToUninit (sp + 0x128#64) 1 ∗
        ptsToUninit (sp + 0x129#64) 7 ∗ ptsToUninit (sp + 0x130#64) 4 ∗ ptsToUninit (sp + 0x134#64) 2 ∗
        ptsToUninit (sp + 0x136#64) 2) := by
    rw [ptsToUninit_add (addr := sp + 0x11f#64) (m := 1) (n := 24) (by decide),
        ptsToUninit_add (addr := sp + 0x11f#64 + 1#64) (m := 8) (n := 16) (by decide),
        ptsToUninit_add (addr := sp + 0x11f#64 + 1#64 + 8#64) (m := 1) (n := 15) (by decide),
        ptsToUninit_add (addr := sp + 0x11f#64 + 1#64 + 8#64 + 1#64) (m := 7) (n := 8) (by decide),
        ptsToUninit_add (addr := sp + 0x11f#64 + 1#64 + 8#64 + 1#64 + 7#64) (m := 4) (n := 4) (by decide),
        ptsToUninit_add (addr := sp + 0x11f#64 + 1#64 + 8#64 + 1#64 + 7#64 + 4#64) (m := 2) (n := 2) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hsplit25]
  conv in (ptsTo (sp + 0x28#64) .full _) => rw [hsr_eq]; dsimp only [List.cons_append, List.nil_append]
  conv in (ptsTo (statePtr + 0xb8#64) .full _) => rw [hsk32]
  conv in (ptsTo (statePtr + 0xe8#64) .full _) => rw [hck32]
  conv in (ptsTo bufSk .full _) => rw [hsk_eq]
  conv in (ptsTo bufCk .full _) => rw [hck_eq]
  refine Reaches.mono_pre ?h2e0
    (tr_step_268_ok_to_2e0 sp statePtr sretPtr bufSk bufCk capCk
      sr0 sr1 sr2 sr3 sr4 sr5 sr6 sr7 sr8 sr9 sr10 sr11 sr12 sr13 sr14 sr15
      sr16 sr17 sr18 sr19 sr20 sr21 sr22 sr23 sr24 sr25 sr26 sr27 sr28 sr29 sr30 sr31
      sk0 sk1 sk2 sk3 sk4 sk5 sk6 sk7 sk8 sk9 sk10 sk11 sk12 sk13 sk14 sk15
      sk16 sk17 sk18 sk19 sk20 sk21 sk22 sk23 sk24 sk25 sk26 sk27 sk28 sk29 sk30 sk31
      ck0 ck1 ck2 ck3 ck4 ck5 ck6 ck7 ck8 ck9 ck10 ck11 ck12 ck13 ck14 ck15
      ck16 ck17 ck18 ck19 ck20 ck21 ck22 ck23 ck24 ck25 ck26 ck27 ck28 ck29 ck30 ck31
      ?dead2e0 rb0 rb hcode hck63 hsp_al hsp_top e_sp e_29 e_19 e_20 e_23 e_25 hsimd
      fun r2e0 u0 u1 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u23 hr2e0 hsimd2e0 => ?_)
  case h2e0 => sep_frame; exact Entails.rfl
  refine Reaches.mono_pre (Carbon.sepConj_elim_right ctx _) ?_
  rw [hr2e0]
  sym_steps to 0x2f8; norm_ws (sp + 0x138#64); sym_steps to 0x304; norm_ws (sp + 0x138#64)
  sym_steps to 0x310; norm_ws (sp + 0x138#64); sym_steps to 0x328; norm_ws (sp + 0x28#64)
  sym_steps to 0x338; norm_ws (sp + 0x28#64); sym_steps to 0x108
  have hubfm : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := by decide
  conv in (regsOwn _) =>
    dsimp only [Carbon.Pure.readSlice, List.drop, List.take]
    simp only [w64_off8, w64_take8, w32_take4, w16_take2, zext64_trunc8, Carbon.Pure.word32OfBytesLE_leBytes32, hubfm, ↓reduceIte]
  conv in (ptsTo (sp + 0x120#64) .full _) => simp only [w64_take8, le64_w64]
  conv in (ptsTo (sp + 0x128#64) .full _) => simp only [zext64_trunc8]
  conv in (ptsTo (sp + 0x130#64) .full _) => dsimp only [Carbon.Pure.readSlice, List.drop, List.take]; simp only [w32_take4, trunc32_zext64, le32_w32]
  conv in (ptsTo (sp + 0x134#64) .full _) => dsimp only [Carbon.Pure.readSlice, List.drop, List.take]; simp only [w16_take2, trunc16_zext64, le16_w16]
  conv in (ptsTo (statePtr + 0xb8#64) .full _) => rw [← hsk32]
  conv in (ptsTo (statePtr + 0xe8#64) .full _) => rw [← hck32]
  conv in (ptsTo bufSk .full _) => rw [← hsk_eq]
  conv in (ptsTo bufCk .full _) => rw [← hck_eq]
  refine reaches_forget_ptsTo (sp + 0x28#64) 33 (by sep_frame; exact Entails.rfl) rfl ?_
  merge_uninit_at (sp + 0x28#64) (sp + 0x49#64) 33 191
  merge_uninit_at sp (sp + 0x28#64) 40 224
  rw [ptsToUninit_add (addr := sp) (m := 240) (n := 24) (by decide)]
  refine reaches_forget_ptsTo (sp + 0x138#64) 24 (by sep_frame; exact Entails.rfl) rfl ?_
  merge_uninit_at (sp + 0x136#64) (sp + 0x138#64) 2 24
  have h120_eq : [ck23, ck24, ck25, ck26, ck27, ck28, ck29, ck30] = (ckKey.drop 23 |>.take 8) := by rw [hck_eq]; rfl
  have h128_eq : ([ck31] : List (BitVec 8)) = [ckKey.getD 31 0#8] := by rw [hck_eq]; rfl
  have h130_eq : [sk1, sk2, sk3, sk4] = (skKey.drop 1 |>.take 4) := by rw [hsk_eq]; rfl
  have h134_eq : [sk5, sk6] = (skKey.drop 5 |>.take 2) := by rw [hsk_eq]; rfl
  rw [h120_eq, h128_eq, h130_eq, h134_eq]
  sym_bind_regs r108
  have hpack_some : ptsTo (sretPtr + 0x18#64) .full
      (assembledSc104 r108.x2 r108.x3 r108.x4 r108.x17 (r108.x8.truncate 32)
        (r108.x18.truncate 8) (skKey.drop 1 |>.take 4) (skKey.drop 5 |>.take 2)
        r108.x9 r108.simd.v0 (r108.x12.truncate 8) (r108.x15.truncate 32)
        r108.x16 (r108.x14.truncate 32) r108.x11 (r108.x13.truncate 32)
        (ckKey.drop 23 |>.take 8) (ckKey.getD 31 0#8) (r108.x10.truncate 32)) ⊢
      OptSenderChainAt (sretPtr + 0x18#64) .full
        (some ⟨⟨srPk, ⟨⟨clampScalarBytes skKey, by simp [clampScalarBytes, hsk32]⟩⟩⟩, ⟨bytesToKey32 ckKey, ckIdx⟩⟩) :=
    pack_sc_some_of_parts (sretPtr + 0x18#64) srPk skKey ckKey ckIdx
      sr0 sr1 sr2 sr3 sr4 sr5 sr6 sr7 sr8 sr9 sr10 sr11 sr12 sr13 sr14 sr15
      sr16 sr17 sr18 sr19 sr20 sr21 sr22 sr23 sr24 sr25 sr26 sr27 sr28 sr29 sr30 sr31
      sk0 sk1 sk2 sk3 sk4 sk5 sk6 sk7 sk8 sk9 sk10 sk11 sk12 sk13 sk14 sk15
      sk16 sk17 sk18 sk19 sk20 sk21 sk22 sk23 sk24 sk25 sk26 sk27 sk28 sk29 sk30 sk31
      ck0 ck1 ck2 ck3 ck4 ck5 ck6 ck7 ck8 ck9 ck10 ck11 ck12 ck13 ck14 ck15
      ck16 ck17 ck18 ck19 ck20 ck21 ck22 ck23 ck24 ck25 ck26 ck27 ck28 ck29 ck30 ck31
      r108.x2 r108.x3 r108.x4 r108.x17 (r108.x8.truncate 32) (r108.x18.truncate 8)
      r108.x9 r108.simd.v0 (r108.x12.truncate 8) (r108.x15.truncate 32) r108.x16
      (r108.x14.truncate 32) r108.x11 (r108.x13.truncate 32) (r108.x10.truncate 32)
      hsret_bnd hsk32 hck32 hsr_eq hsk_eq hck_eq
      (tr_orr_sr0_4 sr0 sr1 sr2 sr3) (le64_w64 ..) (le64_w64 ..)
      (tr_extr_sr20_28 sr15 sr16 sr17 sr18 sr19 sr20 sr21 sr22 sr23 sr24 sr25 sr26 sr27)
      (by dsimp only [r108]; rw [trunc32_zext64, le32_w32]) (clamp_sk0_eq sk0)
      (le64_w64 ..) (le128_w128_exact rfl) (clamp_sk31_eq sk31)
      (by dsimp only [r108]; rw [trunc32_zext64, le32_w32]) (le64_w64 ..)
      (le16_trunc32_lsr40_w64 ck7 ck8 ck9 ck10 ck11 ck12 ck13 ck14)
      (trunc8_lsr16_trunc32_lsr40_w64 ck7 ck8 ck9 ck10 ck11 ck12 ck13 ck14)
      (le32_trunc32_w64 ck15 ck16 ck17 ck18 ck19 ck20 ck21 ck22 [])
      (trunc8_lsr32_w64 ck15 ck16 ck17 ck18 ck19 ck20 ck21 ck22 [])
      (le16_trunc32_lsr40_w64 ck15 ck16 ck17 ck18 ck19 ck20 ck21 ck22)
      (trunc8_lsr16_trunc32_lsr40_w64 ck15 ck16 ck17 ck18 ck19 ck20 ck21 ck22)
      (trunc32_zext64 ckIdx)
  exact Reaches.mono_pre (by sep_frame)
    (hk r108 rfl rfl rfl rfl rfl
      (by rw [show r108.x1.truncate 32 = rb.x24.truncate 32 by dsimp only [r108]; ext i hi; simp]; exact e_24)
      rfl rfl rfl (simdCsEq_v8_15 hsimd2e0) hpack_some)

set_option maxHeartbeats 280000 in
private theorem tr_step_268_ck_ne_to_0cc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (sp statePtr sretPtr : BitVec 64) (capCk ckLen : Nat) (srPk : PublicKey)
    (dead : SepProp) (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded trFromSessionStateAtom pl)
    (hck63 : capCk < 2 ^ 63) (hckLen63 : ckLen < 2 ^ 63) (hck32 : ckLen ≠ 32)
    (hsp_al : sp.toNat % 16 = 0) (hsp_top : sp.toNat + 496 ≤ 2 ^ 64)
    (e_sp : rb.sp = sp) (e_29 : rb.x29 = sp + 0x190#64) (e_19 : rb.x19 = sretPtr)
    (e_20 : rb.x20 = sp + 0x28#64) (e_23 : rb.x23 = sp + 0x138#64) (e_25 : rb.x25 = statePtr)
    (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ rErr : MachineRegs,
      rErr.sp = sp → rErr.x29 = sp + 0x190#64 → rErr.x19 = sretPtr → SimdCsEq rb0 rErr →
      Reaches onExit (pl.atomAddr trFromSessionStateAtom.id + 0xcc#64)
        (ctx ∗ regsOwn rErr ∗ ptsToUninit (sp + 0x28#64) 33 ∗ ptsToUninit (sp + 0x138#64) 24 ∗
          ptsTo (statePtr + 0xb8#64) .full (leBytes64 32#64) ∗
          ptsTo (statePtr + 0xd8#64) .full (leBytes64 (BitVec.ofNat 64 capCk)) ∗
          ptsTo (statePtr + 0xe8#64) .full (leBytes64 (BitVec.ofNat 64 ckLen)) ∗ dead) post) :
    Reaches onExit (pl.atomAddr trFromSessionStateAtom.id + 0x268#64)
      (ctx ∗ regsOwn rb ∗ ptsTo (sp + 0x28#64) .full ([0#8] ++ srPk.bytes.toList) ∗ ptsToUninit (sp + 0x138#64) 24 ∗
        ptsTo (statePtr + 0xb8#64) .full (leBytes64 32#64) ∗
        ptsTo (statePtr + 0xd8#64) .full (leBytes64 (BitVec.ofNat 64 capCk)) ∗
        ptsTo (statePtr + 0xe8#64) .full (leBytes64 (BitVec.ofNat 64 ckLen)) ∗ dead) post := by
  have _ := hsp_top
  rcases list_len32_expand srPk.bytes.toList_length with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsr_eq⟩
  refine reaches_mat_uninit (sp + 0x138#64) 24 (by sep_frame; exact Entails.rfl) fun u138 hu138 => ?_
  rcases list_len24_expand hu138 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
  have hr : rb = { rb with sp := sp, x29 := sp + 0x190#64, x19 := sretPtr,
                           x20 := sp + 0x28#64, x23 := sp + 0x138#64, x25 := statePtr } := by
    cases rb; dsimp only at e_sp e_29 e_19 e_20 e_23 e_25 ⊢; rw [e_sp, e_29, e_19, e_20, e_23, e_25]
  rw [hr]; conv in (ptsTo (sp + 0x28#64) .full _) => rw [hsr_eq]; dsimp only [List.cons_append, List.nil_append]
  sym_steps to 0x280; norm_ws (sp + 0x138#64); sym_steps to 0x284; norm_ws (sp + 0x138#64)
  sym_branch _hne_sk
  sym_steps to 0x294; sym_branch heq_ck
  · exfalso; have hz : BitVec.ofNat 64 capCk + 1#64 = 0#64 := beq_iff_eq.mp heq_ck; bv_omega
  · sym_steps to 0x2a0; sym_branch hne_ck
    · sym_steps to 0x53c; norm_ws (sp + 0x138#64)
      sym_steps to 0x548; norm_ws (sp + 0x138#64)
      sym_steps to 0x54c; norm_ws (sp + 0x138#64)
      sym_steps to 0x550; norm_ws (sp + 0x138#64)
      sym_steps to 0xcc
      refine reaches_forget_ptsTo (sp + 0x28#64) 33 (by sep_frame; exact Entails.rfl) rfl ?_
      refine reaches_forget_ptsTo (sp + 0x138#64) 24 (by sep_frame; exact Entails.rfl) rfl ?_
      sym_bind_regs rErr
      exact Reaches.mono_pre (by sep_frame) (hk rErr rfl rfl rfl (simdCsEq_v8_15 hsimd))
    · exfalso; have heq32 : BitVec.ofNat 64 ckLen = 32#64 := by simpa [bne_iff_ne] using hne_ck
      bv_omega

set_option maxHeartbeats 380000 in
theorem tr_sender_some_268 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sd : ProtoSessionData) (ch : ProtoChainData) (srPk : PublicKey)
    (rcCap : Nat) (rcBuf : BitVec 64) (selfSession : Bool)
    (reqStack physAvail slotsAvail physNeed slotsNeed : Nat) (rb0 rb : MachineRegs)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded trFromSessionStateAtom pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hdrop : ctx ⊢ ProtocolAllocDropCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hcst3a0 : ctx ⊢ ptsTo (pl.atomAddr cst16_off3a0AtomId) .discarded cst16_off120Atom.bytes)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hRemoteIk : ∀ sretPtr : BitVec 64, AbiCallOk onExit (pl.symAddr sessionStateRemoteIkSym) ctx
      (sessionStateRemoteIkExactSpec pl m.Block sretPtr rb0.x0 .full (trSessionAfter sd) 176))
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hsret_al : rb0.x8.toNat % 8 = 0) (hsret264 : rb0.x8.toNat + 264 ≤ 2 ^ 64) (hsd344 : rb0.x0.toNat + 344 ≤ 2 ^ 64)
    (hrk32 : sd.rootKey.length = 32) (hsc_eq : sd.senderChain = some ch)
    (hdes : PublicKey.deserialize ch.senderRatchetKey = .ok srPk) (hrc63 : rcCap < 2 ^ 63)
    (hrcs : (∃ tr, trExtract sd selfSession = .ok tr) → ProtoReceiverChainsWf sd.receiverChains)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bound : 496 ≤ rb0.sp.toNat) (hstack_req : trFromStackNeed m ≤ reqStack)
    (e_sp : rb.sp = rb0.sp - 496#64) (e_29 : rb.x29 = rb0.sp - 496#64 + 0x190#64)
    (e_19 : rb.x19 = rb0.x8) (e_20 : rb.x20 = rb0.sp - 496#64 + 0x28#64)
    (e_21 : leBytes64 rb.x21 = (sd.rootKey.drop 15 |>.take 8)) (e_22 : leBytes64 rb.x22 = (sd.rootKey.drop 7 |>.take 8))
    (e_23 : rb.x23 = rb0.sp - 496#64 + 0x138#64) (e_24 : (rb.x24.truncate 32 != 0#32) = selfSession)
    (e_25 : rb.x25 = rb0.x0) (hsimd : SimdCsEq rb0 rb) :
    let sp := rb0.sp - 496#64
    Reaches onExit (pl.atomAddr trFromSessionStateAtom.id + 0x268#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp (reqStack - 496) ∗
        ptsToUninit sp 40 ∗ ptsTo (sp + 0x28#64) .full ([0#8] ++ srPk.bytes.toList) ∗ ptsToUninit (sp + 0x49#64) 191 ∗
        ptsTo (sp + 0x108#64) .full (sd.rootKey.drop 23 |>.take 8) ∗
        ptsTo (sp + 0x110#64) .full (sd.rootKey.drop 31 |>.take 1) ∗ ptsToUninit (sp + 0x111#64) 7 ∗
        ptsTo (sp + 0x118#64) .full (sd.rootKey.take 7) ∗ ptsToUninit (sp + 0x11f#64) 25 ∗ ptsToUninit (sp + 0x138#64) 24 ∗
        ptsTo (sp + 0x150#64) .full (leBytes64 (BitVec.ofNat 64 rcCap) ++ leBytes64 rcBuf) ∗
        ptsTo (sp + 0x160#64) .full (leBytes64 (BitVec.ofNat 64 sd.receiverChains.length)) ∗
        ptsToUninit (sp + 0x168#64) 40 ∗ VecProtoChainHeap m.Block rcCap rcBuf sd.receiverChains ∗
        TrFromSavedStack sp rb0 ∗ ptsToUninit rb0.x8 264 ∗
        RustVecU8Own m.Block (rb0.x0 + 0x30#64) .full sd.rootKey ∗
        VecProtoChainOwn m.Block (rb0.x0 + 0x48#64) .full [] ∗
        RustVecU8Own m.Block (rb0.x0 + 0x90#64) .full ch.senderRatchetKey ∗
        RustVecU8Own m.Block (rb0.x0 + 0xa8#64) .full ch.senderRatchetKeyPrivate ∗
        VecProtoMessageKeyOwn m.Block (rb0.x0 + 0xc0#64) .full ch.messageKeys ∗
        OptProtoChainKeyOwn m.Block (rb0.x0 + 0xd8#64) .full ch.chainKey ∗
        TrEntrySessRest m.Block rb0.x0 sd ∗ m.Heap physAvail slotsAvail)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp reqStack ∗
        (∃ₛ pa sa : Nat,
          ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
          TripleRatchetResultOwn m.Block rb0.x8 .full (trExtract sd selfSession) ∗
          SessionStructureOwn m.Block rb0.x0 .full (trSessionAfter sd) ∗ m.Heap pa sa)) := by
  intro sp
  have hsp16 : sp.toNat % 16 = 0 := by dsimp only [sp]; bv_omega
  have hsp_top : sp.toNat + 496 ≤ 2 ^ 64 := by dsimp only [sp]; bv_omega
  have hp150 := pack_vec_chain_sp m.Block sp 0x150#64 rcCap rcBuf sd.receiverChains (by bv_omega)
  rw [show sp + 0x150#64 + 0x10#64 = sp + 0x160#64 by bv_omega] at hp150
  have hrk_beq : (sd.rootKey.length == 32) = true := beq_iff_eq.mpr hrk32
  conv in (RustVecU8Own m.Block (rb0.x0 + 0xa8#64) .full _) => dsimp only [RustVecU8Own]
  sym_open_inv as ⟨capSk, bufSk, hskHdr24, hskLe, hsk63, hskNe, hskBnd⟩
  have hrep_sk := repack_vec_u8_hdr m.Block (rb0.x0 + 0xa8#64) bufSk capSk ch.senderRatchetKeyPrivate
    hskHdr24 hskLe hsk63 hskNe hskBnd
  rw [show (rb0.x0 + 0xa8#64) + 8#64 = rb0.x0 + 0xb0#64 by bv_omega,
      show (rb0.x0 + 0xa8#64) + 16#64 = rb0.x0 + 0xb8#64 by bv_omega] at hrep_sk ⊢
  conv => arg 3; dsimp only [ptsToU64]; simp only [↓reduceIte]
  have hrep_sess_mid : ∀ ckOpt (hck_eq : ch.chainKey = ckOpt),
      (RustVecU8Own m.Block (rb0.x0 + 0x30#64) .full sd.rootKey ∗
        VecProtoChainOwn m.Block (rb0.x0 + 0x48#64) .full [] ∗
        RustVecU8Own m.Block (rb0.x0 + 0x90#64) .full ch.senderRatchetKey ∗
        RustVecU8Own m.Block (rb0.x0 + 0xa8#64) .full ch.senderRatchetKeyPrivate ∗
        VecProtoMessageKeyOwn m.Block (rb0.x0 + 0xc0#64) .full ch.messageKeys ∗
        OptProtoChainKeyOwn m.Block (rb0.x0 + 0xd8#64) .full ckOpt ∗
        TrEntrySessRest m.Block rb0.x0 sd) ⊢
      SessionStructureOwn m.Block rb0.x0 .full { sd with receiverChains := [] } := fun ckOpt hck_eq => by
    refine Entails.trans ?_ (tr_entry_sess_close m.Block rb0.x0 sd hsd344)
    rw [hsc_eq, ← hck_eq]; dsimp only [OptProtoChainOwn, ProtoChainOwn]
    rw [pure_eq_emp (by bv_omega : (rb0.x0 + 0x90#64).toNat + 104 ≤ 2 ^ 64), emp_sepConj]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame
  by_cases hsk32 : ch.senderRatchetKeyPrivate.length = 32
  · cases hck_opt : ch.chainKey with
    | some ckData =>
      conv in (OptProtoChainKeyOwn m.Block (rb0.x0 + 0xd8#64) .full _) => dsimp only [OptProtoChainKeyOwn]
      sym_open_inv as ⟨padCk, hckOpt32, hpadCk⟩
      conv in (RustVecU8Own m.Block (rb0.x0 + 0xd8#64) .full _) => dsimp only [RustVecU8Own]
      sym_open_inv as ⟨capCk, bufCk, hckHdr24, hckLe, hck63, hckNe, hckBnd⟩
      have hrep_ck_vec := repack_vec_u8_hdr m.Block (rb0.x0 + 0xd8#64) bufCk capCk ckData.key
        hckHdr24 hckLe hck63 hckNe hckBnd
      rw [show (rb0.x0 + 0xd8#64) + 8#64 = rb0.x0 + 0xe0#64 by bv_omega,
          show (rb0.x0 + 0xd8#64) + 16#64 = rb0.x0 + 0xe8#64 by bv_omega] at hrep_ck_vec ⊢
      rw [show (rb0.x0 + 0xd8#64) + 24#64 = rb0.x0 + 0xf0#64 by bv_omega,
          show (rb0.x0 + 0xd8#64) + 28#64 = rb0.x0 + 0xf4#64 by bv_omega]
      conv => arg 3; dsimp only [ptsToU64, ptsToU32]; simp only [↓reduceIte]
      have hrep_ck_some :
          (RustVecU8Own m.Block (rb0.x0 + 0xd8#64) .full ckData.key ∗
            ptsTo (rb0.x0 + 0xf0#64) .full (leBytes32 ckData.index) ∗
            ptsTo (rb0.x0 + 0xf4#64) .full padCk) ⊢
          OptProtoChainKeyOwn m.Block (rb0.x0 + 0xd8#64) .full (some ckData) := by
        dsimp only [OptProtoChainKeyOwn, ptsToU32]; refine Entails.trans ?_ (sepExists_intro _ padCk)
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; rw [pure_eq_emp ⟨hckOpt32, hpadCk⟩, emp_sepConj]; sep_frame
      by_cases hck32 : ckData.key.length = 32
      · obtain ⟨hbufSk_eq, hbufSk_bnd⟩ := vec_slice_borrow (block := m.Block) (dq := .full) hskLe hskBnd
        obtain ⟨hbufCk_eq, hbufCk_bnd⟩ := vec_slice_borrow (block := m.Block) (dq := .full) hckLe hckBnd
        simp only [↓reduceIte] at hbufSk_eq hbufCk_eq
        conv => arg 3; rw [hbufSk_eq, hbufCk_eq]
        rw [hsk32] at hbufSk_bnd; rw [hck32] at hbufCk_bnd
        refine Reaches.mono_pre ?hFrameOk
          (tr_step_268_ok_to_108 sp rb0.x0 rb0.x8 bufSk bufCk capCk ckData.index
            srPk ch.senderRatchetKeyPrivate ckData.key selfSession ?deadOk rb0 rb
            hcode hsk32 hck32 hck63 hbufSk_bnd hbufCk_bnd (by bv_omega) hsp16 hsp_top
            e_sp e_29 e_19 e_20 e_23 e_24 e_25 hsimd
            fun r108 c_sp c_29 c_19 c_20 c_0 c_self c_21 c_22 c_23 hsimd108 hpack_some => ?_)
        case hFrameOk => sep_frame; exact Entails.rfl
        refine Reaches.mono_pre (Carbon.sepConj_elim_right ctx _) ?_
        rw [hbufSk_eq] at hrep_sk; rw [hbufCk_eq] at hrep_ck_vec
        sep_rw [hrep_sk]; sep_rw [hrep_ck_vec]; sep_rw [hrep_ck_some]
        sep_rw [hrep_sess_mid (some ckData) hck_opt]
        let sc : SenderChain :=
          ⟨⟨srPk, ⟨⟨clampScalarBytes ch.senderRatchetKeyPrivate, by simp [clampScalarBytes, hsk32]⟩⟩⟩,
           ⟨bytesToKey32 ckData.key, ckData.index⟩⟩
        have hdec_ok : protoOptSenderChainDecode sd.senderChain = .ok (some sc) := by
          simp [hsc_eq, protoOptSenderChainDecode, protoSenderChainDecode,
            curveKeyPairDecode, hdes, hsk32, hck_opt, protoChainKeyDecode, hck32, sc]
        have hextr : trExtract sd selfSession =
            (match decodeIdentityKey sd.localIdentityPublic with
             | .error _ => .error (.invalidSessionStructure .missingSenderChain)
             | .ok localIk =>
               match protoRemoteIkDecode sd.remoteIdentityPublic with
               | .error _ => .error (.invalidSessionStructure .missingRemoteIdentity)
               | .ok none => .error (.invalidSessionStructure .missingRemoteIdentity)
               | .ok (some remoteIk) =>
                 .ok ⟨⟨bytesToKey32 sd.rootKey, some sc, sd.receiverChains.filterMap protoReceiverChainDecode?,
                       sd.previousCounter, trMaxForwardJumps selfSession⟩,
                      sd.pqRatchetState, localIk, remoteIk⟩ :
              Except SignalProtocolError (TripleRatchet (List (BitVec 8)))) := by
          unfold trExtract; simp only [hrk_beq, ↓reduceIte, hdec_ok]
          cases decodeIdentityKey sd.localIdentityPublic <;> [rfl; skip]
          cases protoRemoteIkDecode sd.remoteIdentityPublic with
          | error _ => rfl
          | ok o => cases o <;> rfl
        have hafter : trSessionAfter sd = { sd with receiverChains := [], pqRatchetState := [] } := by
          unfold trSessionAfter; simp only [hrk_beq, ↓reduceIte, hdec_ok]
        rw [hextr, hafter]; rw [hafter] at hRemoteIk
        exact Reaches.mono_pre (by sep_frame)
          (tr_join_common_108 m { sd with receiverChains := [] } sd.receiverChains rcCap rcBuf
            (some sc) sd.rootKey selfSession (ckData.key.drop 23 |>.take 8)
            (ch.senderRatchetKeyPrivate.drop 1 |>.take 4) (ch.senderRatchetKeyPrivate.drop 5 |>.take 2)
            (ckData.key.getD 31 0#8) reqStack physAvail slotsAvail physNeed slotsNeed rb0 r108
            hpl hcode hcore hdrop hlog hcst3a0 hrt hm hRemoteIk hlog_align hlog_bnd
            hsret_al hsret264 (fun htr => hrcs (by rwa [hextr])) hpack_some hrc63 hrk32
            (by simp [hck32]) (by simp [hsk32]) (by simp [hsk32]) c_self
            hsp_al hsp_bound (by unfold trFromStackNeed at hstack_req; omega)
            c_sp c_29 c_19 c_20 c_0 ((congrArg leBytes64 c_21).trans e_21) ((congrArg leBytes64 c_22).trans e_22)
            c_23 hsimd108)
      · -- `ckData.key.length ≠ 32` (`+0x268 .. +0x2a0 -> +0x544 .. +0x554 -> +0x0cc`)
        have hdec_err : protoOptSenderChainDecode sd.senderChain =
            .error (.invalidSessionStructure .missingSenderChain) := by
          simp [hsc_eq, protoOptSenderChainDecode, protoSenderChainDecode, hck_opt, protoChainKeyDecode, hck32]
          cases curveKeyPairDecode ch.senderRatchetKey ch.senderRatchetKeyPrivate <;> rfl
        rw [show trExtract sd selfSession = .error (.invalidSessionStructure .missingSenderChain) by
              simp [trExtract, hrk_beq, hdec_err],
            show trSessionAfter sd = { sd with receiverChains := [] } by simp [trSessionAfter, hrk_beq, hdec_err]]
        conv in (ptsTo (rb0.x0 + 0xb8#64) .full _) => rw [hsk32]
        refine Reaches.mono_pre ?hFrameCkErr
          (tr_step_268_ck_ne_to_0cc sp rb0.x0 rb0.x8 capCk ckData.key.length srPk ?deadCkErr rb0 rb
            hcode hck63 (by omega) hck32 hsp16 hsp_top e_sp e_29 e_19 e_20 e_23 e_25 hsimd
            fun rErr c_sp c_29 c_19 hsimdErr => ?_)
        case hFrameCkErr => sep_frame; exact Entails.rfl
        refine Reaches.mono_pre (Carbon.sepConj_elim_right ctx _) ?_
        conv in (ptsTo (rb0.x0 + 0xb8#64) .full _) => rw [← hsk32]
        sep_rw [hrep_sk]; sep_rw [hrep_ck_vec]; sep_rw [hrep_ck_some]
        sep_rw [hrep_sess_mid (some ckData) hck_opt]; sep_rw [hp150]
        refine Reaches.bupd_left
          (by sep_rw [collapse_268_err_stack sp sd.rootKey hrk32]; exact Carbon.bupd_intro _) ?_
        exact Reaches.mono_pre (by sep_frame)
          (tr_err_pre_pq_0cc m { sd with receiverChains := [] } sd.receiverChains .missingSenderChain
            reqStack physAvail slotsAvail physNeed slotsNeed rb0 rErr
            hpl hcode hdrop hcst3a0 hrt hm hsret_al hsret264 hsp_al hsp_bound
            (by unfold trFromStackNeed at hstack_req; omega) c_sp c_29 c_19 hsimdErr)
    | none =>
      have hdec_err : protoOptSenderChainDecode sd.senderChain =
          .error (.invalidSessionStructure .missingSenderChain) := by
        simp [hsc_eq, protoOptSenderChainDecode, protoSenderChainDecode, hck_opt, protoChainKeyDecode]
        cases curveKeyPairDecode ch.senderRatchetKey ch.senderRatchetKeyPrivate <;> rfl
      rw [show trExtract sd selfSession = .error (.invalidSessionStructure .missingSenderChain) by
            simp [trExtract, hrk_beq, hdec_err],
          show trSessionAfter sd = { sd with receiverChains := [] } by
            simp [trSessionAfter, hrk_beq, hdec_err]]
      rcases list_len32_expand srPk.bytes.toList_length with
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsr_eq⟩
      refine reaches_mat_uninit (sp + 0x138#64) 24 (by sep_frame; exact Entails.rfl) fun u138 hu138 => ?_
      rcases list_len24_expand hu138 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
      have hr : rb =
          { rb with sp := sp, x29 := sp + 0x190#64, x19 := rb0.x8,
                    x20 := sp + 0x28#64, x23 := sp + 0x138#64, x25 := rb0.x0 } := by
        cases rb; dsimp only at e_sp e_29 e_19 e_20 e_23 e_25 ⊢; rw [e_sp, e_29, e_19, e_20, e_23, e_25]
      rw [hr]; conv in (ptsTo (sp + 0x28#64) .full _) => rw [hsr_eq]; dsimp only [List.cons_append, List.nil_append]
      conv in (OptProtoChainKeyOwn m.Block (rb0.x0 + 0xd8#64) .full _) => dsimp only [OptProtoChainKeyOwn, ptsToU64]
      sym_open_inv as ⟨tail24_ck, hckOpt32, htail24_ck⟩
      sym_steps to 0x280; norm_ws (sp + 0x138#64); sym_steps to 0x284; norm_ws (sp + 0x138#64)
      sym_branch hne_sk
      · exfalso; rw [hsk32] at hne_sk; exact absurd hne_sk (by decide)
      · sym_steps to 0x294; sym_branch _heq_ck; sym_steps to 0xcc
        sep_rw [hrep_sk]
        have hrep_ck_none :
            (ptsTo (rb0.x0 + 0xd8#64) .full (leBytes64 vecNoneNicheWord) ∗
              ptsTo ((rb0.x0 + 0xd8#64) + 8#64) .full tail24_ck) ⊢
            OptProtoChainKeyOwn m.Block (rb0.x0 + 0xd8#64) .full none := by
          dsimp only [OptProtoChainKeyOwn, ptsToU64]; refine Entails.trans ?_ (sepExists_intro _ tail24_ck)
          rw [pure_eq_emp ⟨hckOpt32, htail24_ck⟩, emp_sepConj]; sep_frame
        sep_rw [hrep_ck_none]; sep_rw [hrep_sess_mid none hck_opt]; sep_rw [hp150]
        refine reaches_forget_ptsTo (sp + 0x28#64) 33 (by sep_frame; exact Entails.rfl) rfl ?_
        refine reaches_forget_ptsTo (sp + 0x138#64) 24 (by sep_frame; exact Entails.rfl) rfl ?_
        refine Reaches.bupd_left
          (by sep_rw [collapse_268_err_stack sp sd.rootKey hrk32]; exact Carbon.bupd_intro _) ?_
        sym_bind_regs rErr
        exact Reaches.mono_pre (by sep_frame)
          (tr_err_pre_pq_0cc m { sd with receiverChains := [] } sd.receiverChains .missingSenderChain
            reqStack physAvail slotsAvail physNeed slotsNeed rb0 rErr
            hpl hcode hdrop hcst3a0 hrt hm hsret_al hsret264 hsp_al hsp_bound
            (by unfold trFromStackNeed at hstack_req; omega) rfl rfl rfl (simdCsEq_v8_15 hsimd))
  · -- `ch.senderRatchetKeyPrivate.length ≠ 32` (`+0x268 .. +0x284 -> +0x35c .. +0x368 -> +0x0cc`)
    have hdec_err : protoOptSenderChainDecode sd.senderChain =
        .error (.invalidSessionStructure .missingSenderChain) := by
      simp [hsc_eq, protoOptSenderChainDecode, protoSenderChainDecode, curveKeyPairDecode, hdes, hsk32]
    rw [show trExtract sd selfSession = .error (.invalidSessionStructure .missingSenderChain) by
          simp [trExtract, hrk_beq, hdec_err],
        show trSessionAfter sd = { sd with receiverChains := [] } by
          simp [trSessionAfter, hrk_beq, hdec_err]]
    rcases list_len32_expand srPk.bytes.toList_length with
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsr_eq⟩
    refine reaches_mat_uninit (sp + 0x138#64) 24 (by sep_frame; exact Entails.rfl) fun u138 hu138 => ?_
    rcases list_len24_expand hu138 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
    have hr : rb =
        { rb with sp := sp, x29 := sp + 0x190#64, x19 := rb0.x8,
                  x20 := sp + 0x28#64, x23 := sp + 0x138#64, x25 := rb0.x0 } := by
      cases rb; dsimp only at e_sp e_29 e_19 e_20 e_23 e_25 ⊢; rw [e_sp, e_29, e_19, e_20, e_23, e_25]
    rw [hr]; conv in (ptsTo (sp + 0x28#64) .full _) => rw [hsr_eq]; dsimp only [List.cons_append, List.nil_append]
    sym_steps to 0x280; norm_ws (sp + 0x138#64); sym_steps to 0x284; norm_ws (sp + 0x138#64)
    sym_branch hne_sk
    · sym_steps to 0xcc
      sep_rw [hrep_sk]; sep_rw [hrep_sess_mid ch.chainKey rfl]; sep_rw [hp150]
      refine reaches_forget_ptsTo (sp + 0x28#64) 33 (by sep_frame; exact Entails.rfl) rfl ?_
      refine reaches_forget_ptsTo (sp + 0x138#64) 24 (by sep_frame; exact Entails.rfl) rfl ?_
      refine Reaches.bupd_left
        (by sep_rw [collapse_268_err_stack sp sd.rootKey hrk32]; exact Carbon.bupd_intro _) ?_
      sym_bind_regs rErr
      exact Reaches.mono_pre (by sep_frame)
        (tr_err_pre_pq_0cc m { sd with receiverChains := [] } sd.receiverChains .missingSenderChain
          reqStack physAvail slotsAvail physNeed slotsNeed rb0 rErr
          hpl hcode hdrop hcst3a0 hrt hm hsret_al hsret264 hsp_al hsp_bound
          (by unfold trFromStackNeed at hstack_req; omega) rfl rfl rfl (simdCsEq_v8_15 hsimd))
    · exfalso; have heq32 : BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length = 32#64 := by simpa [bne_iff_ne] using hne_sk
      bv_omega

end LibsignalBinary.Proofs.Protocol.TripleRatchet11e
