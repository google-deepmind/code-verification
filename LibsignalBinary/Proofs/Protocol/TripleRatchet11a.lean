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

/-!
# `TripleRatchet::from_session_state` `Ok(Some(remoteIk))` Copy & Assembly (`Protocol.TripleRatchet11a`, `P117`)

Proves the `176`-byte SIMD `RatchetState` stack-to-`sret` copy helpers (`split_copy176_ptsTo`,
`join_copy176_ptsTo`), `pack_tr_ok`, and the three `<= 29`-instruction framed steps covering
`+0x3f0 .. +0x520 -> +0x0e4` (`tr_remote_some_3f0`) for `P117`
(`TripleRatchet::from_session_state`, `0x268954`, `hpl.sym_38`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.TripleRatchet11a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp
  SepPersistent Entails Reaches regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsToUninit_add ptsTo_append sepExists_intro sepConj_assoc emp_sepConj)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.LibsignalSession (PublicKey IdentityKey SenderChain RatchetState
  TripleRatchet SignalProtocolError)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (speTagBaseWord RustVecU8Own
  ProtoChainData ProtoChainSliceOwn VecProtoChainOwn ProtoSessionData SessionStructureOwn
  PublicKeyAt IdentityKeyAt OptSenderChainAt RatchetStateOwn TripleRatchetOwn
  TripleRatchetResultOwn)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp reaches_mat_uninit
  reaches_forget_ptsTo reaches_merge_uninit ptsToU64_pair_eq
  SimdCsEq simdCsEq_v8_15 simdCsEq_step)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (list_len32_expand
  trunc16_zext64 le16_w16 le32_w32 le64_w64 w64_off8
  dropGlueSpeCopySpec_frameX16 dropGlueSpeCopySpec_frameX30
  drop_glue_spe_copy_le27_atom_ok)
open LibsignalBinary.Proofs.Protocol.TripleRatchet1 (trFromSessionStateAtom)
open LibsignalBinary.Proofs.Protocol.TripleRatchet4 (keyToBytes32_bytesToKey32
  RemoteIkExactResultOwn reaches_forget_ptsTo_merge)
open LibsignalBinary.Proofs.Protocol.TripleRatchet5 (le32_trunc32_w64
  le16_lsr32_w64 trunc8_lsr48_w64 join_ptsTo_u8_u8_tail)
open LibsignalBinary.Proofs.Protocol.TripleRatchet6 (join_pts)
open LibsignalBinary.Proofs.Protocol.TripleRatchet10a (protoReceiverChainDecode?
  ProtoReceiverChainsWf map_ofReceiverChain_filterMap trMaxForwardJumps TrFromSavedStack)
open LibsignalBinary.Proofs.Protocol.TripleRatchet10 (tr_epilogue_0e4)

attribute [local simp]
  dropGlueSpeCopySpec_frameX16 dropGlueSpeCopySpec_frameX30

local macro "forget_ptsTo_merge" p:term:max p2:term:max m:term:max n:term:max : tactic =>
  `(tactic|
    refine reaches_forget_ptsTo_merge $p $p2 $m $n (by bv_omega) (by decide) ?_
      (by sep_frame; exact Entails.rfl) ?_ <;> [simp; skip])

local macro "merge_uninit_at" p:term:max p2:term:max m:term:max n:term:max : tactic =>
  `(tactic|
    refine reaches_merge_uninit $p $m $n (by decide)
      (by rw [show $p + BitVec.ofNat 64 $m = $p2 by bv_omega]; sep_frame; exact Entails.rfl) ?_)

local macro "bv8_eq" : tactic => `(tactic| (
  (try dsimp only [word64OfBytesLE, word32OfBytesLE, word16OfBytesLE,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some])
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
    h | h | h | h | h | h | h | h <;> (
      subst h; clear hi
      repeat (first
        | rw [BitVec.getLsbD_append]
        | simp [-BitVec.getLsbD_eq_getElem,
            BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
            BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
            BitVec.zeroExtend_eq_setWidth, BitVec.truncate_eq_setWidth,
            BitVec.getLsbD_setWidth]))))

/-! ## 1. `64`-Bit Local-IK Register Packing & `176`-Byte SIMD Copy Helpers -/

private theorem leBytes64_inj {x y : BitVec 64} (h : leBytes64 x = leBytes64 y) : x = y := by
  dsimp only [leBytes64] at h
  injection h with h0 h
  injection h with h1 h
  injection h with h2 h
  injection h with h3 h
  injection h with h4 h
  injection h with h5 h
  injection h with h6 h
  injection h with h7 _
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rcases (show i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
      (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ 56 ≤ i by omega) with
    hb | ⟨hlo, hb⟩ | ⟨hlo, hb⟩ | ⟨hlo, hb⟩ | ⟨hlo, hb⟩ | ⟨hlo, hb⟩ | ⟨hlo, hb⟩ | hlo
  · have e := congrArg (fun v => v.getLsbD i) h0
    simpa [BitVec.getLsbD_extractLsb', hb] using e
  · have e := congrArg (fun v => v.getLsbD (i - 8)) h1
    have hs : i - 8 < 8 := by omega
    have ha : 8 + (i - 8) = i := by omega
    simpa [BitVec.getLsbD_extractLsb', hs, ha] using e
  · have e := congrArg (fun v => v.getLsbD (i - 16)) h2
    have hs : i - 16 < 8 := by omega
    have ha : 16 + (i - 16) = i := by omega
    simpa [BitVec.getLsbD_extractLsb', hs, ha] using e
  · have e := congrArg (fun v => v.getLsbD (i - 24)) h3
    have hs : i - 24 < 8 := by omega
    have ha : 24 + (i - 24) = i := by omega
    simpa [BitVec.getLsbD_extractLsb', hs, ha] using e
  · have e := congrArg (fun v => v.getLsbD (i - 32)) h4
    have hs : i - 32 < 8 := by omega
    have ha : 32 + (i - 32) = i := by omega
    simpa [BitVec.getLsbD_extractLsb', hs, ha] using e
  · have e := congrArg (fun v => v.getLsbD (i - 40)) h5
    have hs : i - 40 < 8 := by omega
    have ha : 40 + (i - 40) = i := by omega
    simpa [BitVec.getLsbD_extractLsb', hs, ha] using e
  · have e := congrArg (fun v => v.getLsbD (i - 48)) h6
    have hs : i - 48 < 8 := by omega
    have ha : 48 + (i - 48) = i := by omega
    simpa [BitVec.getLsbD_extractLsb', hs, ha] using e
  · have e := congrArg (fun v => v.getLsbD (i - 56)) h7
    have hs : i - 56 < 8 := by omega
    have ha : 56 + (i - 56) = i := by omega
    simpa [BitVec.getLsbD_extractLsb', hs, ha] using e

private theorem tr_pack_lk0_6 (lk0 lk1 lk2 lk3 lk4 lk5 lk6 : BitVec 8) :
    BitVec.zeroExtend 64 (word32OfBytesLE [lk0, lk1, lk2, lk3] 0) |||
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 (word16OfBytesLE [lk4, lk5] 0) |||
            BitVec.zeroExtend 64 (word32OfBytesLE [lk6, 0#8, 0#8, 0#8] 0 <<< 16))) <<< 32) =
    word64OfBytesLE [lk0, lk1, lk2, lk3, lk4, lk5, lk6, 0#8] 0 := by
  apply leBytes64_inj
  rw [le64_w64]
  dsimp only [leBytes64, word64OfBytesLE, word32OfBytesLE, word16OfBytesLE,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  refine congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
    (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
      (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
        (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq) rfl)))))))

private theorem tr_pack_lk7_14 (lk7 lk8 lk9 lk10 lk11 lk12 lk13 lk14 : BitVec 8) :
    (BitVec.zeroExtend 64 lk7 ||| (BitVec.zeroExtend 64 lk8 <<< 8)) |||
      ((BitVec.zeroExtend 64 (word32OfBytesLE [lk9, lk10, lk11, lk12] 0) <<< 16) |||
        (BitVec.zeroExtend 64 (word16OfBytesLE [lk13, lk14] 0) <<< 48)) =
    word64OfBytesLE [lk7, lk8, lk9, lk10, lk11, lk12, lk13, lk14] 0 := by
  apply leBytes64_inj
  rw [le64_w64]
  dsimp only [leBytes64, word64OfBytesLE, word32OfBytesLE, word16OfBytesLE,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  refine congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
    (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
      (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq)
        (congrArg₂ List.cons (by bv8_eq) (congrArg₂ List.cons (by bv8_eq) rfl)))))))

theorem le128_w128_exact {c : List (BitVec 8)} (hc : c.length = 16) :
    leBytes128 (word128OfBytesLE c 0) = c := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
    List.take_of_length_le (by omega)]

private theorem chunks11_eq {bs : List (BitVec 8)} (h : bs.length = 176) :
    ((((bs.drop 0).take 16 ++ (bs.drop 16).take 16) ++
      ((bs.drop 32).take 16 ++ (bs.drop 48).take 16)) ++
     (((bs.drop 64).take 16 ++ (bs.drop 80).take 16) ++
      ((bs.drop 96).take 16 ++ (bs.drop 112).take 16))) ++
    (((bs.drop 128).take 16 ++ (bs.drop 144).take 16) ++
      (bs.drop 160).take 16) = bs := by
  have j : ∀ (k m : Nat) (l : List (BitVec 8)),
      (l.drop k).take m ++ l.drop (k + m) = l.drop k := fun k m l => by
    rw [show l.drop (k + m) = (l.drop k).drop m by rw [List.drop_drop], List.take_append_drop]
  have ht10 : (bs.drop 160).take 16 = bs.drop 160 := List.take_of_length_le (by simp [h])
  simp only [ht10, List.append_assoc]
  rw [show (160 : Nat) = 144 + 16 from rfl, j 144 16 bs,
      show (144 : Nat) = 128 + 16 from rfl, j 128 16 bs,
      show (128 : Nat) = 112 + 16 from rfl, j 112 16 bs,
      show (112 : Nat) = 96 + 16 from rfl, j 96 16 bs,
      show (96 : Nat) = 80 + 16 from rfl, j 80 16 bs,
      show (80 : Nat) = 64 + 16 from rfl, j 64 16 bs,
      show (64 : Nat) = 48 + 16 from rfl, j 48 16 bs,
      show (48 : Nat) = 32 + 16 from rfl, j 32 16 bs,
      show (32 : Nat) = 16 + 16 from rfl, j 16 16 bs,
      show (16 : Nat) = 0 + 16 from rfl, j 0 16 bs, List.drop_zero]

theorem split_copy176_ptsTo {p : BitVec 64} {bs : List (BitVec 8)}
    (hp : p.toNat + 176 ≤ 2 ^ 64) (h : bs.length = 176) :
    ptsTo p .full bs =
      (ptsTo p .full ((bs.drop 0).take 16) ∗
        ptsTo (p + 0x10#64) .full ((bs.drop 16).take 16) ∗
        ptsTo (p + 0x20#64) .full ((bs.drop 32).take 16) ∗
        ptsTo (p + 0x30#64) .full ((bs.drop 48).take 16) ∗
        ptsTo (p + 0x40#64) .full ((bs.drop 64).take 16) ∗
        ptsTo (p + 0x50#64) .full ((bs.drop 80).take 16) ∗
        ptsTo (p + 0x60#64) .full ((bs.drop 96).take 16) ∗
        ptsTo (p + 0x70#64) .full ((bs.drop 112).take 16) ∗
        ptsTo (p + 0x80#64) .full ((bs.drop 128).take 16) ∗
        ptsTo (p + 0x90#64) .full ((bs.drop 144).take 16) ∗
        ptsTo (p + 0xa0#64) .full ((bs.drop 160).take 16)) := by
  have _ := hp
  conv => lhs; rw [← chunks11_eq h]
  have l0 : ((bs.drop 0).take 16).length = 16 := by simp [h]
  have l1 : ((bs.drop 16).take 16).length = 16 := by simp [h]
  have l2 : ((bs.drop 32).take 16).length = 16 := by simp [h]
  have l3 : ((bs.drop 48).take 16).length = 16 := by simp [h]
  have l4 : ((bs.drop 64).take 16).length = 16 := by simp [h]
  have l5 : ((bs.drop 80).take 16).length = 16 := by simp [h]
  have l6 : ((bs.drop 96).take 16).length = 16 := by simp [h]
  have l7 : ((bs.drop 112).take 16).length = 16 := by simp [h]
  have l8 : ((bs.drop 128).take 16).length = 16 := by simp [h]
  have l9 : ((bs.drop 144).take 16).length = 16 := by simp [h]
  have l10 : ((bs.drop 160).take 16).length = 16 := by simp [h]
  rw [ptsTo_append (by simp only [List.length_append, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10]; decide),
      ptsTo_append (by simp only [List.length_append, l0, l1, l2, l3, l4, l5, l6, l7]; decide),
      ptsTo_append (by simp only [List.length_append, l0, l1, l2, l3]; decide),
      ptsTo_append (by simp only [l0, l1]; decide),
      ptsTo_append (by simp only [l2, l3]; decide),
      ptsTo_append (by simp only [List.length_append, l4, l5, l6, l7]; decide),
      ptsTo_append (by simp only [l4, l5]; decide),
      ptsTo_append (by simp only [l6, l7]; decide),
      ptsTo_append (by simp only [List.length_append, l8, l9, l10]; decide),
      ptsTo_append (by simp only [l8, l9]; decide)]
  simp only [List.length_append, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9,
    Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem join_copy176_ptsTo {p : BitVec 64} {bs : List (BitVec 8)}
    (hp : p.toNat + 176 ≤ 2 ^ 64) (h : bs.length = 176) :
    (ptsTo p .full (((bs.drop 0).take 16) ++ ((bs.drop 16).take 16)) ∗
      ptsTo (p + 0x20#64) .full (((bs.drop 32).take 16) ++ ((bs.drop 48).take 16)) ∗
      ptsTo (p + 0x40#64) .full (((bs.drop 64).take 16) ++ ((bs.drop 80).take 16)) ∗
      ptsTo (p + 0x60#64) .full (((bs.drop 96).take 16) ++ ((bs.drop 112).take 16)) ∗
      ptsTo (p + 0x80#64) .full (((bs.drop 128).take 16) ++ ((bs.drop 144).take 16)) ∗
      ptsTo (p + 0xa0#64) .full ((bs.drop 160).take 16)) =
    ptsTo p .full bs := by
  have _ := hp
  simp only [← sepConj_assoc]
  rw [join_pts p (p + 0x20#64) _ _ (by simp [h]) (by simp [h]),
      join_pts p (p + 0x40#64) _ _ (by simp [h]) (by simp [h]),
      join_pts p (p + 0x60#64) _ _ (by simp [h]) (by simp [h]),
      join_pts p (p + 0x80#64) _ _ (by simp [h]) (by simp [h]),
      join_pts p (p + 0xa0#64) _ _ (by simp [h]) (by simp [h])]
  conv => rhs; rw [← chunks11_eq h]
  simp only [List.append_assoc]

/-! ## 2. `sret` Packing Lemma (`pack_tr_ok`) -/

@[expose] def VecProtoChainHeap (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (bufPtr : BitVec 64) (chs : List ProtoChainData) : SepProp :=
  ⌜chs.length ≤ cap ∧ cap < 2 ^ 63 ∧ 104 * cap < 2 ^ 63 ∧
    bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 104 * cap ≤ 2 ^ 64⌝ ∗
  (if cap = 0 then emp
   else ProtoChainSliceOwn block bufPtr .full chs ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * chs.length)) (104 * (cap - chs.length)) ∗
     block bufPtr (104 * cap))

theorem pack_tr_ok {block : BitVec 64 → Nat → SepProp} {sretPtr : BitVec 64}
    (chs : List ProtoChainData) (rcCap : Nat) (rcBuf : BitVec 64)
    (optSc : Option SenderChain) (scBytes104 rkBytes pad4 pqBs : List (BitVec 8))
    (prev : BitVec 32) (selfSession : Bool)
    (pqCap : Nat) (pqBuf : BitVec 64)
    (localPk : PublicKey) (remoteIk : IdentityKey)
    (hsret264 : sretPtr.toNat + 264 ≤ 2 ^ 64)
    (hrcs : ProtoReceiverChainsWf chs)
    (hsc104 : scBytes104.length = 104)
    (hpack_sc : ptsTo (sretPtr + 0x18#64) .full scBytes104 ⊢ OptSenderChainAt (sretPtr + 0x18#64) .full optSc)
    (hrk32 : rkBytes.length = 32) (hpad4 : pad4.length = 4)
    (hpqLe : pqBs.length ≤ pqCap) (hpq63 : pqCap < 2 ^ 63)
    (hpqNe : pqBuf ≠ 0#64) (hpqBnd : pqBuf.toNat + pqCap ≤ 2 ^ 64) :
    let hdr24 := leBytes64 (BitVec.ofNat 64 rcCap) ++
      (leBytes64 rcBuf ++ leBytes64 (BitVec.ofNat 64 chs.length))
    let rsTail152 := scBytes104 ++
      (rkBytes ++ (leBytes64 (BitVec.ofNat 64 (trMaxForwardJumps selfSession)) ++
        (leBytes32 prev ++ pad4)))
    let rs : RatchetState :=
      ⟨bytesToKey32 rkBytes, optSc, chs.filterMap protoReceiverChainDecode?, prev,
        trMaxForwardJumps selfSession⟩
    (ptsTo sretPtr .full (hdr24 ++ rsTail152) ∗
      VecProtoChainHeap block rcCap rcBuf chs ∗
      ptsTo (sretPtr + 0xb0#64) .full (leBytes64 (BitVec.ofNat 64 pqCap) ++ leBytes64 pqBuf) ∗
      ptsTo (sretPtr + 0xc0#64) .full (leBytes64 (BitVec.ofNat 64 pqBs.length)) ∗
      (if pqCap = 0 then emp
       else ptsTo pqBuf .full pqBs ∗
         ptsToUninit (pqBuf + BitVec.ofNat 64 pqBs.length) (pqCap - pqBs.length) ∗
         block pqBuf pqCap) ∗
      ptsTo (sretPtr + 0xc8#64) .full localPk.bytes.toList ∗
      ptsTo (sretPtr + 0xe8#64) .full remoteIk.publicKey.bytes.toList) ⊢
    TripleRatchetResultOwn block sretPtr .full (.ok ⟨rs, pqBs, ⟨localPk⟩, remoteIk⟩) := by
  intro hdr24 rsTail152 rs
  have l64 : ∀ w : BitVec 64, (leBytes64 w).length = 8 := fun _ => rfl
  have l32 : ∀ w : BitVec 32, (leBytes32 w).length = 4 := fun _ => rfl
  have hhdr24 : hdr24.length = 24 := by simp [hdr24]
  have htail152 : rsTail152.length = 152 := by simp [rsTail152, hsc104, hrk32, hpad4]
  have hsret176 : sretPtr.toNat + 176 ≤ 2 ^ 64 := by omega
  have hsret24 : sretPtr.toNat + 24 ≤ 2 ^ 64 := by omega
  have hpq24 : (sretPtr + 0xb0#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have hloc32 : (sretPtr + 0xc8#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have hrem32 : (sretPtr + 0xe8#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  rw [ptsTo_append (addr := sretPtr) (bs1 := hdr24) (bs2 := rsTail152) (by omega), hhdr24]
  dsimp only [hdr24, rsTail152]
  rw [ptsTo_append (addr := sretPtr) (by simp), l64,
      ptsTo_append (addr := sretPtr + 8#64) (by simp), l64,
      ptsTo_append (addr := sretPtr + 24#64) (bs1 := scBytes104)
        (by simp [hsc104, hrk32, hpad4]), hsc104,
      ptsTo_append (addr := (sretPtr + 24#64) + 104#64) (bs1 := rkBytes)
        (by simp [hrk32, hpad4]), hrk32,
      ptsTo_append (addr := ((sretPtr + 24#64) + 104#64) + 32#64)
        (bs1 := leBytes64 (BitVec.ofNat 64 (trMaxForwardJumps selfSession)))
        (by simp [hpad4]), l64,
      ptsTo_append (addr := (((sretPtr + 24#64) + 104#64) + 32#64) + 8#64)
        (bs1 := leBytes32 prev) (by simp [hpad4]), l32]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hvec_rc :
      (ptsTo sretPtr .full (leBytes64 (BitVec.ofNat 64 rcCap)) ∗
        ptsTo (sretPtr + 8#64) .full (leBytes64 rcBuf) ∗
        ptsTo (sretPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 chs.length)) ∗
        VecProtoChainHeap block rcCap rcBuf chs) ⊢
      VecProtoChainOwn block sretPtr .full (rs.receiverChains.map .ofReceiverChain) := by
    dsimp only [rs]
    rw [map_ofReceiverChain_filterMap hrcs]
    dsimp only [VecProtoChainOwn, VecProtoChainHeap, ptsToU64]
    refine Entails.trans ?_ (sepExists_intro _ rcCap)
    refine Entails.trans ?_ (sepExists_intro _ rcBuf)
    simp only [hsret24, true_and, ↓reduceIte]
    sep_frame
  have hvec_pq :
      (ptsTo (sretPtr + 0xb0#64) .full (leBytes64 (BitVec.ofNat 64 pqCap) ++ leBytes64 pqBuf) ∗
        ptsTo (sretPtr + 0xc0#64) .full (leBytes64 (BitVec.ofNat 64 pqBs.length)) ∗
        (if pqCap = 0 then emp
         else ptsTo pqBuf .full pqBs ∗
           ptsToUninit (pqBuf + BitVec.ofNat 64 pqBs.length) (pqCap - pqBs.length) ∗
           block pqBuf pqCap)) ⊢
      RustVecU8Own block (sretPtr + 0xb0#64) .full pqBs := by
    rw [← ptsToU64_pair_eq (sretPtr + 0xb0#64)]
    dsimp only [RustVecU8Own, ptsToU64]
    refine Entails.trans ?_ (sepExists_intro _ pqCap)
    refine Entails.trans ?_ (sepExists_intro _ pqBuf)
    simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte]
    rw [pure_eq_emp ⟨hpq24, hpqLe, hpq63, hpqNe, hpqBnd⟩, emp_sepConj]
    sep_frame
  dsimp only [TripleRatchetResultOwn, TripleRatchetOwn, RatchetStateOwn,
    IdentityKeyAt, PublicKeyAt, ptsToU64, ptsToU32, rs]
  rw [pure_eq_emp hsret264, emp_sepConj, keyToBytes32_bytesToKey32 hrk32,
      pure_eq_emp hloc32, emp_sepConj, pure_eq_emp hrem32, emp_sepConj]
  refine Entails.trans ?_ (Carbon.sepConj_mono_left _ (sepExists_intro _ pad4))
  rw [pure_eq_emp ⟨hsret176, hpad4⟩, emp_sepConj]
  simp only [BitVec.ofNat, OfNat.ofNat]
  sep_rw [hpack_sc]
  sep_rw [hvec_rc]
  sep_rw [hvec_pq]
  sep_frame

/-! ## 3. Framed `<= 29`-Insn Steps for `+0x3f0 .. +0x520` (`.ok (some remoteIk)`) -/

private theorem list_len14_expand {bs : List (BitVec 8)} (h : bs.length = 14) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13,
      bs = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13] := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6,
    _ | ⟨b7, _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at h
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, rfl⟩

private theorem w64_take8 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (rest : List (BitVec 8)) :
    word64OfBytesLE (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) 0 =
      word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0 := by
  dsimp only [word64OfBytesLE, word32OfBytesLE, word16OfBytesLE,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ]

private theorem join_spe_slot40 (sp addr9 : BitVec 64) {tail32 : List (BitVec 8)}
    (htail32 : tail32.length = 32) :
    (ptsTo (sp + 0x150#64) .full (leBytes64 (speTagBaseWord + BitVec.ofNat 64 20) ++ leBytes64 addr9) ∗
      ptsTo (sp + 0x160#64) .full tail32) ⊢
    ∃ₛ pl40 : List (BitVec 8), ⌜pl40.length = 40⌝ ∗
      ptsToU64 (sp + 0x150#64) .full (speTagBaseWord + BitVec.ofNat 64 20) ∗
      ptsTo (sp + 0x158#64) .full pl40 := by
  have hp1 := (ptsToU64_pair_eq (sp + 0x150#64)
    (speTagBaseWord + BitVec.ofNat 64 20) addr9).symm
  rw [show (sp + 0x150#64) + 8#64 = sp + 0x158#64 by bv_omega] at hp1
  dsimp only [ptsToU64] at hp1 ⊢
  have hp2 := (ptsTo_append (addr := sp + 0x158#64) (dq := .full)
    (bs1 := leBytes64 addr9) (bs2 := tail32) (by simp [htail32])).symm
  rw [show (leBytes64 addr9).length = 8 from rfl,
    show (sp + 0x158#64) + BitVec.ofNat 64 8 = sp + 0x160#64 by bv_omega] at hp2
  rw [hp1, sepConj_assoc, hp2]
  refine Entails.trans ?_ (sepExists_intro _ (leBytes64 addr9 ++ tail32))
  rw [pure_eq_emp (by simp [htail32] : (leBytes64 addr9 ++ tail32).length = 40), emp_sepConj]
  exact Entails.rfl

set_option maxHeartbeats 400000 in
private theorem tr_step_3f0_to_43c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (sp : BitVec 64)
    (rk0 rk1 rk2 rk3 rk4 rk5 rk6 rk7 rk8 rk9 rk10 rk11 rk12 rk13 rk14 rk15
     rk16 rk17 rk18 rk19 rk20 rk21 rk22 rk23 rk24 rk25 rk26 rk27 rk28 rk29 rk30 rk31 : BitVec 8)
    (pad14 : List (BitVec 8)) (dead : SepProp)
    (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded trFromSessionStateAtom pl)
    (hsp_al : sp.toNat % 16 = 0)
    (hpad14 : pad14.length = 14)
    (e_sp : rb.sp = sp) (e_29 : rb.x29 = sp + 0x190#64)
    (e_23 : rb.x23 = sp + 0x138#64)
    (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ (r43c : MachineRegs) (pl40 : List (BitVec 8)),
      pl40.length = 40 →
      r43c.sp = sp → r43c.x29 = sp + 0x190#64 →
      r43c.x19 = rb.x19 → r43c.x20 = rb.x20 → r43c.x21 = rb.x21 →
      r43c.x24 = rb.x24 → r43c.x25 = rb.x25 → r43c.x26 = rb.x26 →
      r43c.x27 = rb.x27 → r43c.x28 = rb.x28 →
      r43c.x10 = word64OfBytesLE [rk6, rk7, rk8, rk9, rk10, rk11, rk12, rk13] 0 →
      r43c.x12 = word64OfBytesLE [rk14, rk15, rk16, rk17, rk18, rk19, rk20, rk21] 0 →
      SimdCsEq rb0 r43c →
      Reaches onExit (pl.atomAddr trFromSessionStateAtom.id + 0x43c#64)
        (ctx ∗ regsOwn r43c ∗
          ptsTo (sp + 0xe8#64) .full [rk0, rk1, rk2, rk3] ∗
          ptsTo (sp + 0xec#64) .full [rk4, rk5] ∗
          ptsTo (sp + 0x138#64) .full [rk22, rk23, rk24, rk25, rk26, rk27, rk28, rk29] ∗
          ptsTo (sp + 0x140#64) .full [rk30, rk31] ∗
          ptsToU64 (sp + 0x150#64) .full (speTagBaseWord + BitVec.ofNat 64 20) ∗
          ptsTo (sp + 0x158#64) .full pl40 ∗
          dead) post) :
    Reaches onExit (pl.atomAddr trFromSessionStateAtom.id + 0x3f0#64)
      (ctx ∗ regsOwn rb ∗
        ptsToUninit (sp + 0xe8#64) 4 ∗
        ptsToUninit (sp + 0xec#64) 2 ∗
        ptsToUninit (sp + 0x138#64) 8 ∗
        ptsToUninit (sp + 0x140#64) 2 ∗
        ptsTo (sp + 0x150#64) .full
          ([0#8, 1#8, rk0, rk1, rk2, rk3, rk4, rk5, rk6, rk7, rk8, rk9, rk10, rk11, rk12, rk13,
            rk14, rk15, rk16, rk17, rk18, rk19, rk20, rk21, rk22, rk23, rk24, rk25, rk26, rk27,
            rk28, rk29, rk30, rk31] ++ pad14) ∗
        dead) post := by
  have _ := hsp_al
  rcases list_len14_expand hpad14 with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
  dsimp only [List.cons_append, List.nil_append]
  have hr : rb = { rb with sp := sp, x29 := sp + 0x190#64, x23 := sp + 0x138#64 } := by
    cases rb; dsimp only at e_sp e_29 e_23 ⊢; rw [e_sp, e_29, e_23]
  rw [hr]
  have hoff420 :
      sp + 0x190#64 - 0xa8#64 = sp + 0xe8#64 ∧
      sp + 0x190#64 - 0xa4#64 = sp + 0xec#64 ∧
      sp + 0x190#64 - 0x58#64 = sp + 0x138#64 ∧
      sp + 0x190#64 - 0x50#64 = sp + 0x140#64 ∧
      sp + 0x190#64 - 0x40#64 = sp + 0x150#64 :=
    ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩
  sym_chunk_steps (latch := false) to 0x420
  conv in (ptsTo (sp + 0x150#64) .full _) =>
    arg 3
    dsimp only [Carbon.Pure.readSlice, Carbon.Pure.writeSlice, List.length_cons, List.length_nil,
      List.drop, List.take, List.cons_append, List.nil_append]
  sym_steps to 0x434
  refine reaches_forget_ptsTo (sp + 0x150#64) 48 (by sep_frame; exact Entails.rfl) (by simp) ?_
  rw [ptsToUninit_add (addr := sp + 0x150#64) (m := 16) (n := 32) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_mat_uninit (sp + 0x160#64) 32 (by sep_frame; exact Entails.rfl)
    fun tail32 htail32 => ?_
  sym_step
  sym_branch _htbz
  conv in (regsOwn _) => dsimp only [Carbon.Pure.readSlice, List.drop, List.take]
  conv in (ptsTo (sp + 0xe8#64) .full _) => dsimp only [Carbon.Pure.readSlice, List.drop, List.take]
  conv in (ptsTo (sp + 0xec#64) .full _) => dsimp only [Carbon.Pure.readSlice, List.drop, List.take]
  conv in (ptsTo (sp + 0x138#64) .full _) => dsimp only [Carbon.Pure.readSlice, List.drop, List.take]
  conv in (ptsTo (sp + 0x140#64) .full _) => dsimp only [Carbon.Pure.readSlice, List.drop, List.take]
  simp only [trunc16_zext64, le16_w16, le32_w32, le64_w64, w64_off8]
  have htag20 : (0x8000000000000014#64 : BitVec 64) = speTagBaseWord + BitVec.ofNat 64 20 := rfl
  rw [htag20]
  sep_rw [fun addr9 => join_spe_slot40 sp addr9 htail32]
  sym_open_inv as ⟨pl40, hpl40⟩
  sym_bind_regs r43c
  exact Reaches.mono_pre (by sep_frame)
    (hk r43c pl40 hpl40 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (w64_take8 rk14 rk15 rk16 rk17 rk18 rk19 rk20 rk21
        [rk22, rk23, rk24, rk25, rk26, rk27, rk28, rk29])
      (simdCsEq_v8_15 hsimd))

set_option maxHeartbeats 240000 in
theorem tr_step_3f0_to_468 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (sp : BitVec 64) (reqStack : Nat)
    (lk0 lk1 lk2 lk3 lk4 lk5 lk6 lk7 lk8 lk9 lk10 lk11 lk12 lk13 lk14 : BitVec 8)
    (rk0 rk1 rk2 rk3 rk4 rk5 rk6 rk7 rk8 rk9 rk10 rk11 rk12 rk13 rk14 rk15
     rk16 rk17 rk18 rk19 rk20 rk21 rk22 rk23 rk24 rk25 rk26 rk27 rk28 rk29 rk30 rk31 : BitVec 8)
    (pad14 : List (BitVec 8)) (dead : SepProp)
    (rb0 rb : MachineRegs)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded trFromSessionStateAtom pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hsp_al : sp.toNat % 16 = 0)
    (hsp_bound : sp.toNat + 496 ≤ 2 ^ 64)
    (hstack32 : 32 ≤ reqStack - 496)
    (hpad14 : pad14.length = 14)
    (e_sp : rb.sp = sp) (e_29 : rb.x29 = sp + 0x190#64)
    (e_19 : rb.x19 = rb0.x8) (e_20 : rb.x20 = rb.x20)
    (e_21 : rb.x21 = BitVec.zeroExtend 64 lk7)
    (e_23 : rb.x23 = sp + 0x138#64)
    (e_24 : rb.x24 = BitVec.zeroExtend 64 (word16OfBytesLE [lk13, lk14] 0))
    (e_25 : rb.x25 = BitVec.zeroExtend 64 (word32OfBytesLE [lk0, lk1, lk2, lk3] 0))
    (e_26 : rb.x26 = BitVec.zeroExtend 64 lk8)
    (e_27 : rb.x27 = BitVec.zeroExtend 64 (word16OfBytesLE [lk4, lk5] 0))
    (e_28 : rb.x28 = BitVec.zeroExtend 64 (word32OfBytesLE [lk9, lk10, lk11, lk12] 0))
    (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r468 : MachineRegs,
      r468.sp = sp → r468.x29 = sp + 0x190#64 →
      r468.x19 = rb0.x8 → r468.x20 = rb.x20 →
      r468.x21 = word64OfBytesLE [rk14, rk15, rk16, rk17, rk18, rk19, rk20, rk21] 0 →
      r468.x22 = word64OfBytesLE [rk6, rk7, rk8, rk9, rk10, rk11, rk12, rk13] 0 →
      r468.x23 = word64OfBytesLE [lk0, lk1, lk2, lk3, lk4, lk5, lk6, 0#8] 0 →
      r468.x26 = word64OfBytesLE [lk7, lk8, lk9, lk10, lk11, lk12, lk13, lk14] 0 →
      SimdCsEq rb0 r468 →
      Reaches onExit (pl.atomAddr trFromSessionStateAtom.id + 0x468#64)
        (ctx ∗ regsOwn r468 ∗ StackBelow sp (reqStack - 496) ∗
          ptsTo (sp + 0x0c#64) .full [lk6, 0#8, 0#8, 0#8] ∗
          ptsTo (sp + 0xe8#64) .full [rk0, rk1, rk2, rk3] ∗
          ptsTo (sp + 0xec#64) .full [rk4, rk5] ∗
          ptsTo (sp + 0x138#64) .full [rk22, rk23, rk24, rk25, rk26, rk27, rk28, rk29] ∗
          ptsTo (sp + 0x140#64) .full [rk30, rk31] ∗
          ptsToUninit (sp + 0x150#64) 48 ∗
          dead) post) :
    Reaches onExit (pl.atomAddr trFromSessionStateAtom.id + 0x3f0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp (reqStack - 496) ∗
        ptsTo (sp + 0x0c#64) .full [lk6, 0#8, 0#8, 0#8] ∗
        ptsToUninit (sp + 0xe8#64) 4 ∗
        ptsToUninit (sp + 0xec#64) 2 ∗
        ptsToUninit (sp + 0x138#64) 8 ∗
        ptsToUninit (sp + 0x140#64) 2 ∗
        ptsTo (sp + 0x150#64) .full
          ([0#8, 1#8, rk0, rk1, rk2, rk3, rk4, rk5, rk6, rk7, rk8, rk9, rk10, rk11, rk12, rk13,
            rk14, rk15, rk16, rk17, rk18, rk19, rk20, rk21, rk22, rk23, rk24, rk25, rk26, rk27,
            rk28, rk29, rk30, rk31] ++ pad14) ∗
        dead) post := by
  have _ := e_20
  have hv464 := hpl.no_veneers trFromSessionStateAtom.id 0x464
  let dead43c : SepProp :=
    StackBelow sp (reqStack - 496) ∗
    ptsTo (sp + 0x0c#64) .full [lk6, 0#8, 0#8, 0#8] ∗
    dead
  refine Reaches.mono_pre (by dsimp only [dead43c]; sep_frame)
    (tr_step_3f0_to_43c sp
      rk0 rk1 rk2 rk3 rk4 rk5 rk6 rk7 rk8 rk9 rk10 rk11 rk12 rk13 rk14 rk15
      rk16 rk17 rk18 rk19 rk20 rk21 rk22 rk23 rk24 rk25 rk26 rk27 rk28 rk29 rk30 rk31
      pad14 dead43c rb0 rb hcode hsp_al hpad14 e_sp e_29 e_23 hsimd
      fun r43c pl40 hpl40 a_sp a_29 a_19 a_20 a_21 a_24 a_25 a_26 a_27 a_28 a_10 a_12 hsimdA => ?_)
  dsimp only [dead43c]
  have hr43c : r43c =
      { r43c with
        sp := sp, x29 := sp + 0x190#64, x19 := rb0.x8, x20 := rb.x20
        x10 := word64OfBytesLE [rk6, rk7, rk8, rk9, rk10, rk11, rk12, rk13] 0
        x12 := word64OfBytesLE [rk14, rk15, rk16, rk17, rk18, rk19, rk20, rk21] 0
        x21 := BitVec.zeroExtend 64 lk7
        x24 := BitVec.zeroExtend 64 (word16OfBytesLE [lk13, lk14] 0)
        x25 := BitVec.zeroExtend 64 (word32OfBytesLE [lk0, lk1, lk2, lk3] 0)
        x26 := BitVec.zeroExtend 64 lk8
        x27 := BitVec.zeroExtend 64 (word16OfBytesLE [lk4, lk5] 0)
        x28 := BitVec.zeroExtend 64 (word32OfBytesLE [lk9, lk10, lk11, lk12] 0) } := by
    have e19' := a_19.trans e_19
    have e21' := a_21.trans e_21
    have e24' := a_24.trans e_24
    have e25' := a_25.trans e_25
    have e26' := a_26.trans e_26
    have e27' := a_27.trans e_27
    have e28' := a_28.trans e_28
    cases r43c
    dsimp only at a_sp a_29 e19' a_20 a_10 a_12 e21' e24' e25' e26' e27' e28' ⊢
    rw [a_sp, a_29, e19', a_20, a_10, a_12, e21', e24', e25', e26', e27', e28']
  rw [hr43c]
  sym_steps to 0x464
  rw [show sp + 0x190#64 - 0x40#64 = sp + 0x150#64 by bv_omega]
  have htag20_le : 20 ≤ 27 := by decide
  have htag20_cp : DefsLayout.isSpeCopyTag 20 = true := by decide
  sym_bind_regs rPreDr
  have hsPreDr : SimdCsEq rb0 rPreDr := simdCsEq_v8_15 hsimdA
  sym_call (drop_glue_spe_copy_le27_atom_ok (sp + 0x150#64) 20 pl40 hdrop)
  have hcs := ‹CalleeSavedPreserved _ _›
  have hsimd_dr := simdCsEq_step hsPreDr hcs
  sym_bind_regs rRet
  exact Reaches.mono_pre (by sep_frame)
    (hk rRet rfl rfl rfl rfl rfl rfl
      (tr_pack_lk0_6 lk0 lk1 lk2 lk3 lk4 lk5 lk6)
      (tr_pack_lk7_14 lk7 lk8 lk9 lk10 lk11 lk12 lk13 lk14)
      (simdCsEq_v8_15 hsimd_dr))

set_option maxHeartbeats 240000 in
theorem tr_step_468_to_4c4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (sp sretPtr pqBuf : BitVec 64) (pqLen pqCap : Nat)
    (c0 c4 c5 c6 c7 c8 c9 c10 : List (BitVec 8))
    (lk0 lk1 lk2 lk3 lk4 lk5 lk6 : BitVec 8)
    (rk0 rk1 rk2 rk3 rk4 rk5 rk22 rk23 rk24 rk25 rk26 rk27 rk28 rk29 rk30 rk31 : BitVec 8)
    (dead : SepProp) (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded trFromSessionStateAtom pl)
    (hc0 : c0.length = 16) (hc4 : c4.length = 16) (hc5 : c5.length = 16) (hc6 : c6.length = 16)
    (hc7 : c7.length = 16) (hc8 : c8.length = 16) (hc9 : c9.length = 16) (hc10 : c10.length = 16)
    (hsp_al : sp.toNat % 16 = 0) (hsret_al : sretPtr.toNat % 8 = 0)
    (e_sp : rb.sp = sp) (e_29 : rb.x29 = sp + 0x190#64)
    (e_19 : rb.x19 = sretPtr) (e_20 : rb.x20 = BitVec.ofNat 64 pqCap)
    (e_23 : rb.x23 = word64OfBytesLE [lk0, lk1, lk2, lk3, lk4, lk5, lk6, 0#8] 0)
    (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ r4c4 : MachineRegs,
      r4c4.sp = sp → r4c4.x29 = sp + 0x190#64 →
      r4c4.x19 = sretPtr → r4c4.x20 = BitVec.ofNat 64 pqCap →
      r4c4.x21 = rb.x21 → r4c4.x22 = rb.x22 →
      r4c4.x23 = word64OfBytesLE [lk0, lk1, lk2, lk3, lk4, lk5, lk6, 0#8] 0 →
      r4c4.x26 = rb.x26 →
      r4c4.x8 = pqBuf →
      r4c4.x9 = (word64OfBytesLE [lk0, lk1, lk2, lk3, lk4, lk5, lk6, 0#8] 0) >>> 32 →
      r4c4.simd.v0 = word128OfBytesLE c6 0 →
      r4c4.simd.v1 = word128OfBytesLE c0 0 →
      r4c4.simd.v2 = word128OfBytesLE c7 0 →
      SimdCsEq rb0 r4c4 →
      Reaches onExit (pl.atomAddr trFromSessionStateAtom.id + 0x4c4#64)
        (ctx ∗ regsOwn r4c4 ∗
          ptsTo (sp + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 pqLen) ++ leBytes64 pqBuf) ∗
          ptsTo (sp + 0x28#64) .full c0 ∗
          ptsTo (sp + 0x68#64) .full c4 ∗
          ptsTo (sp + 0x78#64) .full c5 ∗
          ptsTo (sp + 0x88#64) .full c6 ∗
          ptsTo (sp + 0x98#64) .full c7 ∗
          ptsTo (sp + 0xa8#64) .full c8 ∗
          ptsTo (sp + 0xb8#64) .full c9 ∗
          ptsTo (sp + 0xc8#64) .full c10 ∗
          ptsTo (sp + 0xe8#64) .full [rk0, rk1, rk2, rk3] ∗
          ptsTo (sp + 0xec#64) .full [rk4, rk5] ∗
          ptsTo (sp + 0x138#64) .full [rk22, rk23, rk24, rk25, rk26, rk27, rk28, rk29] ∗
          ptsTo (sp + 0x140#64) .full [rk30, rk31] ∗
          ptsTo (sp + 0x150#64) .full [rk22, rk23, rk24, rk25, rk26, rk27, rk28, rk29] ∗
          ptsTo (sp + 0x158#64) .full [rk30, rk31] ∗
          ptsTo (sretPtr + 0x40#64) .full (c4 ++ c5) ∗
          ptsTo (sretPtr + 0x80#64) .full (c8 ++ c9) ∗
          ptsTo (sretPtr + 0xa0#64) .full c10 ∗
          ptsTo (sretPtr + 0xc0#64) .full (leBytes64 (BitVec.ofNat 64 pqLen)) ∗
          ptsTo (sretPtr + 0xc8#64) .full [lk0, lk1, lk2, lk3] ∗
          ptsTo (sretPtr + 0xe8#64) .full [rk0, rk1, rk2, rk3] ∗
          ptsTo (sretPtr + 0xec#64) .full [rk4, rk5] ∗
          dead) post) :
    Reaches onExit (pl.atomAddr trFromSessionStateAtom.id + 0x468#64)
      (ctx ∗ regsOwn rb ∗
        ptsTo (sp + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 pqLen) ++ leBytes64 pqBuf) ∗
        ptsTo (sp + 0x28#64) .full c0 ∗
        ptsTo (sp + 0x68#64) .full c4 ∗
        ptsTo (sp + 0x78#64) .full c5 ∗
        ptsTo (sp + 0x88#64) .full c6 ∗
        ptsTo (sp + 0x98#64) .full c7 ∗
        ptsTo (sp + 0xa8#64) .full c8 ∗
        ptsTo (sp + 0xb8#64) .full c9 ∗
        ptsTo (sp + 0xc8#64) .full c10 ∗
        ptsTo (sp + 0xe8#64) .full [rk0, rk1, rk2, rk3] ∗
        ptsTo (sp + 0xec#64) .full [rk4, rk5] ∗
        ptsTo (sp + 0x138#64) .full [rk22, rk23, rk24, rk25, rk26, rk27, rk28, rk29] ∗
        ptsTo (sp + 0x140#64) .full [rk30, rk31] ∗
        ptsToUninit (sp + 0x150#64) 8 ∗
        ptsToUninit (sp + 0x158#64) 2 ∗
        ptsToUninit (sretPtr + 0x40#64) 32 ∗
        ptsToUninit (sretPtr + 0x80#64) 32 ∗
        ptsToUninit (sretPtr + 0xa0#64) 16 ∗
        ptsToUninit (sretPtr + 0xc0#64) 8 ∗
        ptsToUninit (sretPtr + 0xc8#64) 4 ∗
        ptsToUninit (sretPtr + 0xe8#64) 4 ∗
        ptsToUninit (sretPtr + 0xec#64) 2 ∗
        dead) post := by
  have _ := hsret_al
  have hr : rb =
      { rb with
        sp := sp, x29 := sp + 0x190#64, x19 := sretPtr
        x20 := BitVec.ofNat 64 pqCap
        x23 := word64OfBytesLE [lk0, lk1, lk2, lk3, lk4, lk5, lk6, 0#8] 0 } := by
    cases rb; dsimp only at e_sp e_29 e_19 e_20 e_23 ⊢
    rw [e_sp, e_29, e_19, e_20, e_23]
  rw [hr]
  sym_steps to 0x4c4
  simp only [trunc16_zext64, le16_w16, le32_w32, le64_w64,
    le32_trunc32_w64,
    le128_w128_exact hc4, le128_w128_exact hc5,
    le128_w128_exact hc8, le128_w128_exact hc9, le128_w128_exact hc10]
  sym_bind_regs r4c4
  exact Reaches.mono_pre (by sep_frame)
    (hk r4c4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))

end LibsignalBinary.Proofs.Protocol.TripleRatchet11a
