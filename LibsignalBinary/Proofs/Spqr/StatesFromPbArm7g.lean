/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbEntry -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbArm7a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbArm7b -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import LibsignalBinary.Proofs.Spqr.StatesFromPbReloc
import LibsignalBinary.Proofs.Spqr.StatesFromPbSlice
import LibsignalBinary.Proofs.Spqr.StatesFromPbOk
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm7c
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm7d
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm7e
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm7f

/-!
# SPQR v1.6.0 `States::from_pb` Arm 7 Post-`PolyEncoder` Stage (`StatesFromPbArm7g`)

Part of the [SPQR](.)
verification of `States::from_pb` Jump-Table Arm `7` (`ct1Sampled`, entry `0x0404`):
`arm7_after_enc_0e68` (`0x0e68..0x0e7c` & `0x1c50..0x1cd4 -> arm7_ok_1cd8` / `arm7_err_2914` /
`arm7_drop_uc_1b54` / `arm7_drop_uc_1b60`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm7g

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  emp_sepConj sepConj_assoc sepExists_sepConj_left sepExists_sepConj_right
  ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
)
open Carbon.Pure (readSlice writeSlice readSlice_length)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  PolyEncoder PolyDecoder PolynomialError PolynomialDecoder V1State States
  spqrPolyApi spqrAuthApi pbToProtoPolyDecoder
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1Sent)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (polyDecoderFromPb_isOk)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  PolyEncoderFromPbOutOwn polyErrTagByte
  polyDecoderFromPbCallSpec_frameX16 polyDecoderFromPbCallSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  statesFromPbAtom SpqrStatesFromPbPlacement SpqrStatesFromPbDeps
  add_ofNat_bound ofNat64_ne_nicheMinus1
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (
  reaches_bupd_in reaches_rw_in reaches_merge_uninit_in jump_join forget_u64
  cbnz_ne_zero cbnz_zero_of_lt cmn_minus1_beq_iff reclaim_ite_buf
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (
  CsStatesFrame StatesCalleeSavedSlots StatesPostGoal
  optDecPhys optDecSlots statesFromPbPhysNeed statesFromPbSlotsNeed statesSubStackNeed
  csStatesFrame_step csStatesFrame_call
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (
  polyEncTag64 unpack_polyEncoderTag64 repack_protoPolyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbSlice (
  shiftStatesAt shiftStatesAt_addr flatMap_leBytes32_len statesCodeAtomLoaded_subslice
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (readSlice_adj_append)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (ArmEntryBounds materialize_bytes_in)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm7a (Arm7DecOpenOwn bupd_uninit_pts bupd_uninit_pair)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm7b (
  Arm7UcDropBuf Arm7StackUcSlots arm7_drop_uc_1b60 arm7_drop_uc_1b54
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm7c (writeSlice_0_then_15_of_23)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm7d (arm7_ok_1cd8)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm7e (arm7_err_2914)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm7f (getD0_singleton_of_len1)

attribute [local simp]
  polyDecoderFromPbCallSpec_frameX16 polyDecoderFromPbCallSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30

/-! ## 1. Subslice `CodeAtom`s & `24`-Byte Unaligned Copy Combinators -/

private def arm7AfterEncHdrWords : List (BitVec 32) :=
  [0xf943bbf4#32, 0xf1000a9f#32, 0x54006f01#32, 0xf94017e1#32, 0xb50066e1#32, 0x14000339#32]

private def arm7AfterEncHdrAtom : CodeAtom :=
  { id := { unit := "_spqr_arm7EncHdr", idx := 0 }, align := 4,
    bytes := arm7AfterEncHdrWords.flatMap leBytes32, relocs := [] }

set_option maxRecDepth 65536 in
private theorem codeAtomLoaded_arm7AfterEncHdr {pl : LinkPlacement} :
    CodeAtomLoaded statesFromPbAtom pl ⊢ CodeAtomLoaded arm7AfterEncHdrAtom (shiftStatesAt pl 0x0e68#64) :=
  statesCodeAtomLoaded_subslice (off := 0x0e68) (nw := 6) (by omega) rfl rfl
    (flatMap_leBytes32_len arm7AfterEncHdrWords) (by decide) (by omega) (by decide)

private def arm7RelocEnc1Words : List (BitVec 32) :=
  [0x3cc69320#32, 0xf943c7e8#32, 0x52802e02#32, 0xf90067fb#32, 0x395de3fb#32, 0x3d80e7e0#32,
   0xf803f2e8#32, 0x911603e8#32, 0x910d83f7#32, 0x91008100#32, 0x911dc3e8#32, 0x91008101#32]

private def arm7RelocEnc1Atom : CodeAtom :=
  { id := { unit := "_spqr_arm7Reloc1", idx := 0 }, align := 4,
    bytes := arm7RelocEnc1Words.flatMap leBytes32, relocs := [] }

set_option maxRecDepth 65536 in
private theorem codeAtomLoaded_arm7RelocEnc1 {pl : LinkPlacement} :
    CodeAtomLoaded statesFromPbAtom pl ⊢ CodeAtomLoaded arm7RelocEnc1Atom (shiftStatesAt pl 0x1c50#64) :=
  statesCodeAtomLoaded_subslice (off := 0x1c50) (nw := 12) (by omega) rfl rfl
    (flatMap_leBytes32_len arm7RelocEnc1Words) (by decide) (by omega) (by decide)

private def arm7RelocEnc2Words : List (BitVec 32) :=
  [0x3dc0e7e0#32, 0xf843f2e8#32, 0xb10006df#32, 0x911403e9#32, 0xf902c3f4#32,
   0x391623fb#32, 0x3c889120#32, 0xf902cfe8#32, 0x54006380#32, 0x39430388#32,
   0x3ccc1380#32, 0x911dc3e0#32, 0x911d23e1#32, 0xf903a7f6#32, 0x911dc3f6#32,
   0x391d43e8#32, 0xa94d2788#32, 0x3c841320#32, 0xf903b3e8#32, 0xf903b7e9#32]

private def arm7RelocEnc2Atom : CodeAtom :=
  { id := { unit := "_spqr_arm7Reloc2", idx := 0 }, align := 4,
    bytes := arm7RelocEnc2Words.flatMap leBytes32, relocs := [] }

set_option maxRecDepth 65536 in
private theorem codeAtomLoaded_arm7RelocEnc2 {pl : LinkPlacement} :
    CodeAtomLoaded statesFromPbAtom pl ⊢ CodeAtomLoaded arm7RelocEnc2Atom (shiftStatesAt pl 0x1c84#64) :=
  statesCodeAtomLoaded_subslice (off := 0x1c84) (nw := 20) (by omega) rfl rfl
    (flatMap_leBytes32_len arm7RelocEnc2Words) (by decide) (by omega) (by decide)

theorem zext64_trunc8 (b : BitVec 8) :
    (BitVec.zeroExtend 64 b).truncate 8 = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

theorem writeSlice_b0_q1_x16_of_24 (b24 : List (BitVec 8)) (b0 : BitVec 8)
    (s16 s8 : List (BitVec 8)) (hb : b24.length = 24) (h16 : s16.length = 16) (h8 : s8.length = 8) :
    writeSlice (writeSlice (writeSlice b24 0 [b0]) 1 s16) 16 s8 = [b0] ++ s16.take 15 ++ s8 := by
  have hm : writeSlice (writeSlice b24 0 [b0]) 1 s16 = [b0] ++ s16 ++ (b24.drop 1).drop 16 := by
    simp [writeSlice, h16]
  have hmlen : ([b0] ++ s16 ++ (b24.drop 1).drop 16).length = 24 := by
    simp [List.length_drop, hb, h16]
  rw [hm]; unfold writeSlice
  rw [h8, show 16 + 8 = 24 from rfl,
    List.drop_of_length_le (l := [b0] ++ s16 ++ (b24.drop 1).drop 16) (i := 24) (by omega),
    List.append_nil]
  have ht16 : ([b0] ++ s16 ++ (b24.drop 1).drop 16).take 16 = [b0] ++ s16.take 15 := by
    rw [List.take_append_of_le_length (by simp [h16]),
      show (16 : Nat) = 1 + 15 from rfl, List.take_add]
    simp
  rw [ht16]

theorem copy24_from_src (b24 src : List (BitVec 8)) (hb : b24.length = 24) (hsrc : 24 ≤ src.length) :
    writeSlice
      (writeSlice
        (writeSlice b24 0 [(BitVec.zeroExtend 64 ((readSlice src 0 1).getD 0 0#8)).truncate 8])
        1 (leBytes128 (word128OfBytesLE (readSlice src 1 16) 0)))
      16 (leBytes64 (word64OfBytesLE (readSlice src 16 8) 0)) = src.take 24 := by
  rw [zext64_trunc8,
    writeSlice_b0_q1_x16_of_24 b24 _ _ _ hb (by simp) (by simp)]
  have hb0 : [(readSlice src 0 1).getD 0 0#8] = readSlice src 0 1 :=
    getD0_singleton_of_len1 _ (readSlice_length (by omega))
  have hs16 : leBytes128 (word128OfBytesLE (readSlice src 1 16) 0) = readSlice src 1 16 := by
    rw [Carbon.Pure.leBytes128_word128OfBytesLE (by rw [readSlice_length (by omega)]),
      List.drop_zero, List.take_of_length_le (by rw [readSlice_length (by omega)])]
  have hs15 : (readSlice src 1 16).take 15 = readSlice src 1 15 := by
    simp [readSlice, List.take_take]
  have hs8 : leBytes64 (word64OfBytesLE (readSlice src 16 8) 0) = readSlice src 16 8 := by
    rw [Carbon.Pure.leBytes64_word64OfBytesLE (by rw [readSlice_length (by omega)]),
      List.drop_zero, List.take_of_length_le (by rw [readSlice_length (by omega)])]
  rw [hb0, hs16, hs15, hs8, readSlice_adj_append src 0 1 15 (by omega),
    readSlice_adj_append src 0 16 8 (by omega)]
  simp [readSlice]

private theorem copy23_to_390 (b23 enc392 : List (BitVec 8))
    (hb : b23.length = 23) (henc : enc392.length = 392) :
    writeSlice
      (writeSlice b23 0 (leBytes128 (word128OfBytesLE (readSlice enc392 1 16) 0)))
      15 (leBytes64 (word64OfBytesLE (readSlice enc392 16 8) 0)) = readSlice enc392 1 23 := by
  rw [writeSlice_0_then_15_of_23 b23 _ _ hb (by simp) (by simp)]
  have hs16 : leBytes128 (word128OfBytesLE (readSlice enc392 1 16) 0) = readSlice enc392 1 16 := by
    rw [Carbon.Pure.leBytes128_word128OfBytesLE (by rw [readSlice_length (by omega)]),
      List.drop_zero, List.take_of_length_le (by rw [readSlice_length (by omega)])]
  have hs15 : (readSlice enc392 1 16).take 15 = readSlice enc392 1 15 := by
    simp [readSlice, List.take_take]
  have hs8 : leBytes64 (word64OfBytesLE (readSlice enc392 16 8) 0) = readSlice enc392 16 8 := by
    rw [Carbon.Pure.leBytes64_word64OfBytesLE (by rw [readSlice_length (by omega)]),
      List.drop_zero, List.take_of_length_le (by rw [readSlice_length (by omega)])]
  rw [hs16, hs15, hs8, readSlice_adj_append enc392 1 15 8 (by omega)]

private theorem copy24_from_s23 (b24 enc392 : List (BitVec 8))
    (hb : b24.length = 24) (henc : enc392.length = 392) :
    let s23 := readSlice enc392 1 23
    writeSlice
      (writeSlice
        (writeSlice b24 0 [(BitVec.zeroExtend 64 ((readSlice enc392 0 1).getD 0 0#8)).truncate 8])
        1 (leBytes128 (word128OfBytesLE (readSlice s23 0 16) 0)))
      16 (leBytes64 (word64OfBytesLE (readSlice s23 15 8) 0)) = enc392.take 24 := by
  intro s23
  have h16 : readSlice s23 0 16 = readSlice enc392 1 16 := by
    simp [s23, readSlice, List.take_take]
  have h8 : readSlice s23 15 8 = readSlice enc392 16 8 := by
    simp [s23, readSlice, List.drop_take, List.take_take]
  rw [h16, h8]
  exact copy24_from_src b24 enc392 hb (by omega)

private theorem word64_append_0 (xs ys : List (BitVec 8)) (h : xs.length = 8) :
    word64OfBytesLE (xs ++ ys) 0 = word64OfBytesLE xs 0 := by
  rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try simp at h
  rfl

private theorem word64_append_8 (xs ys : List (BitVec 8)) (h : xs.length = 8) :
    word64OfBytesLE (xs ++ ys) 8 = word64OfBytesLE ys 0 := by
  rcases xs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try simp at h
  rfl

private theorem word64_rs16_0 (bs : List (BitVec 8)) (h : bs.length = 32) :
    word64OfBytesLE (readSlice bs 16 16) 0 = word64OfBytesLE (readSlice bs 16 8) 0 := by
  rw [← readSlice_adj_append bs 16 8 8 (by omega)]
  exact word64_append_0 _ _ (readSlice_length (by omega))

private theorem leBytes64_word64_rs16_8 (bs : List (BitVec 8)) (h : bs.length = 32) :
    leBytes64 (word64OfBytesLE (readSlice bs 16 16) 8) = bs.drop 24 := by
  rw [← readSlice_adj_append bs 16 8 8 (by omega),
    word64_append_8 _ _ (readSlice_length (by omega)),
    Carbon.Pure.leBytes64_word64OfBytesLE (by rw [readSlice_length (by omega)]),
    List.drop_zero, List.take_of_length_le (by rw [readSlice_length (by omega)])]
  unfold readSlice; rw [List.take_of_length_le (by rw [List.length_drop, h])]

private theorem rs_take24 (bs : List (BitVec 8)) (off n : Nat) (h : off + n ≤ 24) :
    readSlice (bs.take 24) off n = readSlice bs off n := by
  unfold readSlice; rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

private theorem polyEncTag64_bne_two (enc : PolyEncoder) :
    (polyEncTag64 enc != 2#64) = true := by
  unfold polyEncTag64; cases enc.s <;> rfl

private theorem arm7_reclaim_enc_err (sp0 w28 w500 w508 w510 w518 w528 w540 w558 w570 w578 : BitVec 64)
    (bErr : BitVec 8) :
    (ptsToUninit sp0 0x28 ∗ ptsToU64 (sp0 + 0x28#64) .full w28 ∗
      ptsToUninit (sp0 + 0x30#64) 0x4d0 ∗
      ptsToU64 (sp0 + 0x500#64) .full w500 ∗ ptsToU64 (sp0 + 0x508#64) .full w508 ∗
      ptsToU64 (sp0 + 0x510#64) .full w510 ∗ ptsToU64 (sp0 + 0x518#64) .full w518) ⊢
      |==> ptsToUninit sp0 0x520 ∧
    ((ptsToU64 (sp0 + 0x570#64) .full w570 ∗ ptsToU64 (sp0 + 0x578#64) .full w578 ∗
      ptsToUninit (sp0 + 0x580#64) 0x190 ∗ ptsToUninit (sp0 + 0x710#64) 0x60 ∗
      ptsToU64 (sp0 + 0x770#64) .full 2#64 ∗ ptsToU8 (sp0 + 0x778#64) .full bErr ∗
      ptsToUninit (sp0 + 0x779#64) 391 ∗ ptsToUninit (sp0 + 0x900#64) 0x10) ⊢
      |==> ptsToUninit (sp0 + 0x570#64) 0x3a0) ∧
    (ptsToU64 (sp0 + 0x528#64) .full w528 ⊢ |==> ptsToUninit (sp0 + 0x528#64) 8) ∧
    (ptsToU64 (sp0 + 0x540#64) .full w540 ⊢ |==> ptsToUninit (sp0 + 0x540#64) 8) ∧
    (ptsToU64 (sp0 + 0x558#64) .full w558 ⊢ |==> ptsToUninit (sp0 + 0x558#64) 8) := by
  refine ⟨?_, ?_, forget_u64 _ w528, forget_u64 _ w540, forget_u64 _ w558⟩
  · have p510 := bupd_uninit_pair (sp0 + 0x510#64) 8 8 16 (forget_u64 _ w510)
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using forget_u64 (sp0 + 0x518#64) w518)
    have p508 := bupd_uninit_pair (sp0 + 0x508#64) 8 16 24 (forget_u64 _ w508)
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p510)
    have p500 := bupd_uninit_pair (sp0 + 0x500#64) 8 24 32 (forget_u64 _ w500)
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p508)
    have p30 := bupd_uninit_pair (sp0 + 0x30#64) 0x4d0 32 0x4f0 (Carbon.bupd_intro _)
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p500)
    have p28 := bupd_uninit_pair (sp0 + 0x28#64) 8 0x4f0 0x4f8 (forget_u64 _ w28)
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p30)
    exact bupd_uninit_pair sp0 0x28 0x4f8 0x520 (Carbon.bupd_intro _) p28
  · dsimp only [ptsToU8]
    have q779 := bupd_uninit_pair (sp0 + 0x779#64) 391 0x10 407 (Carbon.bupd_intro _)
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
        Carbon.bupd_intro (ptsToUninit (sp0 + 0x900#64) 0x10))
    have q778 := bupd_uninit_pair (sp0 + 0x778#64) 1 407 408 (ptsTo_uninit_of_full _ [bErr])
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using q779)
    have q770 := bupd_uninit_pair (sp0 + 0x770#64) 8 408 416 (forget_u64 _ 2#64)
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using q778)
    have q710 := bupd_uninit_pair (sp0 + 0x710#64) 0x60 416 512 (Carbon.bupd_intro _)
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using q770)
    have q580 := bupd_uninit_pair (sp0 + 0x580#64) 0x190 512 912 (Carbon.bupd_intro _)
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using q710)
    have q578 := bupd_uninit_pair (sp0 + 0x578#64) 8 912 920 (forget_u64 _ w578)
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using q580)
    exact bupd_uninit_pair (sp0 + 0x570#64) 8 920 0x3a0 (forget_u64 _ w570)
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using q578)

private theorem arm7_reclaim_dec_none (sp0 w500 w508 w510 w518 w570 w578 w580 : BitVec 64)
    (encPad4 : List (BitVec 8)) (hp4 : encPad4.length = 4) :
    ((ptsToUninit (sp0 + 0xd0#64) 0x430 ∗
      ptsToU64 (sp0 + 0x500#64) .full w500 ∗ ptsToU64 (sp0 + 0x508#64) .full w508 ∗
      ptsToU64 (sp0 + 0x510#64) .full w510 ∗ ptsToU64 (sp0 + 0x518#64) .full w518) ⊢
      |==> ptsToUninit (sp0 + 0xd0#64) 0x450) ∧
    ((ptsToU64 (sp0 + 0x570#64) .full w570 ∗ ptsToU64 (sp0 + 0x578#64) .full w578 ∗
      ptsToU64 (sp0 + 0x580#64) .full w580) ⊢
      |==> ptsToUninit (sp0 + 0x570#64) 0x18) ∧
    ((ptsTo (sp0 + 0x70c#64) .full encPad4 ∗ ptsToUninit (sp0 + 0x710#64) 0x60 ∗
      ptsToUninit (sp0 + 0x770#64) 0x1a0) ⊢
      |==> ptsToUninit (sp0 + 0x70c#64) 0x204) := by
  refine ⟨?_, ?_, ?_⟩
  · have p510 := bupd_uninit_pair (sp0 + 0x510#64) 8 8 16 (forget_u64 _ w510)
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using forget_u64 (sp0 + 0x518#64) w518)
    have p508 := bupd_uninit_pair (sp0 + 0x508#64) 8 16 24 (forget_u64 _ w508)
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p510)
    have p500 := bupd_uninit_pair (sp0 + 0x500#64) 8 24 32 (forget_u64 _ w500)
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p508)
    exact bupd_uninit_pair (sp0 + 0xd0#64) 0x430 32 0x450 (Carbon.bupd_intro _)
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p500)
  · have p578 := bupd_uninit_pair (sp0 + 0x578#64) 8 8 16 (forget_u64 _ w578)
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using forget_u64 (sp0 + 0x580#64) w580)
    exact bupd_uninit_pair (sp0 + 0x570#64) 8 16 0x18 (forget_u64 _ w570)
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p578)
  · have p710 := bupd_uninit_pair (sp0 + 0x710#64) 0x60 0x1a0 512 (Carbon.bupd_intro _)
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
        Carbon.bupd_intro (ptsToUninit (sp0 + 0x770#64) 0x1a0))
    exact bupd_uninit_pair (sp0 + 0x70c#64) 4 512 0x204 (bupd_uninit_pts _ encPad4 4 hp4)
      (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p710)

/-! ## 2. Post-`PolyEncoder` (`0x0e68..0x1cd4`) & Post-`Ct1Sent` (`0x0dc4..0x0e64`) Stages -/

attribute [local irreducible] word64OfBytesLE word128OfBytesLE

theorem u_split (base : BitVec 64) (off m n tot : Nat)
    (htot : m + n = tot := by decide) (h64 : tot ≤ 2 ^ 64 := by decide) :
    ptsToUninit (base + BitVec.ofNat 64 off) tot =
      (ptsToUninit (base + BitVec.ofNat 64 off) m ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + m)) n) := by
  subst htot
  rw [ptsToUninit_add (addr := base + BitVec.ofNat 64 off) (m := m) (n := n) h64,
    BitVec.add_assoc, BitVec.ofNat_add]

@[expose] def Arm7UcWords500 {F : ShaCompress} (sp0 : BitVec 64) (uc : Ct1Sent (spqrAuthApi F))
    (capRk : Nat) (ptrRk : BitVec 64) (capMk : Nat) (ptrMk : BitVec 64)
    (capHdr : Nat) (ptrHdr : BitVec 64) (capEs : Nat) (ptrEs : BitVec 64)
    (capCt1 : Nat) (ptrCt1 : BitVec 64) : SepProp :=
  ptsToU64 (sp0 + 0x500#64) .full (BitVec.ofNat 64 capRk) ∗
  ptsToU64 (sp0 + 0x508#64) .full ptrRk ∗
  ptsToU64 (sp0 + 0x510#64) .full (BitVec.ofNat 64 uc.auth.rootKey.length) ∗
  ptsToU64 (sp0 + 0x518#64) .full (BitVec.ofNat 64 capMk) ∗
  ptsToU64 (sp0 + 0x520#64) .full ptrMk ∗
  ptsToU64 (sp0 + 0x528#64) .full (BitVec.ofNat 64 uc.auth.macKey.length) ∗
  ptsToU64 (sp0 + 0x530#64) .full (BitVec.ofNat 64 capHdr) ∗
  ptsToU64 (sp0 + 0x538#64) .full ptrHdr ∗
  ptsToU64 (sp0 + 0x540#64) .full (BitVec.ofNat 64 uc.hdr.length) ∗
  ptsToU64 (sp0 + 0x548#64) .full (BitVec.ofNat 64 capEs) ∗
  ptsToU64 (sp0 + 0x550#64) .full ptrEs ∗
  ptsToU64 (sp0 + 0x558#64) .full (BitVec.ofNat 64 uc.es.length) ∗
  ptsToU64 (sp0 + 0x560#64) .full (BitVec.ofNat 64 capCt1) ∗
  ptsToU64 (sp0 + 0x568#64) .full ptrCt1 ∗
  ptsToU64 (sp0 + 0x570#64) .full (BitVec.ofNat 64 uc.ct1.length) ∗
  ptsToU64 (sp0 + 0x578#64) .full uc.epoch

@[expose] def Arm7UcHeaps {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (uc : Ct1Sent (spqrAuthApi F))
    (capRk : Nat) (ptrRk : BitVec 64) (capMk : Nat) (ptrMk : BitVec 64)
    (capHdr : Nat) (ptrHdr : BitVec 64) (capEs : Nat) (ptrEs : BitVec 64)
    (capCt1 : Nat) (ptrCt1 : BitVec 64) : SepProp :=
  (if capRk = 0 then emp else ptsTo ptrRk .full uc.auth.rootKey ∗
    ptsToUninit (ptrRk + BitVec.ofNat 64 uc.auth.rootKey.length) (capRk - uc.auth.rootKey.length) ∗ m.Block ptrRk capRk) ∗
  (if capMk = 0 then emp else ptsTo ptrMk .full uc.auth.macKey ∗
    ptsToUninit (ptrMk + BitVec.ofNat 64 uc.auth.macKey.length) (capMk - uc.auth.macKey.length) ∗ m.Block ptrMk capMk) ∗
  (if capHdr = 0 then emp else ptsTo ptrHdr .full uc.hdr ∗
    ptsToUninit (ptrHdr + BitVec.ofNat 64 uc.hdr.length) (capHdr - uc.hdr.length) ∗ m.Block ptrHdr capHdr) ∗
  (if capEs = 0 then emp else ptsTo ptrEs .full uc.es ∗
    ptsToUninit (ptrEs + BitVec.ofNat 64 uc.es.length) (capEs - uc.es.length) ∗ m.Block ptrEs capEs) ∗
  (if capCt1 = 0 then emp else ptsTo ptrCt1 .full uc.ct1 ∗
    ptsToUninit (ptrCt1 + BitVec.ofNat 64 uc.ct1.length) (capCt1 - uc.ct1.length) ∗ m.Block ptrCt1 capCt1)

private theorem bupd_sep {A B C D : SepProp} (h1 : A ⊢ |==> B) (h2 : C ⊢ |==> D) :
    (A ∗ C) ⊢ |==> (B ∗ D) :=
  Entails.trans (Carbon.sepConj_mono h1 h2)
    (Entails.trans (Carbon.bupd_frame_r _ _)
      (Entails.trans (Carbon.bupd_mono (Carbon.bupd_frame_l _ _)) (Entails.of_eq (Carbon.bupd_trans _))))

theorem arm7_reclaim_ucHeaps {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (uc : Ct1Sent (spqrAuthApi F))
    (capRk : Nat) (ptrRk : BitVec 64) (capMk : Nat) (ptrMk : BitVec 64)
    (capHdr : Nat) (ptrHdr : BitVec 64) (capEs : Nat) (ptrEs : BitVec 64)
    (capCt1 : Nat) (ptrCt1 : BitVec 64)
    (hrk_le : uc.auth.rootKey.length ≤ capRk) (hcrk63 : capRk < 2 ^ 63)
    (hmk_le : uc.auth.macKey.length ≤ capMk) (hcmk63 : capMk < 2 ^ 63)
    (hh_le : uc.hdr.length ≤ capHdr) (hch63 : capHdr < 2 ^ 63)
    (hes_le : uc.es.length ≤ capEs) (hces63 : capEs < 2 ^ 63)
    (hct1_le : uc.ct1.length ≤ capCt1) (hcc63 : capCt1 < 2 ^ 63) :
    Arm7UcHeaps m uc capRk ptrRk capMk ptrMk capHdr ptrHdr capEs ptrEs capCt1 ptrCt1 ⊢
      |==> (Arm7UcDropBuf m ptrRk capRk ∗ Arm7UcDropBuf m ptrMk capMk ∗
        Arm7UcDropBuf m ptrHdr capHdr ∗ Arm7UcDropBuf m ptrEs capEs ∗ Arm7UcDropBuf m ptrCt1 capCt1) :=
  bupd_sep (reclaim_ite_buf m ptrRk uc.auth.rootKey capRk hrk_le (by omega))
    (bupd_sep (reclaim_ite_buf m ptrMk uc.auth.macKey capMk hmk_le (by omega))
      (bupd_sep (reclaim_ite_buf m ptrHdr uc.hdr capHdr hh_le (by omega))
        (bupd_sep (reclaim_ite_buf m ptrEs uc.es capEs hes_le (by omega))
          (reclaim_ite_buf m ptrCt1 uc.ct1 capCt1 hct1_le (by omega)))))

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 16384 in
/-- `0x0e68..0x0e7c` & `0x1c50..0x1cd4 -> arm7_ok_1cd8`: checks `PolyEncoderFromPbOutOwn`,
relocates `enc` to `sp0 + 0x580`, checks `dec?`, calls `PolyDecoder::from_pb`, and joins `arm7_ok_1cd8`. -/
theorem arm7_after_enc_0e68 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr w22 ptrRk ptrMk ptrHdr ptrEs ptrCt1 : BitVec 64)
    (capRk capMk capHdr capEs capCt1 : Nat)
    (uc : Ct1Sent (spqrAuthApi F))
    (encRes : Except PolynomialError PolyEncoder)
    (dec? : Option PolynomialDecoder)
    (pb : V1State) (physAvail slotsAvail pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (herr_enc : ∀ e, encRes = .error e →
      States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hnone_dec : ∀ enc, encRes = .ok enc → dec? = none →
      States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (herr_dec : ∀ enc decPb e, encRes = .ok enc → dec? = some decPb →
      CryptoVerification.LibsignalSpqrV1.PolyDecoder.fromPb (pbToProtoPolyDecoder decPb) = .ok (.error e) →
      States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hok_dec : ∀ enc decPb dec, encRes = .ok enc → dec? = some decPb →
      CryptoVerification.LibsignalSpqrV1.PolyDecoder.fromPb (pbToProtoPolyDecoder decPb) = .ok (.ok dec) →
      States.from_pb spqrPolyApi (spqrAuthApi F) pb =
        .ok (.ct1Sampled { uc := uc, sending_ct1 := enc, receiving_ek := dec }))
    (hrk_le : uc.auth.rootKey.length ≤ capRk) (hcrk63 : capRk < 2 ^ 63)
    (hprk_ne : ptrRk ≠ 0#64) (hprk_bnd : ptrRk.toNat + capRk ≤ 2 ^ 64)
    (hmk_le : uc.auth.macKey.length ≤ capMk) (hcmk63 : capMk < 2 ^ 63)
    (hpmk_ne : ptrMk ≠ 0#64) (hpmk_bnd : ptrMk.toNat + capMk ≤ 2 ^ 64)
    (hh_le : uc.hdr.length ≤ capHdr) (hch63 : capHdr < 2 ^ 63)
    (hph_ne : ptrHdr ≠ 0#64) (hph_bnd : ptrHdr.toNat + capHdr ≤ 2 ^ 64)
    (hes_le : uc.es.length ≤ capEs) (hces63 : capEs < 2 ^ 63)
    (hpes_ne : ptrEs ≠ 0#64) (hpes_bnd : ptrEs.toNat + capEs ≤ 2 ^ 64)
    (hct1_le : uc.ct1.length ≤ capCt1) (hcc63 : capCt1 < 2 ^ 63)
    (hpct1_ne : ptrCt1 ≠ 0#64) (hpct1_bnd : ptrCt1.toNat + capCt1 ≤ 2 ^ 64)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx21 : rb.x21 = (rb0.sp - 0x980#64) + 0x580#64)
    (hx22 : rb.x22 = w22) (hx23 : rb.x23 = (rb0.sp - 0x980#64) + 0x360#64)
    (hx24 : rb.x24 = BitVec.ofNat 64 capMk) (hx25 : rb.x25 = (rb0.sp - 0x980#64) + 0x710#64)
    (hx26 : rb.x26 = BitVec.ofNat 64 uc.auth.rootKey.length) (hx27 : rb.x27 = ptrRk)
    (hx28 : rb.x28 = pbPtr) (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa_dec : optDecPhys deps dec? ≤ pa) (hsa_dec : optDecSlots deps dec? ≤ sa)
    (hpa_fin : physAvail - statesFromPbPhysNeed deps pb ≤ pa - optDecPhys deps dec?)
    (hsa_fin : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa - optDecSlots deps dec?) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0e68#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x28 ∗
        ptsToU64 (sp0 + 0x28#64) .full (BitVec.ofNat 64 capRk) ∗
        ptsToUninit (sp0 + 0x30#64) 0x4d0 ∗
        Arm7UcWords500 sp0 uc capRk ptrRk capMk ptrMk capHdr ptrHdr capEs ptrEs capCt1 ptrCt1 ∗
        ptsToUninit (sp0 + 0x580#64) 0x190 ∗
        ptsToUninit (sp0 + 0x710#64) 0x60 ∗
        PolyEncoderFromPbOutOwn m.Block (sp0 + 0x770#64) encRes ∗
        ptsToUninit (sp0 + 0x900#64) 0x10 ∗
        ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        Arm7UcHeaps m uc capRk ptrRk capMk ptrMk capHdr ptrHdr capEs ptrEs capCt1 ptrCt1 ∗
        ptsToUninit pbPtr 0xb8 ∗ Arm7DecOpenOwn m.Block pbPtr dec? w22 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only [Arm7UcWords500]
  let sp0 := rb0.sp - 0x980#64
  have _hsp0_16 := hb.sp0_align16
  have hsp0_bnd := hb.sp0_bound
  have hsub_d : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have hsub_p16 : deps.dropPoly16SN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have hhdr_code : ctx ⊢ CodeAtomLoaded arm7AfterEncHdrAtom (shiftStatesAt pl 0x0e68#64) :=
    hcode.trans codeAtomLoaded_arm7AfterEncHdr
  have hrb : rb =
      { rb with
        sp := sp0, x19 := sretPtr, x21 := sp0 + 0x580#64, x22 := w22,
        x23 := sp0 + 0x360#64, x24 := BitVec.ofNat 64 capMk, x25 := sp0 + 0x710#64,
        x26 := BitVec.ofNat 64 uc.auth.rootKey.length, x27 := ptrRk,
        x28 := pbPtr, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx19 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 ⊢
    rw [hsp, hx19, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  cases encRes with
  | error polyErr =>
    have herr := herr_enc polyErr rfl
    dsimp only [PolyEncoderFromPbOutOwn]
    refine Reaches.mono_pre
      (show _ ⊢ ⌜((rb0.sp - 0x980#64) + 0x770#64).toNat + 0x190 ≤ 2 ^ 64⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun _ => ?_)
    have hrec_heaps := arm7_reclaim_ucHeaps m uc capRk ptrRk capMk ptrMk capHdr ptrHdr capEs ptrEs capCt1 ptrCt1
      hrk_le hcrk63 hmk_le hcmk63 hh_le hch63 hes_le hces63 hct1_le hcc63
    have ⟨hr1, hr2, hr3, hr4, hr5⟩ := arm7_reclaim_enc_err (rb0.sp - 0x980#64)
      (BitVec.ofNat 64 capRk) (BitVec.ofNat 64 capRk) ptrRk
      (BitVec.ofNat 64 uc.auth.rootKey.length) (BitVec.ofNat 64 capMk)
      (BitVec.ofNat 64 uc.auth.macKey.length) (BitVec.ofNat 64 uc.hdr.length)
      (BitVec.ofNat 64 uc.es.length) (BitVec.ofNat 64 uc.ct1.length) uc.epoch
      (polyErrTagByte polyErr)
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hr1 hr2 ⊢
    rw [← shiftStatesAt_addr pl (id := arm7AfterEncHdrAtom.id) 0x0e68#64 0x0000#64 0x0e68#64]
    sym_steps to 0x0008; sym_branch _hbr
    sym_steps to 0x0010
    refine reaches_bupd_in hr1 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in hr2 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in hr3 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in hr4 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in hr5 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in hrec_heaps (by sep_frame; exact Entails.rfl) ?_
    sym_branch hbr_rk
    · have hc_ne : capRk ≠ 0 := cbnz_ne_zero hbr_rk
      rw [shiftStatesAt_addr pl (id := arm7AfterEncHdrAtom.id) 0x0e68#64 0x0cec#64 0x1b54#64]
      clear hhdr_code
      dsimp only [Arm7UcDropBuf]; simp only [hc_ne, ↓reduceIte]
      exact jump_join
        (arm7_drop_uc_1b54 deps rb0 _ pbPtr sretPtr ptrRk ptrMk ptrHdr ptrEs ptrCt1
          capRk capMk capHdr capEs capCt1 dec? pb physAvail slotsAvail
          (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)
          pa sa hpl hcode hb.hsp0 hb.hsp980 hb.hsret_bnd hsub_d herr
          hc_ne hcrk63 hprk_ne hcmk63 hpmk_ne hch63 hph_ne hces63 hpes_ne hcc63 hpct1_ne
          (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl (by omega) (by omega))
        (by dsimp only [Arm7StackUcSlots, Arm7UcDropBuf]; sep_perm)
    · have hc0 : capRk = 0 := cbnz_zero_of_lt hcrk63 hbr_rk
      sym_steps to 0x0cf8
      rw [shiftStatesAt_addr pl (id := arm7AfterEncHdrAtom.id) 0x0e68#64 0x0cf8#64 0x1b60#64]
      clear hhdr_code
      subst hc0; dsimp only [Arm7UcDropBuf]; simp only [↓reduceIte, emp_sepConj]
      exact jump_join
        (arm7_drop_uc_1b60 deps rb0 _ pbPtr sretPtr ptrMk ptrHdr ptrEs ptrCt1
          capMk capHdr capEs capCt1 dec? pb physAvail slotsAvail
          (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)
          pa sa hpl hcode hb.hsp0 hb.hsp980 hb.hsret_bnd hsub_d herr
          hcmk63 hpmk_ne hch63 hph_ne hces63 hpes_ne hcc63 hpct1_ne
          (csStatesFrame_step hcsF _) rfl rfl rfl rfl (by omega) (by omega))
        (by dsimp only [Arm7StackUcSlots, Arm7UcDropBuf]; sep_perm)
  | ok enc =>
    dsimp only [PolyEncoderFromPbOutOwn]
    refine reaches_rw_in (unpack_polyEncoderTag64 m.Block ((rb0.sp - 0x980#64) + 0x770#64) enc)
      (by sep_frame; exact Entails.rfl) ?_
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun core388 => Reaches.exists_left fun encPad4 =>
      Reaches.mono_pre
        (show _ ⊢ ⌜((rb0.sp - 0x980#64) + 0x770#64).toNat + 0x190 ≤ 2 ^ 64 ∧
          core388.length = 388 ∧ encPad4.length = 4⌝ ∗ _ by sep_frame; exact Entails.rfl)
        (Reaches.pure_left fun ⟨_, hcore, hencPad4⟩ => ?_)
    rw [← shiftStatesAt_addr pl (id := arm7AfterEncHdrAtom.id) 0x0e68#64 0x0000#64 0x0e68#64]
    sym_steps to 0x0008; sym_branch hbr_enc
    · rw [shiftStatesAt_addr pl (id := arm7AfterEncHdrAtom.id) 0x0e68#64 0x0de8#64 0x1c50#64]
      clear hhdr_code
      set enc392 := core388 ++ encPad4
      have henc392 : enc392.length = 392 := by simp [enc392, hcore, hencPad4]
      set enc24 := enc392.take 24
      set enc368 := enc392.drop 24
      have henc24 : enc24.length = 24 := by simp [enc24, List.length_take, henc392]
      have henc368 : enc368.length = 0x170 := by simp [enc368, List.length_drop, henc392]
      have henc_split :
          (ptsTo (((rb0.sp - 0x980#64) + 0x770#64) + 8#64) .full core388 ∗
            ptsTo (((rb0.sp - 0x980#64) + 0x770#64) + 0x18c#64) .full encPad4) =
          (ptsTo ((rb0.sp - 0x980#64) + 0x778#64) .full enc24 ∗
            ptsTo ((rb0.sp - 0x980#64) + 0x790#64) .full enc368) := by
        have hm1 : (ptsTo ((rb0.sp - 0x980#64) + 0x778#64) .full core388 ∗
            ptsTo ((rb0.sp - 0x980#64) + 0x8fc#64) .full encPad4) =
            ptsTo ((rb0.sp - 0x980#64) + 0x778#64) .full enc392 := by
          symm; dsimp only [enc392]
          rw [ptsTo_append (by rw [hcore, hencPad4]; decide), hcore]
          simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        have hm2 : ptsTo ((rb0.sp - 0x980#64) + 0x778#64) .full enc392 =
            (ptsTo ((rb0.sp - 0x980#64) + 0x778#64) .full enc24 ∗
              ptsTo ((rb0.sp - 0x980#64) + 0x790#64) .full enc368) := by
          conv_lhs => rw [show enc392 = enc24 ++ enc368 from (List.take_append_drop 24 enc392).symm]
          rw [ptsTo_append (by rw [henc24, henc368]; decide), henc24]
          simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hm1 hm2 ⊢
        exact hm1.trans hm2
      refine reaches_rw_in (Entails.of_eq henc_split) (by sep_frame; exact Entails.rfl) ?_
      rw [u_split (rb0.sp - 0x980#64) 0x30 0x98 0x438 0x4d0,
        u_split (rb0.sp - 0x980#64) 0xc8 8 0x430 0x438,
        u_split (rb0.sp - 0x980#64) 0xd0 0x2c0 0x170 0x430,
        u_split (rb0.sp - 0x980#64) 0x390 23 0x159 0x170,
        u_split (rb0.sp - 0x980#64) 0x580 8 0x188 0x190,
        u_split (rb0.sp - 0x980#64) 0x588 24 0x170 0x188]
      refine materialize_bytes_in ((rb0.sp - 0x980#64) + 912#64) 23 (by sep_frame; exact Entails.rfl)
        fun b390_0 hb390_0 => ?_
      refine materialize_bytes_in ((rb0.sp - 0x980#64) + 1416#64) 24 (by sep_frame; exact Entails.rfl)
        fun b588_0 hb588_0 => ?_
      have hr1_code : ctx ⊢ CodeAtomLoaded arm7RelocEnc1Atom (shiftStatesAt pl 0x1c50#64) :=
        hcode.trans codeAtomLoaded_arm7RelocEnc1
      rw [← shiftStatesAt_addr pl (id := arm7RelocEnc1Atom.id) 0x1c50#64 0x0000#64 0x1c50#64]
      sym_steps to 0x0018
      set ws390 := writeSlice b390_0 0 (leBytes128 (word128OfBytesLE (readSlice enc24 1 16) 0))
      have _hws390 : ws390.length = 23 := by
        rw [Carbon.Pure.writeSlice_length (by simp [hb390_0]), hb390_0]
      sym_steps to 0x0030
      rw [shiftStatesAt_addr pl (id := arm7RelocEnc1Atom.id) 0x1c50#64 0x0030#64 0x1c80#64]
      clear hr1_code
      have _hven1c80 := hpl.ven_states_from_pb 0x1c80 (by decide)
      have _h5a0_bnd : ((rb0.sp - 0x980#64) + 1440#64).toNat + enc368.length ≤ 2 ^ 64 := by
        rw [henc368]; exact add_ofNat_bound hsp0_bnd (by decide)
      have _h790_bnd : ((rb0.sp - 0x980#64) + 0x790#64).toNat + enc368.length ≤ 2 ^ 64 := by
        rw [henc368]; exact add_ofNat_bound hsp0_bnd (by decide)
      have _hsn_mc : 0 ≤ statesSubStackNeed deps := Nat.zero_le _
      sym_call (deps.memcpy_ok .full enc368)
      have hcs1 := csStatesFrame_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
      set s23 := readSlice enc392 1 23
      have hs23 : s23.length = 23 := readSlice_length (by omega)
      have h390_eq :
          ptsTo ((rb0.sp - 0x980#64) + 912#64) .full
            (writeSlice ws390 15 (leBytes64 (word64OfBytesLE (readSlice enc24 16 8) 0))) =
          ptsTo ((rb0.sp - 0x980#64) + 912#64) .full s23 := by
        dsimp only [ws390, enc24, s23]
        rw [rs_take24 enc392 1 16 (by decide), rs_take24 enc392 16 8 (by decide),
          copy23_to_390 b390_0 enc392 hb390_0 henc392]
      refine reaches_rw_in (Entails.of_eq h390_eq) (by sep_frame; exact Entails.rfl) ?_
      have hr770 :
          (ptsToU64 ((rb0.sp - 0x980#64) + 0x770#64) .full (polyEncTag64 enc) ∗
            ptsTo ((rb0.sp - 0x980#64) + 0x778#64) .full enc24 ∗
            ptsTo ((rb0.sp - 0x980#64) + 0x790#64) .full enc368 ∗
            ptsToUninit ((rb0.sp - 0x980#64) + 0x900#64) 0x10) ⊢
          |==> ptsToUninit ((rb0.sp - 0x980#64) + 0x770#64) 0x1a0 := by
        have p790 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x790#64) 0x170 0x10 384
          (bupd_uninit_pts _ enc368 0x170 henc368)
          (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
            Carbon.bupd_intro (ptsToUninit ((rb0.sp - 0x980#64) + 0x900#64) 0x10))
        have p778 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x778#64) 24 384 408
          (bupd_uninit_pts _ enc24 24 henc24)
          (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p790)
        exact bupd_uninit_pair ((rb0.sp - 0x980#64) + 0x770#64) 8 408 0x1a0
          (forget_u64 _ (polyEncTag64 enc))
          (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p778)
      refine reaches_bupd_in hr770 (by sep_frame; exact Entails.rfl) ?_
      have hr2_code : ctx ⊢ CodeAtomLoaded arm7RelocEnc2Atom (shiftStatesAt pl 0x1c84#64) :=
        hcode.trans codeAtomLoaded_arm7RelocEnc2
      rw [← shiftStatesAt_addr pl (id := arm7RelocEnc2Atom.id) 0x1c84#64 0x0000#64 0x1c84#64]
      sym_steps to 0x0018
      set ws588_1 := writeSlice b588_0 0
        [(BitVec.zeroExtend 64 ((readSlice enc24 0 1).getD 0 0#8)).truncate 8]
      have _hws588_1 : ws588_1.length = 24 := by
        rw [Carbon.Pure.writeSlice_length (by simp [hb588_0]), hb588_0]
      sym_steps to 0x001c
      set ws588_2 := writeSlice ws588_1 1 (leBytes128 (word128OfBytesLE (readSlice s23 0 16) 0))
      have _hws588_2 : ws588_2.length = 24 := by
        rw [Carbon.Pure.writeSlice_length (by simp [_hws588_1]), _hws588_1]
      sym_steps to 0x0020
      have h588_eq :
          (ptsTo ((rb0.sp - 0x980#64) + 1416#64) .full
              (writeSlice ws588_2 16 (leBytes64 (word64OfBytesLE (readSlice s23 15 8) 0))) ∗
            ptsTo ((rb0.sp - 0x980#64) + 1440#64) .full enc368) =
          (ptsTo ((rb0.sp - 0x980#64) + 0x588#64) .full core388 ∗
            ptsTo ((rb0.sp - 0x980#64) + 0x70c#64) .full encPad4) := by
        have hw24 : writeSlice ws588_2 16 (leBytes64 (word64OfBytesLE (readSlice s23 15 8) 0)) = enc24 := by
          dsimp only [ws588_2, ws588_1, enc24, s23]
          rw [rs_take24 enc392 0 1 (by decide)]
          exact copy24_from_s23 b588_0 enc392 hb588_0 henc392
        rw [hw24]
        have hm1 : (ptsTo ((rb0.sp - 0x980#64) + 1416#64) .full enc24 ∗
            ptsTo ((rb0.sp - 0x980#64) + 1440#64) .full enc368) =
            ptsTo ((rb0.sp - 0x980#64) + 1416#64) .full enc392 := by
          symm
          conv_lhs => rw [show enc392 = enc24 ++ enc368 from (List.take_append_drop 24 enc392).symm]
          rw [ptsTo_append (by rw [henc24, henc368]; decide), henc24]
          simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        have hm2 : ptsTo ((rb0.sp - 0x980#64) + 1416#64) .full enc392 =
            (ptsTo ((rb0.sp - 0x980#64) + 0x588#64) .full core388 ∗
              ptsTo ((rb0.sp - 0x980#64) + 0x70c#64) .full encPad4) := by
          dsimp only [enc392]
          rw [ptsTo_append (by rw [hcore, hencPad4]; decide), hcore]
          simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        exact hm1.trans hm2
      refine reaches_rw_in (Entails.of_eq h588_eq) (by sep_frame; exact Entails.rfl) ?_
      have hrd0 :
          (ptsToUninit ((rb0.sp - 0x980#64) + 208#64) 0x2c0 ∗
            ptsTo ((rb0.sp - 0x980#64) + 912#64) .full s23 ∗
            ptsToUninit ((rb0.sp - 0x980#64) + 935#64) 0x159) ⊢
          |==> ptsToUninit ((rb0.sp - 0x980#64) + 0xd0#64) 0x430 := by
        have p390 := bupd_uninit_pair ((rb0.sp - 0x980#64) + 912#64) 23 0x159 0x170
          (bupd_uninit_pts _ s23 23 hs23)
          (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
            Carbon.bupd_intro (ptsToUninit ((rb0.sp - 0x980#64) + 935#64) 0x159))
        exact bupd_uninit_pair ((rb0.sp - 0x980#64) + 208#64) 0x2c0 0x170 0x430
          (Carbon.bupd_intro _)
          (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using p390)
      refine reaches_bupd_in hrd0 (by sep_frame; exact Entails.rfl) ?_
      rcases dec? with _ | decPb
      · have herr := hnone_dec enc rfl rfl
        simp only [optDecPhys, optDecSlots, Nat.sub_zero] at hpa_fin hsa_fin
        dsimp only [Arm7DecOpenOwn]
        refine Reaches.mono_pre
          (show _ ⊢ ⌜w22 = vecNoneNicheWord⌝ ∗ _ by sep_frame; exact Entails.rfl)
          (Reaches.pure_left fun hw22 => ?_)
        subst hw22
        sym_branch _hbr
        rw [shiftStatesAt_addr pl (id := arm7RelocEnc2Atom.id) 0x1c84#64 0x0c90#64 0x2914#64]
        clear hr2_code
        have ⟨hd1, hd2, hd3⟩ := arm7_reclaim_dec_none (rb0.sp - 0x980#64)
          (BitVec.ofNat 64 capRk) ptrRk (BitVec.ofNat 64 uc.auth.rootKey.length)
          (BitVec.ofNat 64 capMk) (BitVec.ofNat 64 uc.ct1.length) uc.epoch
          (polyEncTag64 enc) encPad4 hencPad4
        have hrec_heaps := arm7_reclaim_ucHeaps m uc capRk ptrRk capMk ptrMk capHdr ptrHdr capEs ptrEs capCt1 ptrCt1
          hrk_le hcrk63 hmk_le hcmk63 hh_le hch63 hes_le hces63 hct1_le hcc63
        refine reaches_bupd_in hd1 (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
        refine reaches_bupd_in hd2 (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
        refine reaches_bupd_in hd3 (by sep_frame; exact Entails.rfl) ?_
        refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 1320#64) (BitVec.ofNat 64 uc.auth.macKey.length))
          (by sep_frame; exact Entails.rfl) ?_
        refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 1344#64) (BitVec.ofNat 64 uc.hdr.length))
          (by sep_frame; exact Entails.rfl) ?_
        refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 1368#64) (BitVec.ofNat 64 uc.es.length))
          (by sep_frame; exact Entails.rfl) ?_
        refine reaches_bupd_in hrec_heaps (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit_in pbPtr 0xb8 0x28 (by decide) (by sep_frame; exact Entails.rfl) ?_
        exact jump_join
          (arm7_err_2914 deps rb0 _ pbPtr sretPtr ptrRk ptrMk ptrHdr ptrEs ptrCt1
            capRk capMk capHdr capEs capCt1 enc core388 pb physAvail slotsAvail
            (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)
            pa sa hpl hcode hb.hsp0 hb.hsp980 hb.hsret_bnd hsub_d hsub_p16 herr hcore
            hcrk63 hprk_ne hcmk63 hpmk_ne hch63 hph_ne hces63 hpes_ne hcc63 hpct1_ne
            (csStatesFrame_step hcs1 _) rfl rfl rfl hpa_fin hsa_fin)
          (by dsimp only [ptsToU64]; simp only [Nat.reduceAdd]; sep_perm)
      · dsimp only [Arm7DecOpenOwn]
        simp only [sepExists_sepConj_left, sepExists_sepConj_right]
        refine Reaches.exists_left fun capDec => Reaches.exists_left fun mid25 =>
          Reaches.exists_left fun decPad7 => Reaches.mono_pre
            (show _ ⊢ ⌜(pbPtr + 0xb8#64).toNat + 0x28 ≤ 2 ^ 64 ∧ capDec < 2 ^ 63 ∧
              mid25.length = 25 ∧ decPad7.length = 7 ∧ w22 = BitVec.ofNat 64 capDec⌝ ∗ _
              by sep_frame; exact Entails.rfl)
            (Reaches.pure_left fun ⟨hpb_b8, hcDec63, hmid25, hdecPad7, hw22⟩ => ?_)
        have hw22_ne : (w22 == vecNoneNicheWord) = false := by
          rw [hw22]; exact beq_false_of_ne (ofNat64_ne_nicheMinus1 hcDec63)
        sym_branch hbr
        · exfalso; rw [cmn_minus1_beq_iff] at hbr; rw [hbr] at hw22_ne; simp at hw22_ne
        · set decSrc32 := mid25 ++ decPad7
          have hdecSrc32 : decSrc32.length = 32 := by simp [decSrc32, hmid25, hdecPad7]
          have hm_pb_c0 :
              (ptsTo (pbPtr + 0xc0#64) .full mid25 ∗ ptsTo (pbPtr + 0xd9#64) .full decPad7) =
              ptsTo (pbPtr + 0xc0#64) .full decSrc32 := by
            symm; dsimp only [decSrc32]
            rw [ptsTo_append (by rw [hmid25, hdecPad7]; decide), hmid25]
            simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
          refine reaches_rw_in (Entails.of_eq hm_pb_c0) (by sep_frame; exact Entails.rfl) ?_
          rw [u_split (rb0.sp - 0x980#64) 0x710 0x38 0x28 0x60,
            u_split (rb0.sp - 0x980#64) 0x748 8 0x20 0x28,
            u_split (rb0.sp - 0x980#64) 0x750 24 8 0x20,
            u_split (rb0.sp - 0x980#64) 0x770 0x190 0x10 0x1a0]
          refine materialize_bytes_in ((rb0.sp - 0x980#64) + 1872#64) 24 (by sep_frame; exact Entails.rfl)
            fun b750_0 hb750_0 => ?_
          have _hpb_c0_bnd : (pbPtr + 0xc0#64).toNat + 32 ≤ 2 ^ 64 := add_ofNat_bound hb.hpb_bnd (by decide)
          sym_steps to 0x0040
          set ws750_1 := writeSlice b750_0 0
            [(BitVec.zeroExtend 64 ((readSlice decSrc32 0 1).getD 0 0#8)).truncate 8]
          have _hws750_1 : ws750_1.length = 24 := by
            rw [Carbon.Pure.writeSlice_length (by simp [hb750_0]), hb750_0]
          sym_steps to 0x0048
          set ws750_2 := writeSlice ws750_1 1 (leBytes128 (word128OfBytesLE (readSlice decSrc32 1 16) 0))
          have _hws750_2 : ws750_2.length = 24 := by
            rw [Carbon.Pure.writeSlice_length (by simp [_hws750_1]), _hws750_1]
          sym_steps to 0x0050
          rw [shiftStatesAt_addr pl (id := arm7RelocEnc2Atom.id) 0x1c84#64 0x0050#64 0x1cd4#64]
          clear hr2_code
          have h750_eq :
              (ptsTo ((rb0.sp - 0x980#64) + 1872#64) .full
                  (writeSlice ws750_2 16 (leBytes64 (word64OfBytesLE (readSlice decSrc32 16 16) 0))) ∗
                ptsToU64 ((rb0.sp - 0x980#64) + 1896#64) .full
                  (word64OfBytesLE (readSlice decSrc32 16 16) 8)) =
              (ptsTo (((rb0.sp - 0x980#64) + 0x748#64) + 8#64) .full mid25 ∗
                ptsTo (((rb0.sp - 0x980#64) + 0x748#64) + 0x21#64) .full decPad7) := by
            dsimp only [ws750_2, ws750_1, ptsToU64]
            rw [word64_rs16_0 decSrc32 hdecSrc32,
              copy24_from_src b750_0 decSrc32 hb750_0 (by omega),
              leBytes64_word64_rs16_8 decSrc32 hdecSrc32]
            have hm1 : (ptsTo ((rb0.sp - 0x980#64) + 1872#64) .full (decSrc32.take 24) ∗
                ptsTo ((rb0.sp - 0x980#64) + 1896#64) .full (decSrc32.drop 24)) =
                ptsTo ((rb0.sp - 0x980#64) + 1872#64) .full decSrc32 := by
              symm
              conv_lhs => rw [show decSrc32 = decSrc32.take 24 ++ decSrc32.drop 24 from (List.take_append_drop 24 decSrc32).symm]
              rw [ptsTo_append (by simp [List.length_take, List.length_drop, hdecSrc32]),
                show (decSrc32.take 24).length = 24 by simp [List.length_take, hdecSrc32]]
              simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
            have hm2 : ptsTo ((rb0.sp - 0x980#64) + 1872#64) .full decSrc32 =
                (ptsTo (((rb0.sp - 0x980#64) + 0x748#64) + 8#64) .full mid25 ∗
                  ptsTo (((rb0.sp - 0x980#64) + 0x748#64) + 0x21#64) .full decPad7) := by
              dsimp only [decSrc32]
              rw [ptsTo_append (by rw [hmid25, hdecPad7]; decide), hmid25]
              simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
            exact hm1.trans hm2
          refine reaches_rw_in (Entails.of_eq h750_eq) (by sep_frame; exact Entails.rfl) ?_
          have h748_bnd : ((rb0.sp - 0x980#64) + 0x748#64).toNat + 0x28 ≤ 2 ^ 64 :=
            add_ofNat_bound hsp0_bnd (by decide)
          have _h770_bnd : ((rb0.sp - 0x980#64) + 0x770#64).toNat + 0x190 ≤ 2 ^ 64 :=
            add_ofNat_bound hsp0_bnd (by decide)
          have hrep_dec := repack_protoPolyDecoderOwn m.Block ((rb0.sp - 0x980#64) + 0x748#64)
            (pbToProtoPolyDecoder decPb) capDec mid25 decPad7 h748_bnd hdecPad7
          rw [hw22]
          refine reaches_rw_in hrep_dec
            (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          have hr_pb :
              (ptsToUninit pbPtr 0xb8 ∗
                ptsToU64 (pbPtr + 0xb8#64) .full (BitVec.ofNat 64 capDec) ∗
                ptsTo (pbPtr + 0xc0#64) .full decSrc32) ⊢
              |==> ptsToUninit pbPtr 0xe0 := by
            have pb8 := bupd_uninit_pair (pbPtr + 0xb8#64) 8 32 0x28
              (forget_u64 _ (BitVec.ofNat 64 capDec))
              (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
                bupd_uninit_pts (pbPtr + 0xc0#64) decSrc32 32 hdecSrc32)
            exact bupd_uninit_pair pbPtr 0xb8 0x28 0xe0 (Carbon.bupd_intro _) pb8
          refine reaches_bupd_in hr_pb (by sep_frame; exact Entails.rfl) ?_
          obtain ⟨decRes, hdecPb⟩ := polyDecoderFromPb_isOk (pbToProtoPolyDecoder decPb)
          simp only [optDecPhys, optDecSlots] at hpa_dec hsa_dec hpa_fin hsa_fin
          have _hsn_dec : deps.decStackNeed ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
          have _hven1cd4 := hpl.ven_states_from_pb 0x1cd4 (by decide)
          sym_call (deps.poly_dec_from_pb_ok ((rb0.sp - 0x980#64) + 0x770#64)
            ((rb0.sp - 0x980#64) + 0x748#64) (pbToProtoPolyDecoder decPb) decRes pa sa)
          have hcs2 := csStatesFrame_call (csStatesFrame_step hcs1 _) ‹CalleeSavedPreserved _ _›
          simp only [sepExists_sepConj_left, sepExists_sepConj_right]
          refine Reaches.exists_left fun pa1 => Reaches.exists_left fun sa1 =>
            Reaches.mono_pre
              (show _ ⊢ ⌜pa - deps.decPhysNeed (pbToProtoPolyDecoder decPb) ≤ pa1 ∧
                sa - deps.decSlotsNeed (pbToProtoPolyDecoder decPb) ≤ sa1⌝ ∗ _
                by sep_frame; exact Entails.rfl)
              (Reaches.pure_left fun ⟨hpa1, hsa1⟩ => ?_)
          refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x710#64) 0x38 0x28 (by decide)
            (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          exact jump_join
            (arm7_ok_1cd8 deps rb0 _ pbPtr sretPtr ptrRk ptrMk ptrHdr ptrEs ptrCt1
              capRk capMk capHdr capEs capCt1 uc enc core388 encPad4 decRes pb
              physAvail slotsAvail pa1 sa1 hpl hcode hb hcore hencPad4
              (fun e he => herr_dec enc decPb e rfl rfl (by rw [hdecPb, he]))
              (fun dec hd => hok_dec enc decPb dec rfl rfl (by rw [hdecPb, hd]))
              hrk_le hcrk63 hprk_ne hprk_bnd hmk_le hcmk63 hpmk_ne hpmk_bnd
              hh_le hch63 hph_ne hph_bnd hes_le hces63 hpes_ne hpes_bnd
              hct1_le hcc63 hpct1_ne hpct1_bnd
              hcs2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (by omega) (by omega))
            (by dsimp only [Arm7UcHeaps, ptsToU64]; simp only [Nat.reduceAdd]; sep_perm)
    · exfalso
      rw [polyEncTag64_bne_two enc] at hbr_enc
      cases hbr_enc

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm7g
