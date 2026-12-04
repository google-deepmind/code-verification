/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbEntry -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import LibsignalBinary.Proofs.Spqr.StatesFromPbSlice
import LibsignalBinary.Proofs.Spqr.StatesFromPbOk
import LibsignalBinary.Proofs.Spqr.StatesFromPbUnchunked
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm3a
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm3b
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm3c
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 3: `Ct1Received` (`StatesFromPbArm3`)

Proves jump-table Arm `3` (`0x0294`, `Some(InnerState::Ct1Received(v))`, 191 arm-local insns) in
`LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm3

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved ptsTo ptsToU64
  ptsToU8 ptsToUninit regsOwn StackBelow Reaches sepConj_assoc sepConj_mono_left
  sepExists_sepConj_left sepExists_sepConj_right ptsTo_uninit_of_full ptsToUninit_add)
open Carbon.Pure (readSlice writeSlice readSlice_length word64OfBytesLE_leBytes64)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Error V1State States spqrPolyApi spqrAuthApi
  encoderFromPbStateDecode)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk (EkSentCt1Received)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptUnchunkedEkSentCt1ReceivedPBOwn
  ChunkedCt1ReceivedPBOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (EkSentCt1ReceivedResultOwn)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (statesFromPbAtom ekSentCt1RecvFromPbAtom
  SpqrStatesFromPbPlacement SpqrStatesFromPbDeps V1StateAuthMaxOk leBytes64_length
  add_ofNat_bound ofNat64_ne_nicheMinus1)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (reaches_bupd_in reaches_merge_uninit_in
  forget_u64 forget_optNiche_none cmn_minus1_beq_iff)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (optCallAuthPhys optCallAuthSlots
  statesFromPbPhysNeed statesFromPbSlotsNeed statesSubStackNeed CsStatesFrame
  StatesCalleeSavedSlots StatesPostGoal csStatesFrame_step csStatesFrame_call open_spqrErr_3u64_in)
open LibsignalBinary.Proofs.Spqr.StatesFromPbSlice (shiftStatesAt shiftStatesAt_addr)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (leBytes64_word64_readSlice8
  leBytes128_word128_readSlice16 readSlice_adj_append ws_split_at15)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (ArmEntryRegs ArmEntryBounds
  materialize_bytes_in)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUnchunked (ekSentCt1RecvFromPbPhysNeed
  ekSentCt1RecvFromPbSlotsNeed ekSentCt1RecvFromPbStackNeed ekSentCt1RecvFromPbSpec_frameX16
  ekSentCt1RecvFromPbSpec_frameX30 ek_sent_ct1_received_from_pb_atom_ok)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm3a (arm3_0294Atom codeAtomLoaded_arm3_0294
  arm3_033cAtom codeAtomLoaded_arm3_033c intro_stateDecode_cur merge_pts_off
  slice_take23_off byte_readSlice1 open_ucOwn_in OptEncHeap
  unpack_optPolyEncoderPB open_reloc_ucPB_in arm3_err_1020)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm3b (zext64_trunc8)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm3c (pull_ctx_regs jump_with_rb open_call3_post_in
  arm3_err_12c8 arm3_after_ek_037c)

attribute [local simp]
  ekSentCt1RecvFromPbSpec_frameX16 ekSentCt1RecvFromPbSpec_frameX30

private theorem split_580_copy {sp0 : BitVec 64} (uBs : List (BitVec 8)) (ekW0 : BitVec 64)
    (ekTail48 : List (BitVec 8)) (_hsp0 : sp0.toNat + 0x980 ≤ 2 ^ 64)
    (huBs : uBs.length = 104) (hek48 : ekTail48.length = 48) :
    let pbBs := uBs ++ (leBytes64 ekW0 ++ ekTail48)
    (ptsTo (sp0 + 0x580#64) .full (readSlice pbBs 0 16) ∗
      ptsTo (sp0 + 0x590#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x10 16) 0)) ∗
      ptsTo (sp0 + 0x5a0#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x20 16) 0)) ∗
      ptsTo (sp0 + 0x5b0#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x30 16) 0)) ∗
      ptsTo (sp0 + 0x5c0#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x40 16) 0)) ∗
      ptsTo (sp0 + 0x5d0#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x50 16) 0)) ∗
      ptsTo (sp0 + 0x5e0#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x60 16) 0)) ∗
      ptsTo (sp0 + 0x5f0#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x70 16) 0)) ∗
      ptsTo (sp0 + 0x600#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x80 16) 0)) ∗
      ptsTo (sp0 + 0x610#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x90 16) 0))) ⊢
    |==> (ptsToUninit (sp0 + 0x580#64) 0x68 ∗
      ptsToU64 (sp0 + 0x5e8#64) .full ekW0 ∗
      ptsTo (sp0 + 0x5f0#64) .full ekTail48) := by
  intro pbBs
  have hpbBs : pbBs.length = 160 := by simp [pbBs, huBs, hek48]
  rw [leBytes128_word128_readSlice16 pbBs 0x10 (by omega),
    leBytes128_word128_readSlice16 pbBs 0x20 (by omega),
    leBytes128_word128_readSlice16 pbBs 0x30 (by omega),
    leBytes128_word128_readSlice16 pbBs 0x40 (by omega),
    leBytes128_word128_readSlice16 pbBs 0x50 (by omega),
    leBytes128_word128_readSlice16 pbBs 0x60 (by omega),
    leBytes128_word128_readSlice16 pbBs 0x70 (by omega),
    leBytes128_word128_readSlice16 pbBs 0x80 (by omega),
    leBytes128_word128_readSlice16 pbBs 0x90 (by omega)]
  have h60 : readSlice pbBs 0x60 16 = readSlice uBs 0x60 8 ++ leBytes64 ekW0 := by
    have h60a : (uBs.drop 0x60).length = 8 := by simp [List.length_drop, huBs]
    unfold readSlice; dsimp only [pbBs]
    rw [List.drop_append_of_le_length (by omega), ← List.append_assoc,
      List.take_append_of_le_length (by simp [h60a]),
      List.take_of_length_le (by simp [h60a]),
      List.take_of_length_le (Nat.le_of_eq h60a)]
  have h70 : readSlice pbBs 0x70 48 = ekTail48 := by
    unfold readSlice; dsimp only [pbBs]
    rw [List.drop_append, huBs, List.drop_eq_nil_of_le (by omega), List.nil_append,
      show 0x70 - 104 = 8 by decide, List.drop_append,
      List.drop_eq_nil_of_le (Nat.le_of_eq (leBytes64_length ekW0)),
      List.nil_append, leBytes64_length ekW0, Nat.sub_self, List.drop_zero,
      List.take_of_length_le (Nat.le_of_eq hek48)]
  have hru8 : (readSlice uBs 0x60 8).length = 8 := readSlice_length (by omega)
  have hsp_5e0 : ptsTo (sp0 + 0x5e0#64) .full (readSlice pbBs 0x60 16) =
      (ptsTo (sp0 + 0x5e0#64) .full (readSlice uBs 0x60 8) ∗ ptsToU64 (sp0 + 0x5e8#64) .full ekW0) := by
    dsimp only [ptsToU64]; rw [h60]
    exact (merge_pts_off (base := sp0) (o1 := 0x5e0) (o2 := 0x5e8) (n1 := 8) (n2 := 8)
      (readSlice uBs 0x60 8) (leBytes64 ekW0) hru8 (leBytes64_length ekW0)).symm
  have mf1 := merge_pts_off (base := sp0) (o1 := 0x600) (o2 := 0x610) (n1 := 16) (n2 := 16)
    (readSlice pbBs 0x80 16) (readSlice pbBs 0x90 16)
    (readSlice_length (by omega)) (readSlice_length (by omega))
  rw [readSlice_adj_append pbBs 0x80 16 16 (by omega)] at mf1
  have mf0 := merge_pts_off (base := sp0) (o1 := 0x5f0) (o2 := 0x600) (n1 := 16) (n2 := 32)
    (readSlice pbBs 0x70 16) (readSlice pbBs 0x80 32)
    (readSlice_length (by omega)) (readSlice_length (by omega))
  rw [readSlice_adj_append pbBs 0x70 16 32 (by omega), h70] at mf0
  have mu5 := merge_pts_off (base := sp0) (o1 := 0x5d0) (o2 := 0x5e0) (n1 := 16) (n2 := 8)
    (readSlice pbBs 0x50 16) (readSlice uBs 0x60 8) (readSlice_length (by omega)) hru8
  have mu4 := merge_pts_off (base := sp0) (o1 := 0x5c0) (o2 := 0x5d0) (n1 := 16) (n2 := 24)
    (readSlice pbBs 0x40 16) (readSlice pbBs 0x50 16 ++ readSlice uBs 0x60 8)
    (readSlice_length (by omega)) (by simp [readSlice_length (bs := pbBs) (off := 0x50) (len := 16) (by omega), hru8])
  have mu3 := merge_pts_off (base := sp0) (o1 := 0x5b0) (o2 := 0x5c0) (n1 := 16) (n2 := 40)
    (readSlice pbBs 0x30 16) (readSlice pbBs 0x40 16 ++ (readSlice pbBs 0x50 16 ++ readSlice uBs 0x60 8))
    (readSlice_length (by omega))
    (by simp [readSlice_length (bs := pbBs) (off := 0x40) (len := 16) (by omega),
      readSlice_length (bs := pbBs) (off := 0x50) (len := 16) (by omega), hru8])
  have mu2 := merge_pts_off (base := sp0) (o1 := 0x5a0) (o2 := 0x5b0) (n1 := 16) (n2 := 56)
    (readSlice pbBs 0x20 16)
    (readSlice pbBs 0x30 16 ++ (readSlice pbBs 0x40 16 ++ (readSlice pbBs 0x50 16 ++ readSlice uBs 0x60 8)))
    (readSlice_length (by omega))
    (by simp [readSlice_length (bs := pbBs) (off := 0x30) (len := 16) (by omega),
      readSlice_length (bs := pbBs) (off := 0x40) (len := 16) (by omega),
      readSlice_length (bs := pbBs) (off := 0x50) (len := 16) (by omega), hru8])
  have mu1 := merge_pts_off (base := sp0) (o1 := 0x590) (o2 := 0x5a0) (n1 := 16) (n2 := 72)
    (readSlice pbBs 0x10 16)
    (readSlice pbBs 0x20 16 ++
      (readSlice pbBs 0x30 16 ++ (readSlice pbBs 0x40 16 ++ (readSlice pbBs 0x50 16 ++ readSlice uBs 0x60 8))))
    (readSlice_length (by omega))
    (by simp [readSlice_length (bs := pbBs) (off := 0x20) (len := 16) (by omega),
      readSlice_length (bs := pbBs) (off := 0x30) (len := 16) (by omega),
      readSlice_length (bs := pbBs) (off := 0x40) (len := 16) (by omega),
      readSlice_length (bs := pbBs) (off := 0x50) (len := 16) (by omega), hru8])
  have mu0 := merge_pts_off (base := sp0) (o1 := 0x580) (o2 := 0x590) (n1 := 16) (n2 := 88)
    (readSlice pbBs 0 16)
    (readSlice pbBs 0x10 16 ++ (readSlice pbBs 0x20 16 ++
      (readSlice pbBs 0x30 16 ++ (readSlice pbBs 0x40 16 ++ (readSlice pbBs 0x50 16 ++ readSlice uBs 0x60 8)))))
    (readSlice_length (by omega))
    (by simp [readSlice_length (bs := pbBs) (off := 0x10) (len := 16) (by omega),
      readSlice_length (bs := pbBs) (off := 0x20) (len := 16) (by omega),
      readSlice_length (bs := pbBs) (off := 0x30) (len := 16) (by omega),
      readSlice_length (bs := pbBs) (off := 0x40) (len := 16) (by omega),
      readSlice_length (bs := pbBs) (off := 0x50) (len := 16) (by omega), hru8])
  rw [hsp_5e0]
  sep_rw [Entails.of_eq mf1]; sep_rw [Entails.of_eq mf0]
  sep_rw [Entails.of_eq mu5]; sep_rw [Entails.of_eq mu4]; sep_rw [Entails.of_eq mu3]
  sep_rw [Entails.of_eq mu2]; sep_rw [Entails.of_eq mu1]; sep_rw [Entails.of_eq mu0]
  have h104 : (readSlice pbBs 0 16 ++ (readSlice pbBs 0x10 16 ++ (readSlice pbBs 0x20 16 ++
      (readSlice pbBs 0x30 16 ++ (readSlice pbBs 0x40 16 ++ (readSlice pbBs 0x50 16 ++ readSlice uBs 0x60 8)))))).length = 0x68 := by
    simp [readSlice_length (bs := pbBs) (off := 0) (len := 16) (by omega),
      readSlice_length (bs := pbBs) (off := 0x10) (len := 16) (by omega),
      readSlice_length (bs := pbBs) (off := 0x20) (len := 16) (by omega),
      readSlice_length (bs := pbBs) (off := 0x30) (len := 16) (by omega),
      readSlice_length (bs := pbBs) (off := 0x40) (len := 16) (by omega),
      readSlice_length (bs := pbBs) (off := 0x50) (len := 16) (by omega), hru8]
  rw [← h104]
  sep_frame

private theorem pack_390_copy {sp0 : BitVec 64} (capDk : Nat) (uTail96 u399b : List (BitVec 8))
    (pbBs : List (BitVec 8)) (_hsp0 : sp0.toNat + 0x980 ≤ 2 ^ 64)
    (hu96 : uTail96.length = 96) (hu399b : u399b.length = 7)
    (hpb_eq : pbBs = (leBytes64 (BitVec.ofNat 64 capDk) ++ uTail96) ++ pbBs.drop 104)
    (hpbBs : pbBs.length = 160) :
    (ptsToU64 (sp0 + 0x390#64) .full (BitVec.ofNat 64 capDk) ∗
      ptsToU8 (sp0 + 0x398#64) .full
        ((BitVec.zeroExtend 64 ((readSlice (readSlice pbBs 0 16) 8 1).getD 0 0#8)).truncate 8) ∗
      ptsTo (sp0 + 0x399#64) .full
        (writeSlice (leBytes128 (word128OfBytesLE (readSlice pbBs 9 16) 0)) 15
          (readSlice (leBytes64 (word64OfBytesLE (readSlice pbBs 0x18 8) 0)) 0 1) ++
          writeSlice u399b 0
            (readSlice (leBytes64 (word64OfBytesLE (readSlice pbBs 0x18 8) 0)) 1 7)) ∗
      ptsTo (sp0 + 0x3b0#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x20 16) 0)) ∗
      ptsTo (sp0 + 0x3c0#64) .full
        (leBytes128 (word128OfBytesLE (readSlice pbBs 0x30 16) 0) ++
          leBytes128 (word128OfBytesLE (readSlice pbBs 0x40 16) 0)) ∗
      ptsTo (sp0 + 0x3e0#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x50 16) 0)) ∗
      ptsToU64 (sp0 + 0x3f0#64) .full (word64OfBytesLE (readSlice pbBs 0x60 8) 0)) ⊢
    ptsTo (sp0 + 0x390#64) .full (leBytes64 (BitVec.ofNat 64 capDk) ++ uTail96) := by
  set uBs := leBytes64 (BitVec.ofNat 64 capDk) ++ uTail96
  have huBs : uBs.length = 104 := by simp [uBs, hu96]
  have hsub16 : readSlice (readSlice pbBs 0 16) 8 1 = readSlice pbBs 8 1 := by
    unfold readSlice
    rw [List.drop_zero, List.drop_take, List.take_take]
    simp
  have hb8 : ptsToU8 (sp0 + 0x398#64) .full
      ((BitVec.zeroExtend 64 ((readSlice (readSlice pbBs 0 16) 8 1).getD 0 0#8)).truncate 8) =
      ptsTo (sp0 + 0x398#64) .full (readSlice pbBs 8 1) := by
    unfold ptsToU8; rw [zext64_trunc8, hsub16, byte_readSlice1 pbBs 8 (by omega)]
  rw [hb8, leBytes128_word128_readSlice16 pbBs 9 (by omega),
    leBytes64_word64_readSlice8 pbBs 0x18 (by omega),
    ws_split_at15 (readSlice pbBs 9 16) u399b (readSlice pbBs 0x18 8)
      (readSlice_length (by omega)) hu399b (readSlice_length (by omega)),
    slice_take23_off pbBs 9 (by omega),
    leBytes128_word128_readSlice16 pbBs 0x20 (by omega),
    leBytes128_word128_readSlice16 pbBs 0x30 (by omega),
    leBytes128_word128_readSlice16 pbBs 0x40 (by omega),
    readSlice_adj_append pbBs 0x30 16 16 (by omega),
    leBytes128_word128_readSlice16 pbBs 0x50 (by omega),
    show ptsToU64 (sp0 + 0x3f0#64) .full (word64OfBytesLE (readSlice pbBs 0x60 8) 0) =
      ptsTo (sp0 + 0x3f0#64) .full (readSlice pbBs 0x60 8) by
      unfold ptsToU64; rw [leBytes64_word64_readSlice8 pbBs 0x60 (by omega)]]
  have m5 := merge_pts_off (base := sp0) (o1 := 0x3e0) (o2 := 0x3f0) (n1 := 16) (n2 := 8)
    (readSlice pbBs 0x50 16) (readSlice pbBs 0x60 8)
    (readSlice_length (by omega)) (readSlice_length (by omega))
  rw [readSlice_adj_append pbBs 0x50 16 8 (by omega)] at m5
  have m4 := merge_pts_off (base := sp0) (o1 := 0x3c0) (o2 := 0x3e0) (n1 := 32) (n2 := 24)
    (readSlice pbBs 0x30 32) (readSlice pbBs 0x50 24)
    (readSlice_length (by omega)) (readSlice_length (by omega))
  rw [readSlice_adj_append pbBs 0x30 32 24 (by omega)] at m4
  have m3 := merge_pts_off (base := sp0) (o1 := 0x3b0) (o2 := 0x3c0) (n1 := 16) (n2 := 56)
    (readSlice pbBs 0x20 16) (readSlice pbBs 0x30 56)
    (readSlice_length (by omega)) (readSlice_length (by omega))
  rw [readSlice_adj_append pbBs 0x20 16 56 (by omega)] at m3
  have m2 := merge_pts_off (base := sp0) (o1 := 0x399) (o2 := 0x3b0) (n1 := 23) (n2 := 72)
    (readSlice pbBs 9 23) (readSlice pbBs 0x20 72)
    (readSlice_length (by omega)) (readSlice_length (by omega))
  rw [readSlice_adj_append pbBs 9 23 72 (by omega)] at m2
  have m1 := merge_pts_off (base := sp0) (o1 := 0x398) (o2 := 0x399) (n1 := 1) (n2 := 95)
    (readSlice pbBs 8 1) (readSlice pbBs 9 95)
    (readSlice_length (by omega)) (readSlice_length (by omega))
  rw [readSlice_adj_append pbBs 8 1 95 (by omega)] at m1
  have htail : readSlice pbBs 8 96 = uTail96 := by
    rw [hpb_eq]; unfold readSlice; dsimp only [uBs]
    rw [List.append_assoc, List.drop_append,
      List.drop_eq_nil_of_le (Nat.le_of_eq (leBytes64_length (BitVec.ofNat 64 capDk))),
      List.nil_append, leBytes64_length (BitVec.ofNat 64 capDk), Nat.sub_self, List.drop_zero,
      List.take_append_of_le_length (Nat.le_of_eq hu96.symm),
      List.take_of_length_le (Nat.le_of_eq hu96)]
  rw [htail] at m1
  have m0 : (ptsToU64 (sp0 + 0x390#64) .full (BitVec.ofNat 64 capDk) ∗
      ptsTo (sp0 + 0x398#64) .full uTail96) = ptsTo (sp0 + 0x390#64) .full uBs :=
    merge_pts_off (base := sp0) (o1 := 0x390) (o2 := 0x398) (n1 := 8) (n2 := 96)
      (leBytes64 (BitVec.ofNat 64 capDk)) uTail96 (leBytes64_length _) hu96
  sep_rw [Entails.of_eq m5]; sep_rw [Entails.of_eq m4]; sep_rw [Entails.of_eq m3]
  sep_rw [Entails.of_eq m2]; sep_rw [Entails.of_eq m1]; sep_rw [Entails.of_eq m0]
  exact Entails.rfl

private theorem read8_of_prefix16 (w : BitVec 64) (rest : List (BitVec 8)) :
    BitVec.extractLsb' 0 64 (word128OfBytesLE (readSlice (leBytes64 w ++ rest) 0 16) 0) = w := by
  have hs : readSlice (leBytes64 w ++ rest) 0 16 = leBytes64 w ++ rest.take 8 := by
    unfold readSlice
    rw [List.drop_zero, List.take_append, leBytes64_length w,
      List.take_of_length_le (Nat.le_trans (Nat.le_of_eq (leBytes64_length w)) (by decide))]
  rw [hs]; unfold word128OfBytesLE
  have hlo : ∀ (hi lo : BitVec 64), (hi ++ lo).extractLsb' 0 64 = lo := fun hi lo => by
    apply BitVec.eq_of_getLsbD_eq; intro i hlt
    rw [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_append]; simp [hlt]
  rw [hlo]; unfold word64OfBytesLE word32OfBytesLE
  have hg : ∀ i < 8, (leBytes64 w ++ rest.take 8).getD i 0#8 = (leBytes64 w).getD i 0#8 := fun i hi => by
    have hlt : i < (leBytes64 w).length := by rw [leBytes64_length w]; exact hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
  rw [hg 0 (by decide), hg 1 (by decide), hg 2 (by decide), hg 3 (by decide),
    hg 4 (by decide), hg 5 (by decide), hg 6 (by decide), hg 7 (by decide)]
  exact word64OfBytesLE_leBytes64 w

private theorem fg64_in {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx : SepProp}
    {rb : MachineRegs} {P R : SepProp} {post : BitVec 64 → SepProp} (a w : BitVec 64)
    (hk : Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsToUninit a 8 ∗ R) post)
    (hp : P ⊢ ptsToU64 a .full w ∗ R := by sep_frame; exact Entails.rfl) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post :=
  reaches_bupd_in (forget_u64 a w) hp hk

private theorem mg_in {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx : SepProp}
    {rb : MachineRegs} {P R : SepProp} {post : BitVec 64 → SepProp}
    (base : BitVec 64) (m n : Nat)
    (hk : Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsToUninit base (m + n) ∗ R) post)
    (hmn : m + n ≤ 2 ^ 64 := by decide)
    (hp : P ⊢ (ptsToUninit base m ∗ ptsToUninit (base + BitVec.ofNat 64 m) n) ∗ R := by
      try simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post :=
  reaches_merge_uninit_in base m n hmn hp hk

private theorem arm3_uc_err_033c {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ekW0 : BitVec 64) (ekTail48 : List (BitVec 8))
    (pb : V1State) (v : V1State.Chunked.Ct1Received)
    (u : V1State.Unchunked.EkSentCt1Received) (err : Error)
    (physAvail slotsAvail pa1 sa1 : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hek48 : ekTail48.length = 48) (hpb : pb.innerState = some (.ct1Received v))
    (huc : v.uc = some u) (huc_res : EkSentCt1Received.from_pb (spqrAuthApi F) u = .error (.err err))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hpa1 : physAvail - ekSentCt1RecvFromPbPhysNeed deps u ≤ pa1)
    (hsa1 : slotsAvail - ekSentCt1RecvFromPbSlotsNeed deps u ≤ sa1) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x033c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit sp0 0x5e8 ∗
        ptsToU64 (sp0 + 0x5e8#64) .full ekW0 ∗ ptsTo (sp0 + 0x5f0#64) .full ekTail48 ∗
        ptsToUninit (sp0 + 0x620#64) 0x150 ∗
        EkSentCt1ReceivedResultOwn (F := F) m.Block (sp0 + 0x770#64) .full (.error (.err err)) ∗
        ptsToUninit (sp0 + 0x7d8#64) 0x138 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗ OptEncHeap m.Block v.sendingEk ekW0 ekTail48 ∗
        ptsToUninit pbPtr 0x78 ∗ ptsTo (pbPtr + 0x78#64) .full ekTail48 ∗
        ptsToUninit (pbPtr + 0xa8#64) 56 ∗ m.Heap pa1 sa1)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only []
  have hsp0_16 := hb.sp0_align16; have hsp0_bnd := hb.sp0_bound
  have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err) := by
    simp [States.from_pb, hpb,
      CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.from_pb, huc, huc_res,
      Bind.bind, Except.bind, Functor.map, Except.map]
  have hpa_err : physAvail - statesFromPbPhysNeed deps pb ≤ pa1 := by
    cases h_au : u.auth <;>
      simp only [statesFromPbPhysNeed, optCallAuthPhys, ekSentCt1RecvFromPbPhysNeed,
        hpb, huc, h_au] at hpa1 ⊢ <;> omega
  have hsa_err : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa1 := by
    cases h_au : u.auth <;>
      simp only [statesFromPbSlotsNeed, optCallAuthSlots, ekSentCt1RecvFromPbSlotsNeed,
        hpb, huc, h_au] at hsa1 ⊢ <;> omega
  have hrb : rb = { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr } := by
    cases rb; subst hsp hx19; rfl
  conv in regsOwn _ => rw [hrb]
  dsimp only [EkSentCt1ReceivedResultOwn]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun tail72 => ?_
  refine Reaches.mono_pre
    (show _ ⊢ ⌜((rb0.sp - 0x980#64) + 0x770#64).toNat + 0x68 ≤ 2 ^ 64 ∧ tail72.length = 72⌝ ∗ _
      by sep_frame; exact Entails.rfl)
    (Reaches.pure_left fun ⟨_, htail72⟩ => ?_)
  refine pull_ctx_regs (by sep_frame; exact Entails.rfl) (by sep_frame; exact Entails.rfl) ?_
  refine open_spqrErr_3u64_in (((rb0.sp - 0x980#64) + 0x770#64) + 8#64) err
    (by sep_frame; exact Entails.rfl) fun w0 w1 w2 => ?_
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hsub2 : ctx ⊢ CodeAtomLoaded arm3_033cAtom (shiftStatesAt pl 0x33c#64) :=
    hcode.trans codeAtomLoaded_arm3_033c
  have hcode_box2 : True ∧ (ctx ⊢ CodeAtomLoaded statesFromPbAtom pl) := ⟨trivial, hcode⟩
  clear hcode
  rw [← shiftStatesAt_addr pl (id := arm3_033cAtom.id) 0x33c#64 0x0000#64 0x033c#64]
  generalize hwTag : vecNoneNicheWord = wTag
  sym_steps to 0x0014
  sym_branch hcond2
  · subst hwTag
    rw [shiftStatesAt_addr pl (id := arm3_033cAtom.id) 0x33c#64 0x0ce4#64 0x1020#64]
    have hcode := hcode_box2.2; clear hcode_box2 hsub2
    refine fg64_in ((rb0.sp - 0x980#64) + 0x770#64) vecNoneNicheWord ?_; refine fg64_in ((rb0.sp - 0x980#64) + 0x778#64) w0 ?_
    refine fg64_in ((rb0.sp - 0x980#64) + 0x780#64) w1 ?_; refine fg64_in ((rb0.sp - 0x980#64) + 0x788#64) w2 ?_
    refine reaches_bupd_in
      (show ptsTo ((rb0.sp - 0x980#64) + 0x790#64) .full tail72 ⊢
          |==> ptsToUninit ((rb0.sp - 0x980#64) + 0x790#64) 72 by
        rw [← htail72]; exact ptsTo_uninit_of_full _ _)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in
      (show ptsTo (pbPtr + 0x78#64) .full ekTail48 ⊢ |==> ptsToUninit (pbPtr + 0x78#64) 48 by
        rw [← hek48]; exact ptsTo_uninit_of_full _ _)
      (by sep_frame; exact Entails.rfl) ?_
    refine mg_in ((rb0.sp - 0x980#64) + 0x620#64) 0x150 8 ?_; refine mg_in ((rb0.sp - 0x980#64) + 0x620#64) 0x158 8 ?_
    refine mg_in ((rb0.sp - 0x980#64) + 0x620#64) 0x160 8 ?_; refine mg_in ((rb0.sp - 0x980#64) + 0x620#64) 0x168 8 ?_
    refine mg_in ((rb0.sp - 0x980#64) + 0x620#64) 0x170 72 ?_; refine mg_in ((rb0.sp - 0x980#64) + 0x620#64) 0x1b8 0x138 ?_
    refine mg_in pbPtr 0x78 48 ?_; refine mg_in pbPtr 0xa8 56 ?_
    refine jump_with_rb
      (fun rbCur hrbCur => arm3_err_1020 deps rb0 rbCur pbPtr sretPtr ekW0 ekTail48 v.sendingEk pb err
        physAvail slotsAvail pa1 sa1 hpl hcode hb hek48 herr
        (by subst hrbCur; exact csStatesFrame_step hcsF _)
        (by subst hrbCur; rfl) (by subst hrbCur; rfl) hpa_err hsa_err)
      (by sep_cancel)
  · subst hwTag; exfalso; revert hcond2; decide

private theorem arm3_uc_ok_033c {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr ekW0 : BitVec 64) (ekTail48 : List (BitVec 8))
    (pb : V1State) (v : V1State.Chunked.Ct1Received)
    (u : V1State.Unchunked.EkSentCt1Received) (uc : EkSentCt1Received (spqrAuthApi F))
    (physAvail slotsAvail pa1 sa1 : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hek48 : ekTail48.length = 48) (hpb : pb.innerState = some (.ct1Received v))
    (huc : v.uc = some u) (huc_res : EkSentCt1Received.from_pb (spqrAuthApi F) u = .ok uc)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx23 : rb.x23 = (rb0.sp - 0x980#64) + 0x360#64)
    (hx25 : rb.x25 = (rb0.sp - 0x980#64) + 0x250#64) (hx28 : rb.x28 = pbPtr)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa1 : physAvail - ekSentCt1RecvFromPbPhysNeed deps u ≤ pa1)
    (hsa1 : slotsAvail - ekSentCt1RecvFromPbSlotsNeed deps u ≤ sa1) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x033c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit sp0 0x5e8 ∗
        ptsToU64 (sp0 + 0x5e8#64) .full ekW0 ∗ ptsTo (sp0 + 0x5f0#64) .full ekTail48 ∗
        ptsToUninit (sp0 + 0x620#64) 0x150 ∗
        EkSentCt1ReceivedResultOwn (F := F) m.Block (sp0 + 0x770#64) .full (.ok uc) ∗
        ptsToUninit (sp0 + 0x7d8#64) 0x138 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗ OptEncHeap m.Block v.sendingEk ekW0 ekTail48 ∗
        ptsToUninit pbPtr 0x78 ∗ ptsTo (pbPtr + 0x78#64) .full ekTail48 ∗
        ptsToUninit (pbPtr + 0xa8#64) 56 ∗ m.Heap pa1 sa1)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only []
  have hsp0_16 := hb.sp0_align16; have hsp0_bnd := hb.sp0_bound
  have hrb : rb =
      { rb with
        sp := rb0.sp - 0x980#64, x19 := sretPtr, x23 := (rb0.sp - 0x980#64) + 0x360#64,
        x25 := (rb0.sp - 0x980#64) + 0x250#64, x28 := pbPtr, x29 := (rb0.sp - 0x980#64) + 0x920#64 } := by
    cases rb; dsimp only at hsp hx19 hx23 hx25 hx28 hx29; subst hsp hx19 hx28; rw [hx23, hx25, hx29]
  conv in regsOwn _ => rw [hrb]
  dsimp only [EkSentCt1ReceivedResultOwn]
  refine open_ucOwn_in m ((rb0.sp - 0x980#64) + 0x770#64) uc (by sep_frame; exact Entails.rfl)
    fun up => ?_
  rw [ptsToUninit_add (addr := rb0.sp - 0x980#64) (m := 0xe8) (n := 0x500) (by decide),
    ptsToUninit_add (addr := (rb0.sp - 0x980#64) + 0xe8#64) (m := 8) (n := 0x4f8) (by decide),
    ptsToUninit_add (addr := ((rb0.sp - 0x980#64) + 0xe8#64) + 8#64) (m := 8) (n := 0x4f0) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hsub2 : ctx ⊢ CodeAtomLoaded arm3_033cAtom (shiftStatesAt pl 0x33c#64) :=
    hcode.trans codeAtomLoaded_arm3_033c
  have hcode_box2 : True ∧ (ctx ⊢ CodeAtomLoaded statesFromPbAtom pl) := ⟨trivial, hcode⟩
  clear hcode
  rw [← shiftStatesAt_addr pl (id := arm3_033cAtom.id) 0x33c#64 0x0000#64 0x033c#64]
  sym_steps to 0x0014
  sym_branch hcond2
  · exact False.elim (ofNat64_ne_nicheMinus1 up.rk63 ((cmn_minus1_beq_iff _).mp hcond2))
  · sym_steps to 0x003c
    sym_branch hcond3
    · rw [shiftStatesAt_addr pl (id := arm3_033cAtom.id) 0x33c#64 0x0f8c#64 0x12c8#64]
      have hcode := hcode_box2.2; clear hcode_box2 hsub2
      cases hek : v.sendingEk with
      | some epb =>
        dsimp only [OptEncHeap]
        conv in (∃ₛ _ : Nat, _) =>
          simp only [LibsignalBinary.Proofs.Spqr.StatesFromPbUtil.pure_sepConj_eq_exists, sepExists_sepConj_right]
        simp only [sepExists_sepConj_left, sepExists_sepConj_right]
        refine Reaches.exists_left fun cap0 => Reaches.exists_left fun ⟨hc0, hw0⟩ => ?_
        exact False.elim (ofNat64_ne_nicheMinus1 hc0 (hw0 ▸ (cmn_minus1_beq_iff ekW0).mp hcond3))
      | none =>
        have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
          simp [States.from_pb, hpb,
            CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.from_pb, huc, huc_res,
            encoderFromPbStateDecode, hek, Bind.bind, Except.bind, Functor.map, Except.map]
        have hpa_none : physAvail - statesFromPbPhysNeed deps pb ≤ pa1 := by
          cases h_au : u.auth <;>
            simp only [statesFromPbPhysNeed, optCallAuthPhys, ekSentCt1RecvFromPbPhysNeed,
              hpb, huc, h_au] at hpa1 ⊢ <;> omega
        have hsa_none : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa1 := by
          cases h_au : u.auth <;>
            simp only [statesFromPbSlotsNeed, optCallAuthSlots, ekSentCt1RecvFromPbSlotsNeed,
              hpb, huc, h_au] at hsa1 ⊢ <;> omega
        dsimp only [OptEncHeap]
        refine Reaches.mono_pre (show _ ⊢ ⌜ekW0 = vecNoneNicheWord⌝ ∗ _ by sep_frame; exact Entails.rfl)
          (Reaches.pure_left fun _ => ?_)
        refine pull_ctx_regs (by sep_frame; exact Entails.rfl) (by sep_frame; exact Entails.rfl) ?_
        have h5e8_bnd : ((rb0.sp - 0x980#64) + 0x5e8#64).toNat + 0x38 ≤ 2 ^ 64 :=
          add_ofNat_bound hsp0_bnd (by decide)
        have hfg5e8 := forget_optNiche_none ((rb0.sp - 0x980#64) + 0x5e8#64) ekW0 ekTail48 0x38
          (by decide) (by omega)
        rw [show ((rb0.sp - 0x980#64) + 0x5e8#64) + 8#64 = (rb0.sp - 0x980#64) + 0x5f0#64 by
          rw [BitVec.add_assoc]; rfl] at hfg5e8
        refine reaches_bupd_in hfg5e8 (by sep_frame; exact Entails.rfl) ?_
        refine fg64_in ((rb0.sp - 0x980#64) + 0x770#64) (BitVec.ofNat 64 up.capRk) ?_; refine fg64_in ((rb0.sp - 0x980#64) + 0x778#64) up.bufRk ?_
        refine fg64_in ((rb0.sp - 0x980#64) + 0x780#64) (BitVec.ofNat 64 uc.auth.rootKey.length) ?_; refine fg64_in ((rb0.sp - 0x980#64) + 0x788#64) (BitVec.ofNat 64 up.capMk) ?_
        refine fg64_in ((rb0.sp - 0x980#64) + 0x790#64) up.bufMk ?_; refine fg64_in ((rb0.sp - 0x980#64) + 0x798#64) (BitVec.ofNat 64 uc.auth.macKey.length) ?_
        refine fg64_in ((rb0.sp - 0x980#64) + 0x7a0#64) (BitVec.ofNat 64 up.capDk) ?_; refine fg64_in ((rb0.sp - 0x980#64) + 0x7a8#64) up.bufDk ?_
        refine fg64_in ((rb0.sp - 0x980#64) + 0x7b0#64) (BitVec.ofNat 64 uc.dk.length) ?_; refine fg64_in ((rb0.sp - 0x980#64) + 0x7b8#64) (BitVec.ofNat 64 up.capCt1) ?_
        refine fg64_in ((rb0.sp - 0x980#64) + 0x7c0#64) up.bufCt1 ?_; refine fg64_in ((rb0.sp - 0x980#64) + 0x7c8#64) (BitVec.ofNat 64 uc.ct1.length) ?_
        refine fg64_in ((rb0.sp - 0x980#64) + 0x7d0#64) uc.epoch ?_
        refine reaches_bupd_in
          (show ptsTo (pbPtr + 0x78#64) .full ekTail48 ⊢ |==> ptsToUninit (pbPtr + 0x78#64) 48 by
            rw [← hek48]; exact ptsTo_uninit_of_full _ _)
          (by sep_frame; exact Entails.rfl) ?_
        refine mg_in ((rb0.sp - 0x980#64) + 0xf8#64) 0x4f0 0x38 ?_; refine mg_in ((rb0.sp - 0x980#64) + 0xf8#64) 0x528 0x150 ?_
        refine mg_in ((rb0.sp - 0x980#64) + 0xf8#64) 0x678 8 ?_; refine mg_in ((rb0.sp - 0x980#64) + 0xf8#64) 0x680 8 ?_
        refine mg_in ((rb0.sp - 0x980#64) + 0xf8#64) 0x688 8 ?_; refine mg_in ((rb0.sp - 0x980#64) + 0xf8#64) 0x690 8 ?_
        refine mg_in ((rb0.sp - 0x980#64) + 0xf8#64) 0x698 8 ?_; refine mg_in ((rb0.sp - 0x980#64) + 0xf8#64) 0x6a0 8 ?_
        refine mg_in ((rb0.sp - 0x980#64) + 0xf8#64) 0x6a8 8 ?_; refine mg_in ((rb0.sp - 0x980#64) + 0xf8#64) 0x6b0 8 ?_
        refine mg_in ((rb0.sp - 0x980#64) + 0xf8#64) 0x6b8 8 ?_; refine mg_in ((rb0.sp - 0x980#64) + 0xf8#64) 0x6c0 8 ?_
        refine mg_in ((rb0.sp - 0x980#64) + 0xf8#64) 0x6c8 8 ?_; refine mg_in ((rb0.sp - 0x980#64) + 0xf8#64) 0x6d0 8 ?_
        refine mg_in ((rb0.sp - 0x980#64) + 0xf8#64) 0x6d8 8 ?_; refine mg_in ((rb0.sp - 0x980#64) + 0xf8#64) 0x6e0 0x138 ?_
        refine mg_in pbPtr 0x78 48 ?_; refine mg_in pbPtr 0xa8 56 ?_
        refine jump_with_rb
          (fun rbCur hrbCur => arm3_err_12c8 deps rb0 rbCur pbPtr sretPtr uc up pb physAvail slotsAvail pa1 sa1
            hpl hcode hb herr
            (by subst hrbCur; exact csStatesFrame_step hcsF _)
            (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl)
            (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl)
            (by subst hrbCur; rfl) (by subst hrbCur; rfl) hpa_none hsa_none)
          (by sep_cancel)
    · rw [shiftStatesAt_addr pl (id := arm3_033cAtom.id) 0x33c#64 0x0040#64 0x037c#64]
      have hcode := hcode_box2.2; clear hcode_box2 hsub2
      cases hek : v.sendingEk with
      | none =>
        dsimp only [OptEncHeap]
        refine Reaches.mono_pre (show _ ⊢ ⌜ekW0 = vecNoneNicheWord⌝ ∗ _ by sep_frame; exact Entails.rfl)
          (Reaches.pure_left fun hek0 => ?_)
        subst hek0; exfalso; revert hcond3; decide
      | some epb =>
        refine fg64_in ((rb0.sp - 0x980#64) + 0x770#64) (BitVec.ofNat 64 up.capRk) ?_; refine fg64_in ((rb0.sp - 0x980#64) + 0x778#64) up.bufRk ?_
        refine fg64_in ((rb0.sp - 0x980#64) + 0x780#64) (BitVec.ofNat 64 uc.auth.rootKey.length) ?_; refine fg64_in ((rb0.sp - 0x980#64) + 0x788#64) (BitVec.ofNat 64 up.capMk) ?_
        refine fg64_in ((rb0.sp - 0x980#64) + 0x790#64) up.bufMk ?_; refine fg64_in ((rb0.sp - 0x980#64) + 0x7a0#64) (BitVec.ofNat 64 up.capDk) ?_
        refine fg64_in ((rb0.sp - 0x980#64) + 0x7a8#64) up.bufDk ?_; refine fg64_in ((rb0.sp - 0x980#64) + 0x7b8#64) (BitVec.ofNat 64 up.capCt1) ?_
        refine fg64_in ((rb0.sp - 0x980#64) + 0x7c0#64) up.bufCt1 ?_
        refine mg_in ((rb0.sp - 0x980#64) + 0x620#64) 0x150 8 ?_; refine mg_in ((rb0.sp - 0x980#64) + 0x620#64) 0x158 8 ?_
        refine mg_in ((rb0.sp - 0x980#64) + 0x620#64) 0x160 8 ?_; refine mg_in ((rb0.sp - 0x980#64) + 0x620#64) 0x168 8 ?_
        refine mg_in ((rb0.sp - 0x980#64) + 0x620#64) 0x170 8 ?_; refine mg_in ((rb0.sp - 0x980#64) + 0x7a0#64) 8 8 ?_
        refine mg_in ((rb0.sp - 0x980#64) + 0x7b8#64) 8 8 ?_
        refine jump_with_rb
          (fun rbCur hrbCur => arm3_after_ek_037c deps rb0 rbCur pbPtr sretPtr ekW0 ekTail48 uc up pb v u epb
            physAvail slotsAvail pa1 sa1 hpl hcode hb hek48 hpb huc huc_res hek
            (by subst hrbCur; exact csStatesFrame_step hcsF _)
            (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl)
            (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl)
            (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl)
            (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl)
            (by subst hrbCur; rfl) (by subst hrbCur; rfl) hpa1 hsa1)
          (by sep_cancel)

theorem exec_arm3_ct1Received {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr : BitVec 64)
    (pb : V1State) (v : V1State.Chunked.Ct1Received)
    (physAvail slotsAvail : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (heks : ctx ⊢ CodeAtomLoaded ekSentCt1RecvFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hr : ArmEntryRegs rb0 rb pbPtr sretPtr)
    (hpb : pb.innerState = some (.ct1Received v)) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0294#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        ptsToUninit pbPtr 8 ∗
        ChunkedCt1ReceivedPBOwn m.Block (pbPtr + 8#64) .full v ∗
        ptsToUninit (pbPtr + 0xa8#64) 56 ∗
        m.Heap physAvail slotsAvail)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  let sp0 := rb0.sp - 0x980#64
  have hsp0_16 := hb.sp0_align16; have hsp0_bnd := hb.sp0_bound
  dsimp only [ChunkedCt1ReceivedPBOwn]
  rw [show (pbPtr + 8#64) + 0x68#64 = pbPtr + 0x70#64 by rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre
    (by sep_rw [unpack_optPolyEncoderPB m.Block (pbPtr + 0x70#64) v.sendingEk]; exact Entails.rfl) ?_
  simp only [sepExists_sepConj_left]
  refine Reaches.exists_left fun ekW0 => Reaches.exists_left fun ekTail48 => ?_
  refine Reaches.mono_pre
    (show _ ⊢ ⌜(pbPtr + 8#64).toNat + 0xa0 ≤ 2 ^ 64⌝ ∗
      ⌜(pbPtr + 0x70#64).toNat + 0x38 ≤ 2 ^ 64 ∧ ekTail48.length = 48⌝ ∗ _
      by sep_frame; exact Entails.rfl)
    (Reaches.pure_left fun _ => Reaches.pure_left fun ⟨_, hek48⟩ => ?_)
  have hs580 : ∀ p : BitVec 64, ptsToUninit p 0xa0 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 0x10#64) 16 ∗ ptsToUninit (p + 0x20#64) 16 ∗
        ptsToUninit (p + 0x30#64) 16 ∗ ptsToUninit (p + 0x40#64) 16 ∗ ptsToUninit (p + 0x50#64) 16 ∗
        ptsToUninit (p + 0x60#64) 16 ∗ ptsToUninit (p + 0x70#64) 16 ∗ ptsToUninit (p + 0x80#64) 16 ∗
        ptsToUninit (p + 0x90#64) 16) := fun p => by
    rw [ptsToUninit_add (addr := p) (m := 16) (n := 0x90) (by decide),
      ptsToUninit_add (addr := p + 16#64) (m := 16) (n := 0x80) (by decide),
      ptsToUninit_add (addr := (p + 16#64) + 16#64) (m := 16) (n := 0x70) (by decide),
      ptsToUninit_add (addr := ((p + 16#64) + 16#64) + 16#64) (m := 16) (n := 0x60) (by decide),
      ptsToUninit_add (addr := (((p + 16#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 0x50) (by decide),
      ptsToUninit_add (addr := ((((p + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 0x40) (by decide),
      ptsToUninit_add (addr := (((((p + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 0x30) (by decide),
      ptsToUninit_add (addr := ((((((p + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 0x20) (by decide),
      ptsToUninit_add (addr := (((((((p + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 0x10) (by decide)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hrb_entry : rb =
      { rb with
        sp := sp0, x19 := sretPtr, x23 := sp0 + 0x360#64,
        x25 := sp0 + 0x250#64, x28 := pbPtr, x29 := sp0 + 0x920#64 } := by
    cases rb
    have hsp := hr.hsp; have hx19 := hr.hx19; have hx23 := hr.hx23
    have hx25 := hr.hx25; have hx28 := hr.hx28; have hx29 := hr.hx29
    dsimp only [sp0] at hsp hx19 hx23 hx25 hx28 hx29 ⊢
    subst hsp hx19 hx28; rw [hx23, hx25, hx29]
  refine pull_ctx_regs (by sep_frame; exact Entails.rfl) (by sep_frame; exact Entails.rfl) ?_
  rcases huc : v.uc with _ | u
  · -- Case 1: `v.uc = none`
    have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.from_pb, huc,
        Bind.bind, Except.bind, Functor.map, Except.map]
    dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun uTail96 => ?_
    refine Reaches.mono_pre
      (show _ ⊢ ⌜(pbPtr + 8#64).toNat + 0x68 ≤ 2 ^ 64 ∧ uTail96.length = 96⌝ ∗ _
        by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun ⟨_, hu96⟩ => ?_)
    set uBs := leBytes64 vecNoneNicheWord ++ uTail96
    set pbBs := uBs ++ (leBytes64 ekW0 ++ ekTail48)
    have huBs : uBs.length = 104 := by simp [uBs, hu96]
    have hpbBs : pbBs.length = 160 := by simp [pbBs, huBs, hek48]
    have hm_pb : (ptsToU64 (pbPtr + 8#64) .full vecNoneNicheWord ∗
        ptsTo ((pbPtr + 8#64) + 8#64) .full uTail96 ∗
        ptsTo (pbPtr + 0x70#64) .full (leBytes64 ekW0 ++ ekTail48)) =
        ptsTo (pbPtr + 8#64) .full pbBs := by
      dsimp only [ptsToU64]
      rw [show (pbPtr + 8#64) + 8#64 = pbPtr + 0x10#64 by rw [BitVec.add_assoc, ← BitVec.ofNat_add],
        ← sepConj_assoc,
        merge_pts_off (base := pbPtr) (o1 := 8) (o2 := 0x10) (n1 := 8) (n2 := 96)
          (leBytes64 vecNoneNicheWord) uTail96 (leBytes64_length _) hu96,
        merge_pts_off (base := pbPtr) (o1 := 8) (o2 := 0x70) (n1 := 104) (n2 := 56)
          uBs (leBytes64 ekW0 ++ ekTail48) huBs (by simp [hek48])]
    refine Reaches.mono_pre (by sep_rw [Entails.of_eq hm_pb]; exact Entails.rfl) ?_
    rw [ptsToUninit_add (addr := rb0.sp - 0x980#64) (m := 0x580) (n := 0x390) (by decide),
      ptsToUninit_add (addr := (rb0.sp - 0x980#64) + 0x580#64) (m := 0xa0) (n := 0x2f0) (by decide),
      hs580 ((rb0.sp - 0x980#64) + 0x580#64)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    conv in regsOwn _ => rw [hrb_entry]
    have hsub : ctx ⊢ CodeAtomLoaded arm3_0294Atom (shiftStatesAt pl 0x294#64) := hcode.trans codeAtomLoaded_arm3_0294
    have hcode_box : True ∧ (ctx ⊢ CodeAtomLoaded statesFromPbAtom pl) := ⟨trivial, hcode⟩; clear hcode
    rw [← shiftStatesAt_addr pl (id := arm3_0294Atom.id) 0x294#64 0x0000#64 0x0294#64]
    dsimp only [sp0]; sym_steps to 0x0058
    have hx8_eq : BitVec.extractLsb' 0 64 (word128OfBytesLE (readSlice pbBs 0 16) 0) = vecNoneNicheWord := by
      have hp : pbBs = leBytes64 vecNoneNicheWord ++ (uTail96 ++ (leBytes64 ekW0 ++ ekTail48)) := by
        simp [pbBs, uBs, List.append_assoc]
      rw [hp]; exact read8_of_prefix16 vecNoneNicheWord _
    sym_branch hcond
    · rw [shiftStatesAt_addr pl (id := arm3_0294Atom.id) 0x294#64 0x0d88#64 0x101c#64]
      have hcode := hcode_box.2; clear hcode_box hsub
      rw [leBytes128_word128_readSlice16 pbBs 0 (by omega)]
      refine pull_ctx_regs (by sep_frame; exact Entails.rfl) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_bupd_in (split_580_copy uBs ekW0 ekTail48 hsp0_bnd huBs hek48) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_bupd_in
        (show ptsTo (pbPtr + 8#64) .full pbBs ⊢ |==> ptsToUninit (pbPtr + 8#64) 0xa0 by
          rw [← hpbBs]; exact ptsTo_uninit_of_full _ _)
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x580 0x68 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in pbPtr 8 0xa0 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in pbPtr 0xa8 56 (by decide) (by sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x1020
      refine intro_stateDecode_cur ?_
      refine jump_with_rb
        (fun rbCur hrbCur => arm3_err_1020 deps rb0 rbCur pbPtr sretPtr ekW0 ekTail48 v.sendingEk pb .stateDecode
          physAvail slotsAvail physAvail slotsAvail hpl hcode hb hek48 herr
          (by subst hrbCur; exact csStatesFrame_step hr.csF _)
          (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by omega) (by omega))
        (by sep_cancel)
    · rw [hx8_eq] at hcond; exfalso; revert hcond; decide
  · -- Case 2: `v.uc = some u`
    dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn]
    refine open_reloc_ucPB_in m (pbPtr + 8#64) u (by sep_frame; exact Entails.rfl)
      fun capDk uTail96 H_uc hdk63 hu96 hrep_u => ?_
    set uBs := leBytes64 (BitVec.ofNat 64 capDk) ++ uTail96
    set pbBs := uBs ++ (leBytes64 ekW0 ++ ekTail48)
    have huBs : uBs.length = 104 := by simp [uBs, hu96]
    have hpbBs : pbBs.length = 160 := by simp [pbBs, huBs, hek48]
    have hpb_eq : pbBs = (leBytes64 (BitVec.ofNat 64 capDk) ++ uTail96) ++ pbBs.drop 104 := by
      dsimp only [pbBs]; rw [List.drop_append_of_le_length (Nat.le_of_eq huBs.symm),
        List.drop_eq_nil_of_le (Nat.le_of_eq huBs), List.nil_append]
    have hm_pb : (ptsTo (pbPtr + 8#64) .full uBs ∗ ptsTo (pbPtr + 0x70#64) .full (leBytes64 ekW0 ++ ekTail48)) =
        ptsTo (pbPtr + 8#64) .full pbBs :=
      merge_pts_off (base := pbPtr) (o1 := 8) (o2 := 0x70) (n1 := 104) (n2 := 56)
        uBs (leBytes64 ekW0 ++ ekTail48) huBs (by simp [hek48])
    refine Reaches.mono_pre (by sep_rw [Entails.of_eq hm_pb]; exact Entails.rfl) ?_
    have hs390 : ptsToUninit ((rb0.sp - 0x980#64) + 0x390#64) 0x68 =
        (ptsToUninit ((rb0.sp - 0x980#64) + 0x390#64) 8 ∗ ptsToUninit ((rb0.sp - 0x980#64) + 0x398#64) 1 ∗
          ptsToUninit ((rb0.sp - 0x980#64) + 0x399#64) 23 ∗ ptsToUninit ((rb0.sp - 0x980#64) + 0x3b0#64) 16 ∗
          ptsToUninit ((rb0.sp - 0x980#64) + 0x3c0#64) 32 ∗ ptsToUninit ((rb0.sp - 0x980#64) + 0x3e0#64) 16 ∗
          ptsToUninit ((rb0.sp - 0x980#64) + 0x3f0#64) 8) := by
      rw [ptsToUninit_add (addr := (rb0.sp - 0x980#64) + 0x390#64) (m := 8) (n := 0x60) (by decide),
        ptsToUninit_add (addr := ((rb0.sp - 0x980#64) + 0x390#64) + 8#64) (m := 1) (n := 0x5f) (by decide),
        ptsToUninit_add (addr := (((rb0.sp - 0x980#64) + 0x390#64) + 8#64) + 1#64) (m := 23) (n := 0x48) (by decide),
        ptsToUninit_add (addr := ((((rb0.sp - 0x980#64) + 0x390#64) + 8#64) + 1#64) + 23#64) (m := 16) (n := 0x38) (by decide),
        ptsToUninit_add (addr := (((((rb0.sp - 0x980#64) + 0x390#64) + 8#64) + 1#64) + 23#64) + 16#64) (m := 32) (n := 0x18) (by decide),
        ptsToUninit_add (addr := ((((((rb0.sp - 0x980#64) + 0x390#64) + 8#64) + 1#64) + 23#64) + 16#64) + 32#64) (m := 16) (n := 8) (by decide)]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    rw [ptsToUninit_add (addr := rb0.sp - 0x980#64) (m := 0x390) (n := 0x580) (by decide),
      ptsToUninit_add (addr := (rb0.sp - 0x980#64) + 0x390#64) (m := 0x68) (n := 0x518) (by decide),
      ptsToUninit_add (addr := ((rb0.sp - 0x980#64) + 0x390#64) + 0x68#64) (m := 0x188) (n := 0x390) (by decide),
      ptsToUninit_add (addr := (((rb0.sp - 0x980#64) + 0x390#64) + 0x68#64) + 0x188#64) (m := 0xa0) (n := 0x2f0) (by decide),
      ptsToUninit_add (addr := ((((rb0.sp - 0x980#64) + 0x390#64) + 0x68#64) + 0x188#64) + 0xa0#64) (m := 0x150) (n := 0x1a0) (by decide),
      ptsToUninit_add (addr := (((((rb0.sp - 0x980#64) + 0x390#64) + 0x68#64) + 0x188#64) + 0xa0#64) + 0x150#64) (m := 0x68) (n := 0x138) (by decide)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    rw [hs390, hs580 ((rb0.sp - 0x980#64) + 0x580#64)]
    refine materialize_bytes_in ((rb0.sp - 0x980#64) + 0x399#64) 23 (by sep_frame; exact Entails.rfl) fun u399 hu399 => ?_
    set u399a := u399.take 16; set u399b := u399.drop 16
    have hu399a : u399a.length = 16 := by simp [u399a, List.length_take, hu399]
    have hu399b : u399b.length = 7 := by simp [u399b, List.length_drop, hu399]
    have hu399_eq : u399 = u399a ++ u399b := (List.take_append_drop 16 u399).symm
    conv in ptsTo ((rb0.sp - 0x980#64) + 0x399#64) _ _ => rw [hu399_eq]
    conv in regsOwn _ => rw [hrb_entry]
    have hsub : ctx ⊢ CodeAtomLoaded arm3_0294Atom (shiftStatesAt pl 0x294#64) := hcode.trans codeAtomLoaded_arm3_0294
    have hcode_box : True ∧ (ctx ⊢ CodeAtomLoaded statesFromPbAtom pl) := ⟨trivial, hcode⟩; clear hcode
    rw [← shiftStatesAt_addr pl (id := arm3_0294Atom.id) 0x294#64 0x0000#64 0x0294#64]
    dsimp only [sp0]; sym_steps to 0x0058
    have hx8_eq : BitVec.extractLsb' 0 64 (word128OfBytesLE (readSlice pbBs 0 16) 0) = BitVec.ofNat 64 capDk := by
      have hp : pbBs = leBytes64 (BitVec.ofNat 64 capDk) ++ (uTail96 ++ (leBytes64 ekW0 ++ ekTail48)) := by
        simp [pbBs, uBs, List.append_assoc]
      rw [hp]; exact read8_of_prefix16 (BitVec.ofNat 64 capDk) _
    sym_branch hcond
    · rw [hx8_eq] at hcond; exact False.elim (ofNat64_ne_nicheMinus1 hdk63 ((cmn_minus1_beq_iff _).mp hcond))
    · conv in regsOwn _ => rw [hx8_eq]
      sym_steps to 0x00a4
      rw [leBytes128_word128_readSlice16 pbBs 0 (by omega),
        shiftStatesAt_addr pl (id := arm3_0294Atom.id) 0x294#64 0x00a4#64 0x0338#64]
      have hcode := hcode_box.2; clear hcode_box hsub
      have h390_bnd : (sp0 + 0x390#64).toNat + 0x68 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
      have hpack_u := (sepConj_mono_left H_uc
        (pack_390_copy capDk uTail96 u399b pbBs hsp0_bnd hu96 hu399b hpb_eq hpbBs)).trans (hrep_u (sp0 + 0x390#64) h390_bnd)
      refine Reaches.mono_pre (by dsimp only [sp0] at hpack_u ⊢; sep_rw [hpack_u]; exact Entails.rfl) ?_
      refine pull_ctx_regs (by sep_frame; exact Entails.rfl) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_bupd_in (split_580_copy uBs ekW0 ekTail48 hsp0_bnd huBs hek48) (by sep_frame; exact Entails.rfl) ?_
      have hpb_split : ptsTo (pbPtr + 8#64) .full pbBs =
          (ptsTo (pbPtr + 8#64) .full (uBs ++ leBytes64 ekW0) ∗ ptsTo (pbPtr + 0x78#64) .full ekTail48) := by
        have ha : pbBs = (uBs ++ leBytes64 ekW0) ++ ekTail48 := by simp [pbBs, List.append_assoc]
        have hl112 : (uBs ++ leBytes64 ekW0).length = 112 := by simp [huBs]
        rw [ha]; exact (merge_pts_off (base := pbPtr) (o1 := 8) (o2 := 0x78) (n1 := 112) (n2 := 48)
          (uBs ++ leBytes64 ekW0) ekTail48 hl112 hek48).symm
      rw [hpb_split]
      refine reaches_bupd_in
        (show ptsTo (pbPtr + 8#64) .full (uBs ++ leBytes64 ekW0) ⊢ |==> ptsToUninit (pbPtr + 8#64) 112 by
          have hl112 : (uBs ++ leBytes64 ekW0).length = 112 := by simp [huBs]
          rw [← hl112]; exact ptsTo_uninit_of_full _ _)
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in pbPtr 8 112 (by decide) (by sep_frame; exact Entails.rfl) ?_
      have _hven_eks := hpl.ven_states_from_pb 0x0338 (by decide)
      have hmax_u : LibsignalBinary.Proofs.Spqr.StatesFromPbBase.OptAuthMaxOk u.auth := by
        have hm := hb.hmax; simp only [V1StateAuthMaxOk, hpb, huc] at hm; exact hm
      have hphys_u : ekSentCt1RecvFromPbPhysNeed deps u ≤ physAvail := by
        have hp := hb.hphys
        cases h_au : u.auth <;>
          simp only [statesFromPbPhysNeed, optCallAuthPhys, ekSentCt1RecvFromPbPhysNeed, hpb, huc, h_au] at hp ⊢ <;> omega
      have hslots_u : ekSentCt1RecvFromPbSlotsNeed deps u ≤ slotsAvail := by
        have hs := hb.hslots
        cases h_au : u.auth <;>
          simp only [statesFromPbSlotsNeed, optCallAuthSlots, ekSentCt1RecvFromPbSlotsNeed, hpb, huc, h_au] at hs ⊢ <;> omega
      have hsn_eks : ekSentCt1RecvFromPbStackNeed deps ≤ statesSubStackNeed deps :=
        Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
      sym_call (ek_sent_ct1_received_from_pb_atom_ok m deps ((rb0.sp - 0x980#64) + 0x770#64)
        ((rb0.sp - 0x980#64) + 0x390#64) u physAvail slotsAvail
        (ekSentCt1RecvFromPbPhysNeed deps u) (ekSentCt1RecvFromPbSlotsNeed deps u)
        (statesSubStackNeed deps) hpl heks (Or.inl hmax_u) (Nat.le_refl _) (Nat.le_refl _) hsn_eks)
      have hcs1 := csStatesFrame_call (csStatesFrame_step hr.csF _) ‹CalleeSavedPreserved _ _›
      refine pull_ctx_regs (by sep_frame; exact Entails.rfl) (by sep_frame; exact Entails.rfl) ?_
      refine open_call3_post_in m
        (physAvail - ekSentCt1RecvFromPbPhysNeed deps u) (slotsAvail - ekSentCt1RecvFromPbSlotsNeed deps u)
        (EkSentCt1ReceivedResultOwn (F := F) m.Block ((rb0.sp - 0x980#64) + 0x770#64) .full
          (EkSentCt1Received.from_pb (spqrAuthApi F) u))
        (ptsToUninit ((rb0.sp - 0x980#64) + 0x390#64) 0x68)
        (by sep_frame; exact Entails.rfl) fun pa1 sa1 hpa1 hsa1 => ?_
      refine mg_in (rb0.sp - 0x980#64) 0x390 0x68 ?_; refine mg_in (rb0.sp - 0x980#64) 0x3f8 0x188 ?_
      refine mg_in (rb0.sp - 0x980#64) 0x580 0x68 ?_
      match huc_res : EkSentCt1Received.from_pb (spqrAuthApi F) u with
      | .error (.panic _) =>
        dsimp only [EkSentCt1ReceivedResultOwn]
        exact Reaches.mono_pre (show _ ⊢ ⌜False⌝ ∗ Carbon.emp by sep_frame)
          (Reaches.pure_left False.elim)
      | .error (.err err) =>
        exact jump_with_rb
          (fun rbCur hrbCur => arm3_uc_err_033c deps rb0 rbCur pbPtr sretPtr ekW0 ekTail48 pb v u err
            physAvail slotsAvail pa1 sa1 hpl hcode hb hek48 hpb huc huc_res
            (by subst hrbCur; exact hcs1)
            (by subst hrbCur; rfl) (by subst hrbCur; rfl) hpa1 hsa1)
          (by sep_cancel)
      | .ok uc =>
        exact jump_with_rb
          (fun rbCur hrbCur => arm3_uc_ok_033c deps rb0 rbCur pbPtr sretPtr ekW0 ekTail48 pb v u uc
            physAvail slotsAvail pa1 sa1 hpl hcode hb hek48 hpb huc huc_res
            (by subst hrbCur; exact hcs1)
            (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl)
            (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl) hpa1 hsa1)
          (by sep_cancel)

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm3
