/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbSlice
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Shared `0x26d0` `Ok` Epilogue & `0x2808` Drop (`StatesFromPbOk`)

Proves the shared 88-instruction `Ok` epilogue `0x26d0..0x2804` (`exec_ok_26d0`, executed by
all 11 `States::from_pb` arms) and the shared nested `Vec<Vec<u8>>` error-drop blocks
`0x2808..0x2890` (`exec_drop_nested_2814`, `exec_drop_nested_280c`, `exec_drop_nested_2808`) in
`LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbOk

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  emp_sepConj sepConj_emp sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_mono pure_sepConj_intro_left
  bupd_intro bupd_mono bupd_frame_l bupd_frame_r bupd_trans
  ptsTo_append ptsToUninit_add ptsToUninit_zero ptsTo_uninit_of_full
)
open Carbon.Pure (readSlice writeSlice readSlice_length)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (
  memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  V1State States spqrPolyApi spqrAuthApi
)
open LibsignalBinary.Proofs.Spqr.Defs (extMemcpySym)
open LibsignalBinary.Proofs.Spqr.StatesDefs (StatesResultOwn)
open LibsignalBinary.Proofs.Spqr.StatesFromPbSlice (
  shiftStatesAt shiftStatesAt_addr ok26d0Atom codeAtomLoaded_ok26d0
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  statesFromPbAtom SpqrStatesFromPbDeps
  add_ofNat_bound ptsTo_leBytes64_pair
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (
  reaches_bupd_in reaches_rw_in jump_join
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (
  CsStatesFrame StatesCalleeSavedSlots StatesPostGoal
  csStatesFrame_step csStatesFrame_after_call exec_epilogue_2870_raw
)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30

/-! ## 1. Pure `readSlice` / `writeSlice` Reduction Lemmas for `0x26d0..0x2804` -/

theorem leBytes64_word64_readSlice8 (bs : List (BitVec 8)) (off : Nat) (h : off + 8 ≤ bs.length) :
    leBytes64 (word64OfBytesLE (readSlice bs off 8) 0) = readSlice bs off 8 := by
  have hlen : (readSlice bs off 8).length = 8 := readSlice_length h
  rw [Carbon.Pure.leBytes64_word64OfBytesLE (by omega)]
  simp [List.take_of_length_le (Nat.le_of_eq hlen)]

theorem leBytes128_word128_readSlice16 (bs : List (BitVec 8)) (off : Nat) (h : off + 16 ≤ bs.length) :
    leBytes128 (word128OfBytesLE (readSlice bs off 16) 0) = readSlice bs off 16 := by
  have hlen : (readSlice bs off 16).length = 16 := readSlice_length h
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega)]
  simp [List.take_of_length_le (Nat.le_of_eq hlen)]

theorem readSlice_adj_append (bs : List (BitVec 8)) (off m n : Nat)
    (h : off + m + n ≤ bs.length) :
    readSlice bs off m ++ readSlice bs (off + m) n = readSlice bs off (m + n) := by
  unfold readSlice
  have hd : bs.drop (off + m) = (bs.drop off).drop m := by
    rw [List.drop_drop, Nat.add_comm]
  rw [hd, ← List.take_append_drop m (List.drop off bs)]
  have htm : ((List.drop off bs).take m).length = m := by simp [List.length_take]; omega
  rw [List.take_append_of_le_length (by omega), List.take_append, htm]
  simp

private theorem eq_list8 {α : Type} {xs : List α} (h : xs.length = 8) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7, xs = [x0, x1, x2, x3, x4, x5, x6, x7] := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try simp at h
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, rfl⟩

private theorem eq_list16 {α : Type} {xs : List α} (h : xs.length = 16) :
    ∃ a b, a.length = 8 ∧ b.length = 8 ∧ xs = a ++ b := by
  refine ⟨xs.take 8, xs.drop 8, ?_, ?_, (List.take_append_drop 8 xs).symm⟩
  · simp [List.length_take, h]
  · simp [List.length_drop, h]

private theorem word128OfBytesLE_append_16 (xs ys : List (BitVec 8)) (h : xs.length = 16) :
    word128OfBytesLE (xs ++ ys) 0 = word128OfBytesLE xs 0 ∧
      word128OfBytesLE (xs ++ ys) 16 = word128OfBytesLE ys 0 := by
  obtain ⟨a, b, ha, hb, rfl⟩ := eq_list16 h
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩ := eq_list8 ha
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩ := eq_list8 hb
  exact ⟨rfl, rfl⟩

theorem leBytes128_word128_readSlice32_lo (bs : List (BitVec 8)) (off : Nat)
    (h : off + 32 ≤ bs.length) :
    leBytes128 (word128OfBytesLE (readSlice bs off 32) 0) = readSlice bs off 16 := by
  rw [← readSlice_adj_append bs off 16 16 (by omega),
    (word128OfBytesLE_append_16 _ _ (readSlice_length (by omega))).1,
    leBytes128_word128_readSlice16 bs off (by omega)]

theorem leBytes128_word128_readSlice32_hi (bs : List (BitVec 8)) (off : Nat)
    (h : off + 32 ≤ bs.length) :
    leBytes128 (word128OfBytesLE (readSlice bs off 32) 16) = readSlice bs (off + 16) 16 := by
  rw [← readSlice_adj_append bs off 16 16 (by omega),
    (word128OfBytesLE_append_16 _ _ (readSlice_length (by omega))).2,
    leBytes128_word128_readSlice16 bs (off + 16) (by omega)]

theorem leBytes128_word128_readSlice32_pair (bs : List (BitVec 8)) (off : Nat)
    (h : off + 32 ≤ bs.length) :
    leBytes128 (word128OfBytesLE (readSlice bs off 32) 0) ++
      leBytes128 (word128OfBytesLE (readSlice bs off 32) 16) =
      readSlice bs off 32 := by
  rw [leBytes128_word128_readSlice32_lo bs off h,
    leBytes128_word128_readSlice32_hi bs off h,
    readSlice_adj_append bs off 16 16 (by omega)]

theorem truncate8_word32_exact4 (b4 : List (BitVec 8)) (h : b4.length = 4) :
    (BitVec.zeroExtend 64 (word32OfBytesLE b4 0)).truncate 8 = b4.getD 0 0#8 := by
  rcases b4 with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | _⟩⟩⟩⟩ <;> try simp at h
  have hle : leBytes32 (word32OfBytesLE [c0, c1, c2, c3] 0) = [c0, c1, c2, c3] := by
    rw [Carbon.Pure.leBytes32_word32OfBytesLE (xs := [c0, c1, c2, c3]) (by simp)]; rfl
  have h0 : (leBytes32 (word32OfBytesLE [c0, c1, c2, c3] 0))[0]? = some c0 := by rw [hle]; rfl
  have hex : (leBytes32 (word32OfBytesLE [c0, c1, c2, c3] 0))[0]? =
      some ((word32OfBytesLE [c0, c1, c2, c3] 0).truncate 8) := rfl
  have heq : (word32OfBytesLE [c0, c1, c2, c3] 0).truncate 8 = c0 := Option.some.inj (hex.symm.trans h0)
  have htr : (BitVec.zeroExtend 64 (word32OfBytesLE [c0, c1, c2, c3] 0)).truncate 8 =
      (word32OfBytesLE [c0, c1, c2, c3] 0).truncate 8 := by bv_omega
  rw [htr, heq]; rfl

theorem x28_bytes7_eq (w : BitVec 64) :
    leBytes32 (w.truncate 32) ++ leBytes16 ((w >>> 32).truncate 16) ++ [((w >>> 48).truncate 8)] =
      (leBytes64 w).take 7 := by
  simp only [leBytes32, leBytes16, leBytes64, List.take, List.cons_append, List.nil_append,
    List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i hi; simp [← Nat.add_assoc, show 8 + i < 16 by omega]; try omega)

theorem ws_split_at0 (k : Nat) (a b w : List (BitVec 8))
    (ha : a.length = k) (hw : w.length = k + 1) :
    writeSlice a 0 (readSlice w 0 k) ++ writeSlice b 0 (readSlice w k 1) =
      w ++ b.drop 1 := by
  have hrk : (readSlice w 0 k).length = k := readSlice_length (by omega)
  have hr1 : (readSlice w k 1).length = 1 := readSlice_length (by omega)
  have hwa : writeSlice a 0 (readSlice w 0 k) = readSlice w 0 k := by
    unfold writeSlice
    rw [List.take_zero, List.nil_append, Nat.zero_add, hrk,
      List.drop_eq_nil_of_le (by omega), List.append_nil]
  have hwb : writeSlice b 0 (readSlice w k 1) = readSlice w k 1 ++ b.drop 1 := by
    unfold writeSlice
    rw [List.take_zero, List.nil_append, Nat.zero_add, hr1]
  have hread : readSlice w 0 k ++ readSlice w k 1 = w := by
    have hk0 : readSlice w k 1 = readSlice w (0 + k) 1 := by simp
    rw [hk0, readSlice_adj_append w 0 k 1 (by omega)]
    unfold readSlice
    rw [List.drop_zero, List.take_of_length_le (by omega)]
  rw [hwa, hwb, ← List.append_assoc, hread]

theorem ws_split_at15 (p16 b7 w8 : List (BitVec 8))
    (hp16 : p16.length = 16) (hb7 : b7.length = 7) (hw8 : w8.length = 8) :
    writeSlice p16 15 (readSlice w8 0 1) ++ writeSlice b7 0 (readSlice w8 1 7) =
      p16.take 15 ++ w8 := by
  have hr1 : (readSlice w8 0 1).length = 1 := readSlice_length (by omega)
  have hr7 : (readSlice w8 1 7).length = 7 := readSlice_length (by omega)
  have hwa : writeSlice p16 15 (readSlice w8 0 1) = p16.take 15 ++ readSlice w8 0 1 := by
    unfold writeSlice
    rw [hr1, List.drop_eq_nil_of_le (by omega), List.append_nil]
  have hwb : writeSlice b7 0 (readSlice w8 1 7) = readSlice w8 1 7 := by
    unfold writeSlice
    rw [List.take_zero, List.nil_append, Nat.zero_add, hr7,
      List.drop_eq_nil_of_le (by omega), List.append_nil]
  have hread : readSlice w8 0 1 ++ readSlice w8 1 7 = w8 := by
    rw [readSlice_adj_append w8 0 1 7 (by omega)]
    unfold readSlice
    rw [List.drop_zero, List.take_of_length_le (by omega)]
  rw [hwa, hwb, List.append_assoc, hread]

theorem slice360_78_eq (b0 : BitVec 8) (s360 : List (BitVec 8)) (w4 : BitVec 64)
    (hs360 : s360.length = 0x30) :
    [b0] ++ readSlice s360 0x20 8 ++ (readSlice s360 0x27 8 ++ leBytes64 w4).drop 1 =
      ([b0] ++ readSlice s360 0x20 15) ++ leBytes64 w4 := by
  have hr8 : (readSlice s360 0x27 8).length = 8 := readSlice_length (by omega)
  have hd1 : (readSlice s360 0x27 8 ++ leBytes64 w4).drop 1 =
      readSlice s360 0x28 7 ++ leBytes64 w4 := by
    rw [List.drop_append_of_le_length (by omega)]
    congr 1
    unfold readSlice
    rw [List.drop_take, List.drop_drop]
  rw [hd1, List.append_assoc, ← List.append_assoc (readSlice s360 0x20 8),
    readSlice_adj_append s360 0x20 8 7 (by omega), List.append_assoc]

theorem slice_take23_a (bs : List (BitVec 8)) (h : 23 ≤ bs.length) :
    (readSlice bs 0 16).take 15 ++ readSlice bs 15 8 = bs.take 23 := by
  have ht : (readSlice bs 0 16).take 15 = readSlice bs 0 15 := by
    unfold readSlice; simp [List.take_take]
  rw [ht, readSlice_adj_append bs 0 15 8 (by omega)]; rfl

theorem slice_take23_b (bs : List (BitVec 8)) (h : 23 ≤ bs.length) :
    readSlice bs 0 16 ++ (readSlice bs 15 8).drop 1 = bs.take 23 := by
  have hd : (readSlice bs 15 8).drop 1 = readSlice bs 16 7 := by
    unfold readSlice; rw [List.drop_take, List.drop_drop]
  rw [hd, readSlice_adj_append bs 0 16 7 (by omega)]; rfl

theorem slice770_eq (s770 : List (BitVec 8)) (h : s770.length = 40) :
    (readSlice s770 0 16 ++ readSlice s770 16 16) ++ readSlice s770 32 8 = s770 := by
  rw [readSlice_adj_append s770 0 16 16 (by omega),
    readSlice_adj_append s770 0 32 8 (by omega)]
  unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq h)]

theorem slice250_drop20_eq (s250 : List (BitVec 8)) (h : s250.length = 0x108) :
    readSlice s250 0x20 0xe8 = s250.drop 0x20 := by
  unfold readSlice
  rw [List.take_of_length_le (by simp [List.length_drop, h])]

/-! ## 2. `SretWritten`, `OkStageOwn`, & Shared `exec_ok_26d0` (`0x26d0..0x2890`) -/

/-- Bytes `0x000..0x230` (`560` B) of `sretPtr` written by `0x26d0..0x27e4` prior to `memcpy`. -/
@[expose] def SretBelow230 (sretPtr : BitVec 64) (rb : MachineRegs)
    (b94 : List (BitVec 8)) (wa8 : BitVec 64) (bbc : List (BitVec 8))
    (wc0 wd8 wf0 : BitVec 64)
    (s250 s360 : List (BitVec 8)) (w918 : BitVec 64) : SepProp :=
  ptsToU64 sretPtr .full rb.x20 ∗
  ptsToU64 (sretPtr + 0x08#64) .full rb.x18 ∗
  ptsToU64 (sretPtr + 0x10#64) .full rb.x9 ∗
  ptsToU64 (sretPtr + 0x18#64) .full rb.x12 ∗
  ptsToU64 (sretPtr + 0x20#64) .full rb.x30 ∗
  ptsToU64 (sretPtr + 0x28#64) .full rb.x16 ∗
  ptsToU64 (sretPtr + 0x30#64) .full rb.x7 ∗
  ptsToU64 (sretPtr + 0x38#64) .full rb.x13 ∗
  ptsToU64 (sretPtr + 0x40#64) .full rb.x15 ∗
  ptsToU64 (sretPtr + 0x48#64) .full rb.x1 ∗
  ptsToU64 (sretPtr + 0x50#64) .full rb.x0 ∗
  ptsToU64 (sretPtr + 0x58#64) .full rb.x3 ∗
  ptsTo (sretPtr + 0x60#64) .full ([rb.x6.truncate 8] ++ (leBytes64 rb.x28).take 7) ∗
  ptsTo (sretPtr + 0x68#64) .full (leBytes128 rb.simd.v3) ∗
  ptsTo (sretPtr + 0x78#64) .full ([rb.x21.truncate 8] ++ readSlice s360 0x20 15) ∗
  ptsToU64 (sretPtr + 0x88#64) .full rb.x4 ∗
  ptsTo (sretPtr + 0x90#64) .full ([bbc.getD 0 0#8] ++ s360.take 23) ∗
  ptsTo (sretPtr + 0xa8#64) .full (s250.drop 0x20) ∗
  ptsToU64 (sretPtr + 0x190#64) .full rb.x5 ∗
  ptsToU64 (sretPtr + 0x198#64) .full rb.x11 ∗
  ptsToU64 (sretPtr + 0x1a0#64) .full wf0 ∗
  ptsToU64 (sretPtr + 0x1a8#64) .full rb.x24 ∗
  ptsToU64 (sretPtr + 0x1b0#64) .full w918 ∗
  ptsToU64 (sretPtr + 0x1b8#64) .full rb.x10 ∗
  ptsToU64 (sretPtr + 0x1c0#64) .full wc0 ∗
  ptsToU64 (sretPtr + 0x1c8#64) .full rb.x26 ∗
  ptsToU64 (sretPtr + 0x1d0#64) .full rb.x22 ∗
  ptsToU64 (sretPtr + 0x1d8#64) .full rb.x2 ∗
  ptsToU64 (sretPtr + 0x1e0#64) .full rb.x27 ∗
  ptsToU64 (sretPtr + 0x1e8#64) .full rb.x14 ∗
  ptsToU64 (sretPtr + 0x1f0#64) .full wd8 ∗
  ptsToU64 (sretPtr + 0x1f8#64) .full rb.x17 ∗
  ptsTo (sretPtr + 0x200#64) .full (leBytes128 rb.simd.v4) ∗
  ptsToU64 (sretPtr + 0x210#64) .full wa8 ∗
  ptsTo (sretPtr + 0x218#64) .full ([b94.getD 0 0#8] ++ s250.take 23)

/-- Bytes `0x000..0x378` (`888` B) of `sretPtr` written by `0x26d0..0x27ec`. -/
@[expose] def SretBelow378 (sretPtr : BitVec 64) (rb : MachineRegs)
    (b94 : List (BitVec 8)) (wa8 : BitVec 64) (bbc : List (BitVec 8))
    (wc0 wd8 wf0 : BitVec 64)
    (s100 s250 s360 : List (BitVec 8)) (w918 : BitVec 64) : SepProp :=
  SretBelow230 sretPtr rb b94 wa8 bbc wc0 wd8 wf0 s250 s360 w918 ∗
  ptsTo (sretPtr + 0x230#64) .full s100

/-- Exact `928`-byte (`0x3a0`) spatial layout written to `sretPtr` by `0x26d0..0x2804`. -/
@[expose] def SretWritten (sretPtr : BitVec 64) (rb : MachineRegs)
    (b94 : List (BitVec 8)) (wa8 : BitVec 64) (bbc : List (BitVec 8))
    (wc0 wd8 wf0 : BitVec 64)
    (s100 s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64) : SepProp :=
  SretBelow378 sretPtr rb b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 w918 ∗
  ptsTo (sretPtr + 0x378#64) .full s770

/-- Stack slots read during `0x26d0..0x2804`. -/
@[expose] def OkStageOwn (sp0 : BitVec 64)
    (b94 : List (BitVec 8)) (wa8 : BitVec 64) (bbc : List (BitVec 8))
    (wc0 wd8 wf0 : BitVec 64)
    (s100 s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64) : SepProp :=
  ptsTo (sp0 + 0x94#64) .full b94 ∗
  ptsToU64 (sp0 + 0xa8#64) .full wa8 ∗
  ptsTo (sp0 + 0xbc#64) .full bbc ∗
  ptsToU64 (sp0 + 0xc0#64) .full wc0 ∗
  ptsToU64 (sp0 + 0xd8#64) .full wd8 ∗
  ptsToU64 (sp0 + 0xf0#64) .full wf0 ∗
  ptsTo (sp0 + 0x100#64) .full s100 ∗
  ptsTo (sp0 + 0x250#64) .full s250 ∗
  ptsTo (sp0 + 0x360#64) .full s360 ∗
  ptsTo (sp0 + 0x770#64) .full s770 ∗
  ptsToU64 (sp0 + 0x918#64) .full w918

/-- Complementary `ptsToUninit` intervals of `[sp0, sp0 + 0x910)` outside `OkStageOwn`. -/
@[expose] def OkStageGaps (sp0 : BitVec 64) : SepProp :=
  ptsToUninit sp0 0x94 ∗
  ptsToUninit (sp0 + 0x98#64) 0x10 ∗
  ptsToUninit (sp0 + 0xb0#64) 0x0c ∗
  ptsToUninit (sp0 + 0xc8#64) 0x10 ∗
  ptsToUninit (sp0 + 0xe0#64) 0x10 ∗
  ptsToUninit (sp0 + 0xf8#64) 8 ∗
  ptsToUninit (sp0 + 0x248#64) 8 ∗
  ptsToUninit (sp0 + 0x358#64) 8 ∗
  ptsToUninit (sp0 + 0x390#64) 0x3e0 ∗
  ptsToUninit (sp0 + 0x798#64) 0x178

private theorem bupd_ptsTo_n (addr : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
    (h : bs.length = n) :
    ptsTo addr .full bs ⊢ |==> ptsToUninit addr n := by
  subst h; exact ptsTo_uninit_of_full addr bs

private theorem bupd_join_zero (base : BitVec 64) {P Q : SepProp} (n1 n2 n : Nat)
    (hp : P ⊢ |==> ptsToUninit base n1)
    (hq : Q ⊢ |==> ptsToUninit (base + BitVec.ofNat 64 n1) n2)
    (hn : n1 + n2 = n := by decide) (h64 : n ≤ 2 ^ 64 := by decide) :
    (P ∗ Q) ⊢ |==> ptsToUninit base n := by
  subst hn
  refine Entails.trans (sepConj_mono hp hq) ?_
  refine Entails.trans (bupd_frame_r (ptsToUninit base n1) _) ?_
  refine Entails.trans (bupd_mono (bupd_frame_l (ptsToUninit base n1) _)) ?_
  exact Entails.trans (Entails.of_eq (bupd_trans _))
    (bupd_mono (Entails.of_eq (ptsToUninit_add h64).symm))

theorem okStage_reclaim (sp0 : BitVec 64)
    (b94 : List (BitVec 8)) (wa8 : BitVec 64) (bbc : List (BitVec 8))
    (wc0 wd8 wf0 : BitVec 64)
    (s100 s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64)
    (hb94 : b94.length = 4) (hbbc : bbc.length = 4)
    (hs100 : s100.length = 0x148) (hs250 : s250.length = 0x108)
    (hs360 : s360.length = 0x30) (hs770 : s770.length = 0x28) :
    (OkStageOwn sp0 b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗ OkStageGaps sp0) ⊢
      |==> (ptsToUninit sp0 0x910 ∗ ptsToUninit (sp0 + 0x918#64) 8) := by
  unfold OkStageOwn OkStageGaps
  have j1 := bupd_join_zero sp0 0x94 4 0x98 (bupd_intro _) (bupd_ptsTo_n _ b94 4 hb94)
  have j2 := bupd_join_zero sp0 0x98 0x10 0xa8 j1 (bupd_intro _)
  have j3 := bupd_join_zero sp0 0xa8 8 0xb0 j2 (ptsTo_uninit_of_full _ (leBytes64 wa8))
  have j4 := bupd_join_zero sp0 0xb0 0x0c 0xbc j3 (bupd_intro _)
  have j5 := bupd_join_zero sp0 0xbc 4 0xc0 j4 (bupd_ptsTo_n _ bbc 4 hbbc)
  have j6 := bupd_join_zero sp0 0xc0 8 0xc8 j5 (ptsTo_uninit_of_full _ (leBytes64 wc0))
  have j7 := bupd_join_zero sp0 0xc8 0x10 0xd8 j6 (bupd_intro _)
  have j8 := bupd_join_zero sp0 0xd8 8 0xe0 j7 (ptsTo_uninit_of_full _ (leBytes64 wd8))
  have j9 := bupd_join_zero sp0 0xe0 0x10 0xf0 j8 (bupd_intro _)
  have j10 := bupd_join_zero sp0 0xf0 8 0xf8 j9 (ptsTo_uninit_of_full _ (leBytes64 wf0))
  have j11 := bupd_join_zero sp0 0xf8 8 0x100 j10 (bupd_intro _)
  have j12 := bupd_join_zero sp0 0x100 0x148 0x248 j11 (bupd_ptsTo_n _ s100 0x148 hs100)
  have j13 := bupd_join_zero sp0 0x248 8 0x250 j12 (bupd_intro _)
  have j14 := bupd_join_zero sp0 0x250 0x108 0x358 j13 (bupd_ptsTo_n _ s250 0x108 hs250)
  have j15 := bupd_join_zero sp0 0x358 8 0x360 j14 (bupd_intro _)
  have j16 := bupd_join_zero sp0 0x360 0x30 0x390 j15 (bupd_ptsTo_n _ s360 0x30 hs360)
  have j17 := bupd_join_zero sp0 0x390 0x3e0 0x770 j16 (bupd_intro _)
  have j18 := bupd_join_zero sp0 0x770 0x28 0x798 j17 (bupd_ptsTo_n _ s770 0x28 hs770)
  have j19 := bupd_join_zero sp0 0x798 0x178 0x910 j18 (bupd_intro _)
  have jw := ptsTo_uninit_of_full (sp0 + 0x918#64) (leBytes64 w918)
  refine Entails.trans ?_ (Entails.trans (sepConj_mono j19 jw) ?_)
  · dsimp only [ptsToU64]; sep_perm
  · refine Entails.trans (bupd_frame_r _ _) ?_
    exact Entails.trans (bupd_mono (bupd_frame_l _ _)) (Entails.of_eq (bupd_trans _))

private theorem merge_off {base : BitVec 64} {o1 o2 n1 n2 : Nat} {b1 b2 : List (BitVec 8)}
    (hb1 : b1.length = n1) (hb2 : b2.length = n2)
    (ho : o1 + n1 = o2 := by decide) (h64 : n1 + n2 ≤ 2 ^ 64 := by decide) :
    (ptsTo (base + BitVec.ofNat 64 o1) .full b1 ∗ ptsTo (base + BitVec.ofNat 64 o2) .full b2) =
      ptsTo (base + BitVec.ofNat 64 o1) .full (b1 ++ b2) := by
  have ha : (base + BitVec.ofNat 64 o1) + BitVec.ofNat 64 n1 = base + BitVec.ofNat 64 o2 := by
    subst ho; rw [BitVec.add_assoc, BitVec.ofNat_add]
  have hlen_le : b1.length + b2.length ≤ 2 ^ 64 := by omega
  rw [ptsTo_append hlen_le, hb1, ha]

theorem merge_s250_drop20 (sretPtr : BitVec 64) (s250 : List (BitVec 8))
    (hs250 : s250.length = 0x108) :
    (ptsTo (sretPtr + 0xa8#64) .full (readSlice s250 0x20 16) ∗
      ptsTo (sretPtr + 0xb8#64) .full (readSlice s250 0x30 16) ∗
      ptsTo (sretPtr + 0xc8#64) .full (readSlice s250 0x40 16) ∗
      ptsTo (sretPtr + 0xd8#64) .full (readSlice s250 0x50 16) ∗
      ptsTo (sretPtr + 0xe8#64) .full (readSlice s250 0x60 16) ∗
      ptsTo (sretPtr + 0xf8#64) .full (readSlice s250 0x70 16) ∗
      ptsTo (sretPtr + 0x108#64) .full (readSlice s250 0x80 32) ∗
      ptsTo (sretPtr + 0x128#64) .full (readSlice s250 0xa0 32) ∗
      ptsTo (sretPtr + 0x148#64) .full (readSlice s250 0xc0 32) ∗
      ptsTo (sretPtr + 0x168#64) .full (readSlice s250 0xe0 32) ∗
      ptsTo (sretPtr + 0x188#64) .full (readSlice s250 0x100 8)) =
      ptsTo (sretPtr + 0xa8#64) .full (s250.drop 0x20) := by
  have hr8 : (readSlice s250 0x100 8).length = 8 := readSlice_length (by omega)
  have m9 := merge_off (base := sretPtr) (o1 := 0x168) (o2 := 0x188) (n1 := 32) (n2 := 8)
    (readSlice_length (bs := s250) (off := 0xe0) (len := 32) (by omega)) hr8
  rw [readSlice_adj_append s250 0xe0 32 8 (by omega)] at m9
  have m8 := merge_off (base := sretPtr) (o1 := 0x148) (o2 := 0x168) (n1 := 32) (n2 := 40)
    (readSlice_length (bs := s250) (off := 0xc0) (len := 32) (by omega)) (readSlice_length (bs := s250) (off := 0xe0) (len := 40) (by omega))
  rw [readSlice_adj_append s250 0xc0 32 40 (by omega)] at m8
  have m7 := merge_off (base := sretPtr) (o1 := 0x128) (o2 := 0x148) (n1 := 32) (n2 := 72)
    (readSlice_length (bs := s250) (off := 0xa0) (len := 32) (by omega)) (readSlice_length (bs := s250) (off := 0xc0) (len := 72) (by omega))
  rw [readSlice_adj_append s250 0xa0 32 72 (by omega)] at m7
  have m6 := merge_off (base := sretPtr) (o1 := 0x108) (o2 := 0x128) (n1 := 32) (n2 := 104)
    (readSlice_length (bs := s250) (off := 0x80) (len := 32) (by omega)) (readSlice_length (bs := s250) (off := 0xa0) (len := 104) (by omega))
  rw [readSlice_adj_append s250 0x80 32 104 (by omega)] at m6
  have m5 := merge_off (base := sretPtr) (o1 := 0xf8) (o2 := 0x108) (n1 := 16) (n2 := 136)
    (readSlice_length (bs := s250) (off := 0x70) (len := 16) (by omega)) (readSlice_length (bs := s250) (off := 0x80) (len := 136) (by omega))
  rw [readSlice_adj_append s250 0x70 16 136 (by omega)] at m5
  have m4 := merge_off (base := sretPtr) (o1 := 0xe8) (o2 := 0xf8) (n1 := 16) (n2 := 152)
    (readSlice_length (bs := s250) (off := 0x60) (len := 16) (by omega)) (readSlice_length (bs := s250) (off := 0x70) (len := 152) (by omega))
  rw [readSlice_adj_append s250 0x60 16 152 (by omega)] at m4
  have m3 := merge_off (base := sretPtr) (o1 := 0xd8) (o2 := 0xe8) (n1 := 16) (n2 := 168)
    (readSlice_length (bs := s250) (off := 0x50) (len := 16) (by omega)) (readSlice_length (bs := s250) (off := 0x60) (len := 168) (by omega))
  rw [readSlice_adj_append s250 0x50 16 168 (by omega)] at m3
  have m2 := merge_off (base := sretPtr) (o1 := 0xc8) (o2 := 0xd8) (n1 := 16) (n2 := 184)
    (readSlice_length (bs := s250) (off := 0x40) (len := 16) (by omega)) (readSlice_length (bs := s250) (off := 0x50) (len := 184) (by omega))
  rw [readSlice_adj_append s250 0x40 16 184 (by omega)] at m2
  have m1 := merge_off (base := sretPtr) (o1 := 0xb8) (o2 := 0xc8) (n1 := 16) (n2 := 200)
    (readSlice_length (bs := s250) (off := 0x30) (len := 16) (by omega)) (readSlice_length (bs := s250) (off := 0x40) (len := 200) (by omega))
  rw [readSlice_adj_append s250 0x30 16 200 (by omega)] at m1
  have m0 := merge_off (base := sretPtr) (o1 := 0xa8) (o2 := 0xb8) (n1 := 16) (n2 := 216)
    (readSlice_length (bs := s250) (off := 0x20) (len := 16) (by omega)) (readSlice_length (bs := s250) (off := 0x30) (len := 216) (by omega))
  rw [readSlice_adj_append s250 0x20 16 216 (by omega), slice250_drop20_eq s250 hs250] at m0
  rw [m9, m8, m7, m6, m5, m4, m3, m2, m1, m0]

/-- Opaque-payload post-`memcpy` tail `0x27ec..0x2804 -> 0x2870..0x2890` (`7` insns + stack reclaim
+ epilogue), keeping `R_tail` completely abstract so `States.from_pb` is never unfolded. -/
private theorem exec_ok_27ec_tail_raw {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (rb0 rb rbPost : MachineRegs) (sretPtr : BitVec 64)
    (b94 : List (BitVec 8)) (wa8 : BitVec 64) (bbc : List (BitVec 8))
    (wc0 wd8 wf0 : BitVec 64)
    (s100 s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64)
    (subSN : Nat) (R_tail : SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hb94 : b94.length = 4) (hbbc : bbc.length = 4)
    (hs100 : s100.length = 0x148) (hs250 : s250.length = 0x108)
    (hs360 : s360.length = 0x30) (hs770 : s770.length = 0x28)
    (hcs : CsStatesFrame rb0 rbPost)
    (hsp : rbPost.sp = rb0.sp - 0x980#64) (hx19 : rbPost.x19 = sretPtr) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x27ec#64)
      (ctx ∗ regsOwn rbPost ∗
        StackBelow sp0 subSN ∗
        SretBelow378 sretPtr rb b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 w918 ∗
        ptsToUninit (sretPtr + 0x378#64) 0x28 ∗
        OkStageOwn sp0 b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗
        OkStageGaps sp0 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        R_tail)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb0.sp (0x980 + subSN) ∗
          (SretWritten sretPtr rb b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗ R_tail)) := by
  dsimp only
  have hsp0_16 : (rb0.sp - 0x980#64).toNat % 16 = 0 := by
    have hbv : (0x980#64 : BitVec 64) ≤ rb0.sp := by rw [BitVec.le_def]; exact hsp980
    rw [BitVec.toNat_sub_of_le hbv]; change (rb0.sp.toNat - 0x980) % 16 = 0; omega
  have hsp0_bnd : (rb0.sp - 0x980#64).toNat + 0x980 ≤ 2 ^ 64 := by
    have hbv : (0x980#64 : BitVec 64) ≤ rb0.sp := by rw [BitVec.le_def]; exact hsp980
    rw [BitVec.toNat_sub_of_le hbv]; have := rb0.sp.isLt; change rb0.sp.toNat - 0x980 + 0x980 ≤ 2 ^ 64; omega
  have h770_bnd : ((rb0.sp - 0x980#64) + 0x770#64).toNat + 0x28 ≤ 2 ^ 64 :=
    add_ofNat_bound hsp0_bnd (by decide)
  have hs378_bnd : (sretPtr + 0x378#64).toNat + 0x28 ≤ 2 ^ 64 :=
    add_ofNat_bound hsret (by decide)
  have hrb : rbPost = { rbPost with sp := rb0.sp - 0x980#64, x19 := sretPtr } := by
    cases rbPost; subst hsp hx19; rfl
  conv in regsOwn _ => rw [hrb]
  dsimp only [OkStageOwn]
  sym_steps to 0x2870
  rw [leBytes128_word128_readSlice16 s770 0 (by omega),
    leBytes128_word128_readSlice16 s770 16 (by omega),
    leBytes64_word64_readSlice8 s770 32 (by omega)]
  have hm770 := merge_off (base := sretPtr) (o1 := 0x378) (o2 := 0x398) (n1 := 32) (n2 := 8)
    (show (readSlice s770 0 16 ++ readSlice s770 16 16).length = 32 by
      simp [readSlice_length (bs := s770) (off := 0) (len := 16) (by omega),
        readSlice_length (bs := s770) (off := 16) (len := 16) (by omega)])
    (readSlice_length (bs := s770) (off := 32) (len := 8) (by omega))
  rw [slice770_eq s770 hs770] at hm770
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine reaches_rw_in (Entails.of_eq hm770) (by sep_frame; exact Entails.rfl) ?_
  have hrec := okStage_reclaim (rb0.sp - 0x980#64) b94 wa8 bbc wc0 wd8 wf0
    s100 s250 s360 s770 w918 hb94 hbbc hs100 hs250 hs360 hs770
  dsimp only [OkStageOwn] at hrec
  refine reaches_bupd_in hrec (by sep_frame; exact Entails.rfl) ?_
  refine jump_join
    (exec_epilogue_2870_raw rb0 _ subSN
      (SretWritten sretPtr rb b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗ R_tail)
      hcode hsp0 hsp980 (csStatesFrame_step hcs _) rfl)
    (by dsimp only [SretWritten]; sep_frame)

private theorem split_24_1_23 (base : BitVec 64) (off : Nat) :
    ptsToUninit (base + BitVec.ofNat 64 off) 0x18 =
      (ptsToUninit (base + BitVec.ofNat 64 off) 1 ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + 1)) 23) := by
  rw [ptsToUninit_add (addr := base + BitVec.ofNat 64 off) (m := 1) (n := 23) (by decide),
    BitVec.add_assoc, BitVec.ofNat_add]

private theorem merge_sret_060 (sretPtr : BitVec 64) (w6 w28 : BitVec 64) :
    (ptsTo (sretPtr + 0x60#64) .full [w6.truncate 8] ∗
      (ptsTo (sretPtr + 0x61#64) .full (leBytes32 (w28.truncate 32)) ∗
        (ptsTo (sretPtr + 0x65#64) .full (leBytes16 ((w28 >>> 32).truncate 16)) ∗
          ptsTo (sretPtr + 0x67#64) .full [((w28 >>> 48).truncate 8)]))) =
      ptsTo (sretPtr + 0x60#64) .full ([w6.truncate 8] ++ (leBytes64 w28).take 7) := by
  have m2 := merge_off (base := sretPtr) (o1 := 0x65) (o2 := 0x67) (n1 := 2) (n2 := 1)
    (b1 := leBytes16 ((w28 >>> 32).truncate 16)) (b2 := [((w28 >>> 48).truncate 8)])
    (by simp [leBytes16]) (by simp)
  have m1 := merge_off (base := sretPtr) (o1 := 0x61) (o2 := 0x65) (n1 := 4) (n2 := 3)
    (b1 := leBytes32 (w28.truncate 32))
    (b2 := leBytes16 ((w28 >>> 32).truncate 16) ++ [((w28 >>> 48).truncate 8)])
    (by simp [leBytes32]) (by simp [leBytes16])
  have m0 := merge_off (base := sretPtr) (o1 := 0x60) (o2 := 0x61) (n1 := 1) (n2 := 7)
    (b1 := [w6.truncate 8])
    (b2 := leBytes32 (w28.truncate 32) ++ (leBytes16 ((w28 >>> 32).truncate 16) ++ [((w28 >>> 48).truncate 8)]))
    (by simp) (by simp [leBytes32, leBytes16])
  rw [m2, m1, m0, ← List.append_assoc (leBytes32 _), x28_bytes7_eq w28]

private theorem split_a8_218 (sretPtr : BitVec 64) :
    ptsToUninit (sretPtr + 0xa8#64) 0x170 =
      (ptsToUninit (sretPtr + 0xa8#64) 0x30 ∗
        ptsToUninit (sretPtr + 0xd8#64) 0x10 ∗
        ptsToUninit (sretPtr + 0xe8#64) 0x20 ∗
        ptsToUninit (sretPtr + 0x108#64) 0x90 ∗
        ptsToUninit (sretPtr + 0x198#64) 0x40 ∗
        ptsToUninit (sretPtr + 0x1d8#64) 0x10 ∗
        ptsToUninit (sretPtr + 0x1e8#64) 0x30) := by
  rw [ptsToUninit_add (addr := sretPtr + 0xa8#64) (m := 0x30) (n := 0x140) (by decide),
    ptsToUninit_add (addr := (sretPtr + 0xa8#64) + 0x30#64) (m := 0x10) (n := 0x130) (by decide),
    ptsToUninit_add (addr := ((sretPtr + 0xa8#64) + 0x30#64) + 0x10#64) (m := 0x20) (n := 0x110) (by decide),
    ptsToUninit_add (addr := (((sretPtr + 0xa8#64) + 0x30#64) + 0x10#64) + 0x20#64) (m := 0x90) (n := 0x80) (by decide),
    ptsToUninit_add (addr := ((((sretPtr + 0xa8#64) + 0x30#64) + 0x10#64) + 0x20#64) + 0x90#64) (m := 0x40) (n := 0x40) (by decide),
    ptsToUninit_add (addr := (((((sretPtr + 0xa8#64) + 0x30#64) + 0x10#64) + 0x20#64) + 0x90#64) + 0x40#64) (m := 0x10) (n := 0x30) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]

private theorem split_sret_uninit (sretPtr : BitVec 64) :
    ptsToUninit sretPtr 0x3a0 =
      (ptsToUninit sretPtr 0x58 ∗
        ptsToUninit (sretPtr + 0x58#64) 8 ∗
        ptsToUninit (sretPtr + 0x60#64) 8 ∗
        ptsToUninit (sretPtr + 0x68#64) 0x10 ∗
        ptsToUninit (sretPtr + 0x78#64) 1 ∗
        ptsToUninit (sretPtr + 0x79#64) 23 ∗
        ptsToUninit (sretPtr + 0x90#64) 1 ∗
        ptsToUninit (sretPtr + 0x91#64) 23 ∗
        ptsToUninit (sretPtr + 0xa8#64) 0x30 ∗
        ptsToUninit (sretPtr + 0xd8#64) 0x10 ∗
        ptsToUninit (sretPtr + 0xe8#64) 0x20 ∗
        ptsToUninit (sretPtr + 0x108#64) 0x90 ∗
        ptsToUninit (sretPtr + 0x198#64) 0x40 ∗
        ptsToUninit (sretPtr + 0x1d8#64) 0x10 ∗
        ptsToUninit (sretPtr + 0x1e8#64) 0x30 ∗
        ptsToUninit (sretPtr + 0x218#64) 1 ∗
        ptsToUninit (sretPtr + 0x219#64) 23 ∗
        ptsToUninit (sretPtr + 0x230#64) 0x148 ∗
        ptsToUninit (sretPtr + 0x378#64) 0x28) := by
  rw [ptsToUninit_add (addr := sretPtr) (m := 0x58) (n := 0x348) (by decide),
    ptsToUninit_add (addr := sretPtr + 0x58#64) (m := 8) (n := 0x340) (by decide),
    ptsToUninit_add (addr := (sretPtr + 0x58#64) + 8#64) (m := 8) (n := 0x338) (by decide),
    ptsToUninit_add (addr := ((sretPtr + 0x58#64) + 8#64) + 8#64) (m := 0x10) (n := 0x328) (by decide),
    ptsToUninit_add (addr := (((sretPtr + 0x58#64) + 8#64) + 8#64) + 0x10#64) (m := 0x18) (n := 0x310) (by decide),
    ptsToUninit_add (addr := ((((sretPtr + 0x58#64) + 8#64) + 8#64) + 0x10#64) + 0x18#64) (m := 0x18) (n := 0x2f8) (by decide),
    ptsToUninit_add (addr := (((((sretPtr + 0x58#64) + 8#64) + 8#64) + 0x10#64) + 0x18#64) + 0x18#64) (m := 0x170) (n := 0x188) (by decide),
    ptsToUninit_add (addr := ((((((sretPtr + 0x58#64) + 8#64) + 8#64) + 0x10#64) + 0x18#64) + 0x18#64) + 0x170#64) (m := 0x18) (n := 0x170) (by decide),
    ptsToUninit_add (addr := (((((((sretPtr + 0x58#64) + 8#64) + 8#64) + 0x10#64) + 0x18#64) + 0x18#64) + 0x170#64) + 0x18#64) (m := 0x148) (n := 0x28) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, split_a8_218]
  rw [split_24_1_23 sretPtr 0x78, split_24_1_23 sretPtr 0x90, split_24_1_23 sretPtr 0x218]
  simp only [Nat.reduceAdd, sepConj_assoc]

/-- Opaque-payload `0x27e8..0x2890` (`memcpy` + `0x27ec` tail). -/
private theorem exec_ok_27e8_raw {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hmemcpy : ∀ (dq : Carbon.Dfrac) (srcBs : List (BitVec 8)),
      Carbon.AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec dq srcBs))
    (rb0 rb rbMid : MachineRegs) (sretPtr : BitVec 64)
    (b94 : List (BitVec 8)) (wa8 : BitVec 64) (bbc : List (BitVec 8))
    (wc0 wd8 wf0 : BitVec 64)
    (s100 s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64)
    (subSN : Nat) (R_tail : SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hven : pl.veneerAt statesFromPbAtom.id 0x27e8 = none)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hb94 : b94.length = 4) (hbbc : bbc.length = 4)
    (hs100 : s100.length = 0x148) (hs250 : s250.length = 0x108)
    (hs360 : s360.length = 0x30) (hs770 : s770.length = 0x28)
    (hcsF : CsStatesFrame rb0 rbMid)
    (hsp : rbMid.sp = rb0.sp - 0x980#64)
    (hx0 : rbMid.x0 = sretPtr + 0x230#64)
    (hx1 : rbMid.x1 = (rb0.sp - 0x980#64) + 0x100#64)
    (hx2 : rbMid.x2 = 0x148#64)
    (hx19 : rbMid.x19 = sretPtr) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x27e8#64)
      (ctx ∗ regsOwn rbMid ∗
        StackBelow sp0 subSN ∗
        SretBelow230 sretPtr rb b94 wa8 bbc wc0 wd8 wf0 s250 s360 w918 ∗
        ptsToUninit (sretPtr + 0x230#64) 0x148 ∗
        ptsToUninit (sretPtr + 0x378#64) 0x28 ∗
        OkStageOwn sp0 b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗
        OkStageGaps sp0 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        R_tail)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb0.sp (0x980 + subSN) ∗
          (SretWritten sretPtr rb b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗ R_tail)) := by
  dsimp only
  let sp0 := rb0.sp - 0x980#64
  have hsp0_16 : sp0.toNat % 16 = 0 := by
    have hbv : (0x980#64 : BitVec 64) ≤ rb0.sp := by rw [BitVec.le_def]; exact hsp980
    dsimp only [sp0]; rw [BitVec.toNat_sub_of_le hbv]; change (rb0.sp.toNat - 0x980) % 16 = 0; omega
  have hsp0_bnd : sp0.toNat + 0x980 ≤ 2 ^ 64 := by
    have hbv : (0x980#64 : BitVec 64) ≤ rb0.sp := by rw [BitVec.le_def]; exact hsp980
    dsimp only [sp0]; rw [BitVec.toNat_sub_of_le hbv]
    have := rb0.sp.isLt; change rb0.sp.toNat - 0x980 + 0x980 ≤ 2 ^ 64; omega
  have h100_bnd : (sp0 + 0x100#64).toNat + 0x148 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have hs230_bnd : (sretPtr + 0x230#64).toNat + 0x148 ≤ 2 ^ 64 := add_ofNat_bound hsret (by decide)
  have hrb : rbMid =
      { rbMid with
        sp := sp0, x0 := sretPtr + 0x230#64, x1 := sp0 + 0x100#64,
        x2 := 0x148#64, x19 := sretPtr } := by
    cases rbMid; dsimp only [sp0] at hsp hx0 hx1 hx2 hx19 ⊢
    subst hsp hx0 hx2 hx19; rw [hx1]
  conv in regsOwn _ => rw [hrb]
  dsimp only [OkStageOwn, sp0]
  sym_call (hmemcpy .full s100)
  have hcs_mc := ‹CalleeSavedPreserved _ _›
  refine jump_join
    (exec_ok_27ec_tail_raw rb0 rb _ sretPtr
      b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 subSN R_tail
      hcode hsp0 hsp980 hsret_al hsret hb94 hbbc hs100 hs250 hs360 hs770
      ?_ rfl rfl)
    (by dsimp only [SretBelow378, OkStageOwn]; sep_frame)
  exact csStatesFrame_after_call hcsF hcs_mc

/-- Opaque-payload `0x26d0..0x2890` (`88` insns + `memcpy` + stack reclaim + `ret`). -/
private theorem exec_ok_26d0_raw {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hmemcpy : ∀ (dq : Carbon.Dfrac) (srcBs : List (BitVec 8)),
      Carbon.AbiCallOk onExit (pl.symAddr extMemcpySym) ctx (memcpyUninitSpec dq srcBs))
    (rb0 rb : MachineRegs) (sretPtr : BitVec 64)
    (b94 : List (BitVec 8)) (wa8 : BitVec 64) (bbc : List (BitVec 8))
    (wc0 wd8 wf0 : BitVec 64)
    (s100 s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64)
    (subSN : Nat) (R_tail : SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hven : pl.veneerAt statesFromPbAtom.id 0x27e8 = none)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hb94 : b94.length = 4) (hbbc : bbc.length = 4)
    (hs100 : s100.length = 0x148) (hs250 : s250.length = 0x108)
    (hs360 : s360.length = 0x30) (hs770 : s770.length = 0x28)
    (hcsF : CsStatesFrame rb0 rb)
    (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hx23 : rb.x23 = (rb0.sp - 0x980#64) + 0x360#64)
    (hx25 : rb.x25 = (rb0.sp - 0x980#64) + 0x250#64)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x26d0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 subSN ∗ ptsToUninit sretPtr 0x3a0 ∗
        OkStageOwn sp0 b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗
        OkStageGaps sp0 ∗ StatesCalleeSavedSlots rb0 sp0 ∗ R_tail)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb0.sp (0x980 + subSN) ∗
          (SretWritten sretPtr rb b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗ R_tail)) := by
  dsimp only
  let sp0 := rb0.sp - 0x980#64
  have hsp0_16 : sp0.toNat % 16 = 0 := by
    have hbv : (0x980#64 : BitVec 64) ≤ rb0.sp := by rw [BitVec.le_def]; exact hsp980
    dsimp only [sp0]; rw [BitVec.toNat_sub_of_le hbv]; change (rb0.sp.toNat - 0x980) % 16 = 0; omega
  have hsp0_bnd : sp0.toNat + 0x980 ≤ 2 ^ 64 := by
    have hbv : (0x980#64 : BitVec 64) ≤ rb0.sp := by rw [BitVec.le_def]; exact hsp980
    dsimp only [sp0]; rw [BitVec.toNat_sub_of_le hbv]
    have := rb0.sp.isLt; change rb0.sp.toNat - 0x980 + 0x980 ≤ 2 ^ 64; omega
  have h250_bnd : (sp0 + 0x250#64).toNat + 0x108 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h360_bnd : (sp0 + 0x360#64).toNat + 0x30 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  rw [split_sret_uninit sretPtr]
  refine Reaches.mono_pre (show _ ⊢ ptsToUninit (sretPtr + 0x79#64) 23 ∗ _ by sep_frame; exact Entails.rfl) ?_
  refine Reaches.materialize_uninit (sretPtr + 0x79#64) 23 fun u79 hu79 => ?_
  set u79a := u79.take 7; set u79b := u79.drop 7
  have hu79a : u79a.length = 7 := by simp [u79a, List.length_take, hu79]
  have hu79b : u79b.length = 16 := by simp [u79b, List.length_drop, hu79]
  have hu79_eq : u79 = u79a ++ u79b := (List.take_append_drop 7 u79).symm
  conv in ptsTo (sretPtr + 0x79#64) _ _ => rw [hu79_eq]
  refine Reaches.mono_pre (show _ ⊢ ptsToUninit (sretPtr + 0x91#64) 23 ∗ _ by sep_frame; exact Entails.rfl) ?_
  refine Reaches.materialize_uninit (sretPtr + 0x91#64) 23 fun u91 hu91 => ?_
  set u91a := u91.take 16; set u91b := u91.drop 16
  have hu91a : u91a.length = 16 := by simp [u91a, List.length_take, hu91]
  have hu91b : u91b.length = 7 := by simp [u91b, List.length_drop, hu91]
  have hu91_eq : u91 = u91a ++ u91b := (List.take_append_drop 16 u91).symm
  conv in ptsTo (sretPtr + 0x91#64) _ _ => rw [hu91_eq]
  refine Reaches.mono_pre (show _ ⊢ ptsToUninit (sretPtr + 0x219#64) 23 ∗ _ by sep_frame; exact Entails.rfl) ?_
  refine Reaches.materialize_uninit (sretPtr + 0x219#64) 23 fun u219 hu219 => ?_
  set u219a := u219.take 15; set u219b := u219.drop 15
  have hu219a : u219a.length = 15 := by simp [u219a, List.length_take, hu219]
  have hu219b : u219b.length = 8 := by simp [u219b, List.length_drop, hu219]
  have hu219_eq : u219 = u219a ++ u219b := (List.take_append_drop 15 u219).symm
  conv in ptsTo (sretPtr + 0x219#64) _ _ => rw [hu219_eq]
  have hrb : rb =
      { rb with
        sp := sp0, x19 := sretPtr,
        x23 := sp0 + 0x360#64, x25 := sp0 + 0x250#64, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx19 hx23 hx25 hx29 ⊢
    subst hsp hx19; rw [hx23, hx25, hx29]
  conv in regsOwn _ => rw [hrb]
  have hsub : ctx ⊢ CodeAtomLoaded ok26d0Atom (shiftStatesAt pl 0x26d0#64) :=
    hcode.trans codeAtomLoaded_ok26d0
  have hnext := fun (rbMid : MachineRegs) =>
    exec_ok_27e8_raw hmemcpy rb0 rb rbMid sretPtr
      b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 subSN R_tail
      hcode hven hsp0 hsp980 hsret_al hsret hb94 hbbc hs100 hs250 hs360 hs770
  clear hcode hven
  rw [← shiftStatesAt_addr pl (id := ok26d0Atom.id) 0x26d0#64 0x0000#64 0x26d0#64]
  dsimp only [OkStageOwn, sp0]
  sym_steps to 0x0118
  rw [shiftStatesAt_addr pl (id := ok26d0Atom.id) 0x26d0#64 0x0118#64 0x27e8#64]
  refine jump_join (hnext _ ?_ rfl rfl rfl rfl rfl) ?_
  · exact csStatesFrame_step hcsF _
  · simp only [ptsTo_leBytes64_pair, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    dsimp only [SretBelow230, OkStageOwn]
    sep_frame
    rw [leBytes64_word64_readSlice8 s360 0x20 (by omega),
      leBytes64_word64_readSlice8 s360 0x27 (by omega),
      leBytes128_word128_readSlice16 s360 0 (by omega),
      leBytes64_word64_readSlice8 s360 15 (by omega),
      leBytes64_word64_readSlice8 s250 15 (by omega),
      leBytes128_word128_readSlice16 s250 0 (by omega),
      ws_split_at0 7 u79a (readSlice s360 0x27 8 ++ leBytes64 rb.x4) (readSlice s360 0x20 8)
        hu79a (readSlice_length (by omega)),
      ws_split_at15 (readSlice s360 0 16) u91b (readSlice s360 15 8)
        (readSlice_length (by omega)) hu91b (readSlice_length (by omega)),
      truncate8_word32_exact4 bbc hbbc,
      slice_take23_a s360 (by omega),
      ws_split_at0 15 u219a (readSlice s250 15 8) (readSlice s250 0 16)
        hu219a (readSlice_length (by omega)),
      truncate8_word32_exact4 b94 hb94,
      slice_take23_b s250 (by omega),
      leBytes128_word128_readSlice16 s250 0x20 (by omega),
      leBytes128_word128_readSlice32_lo s250 0x30 (by omega),
      leBytes128_word128_readSlice32_hi s250 0x30 (by omega),
      leBytes128_word128_readSlice32_lo s250 0x50 (by omega),
      leBytes128_word128_readSlice32_hi s250 0x50 (by omega),
      leBytes128_word128_readSlice16 s250 0x70 (by omega),
      leBytes128_word128_readSlice32_pair s250 0x80 (by omega),
      leBytes128_word128_readSlice32_pair s250 0xa0 (by omega),
      leBytes128_word128_readSlice32_pair s250 0xc0 (by omega),
      leBytes128_word128_readSlice32_pair s250 0xe0 (by omega),
      show ptsToU64 (sretPtr + 0x188#64) .full (word64OfBytesLE (readSlice s250 0x100 8) 0) =
        ptsTo (sretPtr + 0x188#64) .full (readSlice s250 0x100 8) by
        unfold ptsToU64; rw [leBytes64_word64_readSlice8 s250 0x100 (by omega)]]
    have hm78 := merge_off (base := sretPtr) (o1 := 0x78) (o2 := 0x79) (n1 := 1) (n2 := 23)
      (b1 := [rb.x21.truncate 8])
      (b2 := readSlice s360 0x20 8 ++ (readSlice s360 0x27 8 ++ leBytes64 rb.x4).drop 1)
      (by simp)
      (by simp [readSlice_length (bs := s360) (off := 0x20) (len := 8) (by omega),
        readSlice_length (bs := s360) (off := 0x27) (len := 8) (by omega)])
    have hr15 : (readSlice s360 0x20 15).length = 15 := readSlice_length (by omega)
    rw [← List.append_assoc [rb.x21.truncate 8], slice360_78_eq (rb.x21.truncate 8) s360 rb.x4 hs360,
      ptsTo_append (addr := sretPtr + 0x78#64) (bs1 := [rb.x21.truncate 8] ++ readSlice s360 0x20 15)
        (bs2 := leBytes64 rb.x4) (by simp [hr15]),
      show ([rb.x21.truncate 8] ++ readSlice s360 0x20 15).length = 16 by simp [hr15],
      show (sretPtr + 0x78#64) + BitVec.ofNat 64 16 = sretPtr + 0x88#64 by rw [BitVec.add_assoc]; rfl] at hm78
    have hm90 := merge_off (base := sretPtr) (o1 := 0x90) (o2 := 0x91) (n1 := 1) (n2 := 23)
      (b1 := [bbc.getD 0 0#8]) (b2 := s360.take 23) (by simp) (by simp [List.length_take, hs360])
    have hm218 := merge_off (base := sretPtr) (o1 := 0x218) (o2 := 0x219) (n1 := 1) (n2 := 23)
      (b1 := [b94.getD 0 0#8]) (b2 := s250.take 23) (by simp) (by simp [List.length_take, hs250])
    simp only [Nat.reduceAdd]
    sep_rw [Entails.of_eq (merge_sret_060 sretPtr rb.x6 rb.x28)]
    sep_rw [Entails.of_eq hm78]
    sep_rw [Entails.of_eq hm90]
    sep_rw [Entails.of_eq hm218]
    sep_rw [Entails.of_eq (merge_s250_drop20 sretPtr s250 hs250)]
    sep_frame

/-- Shared `Ok` epilogue `0x26d0..0x2890` (`88` insns + `memcpy` + stack reclaim + `ret`). -/
theorem exec_ok_26d0 {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 rb : MachineRegs) (pbPtr sretPtr : BitVec 64) (pb : V1State)
    (b94 : List (BitVec 8)) (wa8 : BitVec 64) (bbc : List (BitVec 8))
    (wc0 wd8 wf0 : BitVec 64)
    (s100 s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64)
    (R_heap : SepProp)
    (physAvail slotsAvail physNeed slotsNeed subSN pa sa : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hven : pl.veneerAt statesFromPbAtom.id 0x27e8 = none)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp980 : 0x980 ≤ rb0.sp.toNat)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hb94 : b94.length = 4) (hbbc : bbc.length = 4)
    (hs100 : s100.length = 0x148) (hs250 : s250.length = 0x108)
    (hs360 : s360.length = 0x30) (hs770 : s770.length = 0x28)
    (hcs : CsStatesFrame rb0 rb)
    (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hx23 : rb.x23 = (rb0.sp - 0x980#64) + 0x360#64)
    (hx25 : rb.x25 = (rb0.sp - 0x980#64) + 0x250#64)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa)
    (hpack :
      (SretWritten sretPtr rb b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗ R_heap) ⊢
        StatesResultOwn (F := F) m.Block sretPtr .full
          (States.from_pb spqrPolyApi (spqrAuthApi F) pb)) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x26d0#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow sp0 subSN ∗
        ptsToUninit sretPtr 0x3a0 ∗
        OkStageOwn sp0 b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗
        OkStageGaps sp0 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        R_heap ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail physNeed slotsNeed subSN) := by
  dsimp only
  refine Reaches.mono_post ?_
    (exec_ok_26d0_raw deps.memcpy_ok rb0 rb sretPtr
      b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 subSN
      (R_heap ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      hcode hven hsp0 hsp980 hsret_al hsret hb94 hbbc hs100 hs250 hs360 hs770
      hcs hsp hx19 hx23 hx25 hx29)
  intro pc'
  dsimp only [StatesPostGoal]
  refine sepConj_mono_right _ ?_
  apply sepExists_mono
  intro rb'
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  refine Entails.trans ?_ (sepExists_intro _ pa)
  refine Entails.trans ?_ (sepExists_intro _ sa)
  rw [← sepConj_assoc]
  exact pure_sepConj_intro_left ⟨hpa, hsa⟩ (sepConj_mono_left _ hpack)

end LibsignalBinary.Proofs.Spqr.StatesFromPbOk
