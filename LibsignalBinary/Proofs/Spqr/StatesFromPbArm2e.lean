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
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbEntry -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbArm2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbArm2d -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import LibsignalBinary.Proofs.Spqr.StatesFromPbOk
import LibsignalBinary.Proofs.Spqr.StatesFromPbPack
import LibsignalBinary.Proofs.Spqr.StatesFromPbSlice
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 2 Part E: `Ok` Staging & Packer (`StatesFromPbArm2e`)

Proves `0x23c8..0x24f8 -> 0x26d0` (`Ok` staging and `SretWritten` packer for `States.headerSent`)
for jump-table Arm `2` in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm2e

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs ptsTo ptsToU8
  ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches bupd_trans sepConj_assoc sepConj_mono
  sepConj_mono_left sepConj_mono_right sepExists_intro
  pure_sepConj_intro_left ptsTo_append ptsTo_uninit_of_full ptsToUninit_add)
open Carbon.Pure (readSlice writeSlice readSlice_length)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Authenticator ProtoAuthenticator PolyEncoder PolyDecoder
  V1State States spqrPolyApi spqrAuthApi)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn AuthenticatorOwn
  PolyEncoderOwn PolyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (UnchunkedEkSentOwn ChunkedHeaderSentOwn StatesOwn
  StatesResultOwn)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (statesFromPbAtom SpqrStatesFromPbDeps
  leBytes64_length add_ofNat_bound pack_byteVec_hdr)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (reaches_bupd_in reaches_rw_in
  forget_u64 jump_join)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (statesFromPbPhysNeed statesFromPbSlotsNeed
  statesSubStackNeed CsStatesFrame StatesCalleeSavedSlots csStatesFrame_step)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (polyEncTag64 polyEncTag32 PolyEncCoreHeap
  PolyDecCoreHeap repack_polyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (SretWritten SretBelow378 SretBelow230 OkStageOwn
  OkStageGaps leBytes64_word64_readSlice8 leBytes128_word128_readSlice16 readSlice_adj_append
  x28_bytes7_eq ws_split_at0 ws_split_at15 exec_ok_26d0)
open LibsignalBinary.Proofs.Spqr.StatesFromPbPack (sretBytes010_190 sretBytes040_190
  sretBytes048_190 sretBytes060_190 sretBytes090_190 pack_polyEncoder_at_008)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (ClonedVecBuf pack_cloned_byteVec
  materialize_bytes_in)
open LibsignalBinary.Proofs.Spqr.StatesFromPbSlice (shiftStatesAt shiftStatesAt_addr)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm2a (
  ok23c8Atom codeAtomLoaded_ok23c8 merge_pts_off polyEncTag64_trunc32 byte_getD_readSlice1
  Arm2AuthEnv VecProps IteBuf Arm2Goal)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm2d (EkSentSlots forget_ekSentSlots)

/-! ## 1. Pure BitVec & `writeSlice` Helpers for `0x236c..0x24f8` -/

private theorem u64_reassemble_2450 (w : BitVec 64) :
    ((BitVec.zeroExtend 64 (word32OfBytesLE (readSlice (leBytes64 w) 1 4) 0) <<< 8) |||
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 (word16OfBytesLE (readSlice (leBytes64 w) 5 2) 0) |||
            BitVec.zeroExtend 64
              (BitVec.zeroExtend 32 ((readSlice (leBytes64 w) 7 1).getD 0 0#8) <<< 16))) <<< 40)) |||
      BitVec.zeroExtend 64 ((readSlice (leBytes64 w) 0 1).getD 0 0#8) = w := by
  dsimp only [leBytes64, readSlice, List.drop, List.take, List.getD, Option.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, word16OfBytesLE, word32OfBytesLE]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true,
    Bool.true_and]
  rcases (show i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨
      (24 ≤ i ∧ i < 32) ∨ (32 ≤ i ∧ i < 40) ∨
      (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ 56 ≤ i by omega) with
    h | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | hlo <;>
  · repeat (first
      | rw [Bool.not_true] | rw [Bool.not_false]
      | rw [Bool.true_and] | rw [Bool.false_and]
      | rw [Bool.false_or] | rw [Bool.or_false]
      | rw [decide_eq_true (by omega)] | rw [decide_eq_false (by omega)])
    (try split_ifs) <;> repeat (rw [Bool.false_or])
    all_goals first | omega | (apply congrArg; omega)

private theorem pack_u64_7_parts (w32 : BitVec 32) (w16 : BitVec 16) (b6 : BitVec 8) :
    let w := BitVec.zeroExtend 64 w32 |||
      (BitVec.zeroExtend 64 (w16.zeroExtend 32 ||| (b6.zeroExtend 32 <<< 16)) <<< 32)
    w.truncate 32 = w32 ∧ (w >>> 32).truncate 16 = w16 ∧ (w >>> 48).truncate 8 = b6 := by
  have hz1 : ∀ i : Nat, w32.getLsbD (32 + i) = false := fun _ => BitVec.getLsbD_of_ge _ _ (by omega)
  have hz2 : ∀ i : Nat, w32.getLsbD (48 + i) = false := fun _ => BitVec.getLsbD_of_ge _ _ (by omega)
  have hz3 : ∀ i : Nat, w16.getLsbD (48 + i - 32) = false := fun _ => BitVec.getLsbD_of_ge _ _ (by omega)
  refine ⟨?_, ?_, ?_⟩ <;> (
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
    repeat (first
      | rw [hz1] | rw [hz2] | rw [hz3]
      | rw [Bool.not_true] | rw [Bool.not_false]
      | rw [Bool.true_and] | rw [Bool.false_and] | rw [Bool.and_false]
      | rw [Bool.false_or] | rw [Bool.or_false]
      | rw [decide_eq_true (by omega)] | rw [decide_eq_false (by omega)])
    try (apply congrArg; omega))

private theorem pack_x28_bytes7 (bs : List (BitVec 8)) (off : Nat) (h : off + 7 ≤ bs.length) :
    (leBytes64
      (BitVec.zeroExtend 64 (word32OfBytesLE (readSlice bs off 4) 0) |||
        (BitVec.zeroExtend 64
          ((word16OfBytesLE (readSlice bs (off + 4) 2) 0).zeroExtend 32 |||
            (((readSlice bs (off + 6) 1).getD 0 0#8).zeroExtend 32 <<< 16)) <<< 32))).take 7 =
      readSlice bs off 7 := by
  rw [← x28_bytes7_eq]
  obtain ⟨ht32, ht16, ht8⟩ := pack_u64_7_parts
    (word32OfBytesLE (readSlice bs off 4) 0)
    (word16OfBytesLE (readSlice bs (off + 4) 2) 0)
    ((readSlice bs (off + 6) 1).getD 0 0#8)
  have hr4 : leBytes32 (word32OfBytesLE (readSlice bs off 4) 0) = readSlice bs off 4 := by
    have hl : (readSlice bs off 4).length = 4 := readSlice_length (by omega)
    rw [Carbon.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero,
      List.take_of_length_le (Nat.le_of_eq hl)]
  have hr2 : leBytes16 (word16OfBytesLE (readSlice bs (off + 4) 2) 0) = readSlice bs (off + 4) 2 := by
    have hl : (readSlice bs (off + 4) 2).length = 2 := readSlice_length (by omega)
    rw [Carbon.Pure.leBytes16_word16OfBytesLE (by omega), List.drop_zero,
      List.take_of_length_le (Nat.le_of_eq hl)]
  rw [ht32, ht16, ht8, hr4, hr2, byte_getD_readSlice1 bs (off + 6) (by omega),
    readSlice_adj_append bs off 4 2 (by omega), readSlice_adj_append bs off 6 1 (by omega)]

theorem leBytes32_zext32_getD0 (b : BitVec 8) :
    (leBytes32 (b.zeroExtend 32)).getD 0 0#8 = b := by
  have htr : (b.zeroExtend 32).extractLsb' 0 8 = b := by
    ext i hi; have h32 : i < 32 := by omega
    simp [BitVec.zeroExtend, hi, h32]
  dsimp only [leBytes32, List.getD]; simp only [List.getElem?_cons_zero, Option.getD_some, htr]

private theorem x28_word_eq (a0 : BitVec 32) (a1 : BitVec 16) (a2 : BitVec 8) :
    BitVec.zeroExtend 64 a0 |||
      BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 a1 ||| BitVec.zeroExtend 64 (BitVec.zeroExtend 32 a2 <<< 16))) <<< 32 =
    a0.zeroExtend 64 ||| ((a1.zeroExtend 32 ||| (a2.zeroExtend 32 <<< 16)).zeroExtend 64 <<< 32) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi64
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, hi64, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · simp [h32]
  · have hsub32 : i - 32 < 32 := by omega
    have hsub64 : i - 32 < 64 := by omega
    simp [h32, hsub32, hsub64]

private theorem s360_arm2_eq (src392 u377 u38f : List (BitVec 8))
    (h392 : src392.length = 392) (hu377 : u377.length = 9) (hu38f : u38f.length = 1) :
    let s360 := ((readSlice src392 0x81 16).take 15 ++ readSlice src392 0x90 8) ++ u377 ++
      (readSlice src392 0x69 8 ++ (readSlice src392 0x70 8).drop 1) ++ u38f
    s360.length = 0x30 ∧ s360.take 23 = readSlice src392 0x81 23 ∧
      readSlice s360 0x20 15 = readSlice src392 0x69 15 := by
  intro s360
  have h81 : (readSlice src392 0x81 16).take 15 ++ readSlice src392 0x90 8 = readSlice src392 0x81 23 := by
    have ht : (readSlice src392 0x81 16).take 15 = readSlice src392 0x81 15 := by
      unfold readSlice; simp [List.take_take]
    rw [ht, readSlice_adj_append src392 0x81 15 8 (by omega)]
  have h69 : readSlice src392 0x69 8 ++ (readSlice src392 0x70 8).drop 1 = readSlice src392 0x69 15 := by
    have hd : (readSlice src392 0x70 8).drop 1 = readSlice src392 0x71 7 := by
      unfold readSlice; rw [List.drop_take, List.drop_drop]
    rw [hd, readSlice_adj_append src392 0x69 8 7 (by omega)]
  have hl23 : (readSlice src392 0x81 23).length = 23 := readSlice_length (by omega)
  have hl15 : (readSlice src392 0x69 15).length = 15 := readSlice_length (by omega)
  dsimp only [s360]; rw [h81, h69]
  refine ⟨by simp [hl23, hl15, hu377, hu38f], ?_, ?_⟩
  · simp only [List.append_assoc]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  · change (((readSlice src392 0x81 23 ++ u377) ++ readSlice src392 0x69 15 ++ u38f).drop 0x20).take 15 =
      readSlice src392 0x69 15
    rw [List.append_assoc (readSlice src392 0x81 23 ++ u377),
      List.drop_append_of_le_length (by simp [hl23, hu377]),
      List.drop_eq_nil_of_le (by simp [hl23, hu377]), List.nil_append,
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

private theorem with_cur_rb {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx P : SepProp} {post : BitVec 64 → SepProp} {rb : MachineRegs}
    (hk : ∀ rbCur : MachineRegs, rbCur = rb → Reaches onExit pc (ctx ∗ regsOwn rbCur ∗ P) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post :=
  hk rb rfl

/-! ## 2. `SretWritten` Packer for Arm 2 (`States.headerSent`) -/

private theorem arm2_pack_ok {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (sretPtr dstRk dstMk ptrDk : BitVec 64)
    (capDk cap0 : Nat) (a : ProtoAuthenticator) (u : V1State.Unchunked.EkSent)
    (enc : PolyEncoder) (core388 pad4 : List (BitVec 8))
    (dec : PolyDecoder) (mid376 decPad7 : List (BitVec 8)) (rb : MachineRegs)
    (b94 : List (BitVec 8)) (wa8 : BitVec 64) (bbc : List (BitVec 8)) (wc0 wd8 wf0 : BitVec 64)
    (s100 s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64) (pb : V1State)
    (vdk : VecProps ptrDk u.dk capDk)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hs100_eq : s100 = mid376.drop 64 ++ leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++
      [if dec.isComplete then 1#8 else 0#8] ++ decPad7)
    (hs250 : s250.length = 0x108) (hs250_t23 : s250.take 23 = readSlice mid376 41 23)
    (hs360 : s360.length = 0x30) (hs770 : s770.length = 0x28)
    (hcore : core388.length = 388) (hpad4 : pad4.length = 4)
    (hmid : mid376.length = 376) (hpad7 : decPad7.length = 7)
    (hres : States.from_pb spqrPolyApi (spqrAuthApi F) pb =
      .ok (.headerSent { uc := { epoch := u.epoch, auth := Authenticator.fromPb a, dk := u.dk },
                         sending_ek := enc, receiving_ct1 := dec }))
    (hx20 : rb.x20 = 4#64) (htag : rb.x18.truncate 32 = polyEncTag32 enc)
    (hbytes : sretBytes010_190 rb bbc s250 s360 ++ leBytes64 rb.x5 = core388 ++ pad4)
    (hx11 : rb.x11 = BitVec.ofNat 64 a.rootKey.length) (hwf0 : wf0 = dstRk)
    (hx24 : rb.x24 = BitVec.ofNat 64 a.rootKey.length)
    (hw918 : w918 = BitVec.ofNat 64 a.macKey.length) (hx10 : rb.x10 = dstMk)
    (hwc0 : wc0 = BitVec.ofNat 64 a.macKey.length)
    (hx26 : rb.x26 = BitVec.ofNat 64 capDk) (hx22 : rb.x22 = ptrDk)
    (hx2 : rb.x2 = BitVec.ofNat 64 u.dk.length) (hx27 : rb.x27 = u.epoch)
    (hx14 : rb.x14 = BitVec.ofNat 64 cap0)
    (hwd8 : leBytes64 wd8 = readSlice mid376 0 8)
    (hx17 : leBytes64 rb.x17 = readSlice mid376 8 8)
    (hv4 : leBytes128 rb.simd.v4 = readSlice mid376 16 16)
    (hwa8 : leBytes64 wa8 = readSlice mid376 32 8)
    (hb94_0 : [b94.getD 0 0#8] = readSlice mid376 40 1) :
    (SretWritten sretPtr rb b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗
      (PolyEncCoreHeap m.Block enc core388 ∗ ClonedVecBuf m dstRk a.rootKey ∗
        ClonedVecBuf m dstMk a.macKey ∗ IteBuf m ptrDk u.dk capDk ∗
        PolyDecCoreHeap m.Block dec cap0 mid376)) ⊢
      StatesResultOwn (F := F) m.Block sretPtr .full
        (States.from_pb spqrPolyApi (spqrAuthApi F) pb) := by
  rw [hres]
  have hs8_370 : (sretPtr + 8#64).toNat + 0x370 ≤ 2 ^ 64 := add_ofNat_bound hsret (by decide)
  have hs198_50 : (sretPtr + 0x198#64).toNat + 0x50 ≤ 2 ^ 64 := add_ofNat_bound hsret (by decide)
  have hs198_48 : (sretPtr + 0x198#64).toNat + 48 ≤ 2 ^ 64 := by omega
  have hs1b0_24 : (sretPtr + 0x1b0#64).toNat + 24 ≤ 2 ^ 64 := add_ofNat_bound hsret (by decide)
  have hs1c8_24 : (sretPtr + 0x1c8#64).toNat + 24 ≤ 2 ^ 64 := add_ofNat_bound hsret (by decide)
  have hs1e8_190 : (sretPtr + 0x1e8#64).toNat + 0x190 ≤ 2 ^ 64 := add_ofNat_bound hsret (by decide)
  have henc := pack_polyEncoder_at_008 m.Block sretPtr rb bbc s250 s360 enc core388 pad4
    hsret hs250 hs360 hcore hpad4 htag hbytes
  have hrk := pack_cloned_byteVec m (sretPtr + 0x198#64) dstRk a.rootKey (by omega)
  have hmk := pack_cloned_byteVec m (sretPtr + 0x1b0#64) dstMk a.macKey hs1b0_24
  have hdk := pack_byteVec_hdr m (sretPtr + 0x1c8#64) u.dk capDk ptrDk hs1c8_24
    vdk.hle vdk.hc63 vdk.hne vdk.hbnd
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hrk hmk hdk
  have hdec_lo :
      (ptsToU64 (sretPtr + 0x1f0#64) .full wd8 ∗
        ptsToU64 (sretPtr + 0x1f8#64) .full rb.x17 ∗
        ptsTo (sretPtr + 0x200#64) .full (leBytes128 rb.simd.v4) ∗
        ptsToU64 (sretPtr + 0x210#64) .full wa8 ∗
        ptsTo (sretPtr + 0x218#64) .full ([b94.getD 0 0#8] ++ s250.take 23)) =
      ptsTo (sretPtr + 0x1f0#64) .full (mid376.take 64) := by
    have h218 : [b94.getD 0 0#8] ++ s250.take 23 = readSlice mid376 40 24 := by
      rw [hb94_0, hs250_t23, readSlice_adj_append mid376 40 1 23 (by omega)]
    change (ptsTo (sretPtr + BitVec.ofNat 64 0x1f0) .full (leBytes64 wd8) ∗
      ptsTo (sretPtr + BitVec.ofNat 64 0x1f8) .full (leBytes64 rb.x17) ∗
      ptsTo (sretPtr + BitVec.ofNat 64 0x200) .full (leBytes128 rb.simd.v4) ∗
      ptsTo (sretPtr + BitVec.ofNat 64 0x210) .full (leBytes64 wa8) ∗
      ptsTo (sretPtr + BitVec.ofNat 64 0x218) .full _) = _
    rw [hwd8, hx17, hv4, hwa8, h218]
    simp only [← sepConj_assoc]
    rw [merge_pts_off (o1 := 0x1f0) (o2 := 0x1f8) (n1 := 8) (n2 := 8) _ _
          (readSlice_length (by omega)) (readSlice_length (by omega)),
        readSlice_adj_append mid376 0 8 8 (by omega),
        merge_pts_off (o1 := 0x1f0) (o2 := 0x200) (n1 := 16) (n2 := 16) _ _
          (readSlice_length (by omega)) (readSlice_length (by omega)),
        readSlice_adj_append mid376 0 16 16 (by omega),
        merge_pts_off (o1 := 0x1f0) (o2 := 0x210) (n1 := 32) (n2 := 8) _ _
          (readSlice_length (by omega)) (readSlice_length (by omega)),
        readSlice_adj_append mid376 0 32 8 (by omega),
        merge_pts_off (o1 := 0x1f0) (o2 := 0x218) (n1 := 40) (n2 := 24) _ _
          (readSlice_length (by omega)) (readSlice_length (by omega)),
        readSlice_adj_append mid376 0 40 24 (by omega)]
    rfl
  have hdec_hi :
      ptsTo (sretPtr + 0x230#64) .full s100 =
      (ptsTo (sretPtr + 0x230#64) .full (mid376.drop 64) ∗
        ptsToU64 ((sretPtr + 0x1e8#64) + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
        ptsToU8 ((sretPtr + 0x1e8#64) + 0x188#64) .full (if dec.isComplete then 1#8 else 0#8) ∗
        ptsTo ((sretPtr + 0x1e8#64) + 0x189#64) .full decPad7) := by
    have hd312 : (mid376.drop 64).length = 312 := by simp [List.length_drop, hmid]
    rw [hs100_eq]
    simp only [List.append_assoc]
    rw [ptsTo_append (addr := sretPtr + 0x230#64) (bs1 := mid376.drop 64)
        (by simp [hd312, hpad7]), hd312,
      show (sretPtr + 0x230#64) + BitVec.ofNat 64 312 = (sretPtr + 0x1e8#64) + 0x180#64 by
        simp only [BitVec.add_assoc]; rfl,
      ptsTo_append (addr := (sretPtr + 0x1e8#64) + 0x180#64)
        (bs1 := leBytes64 (BitVec.ofNat 64 dec.ptsNeeded)) (by simp [hpad7]),
      leBytes64_length,
      show ((sretPtr + 0x1e8#64) + 0x180#64) + 8#64 = (sretPtr + 0x1e8#64) + 0x188#64 by
        simp only [BitVec.add_assoc]; rfl,
      ptsTo_append (addr := (sretPtr + 0x1e8#64) + 0x188#64)
        (bs1 := [if dec.isComplete then 1#8 else 0#8]) (by simp [hpad7]),
      show [if dec.isComplete then (1#8 : BitVec 8) else 0#8].length = 1 from rfl,
      show ((sretPtr + 0x1e8#64) + 0x188#64) + BitVec.ofNat 64 1 = (sretPtr + 0x1e8#64) + 0x189#64 by
        simp only [BitVec.add_assoc]; rfl]
    rfl
  have hdec_mid :
      (ptsTo (sretPtr + 0x1f0#64) .full (mid376.take 64) ∗
        ptsTo (sretPtr + 0x230#64) .full (mid376.drop 64)) =
      ptsTo ((sretPtr + 0x1e8#64) + 8#64) .full mid376 := by
    have m := merge_pts_off (base := sretPtr) (o1 := 0x1f0) (o2 := 0x230) (n1 := 64) (n2 := 312)
      (mid376.take 64) (mid376.drop 64)
      (by simp [List.length_take, hmid]) (by simp [List.length_drop, hmid])
    rw [List.take_append_drop 64 mid376] at m
    simpa [BitVec.add_assoc] using m
  have hdec_pack :
      (ptsToU64 (sretPtr + 0x1e8#64) .full (BitVec.ofNat 64 cap0) ∗
        ptsTo (sretPtr + 0x1f0#64) .full (mid376.take 64) ∗
        ptsTo (sretPtr + 0x230#64) .full s100 ∗
        PolyDecCoreHeap m.Block dec cap0 mid376) ⊢
      PolyDecoderOwn m.Block (sretPtr + 0x1e8#64) .full dec := by
    rw [hdec_hi]
    refine Entails.trans (show _ ⊢
      ptsToU64 (sretPtr + 0x1e8#64) .full (BitVec.ofNat 64 cap0) ∗
      (ptsTo (sretPtr + 0x1f0#64) .full (mid376.take 64) ∗
        ptsTo (sretPtr + 0x230#64) .full (mid376.drop 64)) ∗
      ptsToU64 ((sretPtr + 0x1e8#64) + 0x180#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
      ptsToU8 ((sretPtr + 0x1e8#64) + 0x188#64) .full (if dec.isComplete then 1#8 else 0#8) ∗
      ptsTo ((sretPtr + 0x1e8#64) + 0x189#64) .full decPad7 ∗
      PolyDecCoreHeap m.Block dec cap0 mid376 by sep_perm) ?_
    rw [hdec_mid]
    exact repack_polyDecoderOwn m.Block (sretPtr + 0x1e8#64) dec cap0 mid376 decPad7
      hs1e8_190 hmid hpad7
  dsimp only [SretWritten, SretBelow378, SretBelow230, IteBuf, StatesResultOwn, StatesOwn,
    ChunkedHeaderSentOwn, UnchunkedEkSentOwn, AuthenticatorOwn, Authenticator.fromPb]
  simp only [hx20, hx11, hwf0, hx24, hw918, hx10, hwc0, hx26, hx22, hx2, hx27, hx14]
  sep_rw [Entails.of_eq hdec_lo]
  sep_rw [hdec_pack]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sep_rw [henc]; sep_rw [hrk]; sep_rw [hmk]; sep_rw [hdk]
  refine Entails.trans ?_ (sepExists_intro _ s770)
  refine pure_sepConj_intro_left ⟨hsret, hs770⟩ ?_
  refine Entails.trans (show _ ⊢
    ptsToU64 sretPtr .full 4#64 ∗
    (PolyEncoderOwn m.Block (sretPtr + 8#64) .full enc ∗
      (((SpqrByteVecOwn m.Block (sretPtr + 0x198#64) .full a.rootKey ∗
          SpqrByteVecOwn m.Block (sretPtr + 0x1b0#64) .full a.macKey) ∗
        SpqrByteVecOwn m.Block (sretPtr + 0x1c8#64) .full u.dk ∗
        ptsToU64 (sretPtr + 0x1e0#64) .full u.epoch) ∗
      PolyDecoderOwn m.Block (sretPtr + 0x1e8#64) .full dec)) ∗
    ptsTo (sretPtr + 0x378#64) .full s770 by sep_perm) ?_
  refine sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hs8_370 ?_))
  refine sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hs198_50 ?_))
  exact sepConj_mono_left _ (pure_sepConj_intro_left hs198_48 Entails.rfl)

/-! ## 3. `0x23c8..0x24f8 -> 0x26d0` (`Ok` Staging) -/

private theorem split_stack_23c8 (sp0 : BitVec 64) :
    (ptsToUninit (sp0 + 0xb0#64) 0x18 ∗ ptsToUninit (sp0 + 0xe8#64) 0x18 ∗
      ptsToUninit (sp0 + 0x270#64) 0x290) =
    (ptsToUninit (sp0 + 0xb0#64) 0x0c ∗ ptsToUninit (sp0 + 0xbc#64) 4 ∗
      ptsToUninit (sp0 + 0xc0#64) 8 ∗ ptsToUninit (sp0 + 0xe8#64) 8 ∗
      ptsToUninit (sp0 + 0xf0#64) 8 ∗ ptsToUninit (sp0 + 0xf8#64) 8 ∗
      ptsToUninit (sp0 + 0x270#64) 0xe8 ∗ ptsToUninit (sp0 + 0x358#64) 8 ∗
      ptsToUninit (sp0 + 0x360#64) 23 ∗ ptsToUninit (sp0 + 0x377#64) 9 ∗
      ptsToUninit (sp0 + 0x380#64) 15 ∗ ptsToUninit (sp0 + 0x38f#64) 1 ∗
      ptsToUninit (sp0 + 0x390#64) 0x170) := by
  rw [ptsToUninit_add (addr := sp0 + 0xb0#64) (m := 0x0c) (n := 0x0c) (by decide),
    ptsToUninit_add (addr := sp0 + 0xe8#64) (m := 8) (n := 0x10) (by decide),
    ptsToUninit_add (addr := sp0 + 0x270#64) (m := 0xe8) (n := 0x1a8) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0xbc#64) (m := 4) (n := 8) (by decide),
    ptsToUninit_add (addr := sp0 + 0xf0#64) (m := 8) (n := 8) (by decide),
    ptsToUninit_add (addr := sp0 + 0x358#64) (m := 8) (n := 0x1a0) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0x360#64) (m := 23) (n := 0x189) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0x377#64) (m := 9) (n := 0x180) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0x380#64) (m := 15) (n := 0x171) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsToUninit_add (addr := sp0 + 0x38f#64) (m := 1) (n := 0x170) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, sepConj_assoc]

private theorem bupd_sep {P1 Q1 P2 Q2 : SepProp} (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) :=
  Entails.trans
    (Entails.trans (sepConj_mono h1 h2)
      (Entails.trans (Carbon.bupd_frame_r _ _) (Carbon.bupd_mono (Carbon.bupd_frame_l _ _))))
    (Entails.of_eq (bupd_trans _))

private theorem merge_uninit_off {base : BitVec 64} {o1 o2 n1 n2 : Nat}
    (ho : o1 + n1 = o2 := by decide) (h64 : n1 + n2 ≤ 2 ^ 64 := by decide) :
    (ptsToUninit (base + BitVec.ofNat 64 o1) n1 ∗ ptsToUninit (base + BitVec.ofNat 64 o2) n2) =
      ptsToUninit (base + BitVec.ofNat 64 o1) (n1 + n2) := by
  have ha : (base + BitVec.ofNat 64 o1) + BitVec.ofNat 64 n1 = base + BitVec.ofNat 64 o2 := by
    subst ho; rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [← ha, ← ptsToUninit_add h64]

private theorem reclaim_ok_lo_23c8 (sp0 w68 : BitVec 64) (q10 : List (BitVec 8))
    (hq10 : q10.length = 16) :
    (ptsToUninit sp0 0x10 ∗ ptsTo (sp0 + 0x10#64) .full q10 ∗
      ptsToUninit (sp0 + 0x20#64) 0x48 ∗ ptsToU64 (sp0 + 0x68#64) .full w68 ∗
      ptsToUninit (sp0 + 0x70#64) 0x24) ⊢ |==> ptsToUninit sp0 0x94 := by
  have h10 : ptsTo (sp0 + 0x10#64) .full q10 ⊢ |==> ptsToUninit (sp0 + 0x10#64) 0x10 := by
    simpa [hq10] using ptsTo_uninit_of_full (sp0 + 0x10#64) q10
  refine Entails.trans
    (bupd_sep (Carbon.bupd_intro _) (bupd_sep h10
      (bupd_sep (Carbon.bupd_intro _) (bupd_sep (forget_u64 _ _) (Carbon.bupd_intro _)))))
    (Carbon.bupd_mono ?_)
  simp only [← sepConj_assoc]
  rw [← ptsToUninit_add (addr := sp0) (m := 0x10) (n := 0x10) (by decide),
    ← ptsToUninit_add (addr := sp0) (m := 0x20) (n := 0x48) (by decide),
    ← ptsToUninit_add (addr := sp0) (m := 0x68) (n := 8) (by decide),
    ← ptsToUninit_add (addr := sp0) (m := 0x70) (n := 0x24) (by decide)]
  exact Entails.rfl

private theorem reclaim_ok_mid_23c8 (sp0 wA0 wC8 wD0 wE0 : BitVec 64) :
    (ptsToUninit (sp0 + 0x98#64) 8 ∗ ptsToU64 (sp0 + 0xa0#64) .full wA0 ∗
      ptsToU64 (sp0 + 0xc8#64) .full wC8 ∗ ptsToU64 (sp0 + 0xd0#64) .full wD0 ∗
      ptsToU64 (sp0 + 0xe0#64) .full wE0 ∗ ptsToUninit (sp0 + 0xe8#64) 8) ⊢
    |==> (ptsToUninit (sp0 + 0x98#64) 0x10 ∗ ptsToUninit (sp0 + 0xc8#64) 0x10 ∗
      ptsToUninit (sp0 + 0xe0#64) 0x10) := by
  refine Entails.trans
    (bupd_sep (Carbon.bupd_intro _) (bupd_sep (forget_u64 _ _)
      (bupd_sep (forget_u64 _ _) (bupd_sep (forget_u64 _ _)
        (bupd_sep (forget_u64 _ _) (Carbon.bupd_intro _))))))
    (Carbon.bupd_mono ?_)
  rw [merge_uninit_off (base := sp0) (o1 := 0xe0) (o2 := 0xe8) (n1 := 8) (n2 := 8),
    ← sepConj_assoc (ptsToUninit (sp0 + 0xc8#64) 8),
    merge_uninit_off (base := sp0) (o1 := 0xc8) (o2 := 0xd0) (n1 := 8) (n2 := 8),
    ← sepConj_assoc (ptsToUninit (sp0 + 0x98#64) 8),
    merge_uninit_off (base := sp0) (o1 := 0x98) (o2 := 0xa0) (n1 := 8) (n2 := 8)]
  exact Entails.rfl

private theorem reclaim_ok_hi_23c8 (sp0 dstRk dstMk ptrDk w580 : BitVec 64)
    (a : ProtoAuthenticator) (u : V1State.Unchunked.EkSent) (capDk : Nat)
    (src392 : List (BitVec 8)) (h392 : src392.length = 392) :
    (ptsToUninit (sp0 + 0x390#64) 0x170 ∗ EkSentSlots sp0 dstRk dstMk ptrDk a u capDk ∗
      ptsToUninit (sp0 + 0x550#64) 0x30 ∗ ptsToU64 (sp0 + 0x580#64) .full w580 ∗
      ptsTo (sp0 + 0x588#64) .full src392 ∗ ptsToUninit (sp0 + 0x710#64) 0x60) ⊢
    |==> ptsToUninit (sp0 + 0x390#64) 0x3e0 := by
  have h588 : ptsTo (sp0 + 0x588#64) .full src392 ⊢ |==> ptsToUninit (sp0 + 0x588#64) 0x188 := by
    simpa [h392] using ptsTo_uninit_of_full (sp0 + 0x588#64) src392
  refine Entails.trans
    (bupd_sep (Carbon.bupd_intro _)
      (bupd_sep (forget_ekSentSlots sp0 dstRk dstMk ptrDk a u capDk)
        (bupd_sep (Carbon.bupd_intro _) (bupd_sep (forget_u64 _ _)
          (bupd_sep h588 (Carbon.bupd_intro _))))))
    (Carbon.bupd_mono ?_)
  rw [merge_uninit_off (base := sp0) (o1 := 0x588) (o2 := 0x710) (n1 := 0x188) (n2 := 0x60),
    merge_uninit_off (base := sp0) (o1 := 0x580) (o2 := 0x588) (n1 := 8) (n2 := 0x1e8),
    merge_uninit_off (base := sp0) (o1 := 0x550) (o2 := 0x580) (n1 := 0x30) (n2 := 0x1f0),
    merge_uninit_off (base := sp0) (o1 := 0x500) (o2 := 0x550) (n1 := 0x50) (n2 := 0x220),
    merge_uninit_off (base := sp0) (o1 := 0x390) (o2 := 0x500) (n1 := 0x170) (n2 := 0x270)]
  exact Entails.rfl

theorem arm2_ok_23c8 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.HeaderSent} {u : V1State.Unchunked.EkSent}
    {a : ProtoAuthenticator} {src48 src32 : List (BitVec 8)} {pa0 sa0 : Nat}
    (ae : Arm2AuthEnv deps rb0 pbPtr sretPtr pb v u a src48 src32 pa0 sa0)
    (rb : MachineRegs) (dstRk dstMk ptrDk : BitVec 64) (capDk cap0 : Nat)
    (enc : PolyEncoder) (core388 pad4 : List (BitVec 8))
    (dec : PolyDecoder) (mid376 decPad7 : List (BitVec 8))
    (b94 s100 u250 s770 : List (BitVec 8)) (wa8 wd8 : BitVec 64) (pa sa : Nat)
    (vdk : VecProps ptrDk u.dk capDk)
    (hres : States.from_pb spqrPolyApi (spqrAuthApi F) pb =
      .ok (.headerSent { uc := { epoch := u.epoch, auth := Authenticator.fromPb a, dk := u.dk },
                         sending_ek := enc, receiving_ct1 := dec }))
    (hcore : core388.length = 388) (hpad4 : pad4.length = 4)
    (hmid : mid376.length = 376) (hpad7 : decPad7.length = 7)
    (hb94 : b94.length = 4) (hb94_0 : [b94.getD 0 0#8] = readSlice mid376 40 1)
    (hs100 : s100.length = 0x148)
    (hs100_eq : s100 = mid376.drop 64 ++ leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++
      [if dec.isComplete then 1#8 else 0#8] ++ decPad7)
    (hu250 : u250.length = 0x20) (hu250_t23 : u250.take 23 = readSlice mid376 41 23)
    (hs770 : s770.length = 0x28)
    (hwd8 : leBytes64 wd8 = readSlice mid376 0 8)
    (hwa8 : leBytes64 wa8 = readSlice mid376 32 8)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = BitVec.zeroExtend 64 ((readSlice core388 0 1).getD 0 0#8))
    (hx21 : rb.x21 = (rb0.sp - 0x980#64) + 0x580#64)
    (hx23 : rb.x23 = (rb0.sp - 0x980#64) + 0x360#64)
    (hx24 : rb.x24 = BitVec.ofNat 64 cap0)
    (hx25 : rb.x25 = (rb0.sp - 0x980#64) + 0x250#64)
    (hx26 : rb.x26 = BitVec.ofNat 64 capDk)
    (hx27 : rb.x27 = u.epoch)
    (hx28_bytes : leBytes64 rb.x28 = readSlice mid376 8 8)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x23c8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x10 ∗ ptsTo (sp0 + 0x10#64) .full (readSlice mid376 16 16) ∗
        ptsToUninit (sp0 + 0x20#64) 0x48 ∗ ptsToU64 (sp0 + 0x68#64) .full (polyEncTag64 enc) ∗
        ptsToUninit (sp0 + 0x70#64) 0x24 ∗ ptsTo (sp0 + 0x94#64) .full b94 ∗
        ptsToUninit (sp0 + 0x98#64) 8 ∗
        ptsToU64 (sp0 + 0xa0#64) .full (BitVec.ofNat 64 u.dk.length) ∗
        ptsToU64 (sp0 + 0xa8#64) .full wa8 ∗ ptsToUninit (sp0 + 0xb0#64) 0x18 ∗
        ptsToU64 (sp0 + 0xc8#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
        ptsToU64 (sp0 + 0xd0#64) .full dstMk ∗ ptsToU64 (sp0 + 0xd8#64) .full wd8 ∗
        ptsToU64 (sp0 + 0xe0#64) .full ptrDk ∗ ptsToUninit (sp0 + 0xe8#64) 0x18 ∗
        ptsTo (sp0 + 0x100#64) .full s100 ∗ ptsToUninit (sp0 + 0x248#64) 8 ∗
        ptsTo (sp0 + 0x250#64) .full u250 ∗ ptsToUninit (sp0 + 0x270#64) 0x290 ∗
        EkSentSlots sp0 dstRk dstMk ptrDk a u capDk ∗ ptsToUninit (sp0 + 0x550#64) 0x30 ∗
        ptsToU64 (sp0 + 0x580#64) .full (polyEncTag64 enc) ∗
        ptsTo (sp0 + 0x588#64) .full (core388 ++ pad4) ∗
        ptsToUninit (sp0 + 0x710#64) 0x60 ∗ ptsTo (sp0 + 0x770#64) .full s770 ∗
        ptsToUninit (sp0 + 0x798#64) 0x178 ∗
        ptsToU64 (sp0 + 0x918#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        PolyEncCoreHeap m.Block enc core388 ∗ ClonedVecBuf m dstRk a.rootKey ∗
        ClonedVecBuf m dstMk a.macKey ∗ IteBuf m ptrDk u.dk capDk ∗
        PolyDecCoreHeap m.Block dec cap0 mid376 ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (Arm2Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [EkSentSlots]
  let sp0 := rb0.sp - 0x980#64
  have hsp0_16 := ae.env.hb.sp0_align16; have hsp0_bnd := ae.env.hb.sp0_bound
  set src392 := core388 ++ pad4
  have h392 : src392.length = 392 := by simp [src392, hcore, hpad4]
  have hven27e8 := ae.env.hpl.ven_states_from_pb 0x27e8 (by decide)
  refine reaches_rw_in (Entails.of_eq (split_stack_23c8 sp0)) (by sep_frame; exact Entails.rfl) ?_
  refine materialize_bytes_in (sp0 + 0x360#64) 23 (by sep_frame; exact Entails.rfl) fun u360 hu360 => ?_
  set u360a := u360.take 16; set u360b := u360.drop 16
  have hu360a : u360a.length = 16 := by simp [u360a, List.length_take, hu360]
  have hu360b : u360b.length = 7 := by simp [u360b, List.length_drop, hu360]
  have hu360_eq : u360 = u360a ++ u360b := (List.take_append_drop 16 u360).symm
  conv in ptsTo (sp0 + 0x360#64) _ _ => rw [hu360_eq]
  refine materialize_bytes_in (sp0 + 0x377#64) 9 (by sep_frame; exact Entails.rfl) fun u377 hu377 => ?_
  refine materialize_bytes_in (sp0 + 0x380#64) 15 (by sep_frame; exact Entails.rfl) fun u380 hu380 => ?_
  set u380a := u380.take 7; set u380b := u380.drop 7
  have hu380a : u380a.length = 7 := by simp [u380a, List.length_take, hu380]
  have hu380b : u380b.length = 8 := by simp [u380b, List.length_drop, hu380]
  have hu380_eq : u380 = u380a ++ u380b := (List.take_append_drop 7 u380).symm
  conv in ptsTo (sp0 + 0x380#64) _ _ => rw [hu380_eq]
  refine materialize_bytes_in (sp0 + 0x38f#64) 1 (by sep_frame; exact Entails.rfl) fun u38f hu38f => ?_
  have hrb : rb =
      { rb with
        sp := sp0, x19 := sretPtr,
        x20 := BitVec.zeroExtend 64 ((readSlice core388 0 1).getD 0 0#8),
        x21 := sp0 + 0x580#64, x23 := sp0 + 0x360#64, x24 := BitVec.ofNat 64 cap0,
        x25 := sp0 + 0x250#64, x26 := BitVec.ofNat 64 capDk, x27 := u.epoch,
        x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx19 hx20 hx21 hx23 hx24 hx25 hx26 hx27 hx29 ⊢
    rw [hsp, hx19, hx20, hx21, hx23, hx24, hx25, hx26, hx27, hx29]
  conv in regsOwn _ => rw [hrb]
  have hsub : ctx ⊢ CodeAtomLoaded ok23c8Atom (shiftStatesAt pl 0x23c8#64) :=
    ae.env.hcode.trans codeAtomLoaded_ok23c8
  have hok_cont := fun (rb2 : MachineRegs) (b94 : List (BitVec 8)) (wa8 : BitVec 64)
      (bbc : List (BitVec 8)) (wc0 wd8 wf0 : BitVec 64) (s100 s250 s360 s770 : List (BitVec 8))
      (w918 : BitVec 64) =>
    exec_ok_26d0 deps rb0 rb2 pbPtr sretPtr pb b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918
      (PolyEncCoreHeap m.Block enc core388 ∗ ClonedVecBuf m dstRk a.rootKey ∗
        ClonedVecBuf m dstMk a.macKey ∗ IteBuf m ptrDk u.dk capDk ∗
        PolyDecCoreHeap m.Block dec cap0 mid376)
      pa0 sa0 (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb)
      (statesSubStackNeed deps) pa sa ae.env.hcode hven27e8
      ae.env.hb.hsp0 ae.env.hb.hsp980 ae.env.hb.hsret_al ae.env.hb.hsret_bnd
  rw [← shiftStatesAt_addr pl (id := ok23c8Atom.id) 0x23c8#64 0x0000#64 0x23c8#64]
  have _hmid16 : (readSlice mid376 16 16).length = 16 := readSlice_length (by omega)
  dsimp only [sp0] at *
  sym_steps to 0x0130; sym_step
  rw [shiftStatesAt_addr pl (id := ok23c8Atom.id) 0x23c8#64 0x0308#64 0x26d0#64]; clear hsub
  refine reaches_bupd_in
    (reclaim_ok_lo_23c8 (rb0.sp - 0x980#64) (polyEncTag64 enc) (readSlice mid376 16 16)
      (readSlice_length (by omega)))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in
    (reclaim_ok_mid_23c8 (rb0.sp - 0x980#64) (BitVec.ofNat 64 u.dk.length)
      (BitVec.ofNat 64 a.rootKey.length) dstMk ptrDk)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in
    (reclaim_ok_hi_23c8 (rb0.sp - 0x980#64) dstRk dstMk ptrDk (polyEncTag64 enc) a u capDk src392 h392)
    (by dsimp only [EkSentSlots]; sep_frame; exact Entails.rfl) ?_
  have hs250_merge :
      (ptsTo ((rb0.sp - 0x980#64) + 0x250#64) .full u250 ∗
        ptsTo ((rb0.sp - 0x980#64) + 0x270#64) .full
          (leBytes128 (word128OfBytesLE (readSlice src392 0x98 16) 0) ++
            leBytes128 (word128OfBytesLE (readSlice src392 0xa8 16) 0)) ∗
        ptsTo ((rb0.sp - 0x980#64) + 0x290#64) .full
          (leBytes128 (word128OfBytesLE (readSlice src392 0xb8 16) 0)) ∗
        ptsTo ((rb0.sp - 0x980#64) + 0x2a0#64) .full
          (leBytes128 (word128OfBytesLE (readSlice src392 0xc8 16) 0) ++
            leBytes128 (word128OfBytesLE (readSlice src392 0xd8 16) 0)) ∗
        ptsTo ((rb0.sp - 0x980#64) + 0x2c0#64) .full
          (leBytes128 (word128OfBytesLE (readSlice src392 0xe8 16) 0) ++
            leBytes128 (word128OfBytesLE (readSlice src392 0xf8 16) 0)) ∗
        ptsTo ((rb0.sp - 0x980#64) + 0x2e0#64) .full
          (leBytes128 (word128OfBytesLE (readSlice src392 0x108 16) 0)) ∗
        ptsTo ((rb0.sp - 0x980#64) + 0x2f0#64) .full
          (leBytes128 (word128OfBytesLE (readSlice src392 0x118 16) 0) ++
            leBytes128 (word128OfBytesLE (readSlice src392 0x128 16) 0)) ∗
        ptsTo ((rb0.sp - 0x980#64) + 0x310#64) .full
          (leBytes128 (word128OfBytesLE (readSlice src392 0x138 16) 0)) ∗
        ptsTo ((rb0.sp - 0x980#64) + 0x320#64) .full
          (leBytes128 (word128OfBytesLE (readSlice src392 0x148 16) 0) ++
            leBytes128 (word128OfBytesLE (readSlice src392 0x158 16) 0)) ∗
        ptsTo ((rb0.sp - 0x980#64) + 0x340#64) .full
          (leBytes128 (word128OfBytesLE (readSlice src392 0x168 16) 0)) ∗
        ptsToU64 ((rb0.sp - 0x980#64) + 0x350#64) .full
          (word64OfBytesLE (readSlice src392 0x178 8) 0)) =
      ptsTo ((rb0.sp - 0x980#64) + 0x250#64) .full (u250 ++ readSlice src392 0x98 0xe8) := by
    have h98 : (readSlice src392 0x98 32).length = 32 := readSlice_length (by omega)
    have hb8 : (readSlice src392 0xb8 16).length = 16 := readSlice_length (by omega)
    have hc8 : (readSlice src392 0xc8 32).length = 32 := readSlice_length (by omega)
    have he8 : (readSlice src392 0xe8 32).length = 32 := readSlice_length (by omega)
    have h108 : (readSlice src392 0x108 16).length = 16 := readSlice_length (by omega)
    have h118 : (readSlice src392 0x118 32).length = 32 := readSlice_length (by omega)
    have h138 : (readSlice src392 0x138 16).length = 16 := readSlice_length (by omega)
    have h148 : (readSlice src392 0x148 32).length = 32 := readSlice_length (by omega)
    have h168 : (readSlice src392 0x168 16).length = 16 := readSlice_length (by omega)
    have h178 : (readSlice src392 0x178 8).length = 8 := readSlice_length (by omega)
    change (ptsTo ((rb0.sp - 0x980#64) + BitVec.ofNat 64 0x250) .full u250 ∗
      ptsTo ((rb0.sp - 0x980#64) + BitVec.ofNat 64 0x270) .full _ ∗
      ptsTo ((rb0.sp - 0x980#64) + BitVec.ofNat 64 0x290) .full _ ∗
      ptsTo ((rb0.sp - 0x980#64) + BitVec.ofNat 64 0x2a0) .full _ ∗
      ptsTo ((rb0.sp - 0x980#64) + BitVec.ofNat 64 0x2c0) .full _ ∗
      ptsTo ((rb0.sp - 0x980#64) + BitVec.ofNat 64 0x2e0) .full _ ∗
      ptsTo ((rb0.sp - 0x980#64) + BitVec.ofNat 64 0x2f0) .full _ ∗
      ptsTo ((rb0.sp - 0x980#64) + BitVec.ofNat 64 0x310) .full _ ∗
      ptsTo ((rb0.sp - 0x980#64) + BitVec.ofNat 64 0x320) .full _ ∗
      ptsTo ((rb0.sp - 0x980#64) + BitVec.ofNat 64 0x340) .full _ ∗
      ptsTo ((rb0.sp - 0x980#64) + BitVec.ofNat 64 0x350) .full
        (leBytes64 (word64OfBytesLE (readSlice src392 0x178 8) 0))) = _
    rw [leBytes128_word128_readSlice16 src392 0x98 (by omega),
      leBytes128_word128_readSlice16 src392 0xa8 (by omega),
      leBytes128_word128_readSlice16 src392 0xb8 (by omega),
      leBytes128_word128_readSlice16 src392 0xc8 (by omega),
      leBytes128_word128_readSlice16 src392 0xd8 (by omega),
      leBytes128_word128_readSlice16 src392 0xe8 (by omega),
      leBytes128_word128_readSlice16 src392 0xf8 (by omega),
      leBytes128_word128_readSlice16 src392 0x108 (by omega),
      leBytes128_word128_readSlice16 src392 0x118 (by omega),
      leBytes128_word128_readSlice16 src392 0x128 (by omega),
      leBytes128_word128_readSlice16 src392 0x138 (by omega),
      leBytes128_word128_readSlice16 src392 0x148 (by omega),
      leBytes128_word128_readSlice16 src392 0x158 (by omega),
      leBytes128_word128_readSlice16 src392 0x168 (by omega),
      leBytes64_word64_readSlice8 src392 0x178 (by omega),
      readSlice_adj_append src392 0x98 16 16 (by omega),
      readSlice_adj_append src392 0xc8 16 16 (by omega),
      readSlice_adj_append src392 0xe8 16 16 (by omega),
      readSlice_adj_append src392 0x118 16 16 (by omega),
      readSlice_adj_append src392 0x148 16 16 (by omega)]
    simp only [← sepConj_assoc]
    rw [merge_pts_off (o1 := 0x250) (o2 := 0x270) (n1 := 0x20) (n2 := 32) u250 _ hu250 h98,
      merge_pts_off (o1 := 0x250) (o2 := 0x290) (n1 := 0x40) (n2 := 16) _ _ (by simp [hu250, h98]) hb8,
      merge_pts_off (o1 := 0x250) (o2 := 0x2a0) (n1 := 0x50) (n2 := 32) _ _ (by simp [hu250, h98, hb8]) hc8,
      merge_pts_off (o1 := 0x250) (o2 := 0x2c0) (n1 := 0x70) (n2 := 32) _ _ (by simp [hu250, h98, hb8, hc8]) he8,
      merge_pts_off (o1 := 0x250) (o2 := 0x2e0) (n1 := 0x90) (n2 := 16) _ _ (by simp [hu250, h98, hb8, hc8, he8]) h108,
      merge_pts_off (o1 := 0x250) (o2 := 0x2f0) (n1 := 0xa0) (n2 := 32) _ _ (by simp [hu250, h98, hb8, hc8, he8, h108]) h118,
      merge_pts_off (o1 := 0x250) (o2 := 0x310) (n1 := 0xc0) (n2 := 16) _ _ (by simp [hu250, h98, hb8, hc8, he8, h108, h118]) h138,
      merge_pts_off (o1 := 0x250) (o2 := 0x320) (n1 := 0xd0) (n2 := 32) _ _ (by simp [hu250, h98, hb8, hc8, he8, h108, h118, h138]) h148,
      merge_pts_off (o1 := 0x250) (o2 := 0x340) (n1 := 0xf0) (n2 := 16) _ _ (by simp [hu250, h98, hb8, hc8, he8, h108, h118, h138, h148]) h168,
      merge_pts_off (o1 := 0x250) (o2 := 0x350) (n1 := 0x100) (n2 := 8) _ _ (by simp [hu250, h98, hb8, hc8, he8, h108, h118, h138, h148, h168]) h178]
    simp only [List.append_assoc]
    rw [readSlice_adj_append src392 0x168 16 8 (by omega), readSlice_adj_append src392 0x148 32 24 (by omega),
      readSlice_adj_append src392 0x138 16 56 (by omega), readSlice_adj_append src392 0x118 32 72 (by omega),
      readSlice_adj_append src392 0x108 16 104 (by omega), readSlice_adj_append src392 0xe8 32 120 (by omega),
      readSlice_adj_append src392 0xc8 32 152 (by omega), readSlice_adj_append src392 0xb8 16 184 (by omega),
      readSlice_adj_append src392 0x98 32 200 (by omega)]
  refine reaches_rw_in (Entails.of_eq hs250_merge) (by sep_frame; exact Entails.rfl) ?_
  have hs360_merge :
      (ptsTo ((rb0.sp - 0x980#64) + 0x360#64) .full
          (writeSlice (leBytes128 (word128OfBytesLE (readSlice src392 0x81 16) 0)) 15
            (readSlice (leBytes64 (word64OfBytesLE (readSlice src392 0x90 8) 0)) 0 1) ++
            writeSlice u360b 0
              (readSlice (leBytes64 (word64OfBytesLE (readSlice src392 0x90 8) 0)) 1 7)) ∗
        ptsTo ((rb0.sp - 0x980#64) + 0x377#64) .full u377 ∗
        ptsTo ((rb0.sp - 0x980#64) + 0x380#64) .full
          (writeSlice u380a 0
            (readSlice (leBytes64 (word64OfBytesLE (readSlice src392 0x69 8) 0)) 0 7) ++
            writeSlice (leBytes64 (word64OfBytesLE (readSlice src392 0x70 8) 0)) 0
              (readSlice (leBytes64 (word64OfBytesLE (readSlice src392 0x69 8) 0)) 7 1)) ∗
        ptsTo ((rb0.sp - 0x980#64) + 0x38f#64) .full u38f) =
      ptsTo ((rb0.sp - 0x980#64) + 0x360#64) .full
        (((readSlice src392 0x81 16).take 15 ++ readSlice src392 0x90 8) ++
          u377 ++ (readSlice src392 0x69 8 ++ (readSlice src392 0x70 8).drop 1) ++ u38f) := by
    have h81 : (readSlice src392 0x81 16).length = 16 := readSlice_length (by omega)
    have h90 : (readSlice src392 0x90 8).length = 8 := readSlice_length (by omega)
    have h69 : (readSlice src392 0x69 8).length = 8 := readSlice_length (by omega)
    have h70 : (readSlice src392 0x70 8).length = 8 := readSlice_length (by omega)
    rw [leBytes128_word128_readSlice16 src392 0x81 (by omega),
      leBytes64_word64_readSlice8 src392 0x90 (by omega),
      leBytes64_word64_readSlice8 src392 0x69 (by omega),
      leBytes64_word64_readSlice8 src392 0x70 (by omega),
      ws_split_at15 _ u360b _ h81 hu360b h90,
      ws_split_at0 7 u380a _ _ hu380a h69]
    change (ptsTo ((rb0.sp - 0x980#64) + BitVec.ofNat 64 0x360) .full _ ∗
      ptsTo ((rb0.sp - 0x980#64) + BitVec.ofNat 64 0x377) .full u377 ∗
      ptsTo ((rb0.sp - 0x980#64) + BitVec.ofNat 64 0x380) .full _ ∗
      ptsTo ((rb0.sp - 0x980#64) + BitVec.ofNat 64 0x38f) .full u38f) = _
    simp only [← sepConj_assoc]
    rw [merge_pts_off (o1 := 0x360) (o2 := 0x377) (n1 := 23) (n2 := 9) _ u377
          (by simp [List.length_take, h81, h90]) hu377,
        merge_pts_off (o1 := 0x360) (o2 := 0x380) (n1 := 32) (n2 := 15) _ _
          (by simp [List.length_take, hu377, h81, h90]) (by simp [h69, h70]),
        merge_pts_off (o1 := 0x360) (o2 := 0x38f) (n1 := 47) (n2 := 1) _ u38f
          (by simp [List.length_take, hu377, h81, h90, h69, h70]) hu38f]
  refine reaches_rw_in (Entails.of_eq hs360_merge) (by sep_frame; exact Entails.rfl) ?_
  set s250 := u250 ++ readSlice src392 0x98 0xe8
  set s360 := ((readSlice src392 0x81 16).take 15 ++ readSlice src392 0x90 8) ++ u377 ++
    (readSlice src392 0x69 8 ++ (readSlice src392 0x70 8).drop 1) ++ u38f
  set bbc := leBytes32 (((readSlice src392 0x80 1).getD 0 0#8).zeroExtend 32)
  have hs250_len : s250.length = 0x108 := by
    simp [s250, hu250, readSlice_length (bs := src392) (off := 0x98) (len := 0xe8) (by omega)]
  have hs250_t23 : s250.take 23 = readSlice mid376 41 23 := by
    rw [show s250.take 23 = u250.take 23 by
      dsimp only [s250]; rw [List.take_append_of_le_length (by omega)], hu250_t23]
  have ⟨hs360_len, hs360_t23, hs360_r15⟩ := s360_arm2_eq src392 u377 u38f h392 hu377 hu38f
  have hbbc_len : bbc.length = 4 := by simp [bbc, leBytes32]
  have hs250_drop : s250.drop 0x20 = readSlice src392 0x98 0xe8 := by
    simp [s250, List.drop_append_of_le_length (Nat.le_of_eq hu250.symm), hu250]
  have hbbc_0 : [bbc.getD 0 0#8] = readSlice src392 0x80 1 := by
    rw [leBytes32_zext32_getD0]; exact byte_getD_readSlice1 src392 0x80 (by omega)
  have hc0_eq : readSlice core388 0 1 = readSlice src392 0 1 := by
    dsimp only [src392, readSlice]; rw [List.drop_zero, List.drop_zero,
      List.take_append_of_le_length (by omega)]
  refine with_cur_rb fun rbCur hrbCur => ?_
  have hx9_bytes : leBytes64 rbCur.x9 = readSlice src392 0 8 := by
    subst hrbCur
    set w0 := word64OfBytesLE (readSlice src392 0 8) 0
    have hw0_le : leBytes64 w0 = readSlice src392 0 8 :=
      leBytes64_word64_readSlice8 src392 0 (by omega)
    have hsub1 : readSlice src392 1 4 = readSlice (leBytes64 w0) 1 4 := by
      rw [hw0_le]; unfold readSlice; simp [List.drop_take, List.take_take]
    have hsub5 : readSlice src392 5 2 = readSlice (leBytes64 w0) 5 2 := by
      rw [hw0_le]; unfold readSlice; simp [List.drop_take, List.take_take]
    have hsub7 : readSlice src392 7 1 = readSlice (leBytes64 w0) 7 1 := by
      rw [hw0_le]; unfold readSlice; simp [List.drop_take, List.take_take]
    have hsub0 : readSlice src392 0 1 = readSlice (leBytes64 w0) 0 1 := by
      rw [hw0_le]; unfold readSlice; simp [List.take_take]
    dsimp only
    rw [hc0_eq, hsub1, hsub5, hsub7, hsub0, u64_reassemble_2450 w0, hw0_le]
  have hbytes : sretBytes010_190 rbCur bbc s250 s360 ++ leBytes64 rbCur.x5 = core388 ++ pad4 := by
    dsimp only [sretBytes010_190, sretBytes040_190, sretBytes048_190, sretBytes060_190, sretBytes090_190]
    rw [hx9_bytes]
    subst hrbCur
    have hx6 : [(BitVec.zeroExtend 64 ((readSlice src392 0x50 1).getD 0 0#8)).truncate 8] = readSlice src392 0x50 1 := by
      have ht : ∀ b : BitVec 8, (BitVec.zeroExtend 64 b).truncate 8 = b := fun b => by bv_omega
      rw [ht]; exact byte_getD_readSlice1 src392 0x50 (by omega)
    have hx21_b : [(BitVec.zeroExtend 64 ((readSlice src392 0x68 1).getD 0 0#8)).truncate 8] = readSlice src392 0x68 1 := by
      have ht : ∀ b : BitVec 8, (BitVec.zeroExtend 64 b).truncate 8 = b := fun b => by bv_omega
      rw [ht]; exact byte_getD_readSlice1 src392 0x68 (by omega)
    rw [leBytes64_word64_readSlice8 src392 0x08 (by omega),
      leBytes64_word64_readSlice8 src392 0x10 (by omega), leBytes64_word64_readSlice8 src392 0x18 (by omega),
      leBytes64_word64_readSlice8 src392 0x20 (by omega), leBytes64_word64_readSlice8 src392 0x28 (by omega),
      leBytes64_word64_readSlice8 src392 0x30 (by omega), leBytes64_word64_readSlice8 src392 0x38 (by omega),
      leBytes64_word64_readSlice8 src392 0x40 (by omega), leBytes64_word64_readSlice8 src392 0x48 (by omega),
      hx6, x28_word_eq, pack_x28_bytes7 src392 0x51 (by omega), leBytes128_word128_readSlice16 src392 0x58 (by omega),
      hx21_b, hs360_r15, leBytes64_word64_readSlice8 src392 0x78 (by omega),
      hbbc_0, hs360_t23, hs250_drop, leBytes64_word64_readSlice8 src392 0x180 (by omega)]
    simp only [← List.append_assoc]
    rw [readSlice_adj_append src392 0x00 8 8 (by omega), readSlice_adj_append src392 0x00 16 8 (by omega),
      readSlice_adj_append src392 0x00 24 8 (by omega), readSlice_adj_append src392 0x00 32 8 (by omega),
      readSlice_adj_append src392 0x00 40 8 (by omega), readSlice_adj_append src392 0x00 48 8 (by omega),
      readSlice_adj_append src392 0x00 56 8 (by omega), readSlice_adj_append src392 0x00 64 8 (by omega),
      readSlice_adj_append src392 0x00 72 8 (by omega), readSlice_adj_append src392 0x00 80 1 (by omega),
      readSlice_adj_append src392 0x00 81 7 (by omega), readSlice_adj_append src392 0x00 88 16 (by omega),
      readSlice_adj_append src392 0x00 104 1 (by omega), readSlice_adj_append src392 0x00 105 15 (by omega),
      readSlice_adj_append src392 0x00 120 8 (by omega), readSlice_adj_append src392 0x00 128 1 (by omega),
      readSlice_adj_append src392 0x00 129 23 (by omega), readSlice_adj_append src392 0x00 152 232 (by omega),
      readSlice_adj_append src392 0x00 384 8 (by omega)]
    unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq h392), src392]
  exact jump_join (hok_cont rbCur b94 wa8 bbc (BitVec.ofNat 64 a.macKey.length) wd8 dstRk
      s100 s250 s360 s770 (BitVec.ofNat 64 a.macKey.length)
      hb94 hbbc_len hs100 hs250_len hs360_len hs770
      (by subst hrbCur; exact csStatesFrame_step hcsF _)
      (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl)
      (by subst hrbCur; rfl) (by subst hrbCur; rfl) hpa hsa
      (arm2_pack_ok m sretPtr dstRk dstMk ptrDk capDk cap0 a u enc core388 pad4 dec mid376 decPad7
        rbCur b94 wa8 bbc (BitVec.ofNat 64 a.macKey.length) wd8 dstRk
        s100 s250 s360 s770 (BitVec.ofNat 64 a.macKey.length) pb
        vdk ae.env.hb.hsret_bnd hs100_eq hs250_len hs250_t23 hs360_len hs770 hcore hpad4 hmid hpad7 hres
        (by subst hrbCur; rfl) (by subst hrbCur; exact polyEncTag64_trunc32 enc) hbytes
        (by subst hrbCur; rfl) rfl (by subst hrbCur; rfl) rfl (by subst hrbCur; rfl) rfl
        (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl) (by subst hrbCur; rfl)
        (by subst hrbCur; rfl) hwd8 (by subst hrbCur; exact hx28_bytes)
        (by subst hrbCur; exact leBytes128_word128_readSlice16 mid376 16 (by omega)) hwa8 hb94_0))
    (by dsimp only [OkStageOwn, OkStageGaps, ptsToU32, ptsToU64]; sep_perm)

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm2e
