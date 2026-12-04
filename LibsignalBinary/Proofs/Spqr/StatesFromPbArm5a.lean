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
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbEntry -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbReloc -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import LibsignalBinary.Proofs.Spqr.StatesFromPbOk
import LibsignalBinary.Proofs.Spqr.StatesFromPbPack
import LibsignalBinary.Proofs.Spqr.StatesFromPbSlice
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 5 Tails: Exits & `0x1780` `Ok` Staging (`StatesFromPbArm5a`)

Proves the shared `0x18e0` / `0x1fd4` / `0x28d4` error exits and the `0x1780..0x188c` `Ok` staging
block for Arm `5` (`NoHeaderReceived`) in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm5a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved emp ptsTo ptsToU8
  ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches ptsTo_append ptsTo_uninit_of_full
  emp_sepConj sepConj_assoc sepConj_mono_left sepConj_mono_right sepExists_mono
  sepExists_sepConj_left sepExists_sepConj_right pure_sepConj_elim_left pure_sepConj_intro_left
  ptsToUninit_add)
open Carbon.Pure (readSlice writeSlice readSlice_length)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Error Authenticator ProtoAuthenticator PolyDecoder
  PolynomialDecoder V1State States StatesResult spqrPolyApi spqrAuthApi pbToProtoPolyDecoder
  HEADER_SIZE AUTHENTICATOR_MACSIZE decoderFromPbStateDecode)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn AuthenticatorOwn
  PolyDecoderOwn SpqrErrorOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (UnchunkedNoHeaderReceivedOwn StatesOwn StatesResultOwn)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (statesFromPbAtom SpqrStatesFromPbPlacement
  SpqrStatesFromPbDeps freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_ok ptsTo_leBytes64_pair leBytes64_length add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (reaches_bupd_in reaches_rw_in
  reaches_merge_uninit_in forget_u64 cbz_zero_of_lt cbz_ne_zero cbnz_ne_zero cbnz_zero_of_lt jump_join)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (statesFromPbPhysNeed statesFromPbSlotsNeed
  statesSubStackNeed CsStatesFrame StatesCalleeSavedSlots StatesPostGoal SpqrErrWitness
  csStatesFrame_step csStatesFrame_after_call spqrErrWitness_stateDecode pack_spqrErr_3u64 exec_err_286c)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (SretWritten SretBelow378 SretBelow230 OkStageOwn
  OkStageGaps exec_ok_26d0 leBytes64_word64_readSlice8 leBytes128_word128_readSlice16
  leBytes128_word128_readSlice32_lo leBytes128_word128_readSlice32_hi
  leBytes128_word128_readSlice32_pair readSlice_adj_append x28_bytes7_eq ws_split_at0)
open LibsignalBinary.Proofs.Spqr.StatesFromPbPack (sretBytes048_190
  sretBytes060_190 sretBytes090_190 sretBytes048_190_len merge_sret_048_190 pack_polyDecoder_u64Done
  pack_tail_1d0)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (PolyDecCoreHeap)
open LibsignalBinary.Proofs.Spqr.StatesFromPbSlice (shiftStatesAt shiftStatesAt_addr
  flatMap_leBytes32_len statesCodeAtomLoaded_subslice)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (ArmEntryBounds ClonedVecBuf
  pack_cloned_byteVec reclaim_clonedVecBuf materialize_bytes_in materialize_u64_in)

attribute [local simp] freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30

/-! ## 1. Sub-Atom `0x1780..0x1890` & Pure Byte / Slice Helpers -/

private def arm5Ok1780Words : List (BitVec 32) :=
  [0x911dc3ec#32, 0xf943ebe9#32, 0x9101a28a#32, 0x3cc51180#32, 0x910d83f7#32, 0xf9445fe8#32, 0xf800f2e9#32,
   0x3ccd8182#32, 0x395e5fe9#32, 0x3d80dbe0#32, 0xad460141#32, 0xf901abe8#32, 0xaa1903fe#32, 0x528000f4#32,
   0xf9446be8#32, 0xf843918b#32, 0xaa1903e7#32, 0xad1983e1#32, 0x3cce8180#32, 0x910943f9#32, 0xf9007be8#32,
   0xf94473e8#32, 0x3ccc8181#32, 0xad1703e2#32, 0x3ccf8182#32, 0xf943bfe1#32, 0xf81f83a8#32, 0xf943c3e0#32,
   0xf943c7e3#32, 0xf901c3eb#32, 0xf943dbeb#32, 0x395e43e6#32, 0xf943dfe4#32, 0x395ea3f5#32, 0xf94463e5#32,
   0xf9447be8#32, 0xf80272eb#32, 0xf94467eb#32, 0xf9446ff8#32, 0xf94073ed#32, 0xf9405bf0#32, 0xf90063e8#32,
   0xad450d40#32, 0x7842518a#32, 0x2a094149#32, 0xad1803e2#32, 0x3cc98182#32, 0x3d80cbe3#32, 0x3cca8183#32,
   0xb842118a#32, 0x3cc88180#32, 0xaa09815c#32, 0xad150fe2#32, 0x3ccb8182#32, 0x395f03e9#32, 0x3cc28183#32,
   0xf94477ea#32, 0xad1607e2#32, 0x3cc68182#32, 0x3cc78181#32, 0xf9407fec#32, 0xb900bfe9#32, 0xaa1a03e9#32,
   0xf9447ffa#32, 0xad1387e2#32, 0xaa0c03f2#32, 0x3d80a7e0#32, 0x14000391#32]

private def arm5Ok1780Atom : CodeAtom :=
  { id := { unit := "_spqr_arm5Ok1780", idx := 0 }, align := 4,
    bytes := arm5Ok1780Words.flatMap leBytes32, relocs := [] }

set_option maxRecDepth 65536 in
private theorem codeAtomLoaded_arm5Ok1780 {pl : LinkPlacement} :
    CodeAtomLoaded statesFromPbAtom pl ⊢ CodeAtomLoaded arm5Ok1780Atom (shiftStatesAt pl 0x1780#64) :=
  statesCodeAtomLoaded_subslice (off := 0x1780) (nw := 68) (by omega) rfl rfl
    (flatMap_leBytes32_len arm5Ok1780Words) (by decide) (by omega) (by decide)

theorem u64_pair32_eq (ptr : BitVec 64) (a b : BitVec 32) :
    (ptsToU32 ptr .full a ∗ ptsToU32 (ptr + 4#64) .full b) =
      ptsToU64 ptr .full (word64OfBytesLE (leBytes32 a ++ leBytes32 b) 0) := by
  have hle : leBytes64 (word64OfBytesLE (leBytes32 a ++ leBytes32 b) 0) = leBytes32 a ++ leBytes32 b := by
    rw [Carbon.Pure.leBytes64_word64OfBytesLE (by simp [leBytes32]), List.drop_zero,
      List.take_of_length_le (by simp [leBytes32])]
  change (ptsTo ptr .full (leBytes32 a) ∗ ptsTo (ptr + 4#64) .full (leBytes32 b)) =
    ptsTo ptr .full (leBytes64 (word64OfBytesLE (leBytes32 a ++ leBytes32 b) 0))
  rw [hle, ptsTo_append (by simp [leBytes32]), show (leBytes32 a).length = 4 from rfl]

theorem u64_u8_pad7_eq (ptr : BitVec 64) (b0 : BitVec 8) (pad7 : List (BitVec 8)) (hpad : pad7.length = 7) :
    (ptsToU8 ptr .full b0 ∗ ptsTo (ptr + 1#64) .full pad7) = ptsToU64 ptr .full (word64OfBytesLE (b0 :: pad7) 0) ∧
    (word64OfBytesLE (b0 :: pad7) 0).truncate 8 = b0 := by
  have hle : leBytes64 (word64OfBytesLE (b0 :: pad7) 0) = b0 :: pad7 := by
    rw [Carbon.Pure.leBytes64_word64OfBytesLE (by simp [hpad])]
    simp [List.take_of_length_le (show (b0 :: pad7).length ≤ 8 by simp [hpad])]
  refine ⟨?_, Option.some.inj (rfl.trans (by rw [hle]; rfl : (leBytes64 (word64OfBytesLE (b0 :: pad7) 0))[0]? = some b0))⟩
  change (ptsTo ptr .full [b0] ∗ ptsTo (ptr + 1#64) .full pad7) = ptsTo ptr .full (leBytes64 (word64OfBytesLE (b0 :: pad7) 0))
  rw [hle, show (b0 :: pad7) = [b0] ++ pad7 from rfl, ptsTo_append (by simp [hpad])]; rfl

private theorem merge_off {base : BitVec 64} {o1 o2 n1 n2 : Nat} {b1 b2 : List (BitVec 8)}
    (hb1 : b1.length = n1) (hb2 : b2.length = n2) (ho : o1 + n1 = o2 := by decide) (h64 : n1 + n2 ≤ 2 ^ 64 := by decide) :
    (ptsTo (base + BitVec.ofNat 64 o1) .full b1 ∗ ptsTo (base + BitVec.ofNat 64 o2) .full b2) =
      ptsTo (base + BitVec.ofNat 64 o1) .full (b1 ++ b2) := by
  have ha : (base + BitVec.ofNat 64 o1) + BitVec.ofNat 64 n1 = base + BitVec.ofNat 64 o2 := by
    subst ho; rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [ptsTo_append (by omega), hb1, ha]

private theorem ws_split_at7 (p8 b7 w8 : List (BitVec 8))
    (hp8 : p8.length = 8) (hb7 : b7.length = 7) (hw8 : w8.length = 8) :
    writeSlice p8 7 (readSlice w8 0 1) ++ writeSlice b7 0 (readSlice w8 1 7) = p8.take 7 ++ w8 := by
  have hr1 : (readSlice w8 0 1).length = 1 := readSlice_length (by omega)
  have hr7 : (readSlice w8 1 7).length = 7 := readSlice_length (by omega)
  have hwa : writeSlice p8 7 (readSlice w8 0 1) = p8.take 7 ++ readSlice w8 0 1 := by
    unfold writeSlice; rw [hr1, List.drop_eq_nil_of_le (by omega), List.append_nil]
  have hwb : writeSlice b7 0 (readSlice w8 1 7) = readSlice w8 1 7 := by
    unfold writeSlice; rw [List.take_zero, List.nil_append, Nat.zero_add, hr7, List.drop_eq_nil_of_le (by omega), List.append_nil]
  rw [hwa, hwb, List.append_assoc, readSlice_adj_append w8 0 1 7 (by omega)]
  unfold readSlice; rw [List.drop_zero, List.take_of_length_le (l := w8) (by omega)]

private theorem pack_x28_bytes7 (b4 b2 : List (BitVec 8)) (b1 : BitVec 8) (hb4 : b4.length = 4) (hb2 : b2.length = 2) :
    (leBytes64 (BitVec.zeroExtend 64 (word32OfBytesLE b4 0) |||
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (word16OfBytesLE b2 0) |||
        BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b1 <<< 16))) <<< 32))).take 7 = b4 ++ b2 ++ [b1] := by
  set w32 := word32OfBytesLE b4 0; set w16 := word16OfBytesLE b2 0
  set w : BitVec 64 := BitVec.zeroExtend 64 w32 ||| (BitVec.zeroExtend 64 (BitVec.truncate 32
    (BitVec.zeroExtend 64 w16 ||| BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b1 <<< 16))) <<< 32)
  have ht32 : w.truncate 32 = w32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [w, hi]
  have ht16 : (w >>> 32).truncate 16 = w16 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [w, hi, show ¬(32 + i < 32) by omega, show 32 + i < 64 by omega,
      show i < 32 by omega, show i < 64 by omega]
  have ht8 : (w >>> 48).truncate 8 = b1 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [w, BitVec.getLsbD_ushiftRight, hi, show ¬(48 + i < 32) by omega, show 48 + i < 64 by omega,
      show 48 + i - 32 = 16 + i by omega, show 16 + i < 32 by omega, show ¬(16 + i < 16) by omega]
    intro h; exact absurd (BitVec.lt_of_getLsbD h) (by omega)
  rw [← x28_bytes7_eq w, ht32, ht16, ht8, Carbon.Pure.leBytes32_word32OfBytesLE (by omega),
    Carbon.Pure.leBytes16_word16OfBytesLE (by omega)]
  simp only [List.drop_zero, List.take_of_length_le (Nat.le_of_eq hb4), List.take_of_length_le (Nat.le_of_eq hb2)]

private theorem byte_getD_readSlice1 (bs : List (BitVec 8)) (off : Nat) (h : off + 1 ≤ bs.length) :
    [(readSlice bs off 1).getD 0 0#8] = readSlice bs off 1 := by
  have hl : (readSlice bs off 1).length = 1 := readSlice_length h
  rcases hr : readSlice bs off 1 with _ | ⟨b0, _ | _⟩ <;> simp [hr] at hl ⊢

private theorem zext_trunc8_slice1 (bs : List (BitVec 8)) (off : Nat) (h : off + 1 ≤ bs.length) :
    [BitVec.truncate 8 (BitVec.zeroExtend 64 ((readSlice bs off 1).getD 0 0#8))] = readSlice bs off 1 := by
  have htr : BitVec.truncate 8 (BitVec.zeroExtend 64 ((readSlice bs off 1).getD 0 0#8)) =
      (readSlice bs off 1).getD 0 0#8 := by bv_omega
  rw [htr]; exact byte_getD_readSlice1 bs off h

private theorem leBytes32_zext8_slice1 (bs : List (BitVec 8)) (off : Nat) (h : off + 1 ≤ bs.length) :
    [(leBytes32 (BitVec.zeroExtend 32 ((readSlice bs off 1).getD 0 0#8))).getD 0 0#8] = readSlice bs off 1 := by
  have h0 : (leBytes32 (BitVec.zeroExtend 32 ((readSlice bs off 1).getD 0 0#8))).getD 0 0#8 =
      (readSlice bs off 1).getD 0 0#8 := by
    simp only [leBytes32, List.getD, List.getElem?_cons_zero, Option.getD_some]
    ext i hi; simp [BitVec.getElem_extractLsb', hi]; omega
  rw [h0]; exact byte_getD_readSlice1 bs off h

private theorem s360_slices_eq (mid376 u377 u38f : List (BitVec 8))
    (hmid : mid376.length = 376) (hu377 : u377.length = 9) (hu38f : u38f.length = 1) :
    let s360 := (readSlice mid376 73 16 ++ (readSlice mid376 88 8).drop 1) ++
      (u377 ++ (((readSlice mid376 49 8).take 7 ++ readSlice mid376 56 8) ++ u38f))
    s360.length = 0x30 ∧ s360.take 23 = readSlice mid376 73 23 ∧ readSlice s360 0x20 15 = readSlice mid376 49 15 := by
  intro s360
  have h73 : readSlice mid376 73 16 ++ (readSlice mid376 88 8).drop 1 = readSlice mid376 73 23 := by
    have hd : (readSlice mid376 88 8).drop 1 = readSlice mid376 89 7 := by
      unfold readSlice; rw [List.drop_take, List.drop_drop]
    rw [hd, readSlice_adj_append mid376 73 16 7 (by omega)]
  have h49 : (readSlice mid376 49 8).take 7 ++ readSlice mid376 56 8 = readSlice mid376 49 15 := by
    have ht : (readSlice mid376 49 8).take 7 = readSlice mid376 49 7 := by unfold readSlice; simp [List.take_take]
    rw [ht, readSlice_adj_append mid376 49 7 8 (by omega)]
  have hl23 : (readSlice mid376 73 23).length = 23 := readSlice_length (by omega)
  have hl15 : (readSlice mid376 49 15).length = 15 := readSlice_length (by omega)
  dsimp only [s360]; rw [h73, h49]
  refine ⟨by simp [hl23, hu377, hl15, hu38f],
    by rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)], ?_⟩
  rw [← List.append_assoc (readSlice mid376 73 23) u377]
  change List.take 15 (List.drop 32 ((readSlice mid376 73 23 ++ u377) ++ (readSlice mid376 49 15 ++ u38f))) =
    readSlice mid376 49 15
  rw [List.drop_append]
  simp [List.drop_eq_nil_of_le (show 32 ≥ (readSlice mid376 73 23 ++ u377).length by simp [hl23, hu377]),
    hl23, hu377, List.take_append_of_le_length (Nat.le_of_eq hl15.symm), List.take_of_length_le (Nat.le_of_eq hl15)]

private theorem merge_s250_stack (sp0 : BitVec 64) (u250 mid376 : List (BitVec 8))
    (hu250 : u250.length = 0x20) (hmid : mid376.length = 376) :
    (ptsTo (sp0 + 0x250#64) .full u250 ∗ ptsTo (sp0 + 0x270#64) .full (readSlice mid376 96 16 ++ readSlice mid376 112 16) ∗
      ptsTo (sp0 + 0x290#64) .full (readSlice mid376 128 16) ∗
      ptsTo (sp0 + 0x2a0#64) .full (readSlice mid376 144 16 ++ readSlice mid376 160 16) ∗
      ptsTo (sp0 + 0x2c0#64) .full (readSlice mid376 176 16 ++ readSlice mid376 192 16) ∗
      ptsTo (sp0 + 0x2e0#64) .full (readSlice mid376 208 16 ++ readSlice mid376 224 16) ∗
      ptsTo (sp0 + 0x300#64) .full (readSlice mid376 240 16 ++ readSlice mid376 256 16) ∗
      ptsTo (sp0 + 0x320#64) .full (readSlice mid376 272 16) ∗ ptsTo (sp0 + 0x330#64) .full (readSlice mid376 288 32) ∗
      ptsTo (sp0 + 0x350#64) .full (readSlice mid376 320 8)) = ptsTo (sp0 + 0x250#64) .full (u250 ++ readSlice mid376 96 232) := by
  have step (o1 o2 off n1 n2 : Nat) (ho : o1 + n1 = o2 := by decide) (hb : off + n1 + n2 ≤ 376 := by decide) :
      (ptsTo (sp0 + BitVec.ofNat 64 o1) .full (readSlice mid376 off n1) ∗
        ptsTo (sp0 + BitVec.ofNat 64 o2) .full (readSlice mid376 (off + n1) n2)) =
        ptsTo (sp0 + BitVec.ofNat 64 o1) .full (readSlice mid376 off (n1 + n2)) := by
    rw [merge_off (readSlice_length (by omega)) (readSlice_length (by omega)) ho (by omega),
      readSlice_adj_append mid376 off n1 n2 (by omega)]
  rw [readSlice_adj_append mid376 96 16 16 (by omega), readSlice_adj_append mid376 144 16 16 (by omega),
    readSlice_adj_append mid376 176 16 16 (by omega), readSlice_adj_append mid376 208 16 16 (by omega),
    readSlice_adj_append mid376 240 16 16 (by omega), step 0x330 0x350 288 32 8, step 0x320 0x330 272 16 40,
    step 0x300 0x320 240 32 56, step 0x2e0 0x300 208 32 88, step 0x2c0 0x2e0 176 32 120,
    step 0x2a0 0x2c0 144 32 152, step 0x290 0x2a0 128 16 184, step 0x270 0x290 96 32 200,
    merge_off (base := sp0) (o1 := 0x250) (o2 := 0x270) (n1 := 32) (n2 := 232) hu250 (readSlice_length (by omega))]

/-! ## 2. Shared Error Exits (`0x18e0`, `0x1fe8`, `0x28ec`, `0x1fd4`, `0x28d4`) -/

section Arm5Body
variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}

theorem arm5_err_18e0 {deps : SpqrStatesFromPbDeps F onExit pl ctx m} (rb0 rb : MachineRegs)
    (pbPtr sretPtr : BitVec 64) (pb : V1State) (err : Error) (physAvail slotsAvail pa sa : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl) (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err))
    (hwit : emp ⊢ SpqrErrWitness rb.x26 vecNoneNicheWord rb.x25 err) (hcsF : CsStatesFrame rb0 rb)
    (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa) (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x18e0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  have hsret_al := hb.hsret_al; have hsret_bnd := hb.hsret_bnd
  have hrb : rb = { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr } := by cases rb; subst hsp hx19; rfl
  conv in regsOwn _ => rw [hrb]
  rw [ptsToUninit_add (addr := sretPtr) (m := 8) (n := 0x398) (by decide),
    ptsToUninit_add (addr := sretPtr + 8#64) (m := 0x18) (n := 0x380) (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sym_steps to 0x286c
  have hpack : (ptsToU64 (sretPtr + 8#64) .full rb.x26 ∗
      ptsTo (sretPtr + 0x10#64) .full (leBytes64 vecNoneNicheWord ++ leBytes64 rb.x25)) ⊢
      SpqrErrorOwn (sretPtr + 8#64) .full err := by
    have hp := pack_spqrErr_3u64 (sretPtr + 8#64) rb.x26 vecNoneNicheWord rb.x25 err (add_ofNat_bound hsret_bnd (by decide))
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hp
    rw [ptsTo_leBytes64_pair]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    refine Entails.trans (show _ ⊢ ptsToU64 (sretPtr + 8#64) .full rb.x26 ∗
      ptsToU64 (sretPtr + 16#64) .full vecNoneNicheWord ∗ ptsToU64 (sretPtr + 24#64) .full rb.x25 ∗ emp by sep_perm) ?_
    sep_rw [hwit]; exact Entails.trans (by sep_perm) hp
  refine reaches_rw_in hpack (by sep_frame; exact Entails.rfl) ?_
  exact jump_join (exec_err_286c m rb0 _ pbPtr sretPtr pb err physAvail slotsAvail
    (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps) pa sa
    hcode hb.hsp0 hb.hsp980 hsret_bnd herr (csStatesFrame_step hcsF _) rfl rfl rfl hpa hsa) (by sep_perm)

private theorem arm5_free_mk_1fe8 (deps : SpqrStatesFromPbDeps F onExit pl ctx m) (rb0 rb : MachineRegs)
    (pbPtr sretPtr dstMk : BitVec 64) (mkLen : Nat) (pb : V1State) (physAvail slotsAvail pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hmk_ne : mkLen ≠ 0) (hmk63 : mkLen < 2 ^ 63) (hdst_ne : dstMk ≠ 0#64) (hcsF : CsStatesFrame rb0 rb)
    (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr) (hx25 : rb.x25 = BitVec.ofNat 64 mkLen)
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa) (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1fe8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0xb0 ∗ ptsToU64 ((rb0.sp - 0x980#64) + 0xb0#64) .full dstMk ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0xb8#64) 0x858 ∗ ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        ptsToUninit dstMk mkLen ∗ m.Block dstMk mkLen ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  have hsp0_16 := hb.sp0_align16; have _ := hmk_ne; have _ := hmk63
  have hb0_bnd : ((rb0.sp - 0x980#64) + 0xb0#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hb.sp0_bound (by decide)
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have _hven := hpl.ven_states_from_pb 0x1ff4 (by decide)
  have hrb : rb = { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr, x25 := BitVec.ofNat 64 mkLen } := by
    cases rb; subst hsp hx19 hx25; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x1ff4; sym_call (dealloc_no_refund_ok deps dstMk mkLen pa sa)
  have hcs_d := ‹CalleeSavedPreserved _ _›; sym_steps to 0x18e0
  refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0xb0#64) dstMk) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xb0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xb8 0x858 (by decide) (by sep_frame; exact Entails.rfl) ?_
  exact jump_join (arm5_err_18e0 (deps := deps) rb0 _ pbPtr sretPtr pb .stateDecode physAvail slotsAvail pa sa
    hcode hb herr (spqrErrWitness_stateDecode _ _) (csStatesFrame_after_call hcsF hcs_d) rfl rfl hpa hsa) (by sep_perm)

private theorem arm5_err_28ec {deps : SpqrStatesFromPbDeps F onExit pl ctx m} (rb0 rb : MachineRegs)
    (pbPtr sretPtr dstMk : BitVec 64) (pb : V1State) (physAvail slotsAvail pa sa : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl) (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode)) (hcsF : CsStatesFrame rb0 rb)
    (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa) (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x28ec#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0xb0 ∗ ptsToU64 ((rb0.sp - 0x980#64) + 0xb0#64) .full dstMk ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0xb8#64) 0x858 ∗ ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  have hrb : rb = { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr } := by cases rb; subst hsp hx19; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x18e0
  refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0xb0#64) dstMk) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xb0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xb8 0x858 (by decide) (by sep_frame; exact Entails.rfl) ?_
  exact jump_join (arm5_err_18e0 (deps := deps) rb0 _ pbPtr sretPtr pb .stateDecode physAvail slotsAvail pa sa
    hcode hb herr (spqrErrWitness_stateDecode _ _) (csStatesFrame_step hcsF _) rfl rfl hpa hsa) (by sep_perm)

theorem arm5_err_1fd4 (deps : SpqrStatesFromPbDeps F onExit pl ctx m) (rb0 rb : MachineRegs)
    (pbPtr sretPtr dstRk dstMk : BitVec 64) (a : ProtoAuthenticator) (pb : V1State) (physAvail slotsAvail pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode)) (hcsF : CsStatesFrame rb0 rb)
    (hsp : rb.sp = rb0.sp - 0x980#64) (hx1 : rb.x1 = BitVec.ofNat 64 a.rootKey.length) (hx19 : rb.x19 = sretPtr)
    (hx25 : rb.x25 = BitVec.ofNat 64 a.macKey.length) (hx26 : rb.x26 = dstRk)
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa) (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1fd4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0xb0 ∗ ptsToU64 ((rb0.sp - 0x980#64) + 0xb0#64) .full dstMk ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0xb8#64) 0x858 ∗ ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  have hsp0_16 := hb.sp0_align16
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have _hven := hpl.ven_states_from_pb 0x1fe0 (by decide)
  refine reaches_bupd_in (reclaim_clonedVecBuf m dstRk a.rootKey) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (show _ ⊢ ⌜dstRk ≠ 0#64 ∧ dstRk.toNat + a.rootKey.length ≤ 2 ^ 64 ∧
    a.rootKey.length < 2 ^ 63⌝ ∗ _ by sep_frame; exact Entails.rfl) (Reaches.pure_left fun ⟨hrk_ne, _, hrk63⟩ => ?_)
  refine reaches_bupd_in (reclaim_clonedVecBuf m dstMk a.macKey) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (show _ ⊢ ⌜dstMk ≠ 0#64 ∧ dstMk.toNat + a.macKey.length ≤ 2 ^ 64 ∧
    a.macKey.length < 2 ^ 63⌝ ∗ _ by sep_frame; exact Entails.rfl) (Reaches.pure_left fun ⟨hmk_ne, _, hmk63⟩ => ?_)
  suffices h1fe4 : ∀ rb1 : MachineRegs, CsStatesFrame rb0 rb1 → rb1.sp = rb0.sp - 0x980#64 →
      rb1.x19 = sretPtr → rb1.x25 = BitVec.ofNat 64 a.macKey.length →
      Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1fe4#64)
        (ctx ∗ regsOwn rb1 ∗ StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
          ptsToUninit (rb0.sp - 0x980#64) 0xb0 ∗ ptsToU64 ((rb0.sp - 0x980#64) + 0xb0#64) .full dstMk ∗
          ptsToUninit ((rb0.sp - 0x980#64) + 0xb8#64) 0x858 ∗ ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
          StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
          (if a.macKey.length = 0 then emp else ptsToUninit dstMk a.macKey.length ∗ m.Block dstMk a.macKey.length) ∗
          ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
        (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
          (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) by
    have hrb : rb =
        { rb with
          sp := rb0.sp - 0x980#64, x1 := BitVec.ofNat 64 a.rootKey.length,
          x19 := sretPtr, x25 := BitVec.ofNat 64 a.macKey.length, x26 := dstRk } := by
      cases rb; subst hsp hx1 hx19 hx25 hx26; rfl
    conv in regsOwn _ => rw [hrb]
    sym_steps to 0x1fd4; sym_branch hbr_rk
    · simp only [cbz_zero_of_lt hrk63 hbr_rk, ↓reduceIte, emp_sepConj]
      exact jump_join (h1fe4 _ (csStatesFrame_step hcsF _) rfl rfl rfl) (by sep_perm)
    · have hrk_nz := cbz_ne_zero hbr_rk; simp only [hrk_nz, ↓reduceIte]
      sym_steps to 0x1fe0; sym_call (dealloc_no_refund_ok deps dstRk a.rootKey.length pa sa)
      exact jump_join (h1fe4 _ (csStatesFrame_after_call hcsF ‹_›) rfl rfl rfl) (by sep_perm)
  intro rb1 hcs1 hsp1 hx19_1 hx25_1
  have hrb1 : rb1 = { rb1 with sp := rb0.sp - 0x980#64, x19 := sretPtr, x25 := BitVec.ofNat 64 a.macKey.length } := by
    cases rb1; subst hsp1 hx19_1 hx25_1; rfl
  conv in regsOwn _ => rw [hrb1]
  sym_steps to 0x1fe4; sym_branch hbr_mk
  · simp only [cbz_zero_of_lt hmk63 hbr_mk, ↓reduceIte, emp_sepConj]
    exact jump_join (arm5_err_28ec (deps := deps) rb0 _ pbPtr sretPtr dstMk pb physAvail slotsAvail pa sa
      hcode hb herr (csStatesFrame_step hcs1 _) rfl rfl hpa hsa) (by sep_perm)
  · have hmk_nz := cbz_ne_zero hbr_mk; simp only [hmk_nz, ↓reduceIte]
    exact jump_join (arm5_free_mk_1fe8 deps rb0 _ pbPtr sretPtr dstMk a.macKey.length pb physAvail slotsAvail pa sa
      hpl hcode hb herr hmk_nz hmk63 hmk_ne (csStatesFrame_step hcs1 _) rfl rfl rfl hpa hsa) (by sep_perm)

theorem arm5_err_28d4 (deps : SpqrStatesFromPbDeps F onExit pl ctx m) (rb0 rb : MachineRegs)
    (pbPtr sretPtr dstRk dstMk : BitVec 64) (a : ProtoAuthenticator) (pb : V1State) (physAvail slotsAvail pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode)) (hcsF : CsStatesFrame rb0 rb)
    (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hx25 : rb.x25 = BitVec.ofNat 64 a.macKey.length) (hx26 : rb.x26 = dstRk)
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa) (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x28d4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit (rb0.sp - 0x980#64) 0xb0 ∗
        ptsToU64 ((rb0.sp - 0x980#64) + 0xb0#64) .full dstMk ∗ ptsToUninit ((rb0.sp - 0x980#64) + 0xb8#64) 0x40 ∗
        ptsToU64 ((rb0.sp - 0x980#64) + 0xf8#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x100#64) 0x810 ∗ ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗ ClonedVecBuf m dstRk a.rootKey ∗
        ClonedVecBuf m dstMk a.macKey ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  have hsp0_16 := hb.sp0_align16
  have hf8_bnd : ((rb0.sp - 0x980#64) + 0xf8#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hb.sp0_bound (by decide)
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have _hven := hpl.ven_states_from_pb 0x28e4 (by decide)
  refine reaches_bupd_in (reclaim_clonedVecBuf m dstRk a.rootKey) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (show _ ⊢ ⌜dstRk ≠ 0#64 ∧ dstRk.toNat + a.rootKey.length ≤ 2 ^ 64 ∧
    a.rootKey.length < 2 ^ 63⌝ ∗ _ by sep_frame; exact Entails.rfl) (Reaches.pure_left fun ⟨hrk_ne, _, hrk63⟩ => ?_)
  refine reaches_bupd_in (reclaim_clonedVecBuf m dstMk a.macKey) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (show _ ⊢ ⌜dstMk ≠ 0#64 ∧ dstMk.toNat + a.macKey.length ≤ 2 ^ 64 ∧
    a.macKey.length < 2 ^ 63⌝ ∗ _ by sep_frame; exact Entails.rfl) (Reaches.pure_left fun ⟨hmk_ne, _, hmk63⟩ => ?_)
  suffices h28e8 : ∀ rb1 : MachineRegs, CsStatesFrame rb0 rb1 → rb1.sp = rb0.sp - 0x980#64 →
      rb1.x19 = sretPtr → rb1.x25 = BitVec.ofNat 64 a.macKey.length →
      Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x28e8#64)
        (ctx ∗ regsOwn rb1 ∗ StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
          ptsToUninit (rb0.sp - 0x980#64) 0xb0 ∗ ptsToU64 ((rb0.sp - 0x980#64) + 0xb0#64) .full dstMk ∗
          ptsToUninit ((rb0.sp - 0x980#64) + 0xb8#64) 0x858 ∗ ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
          StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
          (if a.macKey.length = 0 then emp else ptsToUninit dstMk a.macKey.length ∗ m.Block dstMk a.macKey.length) ∗
          ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
        (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
          (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) by
    have hrb : rb =
        { rb with
          sp := rb0.sp - 0x980#64, x19 := sretPtr, x25 := BitVec.ofNat 64 a.macKey.length, x26 := dstRk } := by
      cases rb; subst hsp hx19 hx25 hx26; rfl
    conv in regsOwn _ => rw [hrb]
    sym_steps to 0x28d8
    refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0xf8#64) (BitVec.ofNat 64 a.rootKey.length))
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0xb8#64) 0x40 8 (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0xb8#64) 0x48 0x810 (by decide)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    sym_branch hbr_rk
    · simp only [cbz_zero_of_lt hrk63 hbr_rk, ↓reduceIte, emp_sepConj]; simp only [Nat.reduceAdd]
      exact jump_join (h28e8 _ (csStatesFrame_step hcsF _) rfl rfl rfl) (by sep_perm)
    · have hrk_nz := cbz_ne_zero hbr_rk; simp only [hrk_nz, ↓reduceIte]; simp only [Nat.reduceAdd]
      sym_steps to 0x28e4; sym_call (dealloc_no_refund_ok deps dstRk a.rootKey.length pa sa)
      exact jump_join (h28e8 _ (csStatesFrame_after_call hcsF ‹_›) rfl rfl rfl) (by sep_perm)
  intro rb1 hcs1 hsp1 hx19_1 hx25_1
  have hrb1 : rb1 = { rb1 with sp := rb0.sp - 0x980#64, x19 := sretPtr, x25 := BitVec.ofNat 64 a.macKey.length } := by
    cases rb1; subst hsp1 hx19_1 hx25_1; rfl
  conv in regsOwn _ => rw [hrb1]
  sym_steps to 0x28e8; sym_branch hbr_mk
  · have hmk_nz := cbnz_ne_zero hbr_mk; simp only [hmk_nz, ↓reduceIte]
    exact jump_join (arm5_free_mk_1fe8 deps rb0 _ pbPtr sretPtr dstMk a.macKey.length pb physAvail slotsAvail pa sa
      hpl hcode hb herr hmk_nz hmk63 hmk_ne (csStatesFrame_step hcs1 _) rfl rfl rfl hpa hsa) (by sep_perm)
  · simp only [cbnz_zero_of_lt hmk63 hbr_mk, ↓reduceIte, emp_sepConj]
    exact jump_join (arm5_err_28ec (deps := deps) rb0 _ pbPtr sretPtr dstMk pb physAvail slotsAvail pa sa
      hcode hb herr (csStatesFrame_step hcs1 _) rfl rfl hpa hsa) (by sep_perm)

/-! ## 3. `Ok` Path Packer & `0x1780..0x188c -> 0x26d0` -/

private theorem arm5_pack_ok (m : MallocngIface onExit pl) (sretPtr dstRk dstMk : BitVec 64)
    (a : ProtoAuthenticator) (dec : PolyDecoder) (cap0 : Nat) (mid376 : List (BitVec 8))
    (rb : MachineRegs) (b94 : List (BitVec 8)) (wa8 : BitVec 64) (bbc : List (BitVec 8))
    (wc0 wd8 wf0 : BitVec 64) (s100 s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64)
    (pb : V1State) (v : V1State.Chunked.NoHeaderReceived) (u : V1State.Unchunked.NoHeaderReceived)
    (rhdr : PolynomialDecoder) (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hmid : mid376.length = 376)
    (hs100 : s100.length = 0x148) (hs250 : s250.length = 0x108) (hs360 : s360.length = 0x30) (hs770 : s770.length = 0x28)
    (hpb : pb.innerState = some (.noHeaderReceived v)) (huc : v.uc = some u) (hauth : u.auth = some a)
    (hrhdr : v.receivingHdr = some rhdr) (hptsN : rhdr.ptsNeeded = 0x30#32)
    (hdec : PolyDecoder.fromPb (pbToProtoPolyDecoder rhdr) = .ok (.ok dec))
    (hx20 : rb.x20 = 7#64) (hx18 : rb.x18 = BitVec.ofNat 64 a.rootKey.length) (hx9 : rb.x9 = dstRk)
    (hx12 : rb.x12 = BitVec.ofNat 64 a.rootKey.length) (hx30 : rb.x30 = BitVec.ofNat 64 a.macKey.length)
    (hx16 : rb.x16 = dstMk) (hx7 : rb.x7 = BitVec.ofNat 64 a.macKey.length) (hx13 : rb.x13 = u.epoch)
    (hx15 : rb.x15 = BitVec.ofNat 64 cap0) (hwc0 : wc0 = BitVec.ofNat 64 dec.ptsNeeded)
    (hx26 : rb.x26.truncate 8 = if dec.isComplete then 1#8 else 0#8)
    (hmid_eq : sretBytes048_190 rb bbc s250 s360 ++ (leBytes64 rb.x5 ++ (leBytes64 rb.x11 ++
      (leBytes64 wf0 ++ (leBytes64 rb.x24 ++ (leBytes64 w918 ++ leBytes64 rb.x10))))) = mid376) :
    (SretWritten sretPtr rb b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗
      (ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗ PolyDecCoreHeap m.Block dec cap0 mid376)) ⊢
      StatesResultOwn (F := F) m.Block sretPtr .full (States.from_pb spqrPolyApi (spqrAuthApi F) pb) := by
  have hres : States.from_pb spqrPolyApi (spqrAuthApi F) pb =
      .ok (.noHeaderReceived (CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.mk
        { epoch := u.epoch, auth := Authenticator.fromPb a } dec)) := by
    simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.from_pb,
      hrhdr, hptsN, HEADER_SIZE, AUTHENTICATOR_MACSIZE, huc,
      CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.NoHeaderReceived.from_pb, hauth,
      decoderFromPbStateDecode, spqrPolyApi, spqrAuthApi, hdec,
      StatesResult.ofPanic, Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
  rw [hres]
  have hs8_48 : (sretPtr + 8#64).toNat + 48 ≤ 2 ^ 64 := add_ofNat_bound hsret (by decide)
  have hs20_24 : (sretPtr + 0x20#64).toNat + 24 ≤ 2 ^ 64 := add_ofNat_bound hsret (by decide)
  have hs8_56 : (sretPtr + 8#64).toNat + 0x38 ≤ 2 ^ 64 := add_ofNat_bound hsret (by decide)
  have hs40_400 : (sretPtr + 0x40#64).toNat + 0x190 ≤ 2 ^ 64 := add_ofNat_bound hsret (by decide)
  have hrk := pack_cloned_byteVec m (sretPtr + 8#64) dstRk a.rootKey (by omega)
  have hmk := pack_cloned_byteVec m (sretPtr + 0x20#64) dstMk a.macKey hs20_24
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hrk hmk
  have htail := pack_tail_1d0 sretPtr rb.x22 rb.x2 rb.x27 rb.x14 wd8 rb.x17 rb.simd.v4 wa8
    b94 s100 s250 s770 hs100 (by omega) hs770
  have hm48 := merge_sret_048_190 sretPtr rb bbc s250 s360 hs250 hs360
  have hlen48 := sretBytes048_190_len rb bbc s250 s360 hs250 hs360
  have hm_mid : (ptsTo (sretPtr + 0x48#64) .full (sretBytes048_190 rb bbc s250 s360) ∗
      ptsToU64 (sretPtr + 0x190#64) .full rb.x5 ∗ ptsToU64 (sretPtr + 0x198#64) .full rb.x11 ∗
      ptsToU64 (sretPtr + 0x1a0#64) .full wf0 ∗ ptsToU64 (sretPtr + 0x1a8#64) .full rb.x24 ∗
      ptsToU64 (sretPtr + 0x1b0#64) .full w918 ∗ ptsToU64 (sretPtr + 0x1b8#64) .full rb.x10) =
      ptsTo ((sretPtr + 0x40#64) + 8#64) .full mid376 := by
    change (ptsTo (sretPtr + 0x48#64) .full (sretBytes048_190 rb bbc s250 s360) ∗
      ptsTo (sretPtr + 0x190#64) .full (leBytes64 rb.x5) ∗ ptsTo (sretPtr + 0x198#64) .full (leBytes64 rb.x11) ∗
      ptsTo (sretPtr + 0x1a0#64) .full (leBytes64 wf0) ∗ ptsTo (sretPtr + 0x1a8#64) .full (leBytes64 rb.x24) ∗
      ptsTo (sretPtr + 0x1b0#64) .full (leBytes64 w918) ∗ ptsTo (sretPtr + 0x1b8#64) .full (leBytes64 rb.x10)) =
      ptsTo ((sretPtr + 0x40#64) + 8#64) .full mid376
    rw [merge_off (base := sretPtr) (o1 := 0x1b0) (o2 := 0x1b8) (n1 := 8) (n2 := 8) (leBytes64_length _) (leBytes64_length _),
      merge_off (base := sretPtr) (o1 := 0x1a8) (o2 := 0x1b0) (n1 := 8) (n2 := 16) (leBytes64_length _) (by simp),
      merge_off (base := sretPtr) (o1 := 0x1a0) (o2 := 0x1a8) (n1 := 8) (n2 := 24) (leBytes64_length _) (by simp),
      merge_off (base := sretPtr) (o1 := 0x198) (o2 := 0x1a0) (n1 := 8) (n2 := 32) (leBytes64_length _) (by simp),
      merge_off (base := sretPtr) (o1 := 0x190) (o2 := 0x198) (n1 := 8) (n2 := 40) (leBytes64_length _) (by simp),
      merge_off (base := sretPtr) (o1 := 0x48) (o2 := 0x190) (n1 := 328) (n2 := 48) hlen48 (by simp),
      hmid_eq, BitVec.add_assoc]; rfl
  have hdec_pack := pack_polyDecoder_u64Done m.Block (sretPtr + 0x40#64) dec cap0 mid376
    rb.x15 wc0 rb.x26 hs40_400 hmid hx15 hwc0 hx26
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hm_mid hdec_pack
  dsimp only [SretWritten, SretBelow378, SretBelow230, StatesResultOwn, StatesOwn,
    UnchunkedNoHeaderReceivedOwn, AuthenticatorOwn, Authenticator.fromPb]
  simp only [hx20, hx18, hx9, hx12, hx30, hx16, hx7, hx13, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sep_rw [htail]; sep_rw [hrk]; sep_rw [hmk]; sep_rw [Entails.of_eq hm48]; sep_rw [Entails.of_eq hm_mid]; sep_rw [hdec_pack]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply sepExists_mono; intro tail
  refine Entails.trans (show _ ⊢ ⌜tail.length = 464⌝ ∗ (ptsToU64 sretPtr .full 7#64 ∗
    ((SpqrByteVecOwn m.Block (sretPtr + 8#64) .full a.rootKey ∗
      SpqrByteVecOwn m.Block (sretPtr + 0x20#64) .full a.macKey) ∗ ptsToU64 (sretPtr + 0x38#64) .full u.epoch) ∗
    PolyDecoderOwn m.Block (sretPtr + 0x40#64) .full dec ∗ ptsTo (sretPtr + 0x1d0#64) .full tail) by sep_perm) ?_
  apply pure_sepConj_elim_left; intro htl
  refine pure_sepConj_intro_left ⟨hsret, htl⟩ (sepConj_mono_right _ (sepConj_mono_left _ ?_))
  exact pure_sepConj_intro_left hs8_56 (sepConj_mono_left _ (pure_sepConj_intro_left hs8_48 Entails.rfl))

private theorem split_ok1780_stack (sp0 : BitVec 64) :
    (ptsToUninit sp0 0xb0 ∗ ptsToUninit (sp0 + 0xb8#64) 0x28 ∗
      ptsToUninit (sp0 + 0xe8#64) 0x10 ∗ ptsToUninit (sp0 + 0x100#64) 0x670) =
      (ptsToUninit sp0 0x94 ∗ ptsToUninit (sp0 + 0x94#64) 4 ∗ ptsToUninit (sp0 + 0x98#64) 0x10 ∗
        ptsToUninit (sp0 + 0xa8#64) 8 ∗ ptsToUninit (sp0 + 0xb8#64) 4 ∗ ptsToUninit (sp0 + 0xbc#64) 4 ∗
        ptsToUninit (sp0 + 0xc0#64) 8 ∗ ptsToUninit (sp0 + 0xc8#64) 0x10 ∗ ptsToUninit (sp0 + 0xd8#64) 8 ∗
        ptsToUninit (sp0 + 0xe8#64) 8 ∗ ptsToUninit (sp0 + 0xf0#64) 8 ∗ ptsToUninit (sp0 + 0x100#64) 0x148 ∗
        ptsToUninit (sp0 + 0x248#64) 8 ∗ ptsToUninit (sp0 + 0x250#64) 0x20 ∗ ptsToUninit (sp0 + 0x270#64) 0x20 ∗
        ptsToUninit (sp0 + 0x290#64) 0x10 ∗ ptsToUninit (sp0 + 0x2a0#64) 0x20 ∗ ptsToUninit (sp0 + 0x2c0#64) 0x20 ∗
        ptsToUninit (sp0 + 0x2e0#64) 0x20 ∗ ptsToUninit (sp0 + 0x300#64) 0x20 ∗ ptsToUninit (sp0 + 0x320#64) 0x10 ∗
        ptsToUninit (sp0 + 0x330#64) 0x20 ∗ ptsToUninit (sp0 + 0x350#64) 8 ∗ ptsToUninit (sp0 + 0x358#64) 8 ∗
        ptsToUninit (sp0 + 0x360#64) 23 ∗ ptsToUninit (sp0 + 0x377#64) 9 ∗ ptsToUninit (sp0 + 0x380#64) 8 ∗
        ptsToUninit (sp0 + 0x388#64) 7 ∗ ptsToUninit (sp0 + 0x38f#64) 1 ∗ ptsToUninit (sp0 + 0x390#64) 0x3e0) := by
  have sp_at (o m n : Nat) (h : m + n ≤ 2 ^ 64 := by decide) :
      ptsToUninit (sp0 + BitVec.ofNat 64 o) (m + n) =
        (ptsToUninit (sp0 + BitVec.ofNat 64 o) m ∗ ptsToUninit (sp0 + BitVec.ofNat 64 (o + m)) n) := by
    rw [ptsToUninit_add h, BitVec.add_assoc, BitVec.ofNat_add]
  rw [ptsToUninit_add (addr := sp0) (m := 0x94) (n := 0x1c) (by decide), sp_at 0x94 4 0x18, sp_at 0x98 0x10 8,
    sp_at 0xb8 4 0x24, sp_at 0xbc 4 0x20, sp_at 0xc0 8 0x18, sp_at 0xc8 0x10 8, sp_at 0xe8 8 8,
    sp_at 0x100 0x148 0x528, sp_at 0x248 8 0x520, sp_at 0x250 0x20 0x500, sp_at 0x270 0x20 0x4e0,
    sp_at 0x290 0x10 0x4d0, sp_at 0x2a0 0x20 0x4b0, sp_at 0x2c0 0x20 0x490, sp_at 0x2e0 0x20 0x470,
    sp_at 0x300 0x20 0x450, sp_at 0x320 0x10 0x440, sp_at 0x330 0x20 0x420, sp_at 0x350 8 0x418,
    sp_at 0x358 8 0x410, sp_at 0x360 23 0x3f9, sp_at 0x377 9 0x3f0, sp_at 0x380 8 0x3e8, sp_at 0x388 7 0x3e1,
    sp_at 0x38f 1 0x3e0]; simp only [Nat.reduceAdd, sepConj_assoc]

omit [SepPersistent ctx] in
private theorem with_cur_rb {pc : BitVec 64} {rb : MachineRegs} {P : SepProp} {post : BitVec 64 → SepProp}
    (hk : (rbCur : MachineRegs) → rbCur = rb → Reaches onExit pc (ctx ∗ regsOwn rbCur ∗ P) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post := hk rb rfl

set_option maxRecDepth 16384 in
theorem arm5_ok_1780 (deps : SpqrStatesFromPbDeps F onExit pl ctx m) (rb0 rb : MachineRegs)
    (pbPtr sretPtr dstRk dstMk w28 wDone : BitVec 64) (pb : V1State)
    (v : V1State.Chunked.NoHeaderReceived) (u : V1State.Unchunked.NoHeaderReceived)
    (a : ProtoAuthenticator) (rhdr : PolynomialDecoder) (dec : PolyDecoder)
    (cap0 : Nat) (mid376 : List (BitVec 8)) (physAvail slotsAvail pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hpb : pb.innerState = some (.noHeaderReceived v)) (huc : v.uc = some u) (hauth : u.auth = some a)
    (hrhdr : v.receivingHdr = some rhdr) (hptsN : rhdr.ptsNeeded = 0x30#32)
    (hdec : PolyDecoder.fromPb (pbToProtoPolyDecoder rhdr) = .ok (.ok dec))
    (hmid : mid376.length = 376) (hwDone : wDone.truncate 8 = if dec.isComplete then 1#8 else 0#8)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx15 : rb.x15 = BitVec.ofNat 64 cap0) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = (rb0.sp - 0x980#64) + 0x770#64) (hx25 : rb.x25 = BitVec.ofNat 64 a.macKey.length)
    (hx26 : rb.x26 = dstRk) (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa) (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1780#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0xb0 ∗ ptsToU64 (sp0 + 0xb0#64) .full dstMk ∗ ptsToUninit (sp0 + 0xb8#64) 0x28 ∗
        ptsToU64 (sp0 + 0xe0#64) .full u.epoch ∗ ptsToUninit (sp0 + 0xe8#64) 0x10 ∗
        ptsToU64 (sp0 + 0xf8#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗ ptsToUninit (sp0 + 0x100#64) 0x670 ∗
        ptsToU64 (sp0 + 0x770#64) .full (BitVec.ofNat 64 cap0) ∗ ptsTo (sp0 + 0x778#64) .full mid376 ∗
        ptsToU64 (sp0 + 0x8f0#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗ ptsToU64 (sp0 + 0x8f8#64) .full wDone ∗
        ptsToUninit (sp0 + 0x900#64) 0x10 ∗ ptsToU64 (sp0 + 0x918#64) .full w28 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗ ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
        PolyDecCoreHeap m.Block dec cap0 mid376 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only
  have hsp0_16 := hb.sp0_align16; have hsp0_bnd := hb.sp0_bound
  have hven27e8 := hpl.ven_states_from_pb 0x27e8 (by decide)
  have hok_cont := fun (rb2 : MachineRegs) (b94 : List (BitVec 8)) (wa8 : BitVec 64)
      (bbc : List (BitVec 8)) (wc0 wd8 wf0 : BitVec 64) (s100 s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64) =>
    exec_ok_26d0 deps rb0 rb2 pbPtr sretPtr pb b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918
      (ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗ PolyDecCoreHeap m.Block dec cap0 mid376)
      physAvail slotsAvail (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb)
      (statesSubStackNeed deps) pa sa hcode hven27e8 hb.hsp0 hb.hsp980 hb.hsret_al hb.hsret_bnd
  set sp0 := rb0.sp - 0x980#64
  have h778_bnd : (sp0 + 0x778#64).toNat + 376 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h360_bnd : (sp0 + 0x360#64).toNat + 0x30 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h918_bnd : (sp0 + 0x918#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  refine reaches_rw_in (Entails.of_eq (split_ok1780_stack sp0)) (by sep_frame; exact Entails.rfl) ?_
  refine materialize_bytes_in (sp0 + 0x360#64) 23 (by sep_frame; exact Entails.rfl) fun u360 hu360 => ?_
  set u360a := u360.take 15; set u360b := u360.drop 15
  have hu360a : u360a.length = 15 := by simp [u360a, List.length_take, hu360]
  have hu360b : u360b.length = 8 := by simp [u360b, List.length_drop, hu360]
  have hu360_eq : u360 = u360a ++ u360b := (List.take_append_drop 15 u360).symm
  rw [hu360_eq, ptsTo_append (by omega), hu360a,
    show (sp0 + 0x360#64) + BitVec.ofNat 64 15 = sp0 + 0x36f#64 by rw [BitVec.add_assoc]; rfl]
  refine materialize_bytes_in (sp0 + 0x377#64) 9 (by sep_frame; exact Entails.rfl) fun u377 hu377 => ?_
  refine materialize_bytes_in (sp0 + 0x388#64) 7 (by sep_frame; exact Entails.rfl) fun u388 hu388 => ?_
  refine materialize_bytes_in (sp0 + 0x38f#64) 1 (by sep_frame; exact Entails.rfl) fun u38f hu38f => ?_
  have hrb : rb =
      { rb with
        sp := sp0, x15 := BitVec.ofNat 64 cap0, x19 := sretPtr, x20 := sp0 + 0x770#64,
        x25 := BitVec.ofNat 64 a.macKey.length, x26 := dstRk, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx15 hx19 hx20 hx25 hx26 hx29 ⊢; subst hsp hx15 hx19 hx25 hx26; rw [hx20, hx29]
  conv in regsOwn _ => rw [hrb]
  have hsub : ctx ⊢ CodeAtomLoaded arm5Ok1780Atom (shiftStatesAt pl 0x1780#64) := hcode.trans codeAtomLoaded_arm5Ok1780
  clear hcode
  rw [← shiftStatesAt_addr pl (id := arm5Ok1780Atom.id) 0x1780#64 0x0000#64 0x1780#64]
  sym_steps to 0x0f50
  rw [shiftStatesAt_addr pl (id := arm5Ok1780Atom.id) 0x1780#64 0x0f50#64 0x26d0#64]
  refine with_cur_rb fun rbCur hrbCur => ?_
  refine reaches_bupd_in (forget_u64 (sp0 + 0xb0#64) dstMk) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (sp0 + 0xb0#64) 8 4 (by decide)
    (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_u64 (sp0 + 0xe0#64) u.epoch) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (sp0 + 0xe0#64) 8 8 (by decide)
    (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_u64 (sp0 + 0xf8#64) (BitVec.ofNat 64 a.rootKey.length)) (by sep_frame; exact Entails.rfl) ?_
  have hmid_split : ptsTo (sp0 + 0x778#64) .full mid376 =
      (ptsTo (sp0 + 0x778#64) .full (mid376.take 32) ∗ ptsTo (sp0 + 0x798#64) .full (mid376.drop 32)) := by
    conv_lhs => rw [← List.take_append_drop 32 mid376]
    rw [ptsTo_append (by simp [hmid]), show (mid376.take 32).length = 32 by simp [List.length_take, hmid],
      show (sp0 + 0x778#64) + BitVec.ofNat 64 32 = sp0 + 0x798#64 by rw [BitVec.add_assoc]; rfl]
  rw [hmid_split]
  have hs770_eq : (ptsToU64 (sp0 + 0x770#64) .full (BitVec.ofNat 64 cap0) ∗ ptsTo (sp0 + 0x778#64) .full (mid376.take 32)) =
      ptsTo (sp0 + 0x770#64) .full (leBytes64 (BitVec.ofNat 64 cap0) ++ mid376.take 32) := by
    rw [ptsTo_append (by simp [List.length_take, hmid]), leBytes64_length,
      show (sp0 + 0x770#64) + 8#64 = sp0 + 0x778#64 by rw [BitVec.add_assoc]; rfl]; rfl
  refine reaches_rw_in (Entails.of_eq hs770_eq) (by sep_frame; exact Entails.rfl) ?_
  have hdrop_uninit : ptsTo (sp0 + 0x798#64) .full (mid376.drop 32) ⊢ |==> ptsToUninit (sp0 + 0x798#64) 0x158 := by
    simpa [show (mid376.drop 32).length = 0x158 by simp [List.length_drop, hmid]] using
      ptsTo_uninit_of_full (sp0 + 0x798#64) (mid376.drop 32)
  refine reaches_bupd_in hdrop_uninit (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_u64 (sp0 + 0x8f0#64) (BitVec.ofNat 64 dec.ptsNeeded)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_u64 (sp0 + 0x8f8#64) wDone) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (sp0 + 0x798#64) 0x158 8 (by decide)
    (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (sp0 + 0x798#64) 0x160 8 (by decide)
    (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (sp0 + 0x798#64) 0x168 0x10 (by decide)
    (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  rw [leBytes128_word128_readSlice16 mid376 73 (by omega), leBytes64_word64_readSlice8 mid376 88 (by omega),
    ws_split_at0 15 u360a (readSlice mid376 88 8) (readSlice mid376 73 16) hu360a (readSlice_length (by omega)),
    leBytes64_word64_readSlice8 mid376 49 (by omega), leBytes64_word64_readSlice8 mid376 56 (by omega),
    ws_split_at7 (readSlice mid376 49 8) u388 (readSlice mid376 56 8)
      (readSlice_length (by omega)) hu388 (readSlice_length (by omega)),
    leBytes128_word128_readSlice16 mid376 96 (by omega), leBytes128_word128_readSlice16 mid376 112 (by omega),
    leBytes128_word128_readSlice16 mid376 128 (by omega), leBytes128_word128_readSlice16 mid376 144 (by omega),
    leBytes128_word128_readSlice16 mid376 160 (by omega), leBytes128_word128_readSlice16 mid376 176 (by omega),
    leBytes128_word128_readSlice16 mid376 192 (by omega), leBytes128_word128_readSlice16 mid376 208 (by omega),
    leBytes128_word128_readSlice16 mid376 224 (by omega), leBytes128_word128_readSlice16 mid376 240 (by omega),
    leBytes128_word128_readSlice32_lo mid376 256 (by omega), leBytes128_word128_readSlice32_hi mid376 256 (by omega),
    leBytes128_word128_readSlice32_pair mid376 288 (by omega), leBytes64_word64_readSlice8 mid376 320 (by omega)]
  have hr (o n : Nat) (h : o + n ≤ 376 := by decide) : (readSlice mid376 o n).length = n := readSlice_length (by omega)
  have hm380_1 := merge_off (base := sp0) (o1 := 0x380) (o2 := 0x38f) (n1 := 15) (n2 := 1)
    (b1 := (readSlice mid376 49 8).take 7 ++ readSlice mid376 56 8) (b2 := u38f)
    (by simp [List.length_take, hr 49 8, hr 56 8]) hu38f
  have hm377 := merge_off (base := sp0) (o1 := 0x377) (o2 := 0x380) (n1 := 9) (n2 := 16)
    (b1 := u377) (b2 := ((readSlice mid376 49 8).take 7 ++ readSlice mid376 56 8) ++ u38f)
    hu377 (by simp [List.length_take, hr 49 8, hr 56 8, hu38f])
  have hm360 := merge_off (base := sp0) (o1 := 0x360) (o2 := 0x377) (n1 := 23) (n2 := 25)
    (b1 := readSlice mid376 73 16 ++ (readSlice mid376 88 8).drop 1)
    (b2 := u377 ++ (((readSlice mid376 49 8).take 7 ++ readSlice mid376 56 8) ++ u38f))
    (by simp [hr 73 16, hr 88 8]) (by simp [hu377, List.length_take, hr 49 8, hr 56 8, hu38f])
  refine reaches_rw_in (Entails.of_eq hm380_1) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_rw_in (Entails.of_eq hm377) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_rw_in (Entails.of_eq hm360) (by sep_frame; exact Entails.rfl) ?_
  refine materialize_bytes_in (sp0 + 0x250#64) 0x20 (by sep_frame; exact Entails.rfl) fun u250 hu250 => ?_
  refine Reaches.mono_pre (show _ ⊢ ptsTo (sp0 + 0x250#64) .full (u250 ++ readSlice mid376 96 232) ∗ _ by
    rw [← merge_s250_stack sp0 u250 mid376 hu250 hmid]; sep_frame; exact Entails.rfl) ?_
  refine materialize_bytes_in (sp0 + 0x94#64) 4 (by sep_frame; exact Entails.rfl) fun b94 hb94 => ?_
  refine materialize_u64_in (sp0 + 0xa8#64) (by sep_frame; exact Entails.rfl) fun wa8 => ?_
  refine materialize_u64_in (sp0 + 0xd8#64) (by sep_frame; exact Entails.rfl) fun wd8 => ?_
  refine materialize_bytes_in (sp0 + 0x100#64) 0x148 (by sep_frame; exact Entails.rfl) fun s100 hs100 => ?_
  obtain ⟨hs360_len, hs360_t23, hs360_r15⟩ := s360_slices_eq mid376 u377 u38f hmid hu377 hu38f
  set bbc := leBytes32 (BitVec.zeroExtend 32 ((readSlice mid376 72 1).getD 0 0#8))
  set wc0 := BitVec.ofNat 64 dec.ptsNeeded; set wf0 := word64OfBytesLE (readSlice mid376 344 8) 0
  set w918 := word64OfBytesLE (readSlice mid376 360 8) 0; set s250 := u250 ++ readSlice mid376 96 232
  set s360 := (readSlice mid376 73 16 ++ (readSlice mid376 88 8).drop 1) ++
    (u377 ++ (((readSlice mid376 49 8).take 7 ++ readSlice mid376 56 8) ++ u38f))
  set s770 := leBytes64 (BitVec.ofNat 64 cap0) ++ mid376.take 32
  have hbbc_len : bbc.length = 4 := by simp [bbc, leBytes32]
  have hs250_len : s250.length = 0x108 := by simp [s250, hu250, hr 96 232]
  have hs770_len : s770.length = 0x28 := by simp [s770, List.length_take, hmid]
  have hs250_d20 : s250.drop 0x20 = readSlice mid376 96 232 := by
    simp [s250, List.drop_append_of_le_length (Nat.le_of_eq hu250.symm), hu250]
  have hbbc0 : [bbc.getD 0 0#8] = readSlice mid376 72 1 := leBytes32_zext8_slice1 mid376 72 (by omega)
  have hcsCur : CsStatesFrame rb0 rbCur := by subst hrbCur; exact csStatesFrame_step hcsF _
  refine Reaches.mono_pre ?_
    (hok_cont rbCur b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918
      hb94 hbbc_len hs100 hs250_len hs360_len hs770_len hcsCur
      (by rw [hrbCur]) (by rw [hrbCur]) (by rw [hrbCur]) (by rw [hrbCur]) (by rw [hrbCur]) hpa hsa ?_)
  · dsimp only [OkStageOwn, OkStageGaps, ptsToU64]; simp only [Nat.reduceAdd]; sep_perm
  subst hrbCur
  refine arm5_pack_ok m sretPtr dstRk dstMk a dec cap0 mid376 _
    b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 pb v u rhdr
    hb.hsret_bnd hmid hs100 hs250_len hs360_len hs770_len hpb huc hauth hrhdr hptsN hdec
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hwDone ?_
  dsimp only [sretBytes048_190, sretBytes060_190, sretBytes090_190]
  rw [leBytes64_word64_readSlice8 mid376 0 (by omega), leBytes64_word64_readSlice8 mid376 8 (by omega),
    leBytes64_word64_readSlice8 mid376 16 (by omega), zext_trunc8_slice1 mid376 24 (by omega),
    pack_x28_bytes7 (readSlice mid376 25 4) (readSlice mid376 29 2)
      ((readSlice mid376 31 1).getD 0 0#8) (hr 25 4) (hr 29 2),
    byte_getD_readSlice1 mid376 31 (by omega), leBytes128_word128_readSlice16 mid376 32 (by omega),
    zext_trunc8_slice1 mid376 48 (by omega), hs360_r15, leBytes64_word64_readSlice8 mid376 64 (by omega),
    hbbc0, hs360_t23, hs250_d20,
    leBytes64_word64_readSlice8 mid376 328 (by omega), leBytes64_word64_readSlice8 mid376 336 (by omega),
    leBytes64_word64_readSlice8 mid376 344 (by omega), leBytes64_word64_readSlice8 mid376 352 (by omega),
    leBytes64_word64_readSlice8 mid376 360 (by omega), leBytes64_word64_readSlice8 mid376 368 (by omega)]
  simp only [List.append_assoc]
  rw [readSlice_adj_append mid376 360 8 8 (by omega), readSlice_adj_append mid376 352 8 16 (by omega),
    readSlice_adj_append mid376 344 8 24 (by omega), readSlice_adj_append mid376 336 8 32 (by omega),
    readSlice_adj_append mid376 328 8 40 (by omega), readSlice_adj_append mid376 96 232 48 (by omega),
    readSlice_adj_append mid376 73 23 280 (by omega), readSlice_adj_append mid376 72 1 303 (by omega),
    readSlice_adj_append mid376 64 8 304 (by omega), readSlice_adj_append mid376 49 15 312 (by omega),
    readSlice_adj_append mid376 48 1 327 (by omega), readSlice_adj_append mid376 32 16 328 (by omega),
    readSlice_adj_append mid376 31 1 344 (by omega), readSlice_adj_append mid376 29 2 345 (by omega),
    readSlice_adj_append mid376 25 4 347 (by omega), readSlice_adj_append mid376 24 1 351 (by omega),
    readSlice_adj_append mid376 16 8 352 (by omega), readSlice_adj_append mid376 8 8 360 (by omega),
    readSlice_adj_append mid376 0 8 368 (by omega)]
  unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq hmid)]

end Arm5Body

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm5a
