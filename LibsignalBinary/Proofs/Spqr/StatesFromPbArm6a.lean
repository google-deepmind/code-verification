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
# SPQR v1.6.0 `States::from_pb` Arm 6a: Post-Clone Exits & `0x25b8` `Ok` Staging (`StatesFromPbArm6a`)

Proves the `0x2894` / `0x28f4` post-clone error cleanup blocks and the `0x25b8..0x26cc` `Ok`
staging block for Arm `6` (`HeaderReceived`) in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm6a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs emp ptsTo ptsToU8
  ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches ptsTo_append ptsTo_uninit_of_full
   sepConj_assoc sepConj_mono_left sepConj_mono_right sepExists_mono
  sepExists_sepConj_left sepExists_sepConj_right pure_sepConj_elim_left pure_sepConj_intro_left
  ptsToUninit_add)
open Carbon.Pure (readSlice writeSlice readSlice_length)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Authenticator ProtoAuthenticator PolyDecoder
  PolynomialDecoder V1State States StatesResult spqrPolyApi spqrAuthApi pbToProtoPolyDecoder
  HEADER_SIZE ENCAPSULATION_KEY_SIZE decoderFromPbStateDecode)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn AuthenticatorOwn PolyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (UnchunkedHeaderReceivedOwn StatesOwn StatesResultOwn)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (statesFromPbAtom SpqrStatesFromPbPlacement
  SpqrStatesFromPbDeps pack_byteVec_hdr leBytes64_length add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (reaches_bupd_in reaches_rw_in
  reaches_merge_uninit_in forget_u64)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (statesFromPbPhysNeed statesFromPbSlotsNeed
  statesSubStackNeed CsStatesFrame StatesCalleeSavedSlots StatesPostGoal csStatesFrame_step)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (SretWritten SretBelow378 SretBelow230 OkStageOwn
  OkStageGaps exec_ok_26d0 leBytes64_word64_readSlice8 leBytes128_word128_readSlice16
  readSlice_adj_append x28_bytes7_eq)
open LibsignalBinary.Proofs.Spqr.StatesFromPbPack (sretBytes060_190 sretBytes090_190
  sretBytes060_190_len merge_sret_060_190 pack_polyDecoder_u64Done pack_tail_1e8)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (PolyDecCoreHeap)
open LibsignalBinary.Proofs.Spqr.StatesFromPbSlice (shiftStatesAt shiftStatesAt_addr
  flatMap_leBytes32_len statesCodeAtomLoaded_subslice)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (ArmEntryBounds ClonedVecBuf
  pack_cloned_byteVec materialize_bytes_in materialize_u64_in)

attribute [local simp] memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30

/-! ## 1. Sub-Atom `0x25b8..0x26d0` & Pure Byte / Slice Helpers -/

private def arm6Ok25b8Words : List (BitVec 32) :=
  [0x911dc3ea#32, 0xf943cfe9#32, 0x910d83f7#32, 0xf8421148#32, 0x3cc39140#32, 0xaa1c03fe#32, 0x3dc1f3e1#32,
   0x3dc203e2#32, 0x3dc217e3#32, 0xf901c3e8#32, 0xf943dfe8#32, 0x52800114#32, 0xf80272e9#32, 0x7840d149#32,
   0xaa1e03e7#32, 0x3d80dbe0#32, 0x3dc1f7e0#32, 0x910943f9#32, 0xf800f2e8#32, 0x395dffe8#32, 0xf9407fec#32,
   0xad1383e1#32, 0x3dc207e0#32, 0x3dc1fbe1#32, 0x2a084128#32, 0xaa0c03f2#32, 0xb8409149#32, 0xad1583e2#32,
   0x3dc1ffe0#32, 0x3dc21be2#32, 0xaa08813c#32, 0xaa1603e9#32, 0xf94453e8#32, 0xad1483e1#32, 0x3dc213e1#32,
   0x3dc21fe0#32, 0xf901abe8#32, 0x395ea3e8#32, 0xf943d3e4#32, 0xad180be3#32, 0x3dc20be2#32, 0x3dc20fe3#32,
   0xb900bfe8#32, 0xf9445fe8#32, 0x395de3e6#32, 0xad1707e3#32, 0x3dc223e1#32, 0x3dc1e3e3#32, 0xf9007be8#32,
   0xf94467e8#32, 0xf94457e5#32, 0x3d80b7e2#32, 0x3dc227e2#32, 0x395e43f5#32, 0xf81f83a8#32, 0xf9446fe8#32,
   0xf9445beb#32, 0xf94463f8#32, 0xf9446bea#32, 0xf94473fa#32, 0xf90063e8#32, 0xf94477f6#32, 0xf9447be2#32,
   0xf9447ffb#32, 0xf94073ed#32, 0xf9404fef#32, 0xf9405bf0#32, 0xad198be1#32, 0x3d80cbe0#32, 0xa94807e0#32]

private def arm6Ok25b8Atom : CodeAtom :=
  { id := { unit := "_spqr_arm6Ok25b8", idx := 0 }, align := 4,
    bytes := arm6Ok25b8Words.flatMap leBytes32, relocs := [] }

set_option maxRecDepth 65536 in
private theorem codeAtomLoaded_arm6Ok25b8 {pl : LinkPlacement} :
    CodeAtomLoaded statesFromPbAtom pl ⊢ CodeAtomLoaded arm6Ok25b8Atom (shiftStatesAt pl 0x25b8#64) :=
  statesCodeAtomLoaded_subslice (off := 0x25b8) (nw := 70) (by omega) rfl rfl
    (flatMap_leBytes32_len arm6Ok25b8Words) (by decide) (by omega) (by decide)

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

private theorem ws_pair_360 (u23 s16 s8 : List (BitVec 8))
    (hu23 : u23.length = 23) (hs16 : s16.length = 16) (hs8 : s8.length = 8) :
    writeSlice (writeSlice u23 0 s16) 15 s8 = s16.take 15 ++ s8 := by
  have hw1 : writeSlice u23 0 s16 = s16 ++ u23.drop 16 := by
    unfold writeSlice; rw [List.take_zero, List.nil_append, Nat.zero_add, hs16]
  rw [hw1]
  unfold writeSlice
  rw [List.take_append_of_le_length (by omega), hs8,
    List.drop_eq_nil_of_le (by simp [List.length_drop, hs16, hu23]), List.append_nil]

private theorem pack_x28_bytes7 (b4 b2 : List (BitVec 8)) (b1 : BitVec 8) (hb4 : b4.length = 4) (hb2 : b2.length = 2) :
    (leBytes64 (BitVec.zeroExtend 64 (word32OfBytesLE b4 0) |||
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (word16OfBytesLE b2 0) |||
        BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b1 <<< 16))) <<< 32))).take 7 = b4 ++ b2 ++ [b1] := by
  set w32 := word32OfBytesLE b4 0; set w16 := word16OfBytesLE b2 0
  set w : BitVec 64 := BitVec.zeroExtend 64 w32 ||| (BitVec.zeroExtend 64 (BitVec.truncate 32
    (BitVec.zeroExtend 64 w16 ||| BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b1 <<< 16))) <<< 32)
  have ht32 : w.truncate 32 = w32 := by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [w, hi]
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
    let s360 := ((readSlice mid376 49 16).take 15 ++ readSlice mid376 64 8) ++
      (u377 ++ (((readSlice mid376 25 8).take 7 ++ readSlice mid376 32 8) ++ u38f))
    s360.length = 0x30 ∧ s360.take 23 = readSlice mid376 49 23 ∧ readSlice s360 0x20 15 = readSlice mid376 25 15 := by
  intro s360
  have h49 : (readSlice mid376 49 16).take 15 ++ readSlice mid376 64 8 = readSlice mid376 49 23 := by
    have ht : (readSlice mid376 49 16).take 15 = readSlice mid376 49 15 := by unfold readSlice; simp [List.take_take]
    rw [ht, readSlice_adj_append mid376 49 15 8 (by omega)]
  have h25 : (readSlice mid376 25 8).take 7 ++ readSlice mid376 32 8 = readSlice mid376 25 15 := by
    have ht : (readSlice mid376 25 8).take 7 = readSlice mid376 25 7 := by unfold readSlice; simp [List.take_take]
    rw [ht, readSlice_adj_append mid376 25 7 8 (by omega)]
  have hl23 : (readSlice mid376 49 23).length = 23 := readSlice_length (by omega)
  have hl15 : (readSlice mid376 25 15).length = 15 := readSlice_length (by omega)
  dsimp only [s360]; rw [h49, h25]
  refine ⟨by simp [hl23, hu377, hl15, hu38f],
    by rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)], ?_⟩
  rw [← List.append_assoc (readSlice mid376 49 23) u377]
  change List.take 15 (List.drop 32 ((readSlice mid376 49 23 ++ u377) ++ (readSlice mid376 25 15 ++ u38f))) =
    readSlice mid376 25 15
  rw [List.drop_append]
  simp [List.drop_eq_nil_of_le (show 32 ≥ (readSlice mid376 49 23 ++ u377).length by simp [hl23, hu377]),
    hl23, hu377, List.take_append_of_le_length (Nat.le_of_eq hl15.symm), List.take_of_length_le (Nat.le_of_eq hl15)]

private theorem merge_s250_stack (sp0 : BitVec 64) (u250 mid376 : List (BitVec 8))
    (hu250 : u250.length = 0x20) (hmid : mid376.length = 376) :
    (ptsTo (sp0 + 0x250#64) .full u250 ∗
      ptsTo (sp0 + 0x270#64) .full (readSlice mid376 72 16 ++ readSlice mid376 88 16) ∗
      ptsTo (sp0 + 0x290#64) .full (readSlice mid376 104 16 ++ readSlice mid376 120 16) ∗
      ptsTo (sp0 + 0x2b0#64) .full (readSlice mid376 136 16 ++ readSlice mid376 152 16) ∗
      ptsTo (sp0 + 0x2d0#64) .full (readSlice mid376 168 16) ∗
      ptsTo (sp0 + 0x2e0#64) .full (readSlice mid376 184 16 ++ readSlice mid376 200 16) ∗
      ptsTo (sp0 + 0x300#64) .full (readSlice mid376 216 16 ++ readSlice mid376 232 16) ∗
      ptsTo (sp0 + 0x320#64) .full (readSlice mid376 248 16) ∗
      ptsTo (sp0 + 0x330#64) .full (readSlice mid376 264 16 ++ readSlice mid376 280 16) ∗
      ptsTo (sp0 + 0x350#64) .full (readSlice mid376 296 8)) =
      ptsTo (sp0 + 0x250#64) .full (u250 ++ readSlice mid376 72 232) := by
  have step (o1 o2 off n1 n2 : Nat) (ho : o1 + n1 = o2 := by decide) (hb : off + n1 + n2 ≤ 376 := by decide) :
      (ptsTo (sp0 + BitVec.ofNat 64 o1) .full (readSlice mid376 off n1) ∗
        ptsTo (sp0 + BitVec.ofNat 64 o2) .full (readSlice mid376 (off + n1) n2)) =
        ptsTo (sp0 + BitVec.ofNat 64 o1) .full (readSlice mid376 off (n1 + n2)) := by
    rw [merge_off (readSlice_length (by omega)) (readSlice_length (by omega)) ho (by omega),
      readSlice_adj_append mid376 off n1 n2 (by omega)]
  rw [readSlice_adj_append mid376 72 16 16 (by omega), readSlice_adj_append mid376 104 16 16 (by omega),
    readSlice_adj_append mid376 136 16 16 (by omega), readSlice_adj_append mid376 184 16 16 (by omega),
    readSlice_adj_append mid376 216 16 16 (by omega), readSlice_adj_append mid376 264 16 16 (by omega),
    step 0x330 0x350 264 32 8, step 0x320 0x330 248 16 40,
    step 0x300 0x320 216 32 56, step 0x2e0 0x300 184 32 88,
    step 0x2d0 0x2e0 168 16 120, step 0x2b0 0x2d0 136 32 136,
    step 0x290 0x2b0 104 32 168, step 0x270 0x290 72 32 200,
    merge_off (base := sp0) (o1 := 0x250) (o2 := 0x270) (n1 := 32) (n2 := 232) hu250 (readSlice_length (by omega))]

/-! ## 2. `Ok` Path Packer & `0x25b8..0x26cc -> 0x26d0` -/

section Arm6Body
variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}

private theorem arm6_pack_ok (m : MallocngIface onExit pl) (sretPtr ptrHdr dstRk dstMk : BitVec 64)
    (a : ProtoAuthenticator) (capHdr : Nat) (dec : PolyDecoder) (cap0 : Nat) (mid376 : List (BitVec 8))
    (rb : MachineRegs) (b94 : List (BitVec 8)) (wa8 : BitVec 64) (bbc : List (BitVec 8))
    (wc0 wd8 wf0 : BitVec 64) (s100 s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64)
    (pb : V1State) (v : V1State.Chunked.HeaderReceived) (u : V1State.Unchunked.HeaderReceived)
    (d : PolynomialDecoder) (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64) (hmid : mid376.length = 376)
    (hs100 : s100.length = 0x148) (hs250 : s250.length = 0x108)
    (hs360 : s360.length = 0x30) (hs770 : s770.length = 0x28)
    (hhdr_le : u.hdr.length ≤ capHdr) (hchdr63 : capHdr < 2 ^ 63)
    (hphdr_ne : ptrHdr ≠ 0#64) (hphdr_bnd : ptrHdr.toNat + capHdr ≤ 2 ^ 64)
    (hpb : pb.innerState = some (.headerReceived v)) (huc : v.uc = some u)
    (hhdr64 : u.hdr.length = 64) (hauth : u.auth = some a)
    (hrek : v.receivingEk = some d) (hptsN : d.ptsNeeded = 0x240#32)
    (hdec : PolyDecoder.fromPb (pbToProtoPolyDecoder d) = .ok (.ok dec))
    (hx20 : rb.x20 = 8#64) (hx18 : rb.x18 = BitVec.ofNat 64 a.rootKey.length) (hx9 : rb.x9 = dstRk)
    (hx12 : rb.x12 = BitVec.ofNat 64 a.rootKey.length) (hx30 : rb.x30 = BitVec.ofNat 64 a.macKey.length)
    (hx16 : rb.x16 = dstMk) (hx7 : rb.x7 = BitVec.ofNat 64 a.macKey.length)
    (hx13 : rb.x13 = BitVec.ofNat 64 capHdr) (hx15 : rb.x15 = ptrHdr)
    (hx1 : rb.x1 = BitVec.ofNat 64 u.hdr.length) (hx0 : rb.x0 = u.epoch)
    (hx3 : rb.x3 = BitVec.ofNat 64 cap0) (hx2 : rb.x2 = BitVec.ofNat 64 dec.ptsNeeded)
    (hx27 : rb.x27.truncate 8 = if dec.isComplete then 1#8 else 0#8)
    (hmid_eq : sretBytes060_190 rb bbc s250 s360 ++ (leBytes64 rb.x5 ++ (leBytes64 rb.x11 ++
      (leBytes64 wf0 ++ (leBytes64 rb.x24 ++ (leBytes64 w918 ++ (leBytes64 rb.x10 ++
        (leBytes64 wc0 ++ (leBytes64 rb.x26 ++ leBytes64 rb.x22)))))))) = mid376) :
    (SretWritten sretPtr rb b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗
      (ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
        (if capHdr = 0 then emp else ptsTo ptrHdr .full u.hdr ∗
          ptsToUninit (ptrHdr + BitVec.ofNat 64 u.hdr.length) (capHdr - u.hdr.length) ∗ m.Block ptrHdr capHdr) ∗
        PolyDecCoreHeap m.Block dec cap0 mid376)) ⊢
      StatesResultOwn (F := F) m.Block sretPtr .full (States.from_pb spqrPolyApi (spqrAuthApi F) pb) := by
  have hres : States.from_pb spqrPolyApi (spqrAuthApi F) pb =
      .ok (.headerReceived (CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.mk
        { epoch := u.epoch, auth := Authenticator.fromPb a, hdr := u.hdr } dec)) := by
    simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.from_pb,
      hrek, hptsN, ENCAPSULATION_KEY_SIZE, huc,
      CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.from_pb, hhdr64, HEADER_SIZE, hauth,
      decoderFromPbStateDecode, spqrPolyApi, spqrAuthApi, hdec,
      StatesResult.ofPanic, Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
  rw [hres]
  have hs8_48 : (sretPtr + 8#64).toNat + 48 ≤ 2 ^ 64 := add_ofNat_bound hsret (by decide)
  have hs20_24 : (sretPtr + 0x20#64).toNat + 24 ≤ 2 ^ 64 := add_ofNat_bound hsret (by decide)
  have hs38_24 : (sretPtr + 0x38#64).toNat + 24 ≤ 2 ^ 64 := add_ofNat_bound hsret (by decide)
  have hs8_80 : (sretPtr + 8#64).toNat + 0x50 ≤ 2 ^ 64 := add_ofNat_bound hsret (by decide)
  have hs58_400 : (sretPtr + 0x58#64).toNat + 0x190 ≤ 2 ^ 64 := add_ofNat_bound hsret (by decide)
  have hrk := pack_cloned_byteVec m (sretPtr + 8#64) dstRk a.rootKey (by omega)
  have hmk := pack_cloned_byteVec m (sretPtr + 0x20#64) dstMk a.macKey hs20_24
  have hhdr := pack_byteVec_hdr m (sretPtr + 0x38#64) u.hdr capHdr ptrHdr hs38_24 hhdr_le hchdr63 hphdr_ne hphdr_bnd
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hrk hmk hhdr
  have htail := pack_tail_1e8 sretPtr rb.x14 wd8 rb.x17 rb.simd.v4 wa8 b94 s100 s250 s770 hs100 (by omega) hs770
  have hm60 := merge_sret_060_190 sretPtr rb bbc s250 s360 hs250 hs360
  have hlen60 := sretBytes060_190_len rb bbc s250 s360 hs250 hs360
  have hm_mid : (ptsTo (sretPtr + 0x60#64) .full (sretBytes060_190 rb bbc s250 s360) ∗
      ptsToU64 (sretPtr + 0x190#64) .full rb.x5 ∗ ptsToU64 (sretPtr + 0x198#64) .full rb.x11 ∗
      ptsToU64 (sretPtr + 0x1a0#64) .full wf0 ∗ ptsToU64 (sretPtr + 0x1a8#64) .full rb.x24 ∗
      ptsToU64 (sretPtr + 0x1b0#64) .full w918 ∗ ptsToU64 (sretPtr + 0x1b8#64) .full rb.x10 ∗
      ptsToU64 (sretPtr + 0x1c0#64) .full wc0 ∗ ptsToU64 (sretPtr + 0x1c8#64) .full rb.x26 ∗
      ptsToU64 (sretPtr + 0x1d0#64) .full rb.x22) =
      ptsTo ((sretPtr + 0x58#64) + 8#64) .full mid376 := by
    change (ptsTo (sretPtr + 0x60#64) .full (sretBytes060_190 rb bbc s250 s360) ∗
      ptsTo (sretPtr + 0x190#64) .full (leBytes64 rb.x5) ∗ ptsTo (sretPtr + 0x198#64) .full (leBytes64 rb.x11) ∗
      ptsTo (sretPtr + 0x1a0#64) .full (leBytes64 wf0) ∗ ptsTo (sretPtr + 0x1a8#64) .full (leBytes64 rb.x24) ∗
      ptsTo (sretPtr + 0x1b0#64) .full (leBytes64 w918) ∗ ptsTo (sretPtr + 0x1b8#64) .full (leBytes64 rb.x10) ∗
      ptsTo (sretPtr + 0x1c0#64) .full (leBytes64 wc0) ∗ ptsTo (sretPtr + 0x1c8#64) .full (leBytes64 rb.x26) ∗
      ptsTo (sretPtr + 0x1d0#64) .full (leBytes64 rb.x22)) =
      ptsTo ((sretPtr + 0x58#64) + 8#64) .full mid376
    rw [merge_off (base := sretPtr) (o1 := 0x1c8) (o2 := 0x1d0) (n1 := 8) (n2 := 8) (leBytes64_length _) (leBytes64_length _),
      merge_off (base := sretPtr) (o1 := 0x1c0) (o2 := 0x1c8) (n1 := 8) (n2 := 16) (leBytes64_length _) (by simp),
      merge_off (base := sretPtr) (o1 := 0x1b8) (o2 := 0x1c0) (n1 := 8) (n2 := 24) (leBytes64_length _) (by simp),
      merge_off (base := sretPtr) (o1 := 0x1b0) (o2 := 0x1b8) (n1 := 8) (n2 := 32) (leBytes64_length _) (by simp),
      merge_off (base := sretPtr) (o1 := 0x1a8) (o2 := 0x1b0) (n1 := 8) (n2 := 40) (leBytes64_length _) (by simp),
      merge_off (base := sretPtr) (o1 := 0x1a0) (o2 := 0x1a8) (n1 := 8) (n2 := 48) (leBytes64_length _) (by simp),
      merge_off (base := sretPtr) (o1 := 0x198) (o2 := 0x1a0) (n1 := 8) (n2 := 56) (leBytes64_length _) (by simp),
      merge_off (base := sretPtr) (o1 := 0x190) (o2 := 0x198) (n1 := 8) (n2 := 64) (leBytes64_length _) (by simp),
      merge_off (base := sretPtr) (o1 := 0x60) (o2 := 0x190) (n1 := 304) (n2 := 72) hlen60 (by simp),
      hmid_eq, BitVec.add_assoc]; rfl
  have hdec_pack := pack_polyDecoder_u64Done m.Block (sretPtr + 0x58#64) dec cap0 mid376
    rb.x3 rb.x2 rb.x27 hs58_400 hmid hx3 hx2 hx27
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hm_mid hdec_pack
  dsimp only [SretWritten, SretBelow378, SretBelow230, StatesResultOwn, StatesOwn,
    UnchunkedHeaderReceivedOwn, AuthenticatorOwn, Authenticator.fromPb]
  simp only [hx20, hx18, hx9, hx12, hx30, hx16, hx7, hx13, hx15, hx1, hx0,
    BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sep_rw [htail]; sep_rw [hrk]; sep_rw [hmk]; sep_rw [hhdr]
  sep_rw [Entails.of_eq hm60]; sep_rw [Entails.of_eq hm_mid]; sep_rw [hdec_pack]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply sepExists_mono; intro tail
  refine Entails.trans (show _ ⊢ ⌜tail.length = 440⌝ ∗ (ptsToU64 sretPtr .full 8#64 ∗
    ((SpqrByteVecOwn m.Block (sretPtr + 8#64) .full a.rootKey ∗
      SpqrByteVecOwn m.Block (sretPtr + 0x20#64) .full a.macKey) ∗
      SpqrByteVecOwn m.Block (sretPtr + 0x38#64) .full u.hdr ∗
      ptsToU64 (sretPtr + 0x50#64) .full u.epoch) ∗
    PolyDecoderOwn m.Block (sretPtr + 0x58#64) .full dec ∗ ptsTo (sretPtr + 0x1e8#64) .full tail) by sep_perm) ?_
  apply pure_sepConj_elim_left; intro htl
  refine pure_sepConj_intro_left ⟨hsret, htl⟩ (sepConj_mono_right _ (sepConj_mono_left _ ?_))
  exact pure_sepConj_intro_left hs8_80 (sepConj_mono_left _ (pure_sepConj_intro_left hs8_48 Entails.rfl))

private theorem split_ok25b8_stack (sp0 : BitVec 64) :
    (ptsToUninit (sp0 + 0x90#64) 8 ∗ ptsToUninit (sp0 + 0xa0#64) 0x10 ∗
      ptsToUninit (sp0 + 0xb8#64) 0x28 ∗ ptsToUninit (sp0 + 0xe8#64) 0x10 ∗
      ptsToUninit (sp0 + 0x100#64) 0x670) =
      (ptsToUninit (sp0 + 0x90#64) 4 ∗ ptsToUninit (sp0 + 0x94#64) 4 ∗
        ptsToUninit (sp0 + 0xa0#64) 8 ∗ ptsToUninit (sp0 + 0xa8#64) 8 ∗
        ptsToUninit (sp0 + 0xb8#64) 4 ∗ ptsToUninit (sp0 + 0xbc#64) 4 ∗
        ptsToUninit (sp0 + 0xc0#64) 8 ∗ ptsToUninit (sp0 + 0xc8#64) 0x10 ∗
        ptsToUninit (sp0 + 0xd8#64) 8 ∗ ptsToUninit (sp0 + 0xe8#64) 8 ∗
        ptsToUninit (sp0 + 0xf0#64) 8 ∗ ptsToUninit (sp0 + 0x100#64) 0x148 ∗
        ptsToUninit (sp0 + 0x248#64) 8 ∗ ptsToUninit (sp0 + 0x250#64) 0x20 ∗
        ptsToUninit (sp0 + 0x270#64) 0x20 ∗ ptsToUninit (sp0 + 0x290#64) 0x20 ∗
        ptsToUninit (sp0 + 0x2b0#64) 0x20 ∗ ptsToUninit (sp0 + 0x2d0#64) 0x10 ∗
        ptsToUninit (sp0 + 0x2e0#64) 0x20 ∗ ptsToUninit (sp0 + 0x300#64) 0x20 ∗
        ptsToUninit (sp0 + 0x320#64) 0x10 ∗ ptsToUninit (sp0 + 0x330#64) 0x20 ∗
        ptsToUninit (sp0 + 0x350#64) 8 ∗ ptsToUninit (sp0 + 0x358#64) 8 ∗
        ptsToUninit (sp0 + 0x360#64) 23 ∗ ptsToUninit (sp0 + 0x377#64) 9 ∗
        ptsToUninit (sp0 + 0x380#64) 8 ∗ ptsToUninit (sp0 + 0x388#64) 7 ∗
        ptsToUninit (sp0 + 0x38f#64) 1 ∗ ptsToUninit (sp0 + 0x390#64) 0x3e0) := by
  have sp_at (o m1 n1 : Nat) (h : m1 + n1 ≤ 2 ^ 64 := by decide) :
      ptsToUninit (sp0 + BitVec.ofNat 64 o) (m1 + n1) =
        (ptsToUninit (sp0 + BitVec.ofNat 64 o) m1 ∗ ptsToUninit (sp0 + BitVec.ofNat 64 (o + m1)) n1) := by
    rw [ptsToUninit_add h, BitVec.add_assoc, BitVec.ofNat_add]
  rw [sp_at 0x90 4 4, sp_at 0xa0 8 8, sp_at 0xb8 4 0x24, sp_at 0xbc 4 0x20, sp_at 0xc0 8 0x18,
    sp_at 0xc8 0x10 8, sp_at 0xe8 8 8, sp_at 0x100 0x148 0x528, sp_at 0x248 8 0x520,
    sp_at 0x250 0x20 0x500, sp_at 0x270 0x20 0x4e0, sp_at 0x290 0x20 0x4c0,
    sp_at 0x2b0 0x20 0x4a0, sp_at 0x2d0 0x10 0x490, sp_at 0x2e0 0x20 0x470,
    sp_at 0x300 0x20 0x450, sp_at 0x320 0x10 0x440, sp_at 0x330 0x20 0x420,
    sp_at 0x350 8 0x418, sp_at 0x358 8 0x410, sp_at 0x360 23 0x3f9, sp_at 0x377 9 0x3f0,
    sp_at 0x380 8 0x3e8, sp_at 0x388 7 0x3e1, sp_at 0x38f 1 0x3e0]
  simp only [Nat.reduceAdd, sepConj_assoc]

omit [SepPersistent ctx] in
private theorem with_cur_rb {pc : BitVec 64} {rb : MachineRegs} {P : SepProp} {post : BitVec 64 → SepProp}
    (hk : (rbCur : MachineRegs) → rbCur = rb → Reaches onExit pc (ctx ∗ regsOwn rbCur ∗ P) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post := hk rb rfl

set_option maxRecDepth 16384 in
theorem arm6_ok_25b8 (deps : SpqrStatesFromPbDeps F onExit pl ctx m) (rb0 rb : MachineRegs)
    (pbPtr sretPtr ptrHdr dstRk dstMk w918_in wDone : BitVec 64) (pb : V1State)
    (v : V1State.Chunked.HeaderReceived) (u : V1State.Unchunked.HeaderReceived)
    (a : ProtoAuthenticator) (d : PolynomialDecoder) (dec : PolyDecoder)
    (capHdr cap0 : Nat) (mid376 : List (BitVec 8)) (physAvail slotsAvail pa sa : Nat)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl)
    (hb : ArmEntryBounds deps rb0 pbPtr sretPtr pb physAvail slotsAvail)
    (hhdr_le : u.hdr.length ≤ capHdr) (hchdr63 : capHdr < 2 ^ 63)
    (hphdr_ne : ptrHdr ≠ 0#64) (hphdr_bnd : ptrHdr.toNat + capHdr ≤ 2 ^ 64)
    (hpb : pb.innerState = some (.headerReceived v)) (huc : v.uc = some u)
    (hhdr64 : u.hdr.length = 64) (hauth : u.auth = some a)
    (hrek : v.receivingEk = some d) (hptsN : d.ptsNeeded = 0x240#32)
    (hdec : PolyDecoder.fromPb (pbToProtoPolyDecoder d) = .ok (.ok dec))
    (hmid : mid376.length = 376) (hwDone : wDone.truncate 8 = if dec.isComplete then 1#8 else 0#8)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx3 : rb.x3 = BitVec.ofNat 64 cap0) (hx19 : rb.x19 = sretPtr)
    (hx22 : rb.x22 = dstRk) (hx28 : rb.x28 = BitVec.ofNat 64 a.macKey.length)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa : physAvail - statesFromPbPhysNeed deps pb ≤ pa) (hsa : slotsAvail - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x25b8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x80 ∗ ptsToU64 (sp0 + 0x80#64) .full u.epoch ∗
        ptsToU64 (sp0 + 0x88#64) .full (BitVec.ofNat 64 u.hdr.length) ∗
        ptsToUninit (sp0 + 0x90#64) 8 ∗ ptsToU64 (sp0 + 0x98#64) .full ptrHdr ∗
        ptsToUninit (sp0 + 0xa0#64) 0x10 ∗ ptsToU64 (sp0 + 0xb0#64) .full dstMk ∗
        ptsToUninit (sp0 + 0xb8#64) 0x28 ∗ ptsToU64 (sp0 + 0xe0#64) .full (BitVec.ofNat 64 capHdr) ∗
        ptsToUninit (sp0 + 0xe8#64) 0x10 ∗
        ptsToU64 (sp0 + 0xf8#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
        ptsToUninit (sp0 + 0x100#64) 0x670 ∗
        ptsToU64 (sp0 + 0x770#64) .full (BitVec.ofNat 64 cap0) ∗ ptsTo (sp0 + 0x778#64) .full mid376 ∗
        ptsToU64 (sp0 + 0x8f0#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
        ptsToU64 (sp0 + 0x8f8#64) .full wDone ∗ ptsToUninit (sp0 + 0x900#64) 0x10 ∗
        ptsToU64 (sp0 + 0x918#64) .full w918_in ∗ StatesCalleeSavedSlots rb0 sp0 ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
        (if capHdr = 0 then emp else ptsTo ptrHdr .full u.hdr ∗
          ptsToUninit (ptrHdr + BitVec.ofNat 64 u.hdr.length) (capHdr - u.hdr.length) ∗ m.Block ptrHdr capHdr) ∗
        PolyDecCoreHeap m.Block dec cap0 mid376 ∗ ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (StatesPostGoal F m rb0 pbPtr sretPtr pb physAvail slotsAvail
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)) := by
  dsimp only
  have hsp0_16 := hb.sp0_align16; have hsp0_bnd := hb.sp0_bound
  have hven27e8 := hpl.ven_states_from_pb 0x27e8 (by decide)
  have hok_cont := fun (rb2 : MachineRegs) (b94 : List (BitVec 8)) (wa8 : BitVec 64)
      (bbc : List (BitVec 8)) (wc0 wd8 wf0 : BitVec 64) (s100 s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64) =>
    exec_ok_26d0 deps rb0 rb2 pbPtr sretPtr pb b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918
      (ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
        (if capHdr = 0 then emp else ptsTo ptrHdr .full u.hdr ∗
          ptsToUninit (ptrHdr + BitVec.ofNat 64 u.hdr.length) (capHdr - u.hdr.length) ∗ m.Block ptrHdr capHdr) ∗
        PolyDecCoreHeap m.Block dec cap0 mid376)
      physAvail slotsAvail (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb)
      (statesSubStackNeed deps) pa sa hcode hven27e8 hb.hsp0 hb.hsp980 hb.hsret_al hb.hsret_bnd
  set sp0 := rb0.sp - 0x980#64
  have h778_bnd : (sp0 + 0x778#64).toNat + 376 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h360_bnd : (sp0 + 0x360#64).toNat + 0x30 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h918_bnd : (sp0 + 0x918#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h920_sub : (sp0 + 0x920#64) - 8#64 = sp0 + 0x918#64 := by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  refine reaches_rw_in (Entails.of_eq (split_ok25b8_stack sp0)) (by sep_frame; exact Entails.rfl) ?_
  refine materialize_bytes_in (sp0 + 0x360#64) 23 (by sep_frame; exact Entails.rfl) fun u360 hu360 => ?_
  refine materialize_bytes_in (sp0 + 0x377#64) 9 (by sep_frame; exact Entails.rfl) fun u377 hu377 => ?_
  refine materialize_bytes_in (sp0 + 0x388#64) 7 (by sep_frame; exact Entails.rfl) fun u388 hu388 => ?_
  refine materialize_bytes_in (sp0 + 0x38f#64) 1 (by sep_frame; exact Entails.rfl) fun u38f hu38f => ?_
  have hrb : rb =
      { rb with
        sp := sp0, x3 := BitVec.ofNat 64 cap0, x19 := sretPtr, x22 := dstRk,
        x28 := BitVec.ofNat 64 a.macKey.length, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx3 hx19 hx22 hx28 hx29 ⊢; subst hsp hx3 hx19 hx22 hx28; rw [hx29]
  conv in regsOwn _ => rw [hrb]
  have hsub : ctx ⊢ CodeAtomLoaded arm6Ok25b8Atom (shiftStatesAt pl 0x25b8#64) := hcode.trans codeAtomLoaded_arm6Ok25b8
  clear hcode
  rw [← shiftStatesAt_addr pl (id := arm6Ok25b8Atom.id) 0x25b8#64 0x0000#64 0x25b8#64]
  sym_steps to 0x0040
  set ws360 := writeSlice u360 0 (leBytes128 (word128OfBytesLE (readSlice mid376 49 16) 0))
  have hws360 : ws360.length = 23 := by
    rw [Carbon.Pure.writeSlice_length (by simp [hu360, leBytes128]), hu360]
  sym_steps to 0x0118
  rw [shiftStatesAt_addr pl (id := arm6Ok25b8Atom.id) 0x25b8#64 0x0118#64 0x26d0#64]
  refine with_cur_rb fun rbCur hrbCur => ?_
  refine reaches_bupd_in (forget_u64 (sp0 + 0x80#64) u.epoch) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_u64 (sp0 + 0x88#64) (BitVec.ofNat 64 u.hdr.length)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in sp0 0x80 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in sp0 0x88 8 (by decide) (by simp only [Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in sp0 0x90 4 (by decide) (by simp only [Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_u64 (sp0 + 0x98#64) ptrHdr) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (sp0 + 0x98#64) 8 8 (by decide)
    (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_u64 (sp0 + 0xb0#64) dstMk) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (sp0 + 0xb0#64) 8 4 (by decide)
    (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_u64 (sp0 + 0xe0#64) (BitVec.ofNat 64 capHdr)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (sp0 + 0xe0#64) 8 8 (by decide)
    (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_u64 (sp0 + 0xf8#64) (BitVec.ofNat 64 a.rootKey.length))
    (by sep_frame; exact Entails.rfl) ?_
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
  have hr (o n : Nat) (h : o + n ≤ 376 := by decide) : (readSlice mid376 o n).length = n := readSlice_length (by omega)
  have hws360_fin : writeSlice ws360 15 (leBytes64 (word64OfBytesLE (readSlice mid376 64 8) 0)) =
      (readSlice mid376 49 16).take 15 ++ readSlice mid376 64 8 := by
    dsimp only [ws360]
    rw [leBytes128_word128_readSlice16 mid376 49 (by omega), leBytes64_word64_readSlice8 mid376 64 (by omega)]
    exact ws_pair_360 u360 (readSlice mid376 49 16) (readSlice mid376 64 8) hu360 (hr 49 16) (hr 64 8)
  rw [hws360_fin,
    leBytes64_word64_readSlice8 mid376 25 (by omega), leBytes64_word64_readSlice8 mid376 32 (by omega),
    ws_split_at7 (readSlice mid376 25 8) u388 (readSlice mid376 32 8) (hr 25 8) hu388 (hr 32 8),
    leBytes128_word128_readSlice16 mid376 72 (by omega), leBytes128_word128_readSlice16 mid376 88 (by omega),
    leBytes128_word128_readSlice16 mid376 104 (by omega), leBytes128_word128_readSlice16 mid376 120 (by omega),
    leBytes128_word128_readSlice16 mid376 136 (by omega), leBytes128_word128_readSlice16 mid376 152 (by omega),
    leBytes128_word128_readSlice16 mid376 168 (by omega), leBytes128_word128_readSlice16 mid376 184 (by omega),
    leBytes128_word128_readSlice16 mid376 200 (by omega), leBytes128_word128_readSlice16 mid376 216 (by omega),
    leBytes128_word128_readSlice16 mid376 232 (by omega), leBytes128_word128_readSlice16 mid376 248 (by omega),
    leBytes128_word128_readSlice16 mid376 264 (by omega), leBytes128_word128_readSlice16 mid376 280 (by omega),
    leBytes64_word64_readSlice8 mid376 296 (by omega)]
  have hm380_1 := merge_off (base := sp0) (o1 := 0x380) (o2 := 0x38f) (n1 := 15) (n2 := 1)
    (b1 := (readSlice mid376 25 8).take 7 ++ readSlice mid376 32 8) (b2 := u38f)
    (by simp [List.length_take, hr 25 8, hr 32 8]) hu38f
  have hm377 := merge_off (base := sp0) (o1 := 0x377) (o2 := 0x380) (n1 := 9) (n2 := 16)
    (b1 := u377) (b2 := ((readSlice mid376 25 8).take 7 ++ readSlice mid376 32 8) ++ u38f)
    hu377 (by simp [List.length_take, hr 25 8, hr 32 8, hu38f])
  have hm360 := merge_off (base := sp0) (o1 := 0x360) (o2 := 0x377) (n1 := 23) (n2 := 25)
    (b1 := (readSlice mid376 49 16).take 15 ++ readSlice mid376 64 8)
    (b2 := u377 ++ (((readSlice mid376 25 8).take 7 ++ readSlice mid376 32 8) ++ u38f))
    (by simp [List.length_take, hr 49 16, hr 64 8]) (by simp [hu377, List.length_take, hr 25 8, hr 32 8, hu38f])
  refine reaches_rw_in (Entails.of_eq hm380_1) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_rw_in (Entails.of_eq hm377) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_rw_in (Entails.of_eq hm360) (by sep_frame; exact Entails.rfl) ?_
  refine materialize_bytes_in (sp0 + 0x250#64) 0x20 (by sep_frame; exact Entails.rfl) fun u250 hu250 => ?_
  refine Reaches.mono_pre (show _ ⊢ ptsTo (sp0 + 0x250#64) .full (u250 ++ readSlice mid376 72 232) ∗ _ by
    rw [← merge_s250_stack sp0 u250 mid376 hu250 hmid]; sep_frame; exact Entails.rfl) ?_
  refine materialize_bytes_in (sp0 + 0x94#64) 4 (by sep_frame; exact Entails.rfl) fun b94 hb94 => ?_
  refine materialize_u64_in (sp0 + 0xa8#64) (by sep_frame; exact Entails.rfl) fun wa8 => ?_
  refine materialize_u64_in (sp0 + 0xd8#64) (by sep_frame; exact Entails.rfl) fun wd8 => ?_
  refine materialize_bytes_in (sp0 + 0x100#64) 0x148 (by sep_frame; exact Entails.rfl) fun s100 hs100 => ?_
  obtain ⟨hs360_len, hs360_t23, hs360_r15⟩ := s360_slices_eq mid376 u377 u38f hmid hu377 hu38f
  set bbc := leBytes32 (BitVec.zeroExtend 32 ((readSlice mid376 48 1).getD 0 0#8))
  set wc0 := word64OfBytesLE (readSlice mid376 352 8) 0; set wf0 := word64OfBytesLE (readSlice mid376 320 8) 0
  set w918 := word64OfBytesLE (readSlice mid376 336 8) 0; set s250 := u250 ++ readSlice mid376 72 232
  set s360 := ((readSlice mid376 49 16).take 15 ++ readSlice mid376 64 8) ++
    (u377 ++ (((readSlice mid376 25 8).take 7 ++ readSlice mid376 32 8) ++ u38f))
  set s770 := leBytes64 (BitVec.ofNat 64 cap0) ++ mid376.take 32
  have hbbc_len : bbc.length = 4 := by simp [bbc, leBytes32]
  have hs250_len : s250.length = 0x108 := by simp [s250, hu250, hr 72 232]
  have hs770_len : s770.length = 0x28 := by simp [s770, List.length_take, hmid]
  have hs250_d20 : s250.drop 0x20 = readSlice mid376 72 232 := by
    simp [s250, List.drop_append_of_le_length (Nat.le_of_eq hu250.symm), hu250]
  have hbbc0 : [bbc.getD 0 0#8] = readSlice mid376 48 1 := leBytes32_zext8_slice1 mid376 48 (by omega)
  have hcsCur : CsStatesFrame rb0 rbCur := by subst hrbCur; exact csStatesFrame_step hcsF _
  refine Reaches.mono_pre ?_
    (hok_cont rbCur b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918
      hb94 hbbc_len hs100 hs250_len hs360_len hs770_len hcsCur
      (by rw [hrbCur]) (by rw [hrbCur]) (by rw [hrbCur]) (by rw [hrbCur]) (by rw [hrbCur]) hpa hsa ?_)
  · dsimp only [OkStageOwn, OkStageGaps, ptsToU64]; simp only [Nat.reduceAdd]; sep_perm
  subst hrbCur
  refine arm6_pack_ok m sretPtr ptrHdr dstRk dstMk a capHdr dec cap0 mid376 _
    b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 pb v u d
    hb.hsret_bnd hmid hs100 hs250_len hs360_len hs770_len hhdr_le hchdr63 hphdr_ne hphdr_bnd
    hpb huc hhdr64 hauth hrek hptsN hdec
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hwDone ?_
  dsimp only [sretBytes060_190, sretBytes090_190]
  rw [zext_trunc8_slice1 mid376 0 (by omega),
    pack_x28_bytes7 (readSlice mid376 1 4) (readSlice mid376 5 2)
      ((readSlice mid376 7 1).getD 0 0#8) (hr 1 4) (hr 5 2),
    byte_getD_readSlice1 mid376 7 (by omega), leBytes128_word128_readSlice16 mid376 8 (by omega),
    zext_trunc8_slice1 mid376 24 (by omega), hs360_r15, leBytes64_word64_readSlice8 mid376 40 (by omega),
    hbbc0, hs360_t23, hs250_d20,
    leBytes64_word64_readSlice8 mid376 304 (by omega), leBytes64_word64_readSlice8 mid376 312 (by omega),
    leBytes64_word64_readSlice8 mid376 320 (by omega), leBytes64_word64_readSlice8 mid376 328 (by omega),
    leBytes64_word64_readSlice8 mid376 336 (by omega), leBytes64_word64_readSlice8 mid376 344 (by omega),
    leBytes64_word64_readSlice8 mid376 352 (by omega), leBytes64_word64_readSlice8 mid376 360 (by omega),
    leBytes64_word64_readSlice8 mid376 368 (by omega)]
  simp only [List.append_assoc]
  rw [readSlice_adj_append mid376 360 8 8 (by omega), readSlice_adj_append mid376 352 8 16 (by omega),
    readSlice_adj_append mid376 344 8 24 (by omega), readSlice_adj_append mid376 336 8 32 (by omega),
    readSlice_adj_append mid376 328 8 40 (by omega), readSlice_adj_append mid376 320 8 48 (by omega),
    readSlice_adj_append mid376 312 8 56 (by omega), readSlice_adj_append mid376 304 8 64 (by omega),
    readSlice_adj_append mid376 72 232 72 (by omega), readSlice_adj_append mid376 49 23 304 (by omega),
    readSlice_adj_append mid376 48 1 327 (by omega), readSlice_adj_append mid376 40 8 328 (by omega),
    readSlice_adj_append mid376 25 15 336 (by omega), readSlice_adj_append mid376 24 1 351 (by omega),
    readSlice_adj_append mid376 8 16 352 (by omega), readSlice_adj_append mid376 7 1 368 (by omega),
    readSlice_adj_append mid376 5 2 369 (by omega), readSlice_adj_append mid376 1 4 371 (by omega),
    readSlice_adj_append mid376 0 1 375 (by omega)]
  unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq hmid)]

end Arm6Body

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm6a
