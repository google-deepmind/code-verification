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
public import LibsignalBinary.Proofs.Spqr.StatesFromPbSlice -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import LibsignalBinary.Proofs.Spqr.StatesFromPbOk
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 8 Part A: Sub-Atoms, Relocation, & `0x1060` Exit (`StatesFromPbArm8a`)

Proves reloc-free sub-atom slices (`0x06bc`, `0x0728`, `0x2a20`), byte/slice copy lemmas,
`OptPolyEncoderPBOwn` and `UnchunkedCt1SentEkReceivedPBOwn` relocation helpers, and the `0x1060`
error exit for jump-table Arm `8` (`ekReceivedCt1Sampled`) in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm8a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs emp ptsTo ptsToU64 ptsToUninit regsOwn
  StackBelow Reaches emp_sepConj sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_intro_left pure_sepConj_elim_left ptsTo_append ptsTo_uninit_of_full ptsToUninit_add)
open Carbon.Pure (readSlice writeSlice readSlice_length writeSlice_length)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator PolyEncoder PolynomialEncoder V1State
  States pbToProtoPolyEncoder spqrPolyApi spqrAuthApi)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn ProtoAuthenticatorOwn
  ProtoPolyEncoderOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptProtoAuthenticatorOwn OptPolyEncoderPBOwn
  PolynomialEncoderPBOwn UnchunkedCt1SentEkReceivedPBOwn)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (statesFromPbAtom SpqrStatesFromPbPlacement
  SpqrStatesFromPbDeps leBytes64_length ptsTo_leBytes64_pair add_ofNat_bound
  unpack_byteVec_front pack_byteVec_hdr)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (pure_sepConj_eq_exists reaches_rw_in jump_join)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (statesFromPbPhysNeed statesFromPbSlotsNeed
  statesSubStackNeed CsStatesFrame StatesCalleeSavedSlots StatesPostGoal spqrErrWitness_stateDecode
  pack_spqrErr_3u64 exec_err_286c csStatesFrame_step)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (polyEncTag64 polyEncTag32
  ProtoPolyEncHeap unpack_protoPolyEncoderOwn repack_protoPolyEncoderOwn)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (leBytes64_word64_readSlice8
  leBytes128_word128_readSlice16 readSlice_adj_append)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (ArmEntryBounds)
open LibsignalBinary.Proofs.Spqr.StatesFromPbSlice (shiftStatesAt flatMap_leBytes32_len
  statesCodeAtomLoaded_subslice)

/-! ## 1. Reloc-Free Sub-Atom Slices (`0x06bc..0x0728`, `0x0728..0x07ac`, `0x2a20..0x2a64`) -/

@[expose] def sub06bcWords : List (BitVec 32) :=
  [0x3cc88380#32, 0x3cc98381#32, 0x3cca8382#32, 0xf9405f88#32, 0x3d8183e0#32, 0x3cc48380#32, 0x3d8187e1#32,
   0x3cc58381#32, 0x3d818be2#32, 0x3cc08382#32, 0x3d8173e0#32, 0x3cc68380#32, 0x3d8177e1#32, 0x3cc18381#32,
   0x3d8163e2#32, 0x3cc78382#32, 0xf942c3fa#32, 0x3d817be0#32, 0x3cc28380#32, 0x3d8167e1#32, 0x3cc38381#32,
   0xb100075f#32, 0xf9031be8#32, 0x3d817fe2#32, 0x3d816be0#32, 0x3d816fe1#32, 0x54004900#32]
@[expose] def sub06bcAtom : CodeAtom :=
  { id := { unit := "_spqr_sub06bc", idx := 0 }, align := 4,
    bytes := sub06bcWords.flatMap leBytes32, relocs := [] }
set_option maxRecDepth 65536 in
theorem codeAtomLoaded_sub06bc {pl : LinkPlacement} :
    CodeAtomLoaded statesFromPbAtom pl ⊢ CodeAtomLoaded sub06bcAtom (shiftStatesAt pl 0x6bc#64) :=
  statesCodeAtomLoaded_subslice (off := 0x6bc) (nw := 27) (by omega) rfl rfl
    (flatMap_leBytes32_len sub06bcWords) (by decide) (by omega) (by decide)

@[expose] def sub0728Words : List (BitVec 32) :=
  [0x3cc48380#32, 0x3cc58381#32, 0x3cc68382#32, 0x395623e8#32, 0xf901cbfa#32, 0xad1e87e0#32, 0x3cc11381#32,
   0x3cc78380#32, 0x390e63e8#32, 0xf9401388#32, 0x3c8392e1#32, 0x3cc38381#32, 0xf941d3e9#32, 0xad1f83e2#32,
   0x3cc28380#32, 0xf901d7e8#32, 0xf120813f#32, 0xad1d87e0#32, 0x540004e1#32, 0xf941ebe8#32, 0xf10f011f#32,
   0x54000481#32, 0xf941dfe8#32, 0xf112011f#32, 0x54000421#32, 0xf941eff7#32, 0xb10006ff#32, 0x54010ba0#32,
   0xf941f7f6#32, 0xf941f3f9#32, 0xf94207e8#32, 0xf90057e8#32, 0xb4010f16#32]
@[expose] def sub0728Atom : CodeAtom :=
  { id := { unit := "_spqr_sub0728", idx := 0 }, align := 4,
    bytes := sub0728Words.flatMap leBytes32, relocs := [] }
set_option maxRecDepth 65536 in
theorem codeAtomLoaded_sub0728 {pl : LinkPlacement} :
    CodeAtomLoaded statesFromPbAtom pl ⊢ CodeAtomLoaded sub0728Atom (shiftStatesAt pl 0x728#64) :=
  statesCodeAtomLoaded_subslice (off := 0x728) (nw := 33) (by omega) rfl rfl
    (flatMap_leBytes32_len sub0728Words) (by decide) (by omega) (by decide)

@[expose] def sub2a20Words : List (BitVec 32) :=
  [0xf94303e8#32, 0xb100051f#32, 0x54000820#32, 0x3cca8380#32, 0xf90083e8#32, 0x911dc3e0#32, 0x395823e8#32,
   0xf9405f89#32, 0x910403e1#32, 0x3d804be0#32, 0x3cc91380#32, 0x390423e8#32, 0xf9405388#32, 0xf9009be9#32,
   0x91002be9#32, 0x3c8ff120#32, 0xf9008fe8#32]
@[expose] def sub2a20Atom : CodeAtom :=
  { id := { unit := "_spqr_sub2a20", idx := 0 }, align := 4,
    bytes := sub2a20Words.flatMap leBytes32, relocs := [] }
set_option maxRecDepth 65536 in
theorem codeAtomLoaded_sub2a20 {pl : LinkPlacement} :
    CodeAtomLoaded statesFromPbAtom pl ⊢ CodeAtomLoaded sub2a20Atom (shiftStatesAt pl 0x2a20#64) :=
  statesCodeAtomLoaded_subslice (off := 0x2a20) (nw := 17) (by omega) rfl rfl
    (flatMap_leBytes32_len sub2a20Words) (by decide) (by omega) (by decide)

/-! ## 2. Pure Byte/Slice Copy Lemmas -/

theorem merge_pts_off {base : BitVec 64} {o1 o2 n1 n2 : Nat} (b1 b2 : List (BitVec 8))
    (hb1 : b1.length = n1) (hb2 : b2.length = n2)
    (ho : o1 + n1 = o2 := by decide) (h64 : n1 + n2 ≤ 2 ^ 64 := by decide) :
    (ptsTo (base + BitVec.ofNat 64 o1) .full b1 ∗ ptsTo (base + BitVec.ofNat 64 o2) .full b2) =
      ptsTo (base + BitVec.ofNat 64 o1) .full (b1 ++ b2) := by
  have ha : (base + BitVec.ofNat 64 o1) + BitVec.ofNat 64 n1 = base + BitVec.ofNat 64 o2 := by
    subst ho; rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [ptsTo_append (by omega), hb1, ha]

theorem polyEncTag64_ne_two (enc : PolyEncoder) : (polyEncTag64 enc != 2#64) = true := by
  unfold polyEncTag64; cases enc.s <;> rfl

theorem polyEncTag64_trunc32 (enc : PolyEncoder) :
    (polyEncTag64 enc).truncate 32 = polyEncTag32 enc := by
  unfold polyEncTag64 polyEncTag32; cases enc.s <;> rfl

theorem byte_getD_readSlice1 (bs : List (BitVec 8)) (off : Nat) (h : off + 1 ≤ bs.length) :
    [(readSlice bs off 1).getD 0 0#8] = readSlice bs off 1 := by
  have hl : (readSlice bs off 1).length = 1 := readSlice_length h
  rcases hr : readSlice bs off 1 with _ | ⟨b0, _ | _⟩ <;> simp [hr] at hl ⊢

theorem leBytes32_zext32_getD0 (b : BitVec 8) :
    (leBytes32 (b.zeroExtend 32)).getD 0 0#8 = b := by
  have htr : (b.zeroExtend 32).extractLsb' 0 8 = b := by
    ext i hi; have h32 : i < 32 := by omega
    simp [BitVec.zeroExtend, hi, h32]
  dsimp only [leBytes32, List.getD]; simp only [List.getElem?_cons_zero, Option.getD_some, htr]

theorem src48_slices_eq (src48 : List (BitVec 8)) (h : src48.length = 48) :
    [(readSlice src48 0 1).getD 0 0#8] ++ ((readSlice src48 1 16).take 15 ++ readSlice src48 16 8) ++
      readSlice src48 24 16 ++ readSlice src48 40 8 = src48 := by
  have ht15 : (readSlice src48 1 16).take 15 = readSlice src48 1 15 := by
    unfold readSlice; simp [List.take_take]
  rw [byte_getD_readSlice1 src48 0 (by omega), ht15,
    readSlice_adj_append src48 1 15 8 (by omega), readSlice_adj_append src48 0 1 23 (by omega),
    readSlice_adj_append src48 0 24 16 (by omega), readSlice_adj_append src48 0 40 8 (by omega)]
  unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq h)]

theorem ws_u24_mid8 (u24 b0 b1_16 : List (BitVec 8))
    (hu24 : u24.length = 24) (hb0 : b0.length = 1) (hb1 : b1_16.length = 16) :
    readSlice (writeSlice (writeSlice u24 0 b0) 1 b1_16) 8 8 = readSlice b1_16 7 8 := by
  set s1 := writeSlice u24 0 b0
  have _ := hu24
  have hs1_t1 : s1.take 1 = b0 := by
    dsimp only [s1, writeSlice]
    rw [List.take_zero, List.nil_append, List.take_append_of_le_length (Nat.le_of_eq hb0.symm),
      List.take_of_length_le (Nat.le_of_eq hb0)]
  have hs2 : writeSlice s1 1 b1_16 = b0 ++ (b1_16 ++ s1.drop 17) := by
    dsimp only [writeSlice]; rw [hs1_t1, hb1, List.append_assoc]
  rw [hs2]; unfold readSlice
  rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hb0]; decide), List.nil_append,
    show 8 - b0.length = 7 by omega,
    List.drop_append_of_le_length (by rw [hb1]; decide),
    List.take_append_of_le_length (by simp [List.length_drop, hb1])]

theorem ws_u24_full (u24 b0 b1_16 b16_8 : List (BitVec 8))
    (hu24 : u24.length = 24) (hb0 : b0.length = 1) (hb1 : b1_16.length = 16)
    (hb16 : b16_8.length = 8) :
    writeSlice (writeSlice (writeSlice u24 0 b0) 1 b1_16) 16 b16_8 =
      b0 ++ b1_16.take 15 ++ b16_8 := by
  set s1 := writeSlice u24 0 b0
  have hs1_len : s1.length = 24 := by dsimp only [s1]; rw [writeSlice_length (by omega), hu24]
  set s2 := writeSlice s1 1 b1_16
  have hs2_len : s2.length = 24 := by dsimp only [s2]; rw [writeSlice_length (by omega), hs1_len]
  have hs1_t1 : s1.take 1 = b0 := by
    dsimp only [s1, writeSlice]
    rw [List.take_zero, List.nil_append, List.take_append_of_le_length (Nat.le_of_eq hb0.symm),
      List.take_of_length_le (Nat.le_of_eq hb0)]
  have hs2_t16 : s2.take 16 = b0 ++ b1_16.take 15 := by
    dsimp only [s2, writeSlice]
    rw [hs1_t1, hb1, List.append_assoc, List.take_append,
      List.take_of_length_le (by rw [hb0]; decide),
      show 16 - b0.length = 15 by omega, List.take_append_of_le_length (by rw [hb1]; decide)]
  dsimp only [writeSlice]
  rw [hs2_t16, hb16, List.drop_eq_nil_of_le (by omega), List.append_nil]

theorem readSlice_mid {xs ys zs : List (BitVec 8)} {off len : Nat}
    (hxs : xs.length = off) (hys : ys.length = len) :
    readSlice (xs ++ ys ++ zs) off len = ys := by
  unfold readSlice
  rw [List.append_assoc, ← hxs, List.drop_left, ← hys, List.take_left]

theorem readSlice_end {xs ys : List (BitVec 8)} {off len : Nat}
    (hxs : xs.length = off) (hys : ys.length = len) :
    readSlice (xs ++ ys) off len = ys := by
  simpa using readSlice_mid (zs := []) hxs hys

theorem merge_copy_580 (sp0 : BitVec 64) (ucBytes : List (BitVec 8)) (h128 : ucBytes.length = 128) :
    (ptsTo (sp0 + 0x580#64) .full (leBytes128 (word128OfBytesLE (readSlice ucBytes 0x00 16) 0)) ∗
      ptsTo (sp0 + 0x590#64) .full (leBytes128 (word128OfBytesLE (readSlice ucBytes 0x10 16) 0)) ∗
      ptsTo (sp0 + 0x5a0#64) .full (leBytes128 (word128OfBytesLE (readSlice ucBytes 0x20 16) 0)) ∗
      ptsTo (sp0 + 0x5b0#64) .full (leBytes128 (word128OfBytesLE (readSlice ucBytes 0x30 16) 0)) ∗
      ptsTo (sp0 + 0x5c0#64) .full (leBytes128 (word128OfBytesLE (readSlice ucBytes 0x40 16) 0)) ∗
      ptsTo (sp0 + 0x5d0#64) .full (leBytes128 (word128OfBytesLE (readSlice ucBytes 0x50 16) 0)) ∗
      ptsTo (sp0 + 0x5e0#64) .full (leBytes128 (word128OfBytesLE (readSlice ucBytes 0x60 16) 0)) ∗
      ptsTo (sp0 + 0x5f0#64) .full (leBytes128 (word128OfBytesLE (readSlice ucBytes 0x70 16) 0))) =
      ptsTo (sp0 + 0x580#64) .full ucBytes := by
  have h00 : (readSlice ucBytes 0x00 16).length = 16 := readSlice_length (by omega)
  have h10 : (readSlice ucBytes 0x10 16).length = 16 := readSlice_length (by omega)
  have h20 : (readSlice ucBytes 0x20 16).length = 16 := readSlice_length (by omega)
  have h30 : (readSlice ucBytes 0x30 16).length = 16 := readSlice_length (by omega)
  have h40 : (readSlice ucBytes 0x40 16).length = 16 := readSlice_length (by omega)
  have h50 : (readSlice ucBytes 0x50 16).length = 16 := readSlice_length (by omega)
  have h60 : (readSlice ucBytes 0x60 16).length = 16 := readSlice_length (by omega)
  have h70 : (readSlice ucBytes 0x70 16).length = 16 := readSlice_length (by omega)
  rw [leBytes128_word128_readSlice16 ucBytes 0x00 (by omega),
    leBytes128_word128_readSlice16 ucBytes 0x10 (by omega),
    leBytes128_word128_readSlice16 ucBytes 0x20 (by omega),
    leBytes128_word128_readSlice16 ucBytes 0x30 (by omega),
    leBytes128_word128_readSlice16 ucBytes 0x40 (by omega),
    leBytes128_word128_readSlice16 ucBytes 0x50 (by omega),
    leBytes128_word128_readSlice16 ucBytes 0x60 (by omega),
    leBytes128_word128_readSlice16 ucBytes 0x70 (by omega)]
  change (ptsTo (sp0 + BitVec.ofNat 64 0x580) .full _ ∗ ptsTo (sp0 + BitVec.ofNat 64 0x590) .full _ ∗
    ptsTo (sp0 + BitVec.ofNat 64 0x5a0) .full _ ∗ ptsTo (sp0 + BitVec.ofNat 64 0x5b0) .full _ ∗
    ptsTo (sp0 + BitVec.ofNat 64 0x5c0) .full _ ∗ ptsTo (sp0 + BitVec.ofNat 64 0x5d0) .full _ ∗
    ptsTo (sp0 + BitVec.ofNat 64 0x5e0) .full _ ∗ ptsTo (sp0 + BitVec.ofNat 64 0x5f0) .full _) = _
  simp only [← sepConj_assoc]
  rw [merge_pts_off (o1 := 0x580) (o2 := 0x590) (n1 := 16) (n2 := 16) _ _ h00 h10,
    merge_pts_off (o1 := 0x580) (o2 := 0x5a0) (n1 := 32) (n2 := 16) _ _ (by simp [h00, h10]) h20,
    merge_pts_off (o1 := 0x580) (o2 := 0x5b0) (n1 := 48) (n2 := 16) _ _ (by simp [h00, h10, h20]) h30,
    merge_pts_off (o1 := 0x580) (o2 := 0x5c0) (n1 := 64) (n2 := 16) _ _ (by simp [h00, h10, h20, h30]) h40,
    merge_pts_off (o1 := 0x580) (o2 := 0x5d0) (n1 := 80) (n2 := 16) _ _ (by simp [h00, h10, h20, h30, h40]) h50,
    merge_pts_off (o1 := 0x580) (o2 := 0x5e0) (n1 := 96) (n2 := 16) _ _ (by simp [h00, h10, h20, h30, h40, h50]) h60,
    merge_pts_off (o1 := 0x580) (o2 := 0x5f0) (n1 := 112) (n2 := 16) _ _ (by simp [h00, h10, h20, h30, h40, h50, h60]) h70]
  simp only [List.append_assoc]
  rw [readSlice_adj_append ucBytes 0x60 16 16 (by omega),
    readSlice_adj_append ucBytes 0x50 16 32 (by omega),
    readSlice_adj_append ucBytes 0x40 16 48 (by omega),
    readSlice_adj_append ucBytes 0x30 16 64 (by omega),
    readSlice_adj_append ucBytes 0x20 16 80 (by omega),
    readSlice_adj_append ucBytes 0x10 16 96 (by omega),
    readSlice_adj_append ucBytes 0x00 16 112 (by omega)]
  unfold readSlice; rw [List.drop_zero, List.take_of_length_le (Nat.le_of_eq h128)]

theorem merge_copy_600 (sp0 : BitVec 64) (hsp0 : sp0.toNat + 0x980 ≤ 2 ^ 64)
    (wEnc : BitVec 64) (src48 : List (BitVec 8)) (h48 : src48.length = 48) :
    let encBytes := leBytes64 wEnc ++ src48
    (ptsTo (sp0 + 0x600#64) .full (leBytes128 (word128OfBytesLE (readSlice encBytes 0x00 16) 0)) ∗
      ptsTo (sp0 + 0x610#64) .full (leBytes128 (word128OfBytesLE (readSlice encBytes 0x10 16) 0)) ∗
      ptsTo (sp0 + 0x620#64) .full (leBytes128 (word128OfBytesLE (readSlice encBytes 0x20 16) 0)) ∗
      ptsToU64 (sp0 + 0x630#64) .full (word64OfBytesLE (readSlice encBytes 0x30 8) 0)) =
      (ptsToU64 (sp0 + 0x600#64) .full wEnc ∗ ptsTo (sp0 + 0x608#64) .full src48) := by
  intro encBytes
  have h56 : encBytes.length = 56 := by simp [encBytes, h48]
  have h600_bnd : (sp0 + 0x600#64).toNat + 56 ≤ 2 ^ 64 := add_ofNat_bound hsp0 (by decide)
  have h00 : (readSlice encBytes 0x00 16).length = 16 := readSlice_length (by omega)
  have h10 : (readSlice encBytes 0x10 16).length = 16 := readSlice_length (by omega)
  have h20 : (readSlice encBytes 0x20 16).length = 16 := readSlice_length (by omega)
  have h30 : (readSlice encBytes 0x30 8).length = 8 := readSlice_length (by omega)
  rw [leBytes128_word128_readSlice16 encBytes 0x00 (by omega),
    leBytes128_word128_readSlice16 encBytes 0x10 (by omega),
    leBytes128_word128_readSlice16 encBytes 0x20 (by omega)]
  change (ptsTo (sp0 + BitVec.ofNat 64 0x600) .full _ ∗ ptsTo (sp0 + BitVec.ofNat 64 0x610) .full _ ∗
    ptsTo (sp0 + BitVec.ofNat 64 0x620) .full _ ∗
    ptsTo (sp0 + BitVec.ofNat 64 0x630) .full (leBytes64 (word64OfBytesLE (readSlice encBytes 0x30 8) 0))) = _
  rw [leBytes64_word64_readSlice8 encBytes 0x30 (by omega)]
  simp only [← sepConj_assoc]
  rw [merge_pts_off (o1 := 0x600) (o2 := 0x610) (n1 := 16) (n2 := 16) _ _ h00 h10,
    merge_pts_off (o1 := 0x600) (o2 := 0x620) (n1 := 32) (n2 := 16) _ _ (by simp [h00, h10]) h20,
    merge_pts_off (o1 := 0x600) (o2 := 0x630) (n1 := 48) (n2 := 8) _ _ (by simp [h00, h10, h20]) h30]
  simp only [List.append_assoc]
  rw [readSlice_adj_append encBytes 0x20 16 8 (by omega),
    readSlice_adj_append encBytes 0x10 16 24 (by omega),
    readSlice_adj_append encBytes 0x00 16 40 (by omega)]
  have hall : readSlice encBytes 0 56 = leBytes64 wEnc ++ src48 := by
    unfold readSlice; rw [List.drop_zero, List.take_of_length_le (Nat.le_of_eq h56)]
  rw [hall]
  change ptsTo (sp0 + 0x600#64) .full (leBytes64 wEnc ++ src48) = _
  rw [ptsTo_append (by simp [h48]), leBytes64_length,
    show (sp0 + 0x600#64) + 8#64 = sp0 + 0x608#64 by rw [BitVec.add_assoc]; rfl]; rfl

/-! ## 3. Unpacked `OptPolyEncoderPBOwn` & `UnchunkedCt1SentEkReceivedPBOwn` Helpers -/

@[expose] def OptEncHeap (block : BitVec 64 → Nat → SepProp)
    (opt : Option PolynomialEncoder) (wEnc : BitVec 64) (src48 : List (BitVec 8)) : SepProp :=
  match opt with
  | none => ⌜wEnc = vecNoneNicheWord⌝
  | some epb => ∃ₛ cap0 : Nat,
      ⌜cap0 < 2 ^ 63 ∧ wEnc = BitVec.ofNat 64 cap0⌝ ∗
      ProtoPolyEncHeap block (pbToProtoPolyEncoder epb) cap0 (src48.take 44)

theorem unpack_optPolyEncPB (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (opt : Option PolynomialEncoder) :
    OptPolyEncoderPBOwn block ptr .full opt ⊢
      ∃ₛ wEnc : BitVec 64, ∃ₛ src48 : List (BitVec 8),
        ⌜ptr.toNat + 0x38 ≤ 2 ^ 64 ∧ src48.length = 48⌝ ∗
        ptsToU64 ptr .full wEnc ∗ ptsTo (ptr + 8#64) .full src48 ∗ OptEncHeap block opt wEnc src48 := by
  cases opt with
  | none =>
    dsimp only [OptPolyEncoderPBOwn, OptEncHeap]
    apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro ⟨hbnd, htail⟩
    refine Entails.trans ?_ (sepExists_intro _ vecNoneNicheWord)
    refine Entails.trans ?_ (sepExists_intro _ tail)
    have hp : emp ⊢ (⌜vecNoneNicheWord = vecNoneNicheWord⌝ : SepProp) := Carbon.pure_intro rfl
    refine pure_sepConj_intro_left ⟨hbnd, htail⟩ ?_
    sep_rw [← Carbon.sepConj_emp (ptsTo (ptr + 8#64) .full tail)]
    sep_rw [hp]; sep_perm
  | some epb =>
    dsimp only [OptPolyEncoderPBOwn, PolynomialEncoderPBOwn, OptEncHeap]
    refine Entails.trans (unpack_protoPolyEncoderOwn block ptr (pbToProtoPolyEncoder epb)) ?_
    apply sepExists_elim; intro cap0; apply sepExists_elim; intro mid44; apply sepExists_elim; intro pad4
    apply pure_sepConj_elim_left; intro ⟨hbnd, hc0, hmid, hpad⟩
    have hm : ptsTo (ptr + 8#64) .full (mid44 ++ pad4) =
        (ptsTo (ptr + 8#64) .full mid44 ∗ ptsTo (ptr + 0x34#64) .full pad4) := by
      rw [ptsTo_append (by simp [hmid, hpad]), hmid,
        show (ptr + 8#64) + BitVec.ofNat 64 44 = ptr + 0x34#64 by rw [BitVec.add_assoc]; rfl]
    have htake : (mid44 ++ pad4).take 44 = mid44 := by
      rw [List.take_append_of_le_length (Nat.le_of_eq hmid.symm), List.take_of_length_le (Nat.le_of_eq hmid)]
    refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 cap0))
    refine Entails.trans ?_ (sepExists_intro _ (mid44 ++ pad4))
    rw [htake, hm]; refine pure_sepConj_intro_left ⟨hbnd, by simp [hmid, hpad]⟩ ?_
    refine Entails.trans (show _ ⊢ ptsToU64 ptr .full (BitVec.ofNat 64 cap0) ∗
      (ptsTo (ptr + 8#64) .full mid44 ∗ ptsTo (ptr + 0x34#64) .full pad4) ∗
      ProtoPolyEncHeap block (pbToProtoPolyEncoder epb) cap0 mid44 by sep_perm) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ cap0)
    exact pure_sepConj_intro_left ⟨hc0, rfl⟩ Entails.rfl

theorem repack_optPolyEnc_some (block : BitVec 64 → Nat → SepProp)
    (dst : BitVec 64) (epb : PolynomialEncoder) (wEnc : BitVec 64) (src48 : List (BitVec 8))
    (hdst : dst.toNat + 0x38 ≤ 2 ^ 64) (h48 : src48.length = 48) :
    (ptsToU64 dst .full wEnc ∗ ptsTo (dst + 8#64) .full src48 ∗
      OptEncHeap block (some epb) wEnc src48) ⊢
      ProtoPolyEncoderOwn block dst .full (pbToProtoPolyEncoder epb) := by
  dsimp only [OptEncHeap]; conv_lhs => simp only [pure_sepConj_eq_exists, sepExists_sepConj_right]
  apply sepExists_elim; intro cap0; apply sepExists_elim; intro ⟨_, hwEnc⟩; subst hwEnc
  have hsp : src48 = src48.take 44 ++ src48.drop 44 := (List.take_append_drop 44 src48).symm
  have ht44 : (src48.take 44).length = 44 := by simp [List.length_take, h48]
  have hd4 : (src48.drop 44).length = 4 := by simp [List.length_drop, h48]
  conv in ptsTo (dst + 8#64) .full src48 => rw [hsp]
  rw [ptsTo_append (by simp [ht44, hd4]), ht44,
    show (dst + 8#64) + BitVec.ofNat 64 44 = dst + 0x34#64 by rw [BitVec.add_assoc]; rfl]
  refine Entails.trans (show _ ⊢ ptsToU64 dst .full (BitVec.ofNat 64 cap0) ∗
    ptsTo (dst + 8#64) .full (src48.take 44) ∗ ptsTo (dst + 0x34#64) .full (src48.drop 44) ∗
    ProtoPolyEncHeap block (pbToProtoPolyEncoder epb) cap0 (src48.take 44) by sep_perm) ?_
  exact repack_protoPolyEncoderOwn block dst (pbToProtoPolyEncoder epb) cap0
    (src48.take 44) (src48.drop 44) hdst hd4

structure VecProps (ptr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) : Prop where
  hle  : bs.length ≤ cap
  hc63 : cap < 2 ^ 63
  hne  : ptr ≠ 0#64
  hbnd : ptr.toNat + cap ≤ 2 ^ 64

abbrev IteBuf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) : SepProp :=
  if cap = 0 then emp
  else ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ m.Block ptr cap

@[expose] def OptAuthHeap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (opt : Option ProtoAuthenticator)
    (w0 w1 w2 w3 w4 w5 : BitVec 64) : SepProp :=
  match opt with
  | none => ⌜w0 = vecNoneNicheWord⌝
  | some a =>
    ∃ₛ capRk : Nat, ∃ₛ capMk : Nat,
      ⌜VecProps w1 a.rootKey capRk ∧ VecProps w4 a.macKey capMk ∧
        w0 = BitVec.ofNat 64 capRk ∧ w2 = BitVec.ofNat 64 a.rootKey.length ∧
        w3 = BitVec.ofNat 64 capMk ∧ w5 = BitVec.ofNat 64 a.macKey.length⌝ ∗
      IteBuf m w1 a.rootKey capRk ∗ IteBuf m w4 a.macKey capMk

structure UcRaw where
  capEs  : Nat
  ptrEs  : BitVec 64
  capEk  : Nat
  ptrEk  : BitVec 64
  capCt1 : Nat
  ptrCt1 : BitVec 64
  w0     : BitVec 64
  w1     : BitVec 64
  w2     : BitVec 64
  w3     : BitVec 64
  w4     : BitVec 64
  w5     : BitVec 64

structure UcRawProps (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) : Prop where
  ves  : VecProps r.ptrEs u.es r.capEs
  vek  : VecProps r.ptrEk u.ek r.capEk
  vct1 : VecProps r.ptrCt1 u.ct1 r.capCt1

@[expose] def UcRaw.bytes (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) : List (BitVec 8) :=
  leBytes64 (BitVec.ofNat 64 r.capEs) ++ leBytes64 r.ptrEs ++ leBytes64 (BitVec.ofNat 64 u.es.length) ++
  leBytes64 (BitVec.ofNat 64 r.capEk) ++ leBytes64 r.ptrEk ++ leBytes64 (BitVec.ofNat 64 u.ek.length) ++
  leBytes64 (BitVec.ofNat 64 r.capCt1) ++ leBytes64 r.ptrCt1 ++ leBytes64 (BitVec.ofNat 64 u.ct1.length) ++
  leBytes64 r.w0 ++ leBytes64 r.w1 ++ leBytes64 r.w2 ++
  leBytes64 r.w3 ++ leBytes64 r.w4 ++ leBytes64 r.w5 ++ leBytes64 u.epoch

theorem UcRaw.bytes_len (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) :
    (r.bytes u).length = 128 := by
  simp [UcRaw.bytes]

@[expose] def UcRaw.Slots (ptr : BitVec 64) (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) :
    SepProp :=
  ptsToU64 ptr .full (BitVec.ofNat 64 r.capEs) ∗
  ptsToU64 (ptr + 0x08#64) .full r.ptrEs ∗
  ptsToU64 (ptr + 0x10#64) .full (BitVec.ofNat 64 u.es.length) ∗
  ptsToU64 (ptr + 0x18#64) .full (BitVec.ofNat 64 r.capEk) ∗
  ptsToU64 (ptr + 0x20#64) .full r.ptrEk ∗
  ptsToU64 (ptr + 0x28#64) .full (BitVec.ofNat 64 u.ek.length) ∗
  ptsToU64 (ptr + 0x30#64) .full (BitVec.ofNat 64 r.capCt1) ∗
  ptsToU64 (ptr + 0x38#64) .full r.ptrCt1 ∗
  ptsToU64 (ptr + 0x40#64) .full (BitVec.ofNat 64 u.ct1.length) ∗
  ptsToU64 (ptr + 0x48#64) .full r.w0 ∗
  ptsToU64 (ptr + 0x50#64) .full r.w1 ∗
  ptsToU64 (ptr + 0x58#64) .full r.w2 ∗
  ptsToU64 (ptr + 0x60#64) .full r.w3 ∗
  ptsToU64 (ptr + 0x68#64) .full r.w4 ∗
  ptsToU64 (ptr + 0x70#64) .full r.w5 ∗
  ptsToU64 (ptr + 0x78#64) .full u.epoch

@[expose] def UcRaw.Heap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) : SepProp :=
  IteBuf m r.ptrEs u.es r.capEs ∗
  IteBuf m r.ptrEk u.ek r.capEk ∗
  IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗
  OptAuthHeap m u.auth r.w0 r.w1 r.w2 r.w3 r.w4 r.w5

theorem ucSlots_eq_bytes (ptr : BitVec 64) (hptr : ptr.toNat + 0x80 ≤ 2 ^ 64)
    (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) :
    r.Slots ptr u = ptsTo ptr .full (r.bytes u) := by
  dsimp only [UcRaw.Slots, UcRaw.bytes, ptsToU64]
  have hp0 : ptsTo ptr = ptsTo (ptr + BitVec.ofNat 64 0x00) := by rw [BitVec.add_zero]
  rw [hp0]
  simp only [List.append_assoc, ← sepConj_assoc]
  have _ := hptr
  rw [merge_pts_off (o1 := 0x00) (o2 := 0x08) (n1 := 8) (n2 := 8) _ _ (by simp) (by simp),
    merge_pts_off (o1 := 0x00) (o2 := 0x10) (n1 := 16) (n2 := 8) _ _ (by simp) (by simp),
    merge_pts_off (o1 := 0x00) (o2 := 0x18) (n1 := 24) (n2 := 8) _ _ (by simp) (by simp),
    merge_pts_off (o1 := 0x00) (o2 := 0x20) (n1 := 32) (n2 := 8) _ _ (by simp) (by simp),
    merge_pts_off (o1 := 0x00) (o2 := 0x28) (n1 := 40) (n2 := 8) _ _ (by simp) (by simp),
    merge_pts_off (o1 := 0x00) (o2 := 0x30) (n1 := 48) (n2 := 8) _ _ (by simp) (by simp),
    merge_pts_off (o1 := 0x00) (o2 := 0x38) (n1 := 56) (n2 := 8) _ _ (by simp) (by simp),
    merge_pts_off (o1 := 0x00) (o2 := 0x40) (n1 := 64) (n2 := 8) _ _ (by simp) (by simp),
    merge_pts_off (o1 := 0x00) (o2 := 0x48) (n1 := 72) (n2 := 8) _ _ (by simp) (by simp),
    merge_pts_off (o1 := 0x00) (o2 := 0x50) (n1 := 80) (n2 := 8) _ _ (by simp) (by simp),
    merge_pts_off (o1 := 0x00) (o2 := 0x58) (n1 := 88) (n2 := 8) _ _ (by simp) (by simp),
    merge_pts_off (o1 := 0x00) (o2 := 0x60) (n1 := 96) (n2 := 8) _ _ (by simp) (by simp),
    merge_pts_off (o1 := 0x00) (o2 := 0x68) (n1 := 104) (n2 := 8) _ _ (by simp) (by simp),
    merge_pts_off (o1 := 0x00) (o2 := 0x70) (n1 := 112) (n2 := 8) _ _ (by simp) (by simp),
    merge_pts_off (o1 := 0x00) (o2 := 0x78) (n1 := 120) (n2 := 8) _ _ (by simp) (by simp)]
  simp only [List.append_assoc]

theorem forget_ucSlots (ptr : BitVec 64) (hptr : ptr.toNat + 0x80 ≤ 2 ^ 64)
    (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) :
    r.Slots ptr u ⊢ |==> ptsToUninit ptr 0x80 := by
  rw [ucSlots_eq_bytes ptr hptr u r]
  simpa [r.bytes_len u] using ptsTo_uninit_of_full ptr (r.bytes u)

private theorem ptsTo_40_to_5u64 (ptr : BitVec 64) (bs : List (BitVec 8))
    (_hbnd : ptr.toNat + 40 ≤ 2 ^ 64) (hlen : bs.length = 40) :
    ptsTo ptr .full bs =
      (ptsToU64 ptr .full (word64OfBytesLE (readSlice bs 0 8) 0) ∗
        ptsToU64 (ptr + 8#64) .full (word64OfBytesLE (readSlice bs 8 8) 0) ∗
        ptsToU64 (ptr + 16#64) .full (word64OfBytesLE (readSlice bs 16 8) 0) ∗
        ptsToU64 (ptr + 24#64) .full (word64OfBytesLE (readSlice bs 24 8) 0) ∗
        ptsToU64 (ptr + 32#64) .full (word64OfBytesLE (readSlice bs 32 8) 0)) := by
  have hbs : bs = readSlice bs 0 8 ++ (readSlice bs 8 8 ++
      (readSlice bs 16 8 ++ (readSlice bs 24 8 ++ readSlice bs 32 8))) := by
    rw [readSlice_adj_append bs 24 8 8 (by omega), readSlice_adj_append bs 16 8 16 (by omega),
      readSlice_adj_append bs 8 8 24 (by omega), readSlice_adj_append bs 0 8 32 (by omega)]
    unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq hlen)]
  have hl0 : (readSlice bs 0 8).length = 8 := readSlice_length (by omega)
  have hl8 : (readSlice bs 8 8).length = 8 := readSlice_length (by omega)
  have hl16 : (readSlice bs 16 8).length = 8 := readSlice_length (by omega)
  have hl24 : (readSlice bs 24 8).length = 8 := readSlice_length (by omega)
  have hl32 : (readSlice bs 32 8).length = 8 := readSlice_length (by omega)
  conv_lhs => rw [hbs]
  rw [ptsTo_append (by simp [hl0, hl8, hl16, hl24, hl32]), hl0,
    ptsTo_append (by simp [hl8, hl16, hl24, hl32]), hl8,
    ptsTo_append (by simp [hl16, hl24, hl32]), hl16,
    ptsTo_append (by simp [hl24, hl32]), hl24]
  dsimp only [ptsToU64]
  rw [leBytes64_word64_readSlice8 bs 0 (by omega), leBytes64_word64_readSlice8 bs 8 (by omega),
    leBytes64_word64_readSlice8 bs 16 (by omega), leBytes64_word64_readSlice8 bs 24 (by omega),
    leBytes64_word64_readSlice8 bs 32 (by omega)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]

private theorem open_optProtoAuth_6u64_in {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {state rest : SepProp} {post : BitVec 64 → SepProp}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (opt : Option ProtoAuthenticator)
    (hsplit : state ⊢ OptProtoAuthenticatorOwn m.Block ptr .full opt ∗ rest)
    (hk : ∀ w0 w1 w2 w3 w4 w5 : BitVec 64,
      Reaches onExit pc
        ((ptsToU64 ptr .full w0 ∗ ptsToU64 (ptr + 8#64) .full w1 ∗
          ptsToU64 (ptr + 16#64) .full w2 ∗ ptsToU64 (ptr + 24#64) .full w3 ∗
          ptsToU64 (ptr + 32#64) .full w4 ∗ ptsToU64 (ptr + 40#64) .full w5 ∗
          OptAuthHeap m opt w0 w1 w2 w3 w4 w5) ∗ rest) post) :
    Reaches onExit pc state post := by
  refine Reaches.mono_pre hsplit ?_
  rcases opt with _ | a
  · dsimp only [OptProtoAuthenticatorOwn, OptAuthHeap]
    simp only [sepExists_sepConj_left]
    refine Reaches.exists_left fun tail40 => Reaches.mono_pre
      (show _ ⊢ ⌜ptr.toNat + 0x30 ≤ 2 ^ 64 ∧ tail40.length = 40⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun ⟨hbnd, h40⟩ => ?_)
    have hp8 : (ptr + 8#64).toNat + 40 ≤ 2 ^ 64 := add_ofNat_bound hbnd (by decide)
    rw [ptsTo_40_to_5u64 (ptr + 8#64) tail40 hp8 h40]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    have hpure : emp ⊢ (⌜vecNoneNicheWord = vecNoneNicheWord⌝ : SepProp) := Carbon.pure_intro rfl
    refine Reaches.mono_pre ?_ (hk vecNoneNicheWord
      (word64OfBytesLE (readSlice tail40 0 8) 0)
      (word64OfBytesLE (readSlice tail40 8 8) 0)
      (word64OfBytesLE (readSlice tail40 16 8) 0)
      (word64OfBytesLE (readSlice tail40 24 8) 0)
      (word64OfBytesLE (readSlice tail40 32 8) 0))
    dsimp only [OptAuthHeap]
    sep_rw [← emp_sepConj (ptsToU64 ptr .full vecNoneNicheWord)]
    sep_rw [hpure]; sep_perm
  · dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn, OptAuthHeap]
    refine Reaches.mono_pre (show _ ⊢ ⌜ptr.toNat + 48 ≤ 2 ^ 64⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun _ => ?_)
    refine Reaches.mono_pre (show _ ⊢ SpqrByteVecOwn m.Block ptr .full a.rootKey ∗ _
        by sep_frame; exact Entails.rfl)
      (unpack_byteVec_front m ptr a.rootKey fun capRk ptrRk _ hrk_le hcrk63 hprk_ne hprk_bnd => ?_)
    refine Reaches.mono_pre (show _ ⊢ SpqrByteVecOwn m.Block (ptr + 24#64) .full a.macKey ∗ _
        by sep_frame; exact Entails.rfl)
      (unpack_byteVec_front m (ptr + 24#64) a.macKey fun capMk ptrMk _ hmk_le hcmk63 hpmk_ne hpmk_bnd => ?_)
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    have vrk : VecProps ptrRk a.rootKey capRk := ⟨hrk_le, hcrk63, hprk_ne, hprk_bnd⟩
    have vmk : VecProps ptrMk a.macKey capMk := ⟨hmk_le, hcmk63, hpmk_ne, hpmk_bnd⟩
    have hpackH : (IteBuf m ptrRk a.rootKey capRk ∗ IteBuf m ptrMk a.macKey capMk) ⊢
        ∃ₛ crk : Nat, ∃ₛ cmk : Nat,
          ⌜VecProps ptrRk a.rootKey crk ∧ VecProps ptrMk a.macKey cmk ∧
            BitVec.ofNat 64 capRk = BitVec.ofNat 64 crk ∧
            BitVec.ofNat 64 a.rootKey.length = BitVec.ofNat 64 a.rootKey.length ∧
            BitVec.ofNat 64 capMk = BitVec.ofNat 64 cmk ∧
            BitVec.ofNat 64 a.macKey.length = BitVec.ofNat 64 a.macKey.length⌝ ∗
          IteBuf m ptrRk a.rootKey crk ∗ IteBuf m ptrMk a.macKey cmk := by
      refine Entails.trans ?_ (sepExists_intro _ capRk)
      refine Entails.trans ?_ (sepExists_intro _ capMk)
      exact pure_sepConj_intro_left ⟨vrk, vmk, rfl, rfl, rfl, rfl⟩ Entails.rfl
    refine Reaches.mono_pre ?_ (hk (BitVec.ofNat 64 capRk) ptrRk
      (BitVec.ofNat 64 a.rootKey.length) (BitVec.ofNat 64 capMk) ptrMk
      (BitVec.ofNat 64 a.macKey.length))
    dsimp only [OptAuthHeap]
    refine Entails.trans (show _ ⊢
      (ptsToU64 ptr .full (BitVec.ofNat 64 capRk) ∗
        ptsToU64 (ptr + 8#64) .full ptrRk ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 a.rootKey.length) ∗
        ptsToU64 (ptr + 24#64) .full (BitVec.ofNat 64 capMk) ∗
        ptsToU64 (ptr + 32#64) .full ptrMk ∗
        ptsToU64 (ptr + 40#64) .full (BitVec.ofNat 64 a.macKey.length)) ∗
      (IteBuf m ptrRk a.rootKey capRk ∗ IteBuf m ptrMk a.macKey capMk) ∗ rest by
      dsimp only [IteBuf]; sep_perm) ?_
    sep_rw [hpackH]; sep_perm

theorem open_ucPB_in {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {state rest : SepProp} {post : BitVec 64 → SepProp}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (u : V1State.Unchunked.Ct1SentEkReceived)
    (hsplit : state ⊢ UnchunkedCt1SentEkReceivedPBOwn m.Block ptr .full u ∗ rest)
    (hk : ∀ r : UcRaw, UcRawProps u r →
      Reaches onExit pc ((ptsTo ptr .full (r.bytes u) ∗ r.Heap m u) ∗ rest) post) :
    Reaches onExit pc state post := by
  refine Reaches.mono_pre hsplit ?_
  dsimp only [UnchunkedCt1SentEkReceivedPBOwn]
  refine Reaches.mono_pre (show _ ⊢ ⌜ptr.toNat + 0x80 ≤ 2 ^ 64⌝ ∗ _ by sep_frame; exact Entails.rfl)
    (Reaches.pure_left fun hptr => ?_)
  refine Reaches.mono_pre (show _ ⊢ SpqrByteVecOwn m.Block ptr .full u.es ∗ _
      by sep_frame; exact Entails.rfl)
    (unpack_byteVec_front m ptr u.es fun capEs ptrEs _ hes_le hces63 hpes_ne hpes_bnd => ?_)
  refine Reaches.mono_pre (show _ ⊢ SpqrByteVecOwn m.Block (ptr + 0x18#64) .full u.ek ∗ _
      by sep_frame; exact Entails.rfl)
    (unpack_byteVec_front m (ptr + 0x18#64) u.ek fun capEk ptrEk _ hek_le hcek63 hpek_ne hpek_bnd => ?_)
  refine Reaches.mono_pre (show _ ⊢ SpqrByteVecOwn m.Block (ptr + 0x30#64) .full u.ct1 ∗ _
      by sep_frame; exact Entails.rfl)
    (unpack_byteVec_front m (ptr + 0x30#64) u.ct1 fun capCt1 ptrCt1 _ hct1_le hcct163 hpct1_ne hpct1_bnd => ?_)
  refine open_optProtoAuth_6u64_in m (ptr + 0x48#64) u.auth (by sep_frame; exact Entails.rfl)
    fun w0 w1 w2 w3 w4 w5 => ?_
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  let r : UcRaw := ⟨capEs, ptrEs, capEk, ptrEk, capCt1, ptrCt1, w0, w1, w2, w3, w4, w5⟩
  have hprops : UcRawProps u r :=
    ⟨⟨hes_le, hces63, hpes_ne, hpes_bnd⟩, ⟨hek_le, hcek63, hpek_ne, hpek_bnd⟩, ⟨hct1_le, hcct163, hpct1_ne, hpct1_bnd⟩⟩
  refine Reaches.mono_pre ?_ (hk r hprops)
  rw [← ucSlots_eq_bytes ptr hptr u r]
  dsimp only [UcRaw.Slots, UcRaw.Heap, IteBuf, r]
  sep_perm

theorem repack_ucSlots_none {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw)
    (hptr : ptr.toNat + 0x80 ≤ 2 ^ 64) (hp : UcRawProps u r)
    (hnone : u.auth = none) (hw0 : r.w0 = vecNoneNicheWord) :
    (r.Slots ptr u ∗ r.Heap m u) ⊢ UnchunkedCt1SentEkReceivedPBOwn m.Block ptr .full u := by
  have hp0 : ptr.toNat + 24 ≤ 2 ^ 64 := by omega
  have hp18 : (ptr + 0x18#64).toNat + 24 ≤ 2 ^ 64 := add_ofNat_bound hptr (by decide)
  have hp30 : (ptr + 0x30#64).toNat + 24 ≤ 2 ^ 64 := add_ofNat_bound hptr (by decide)
  have hp48 : (ptr + 0x48#64).toNat + 0x30 ≤ 2 ^ 64 := add_ofNat_bound hptr (by decide)
  have hes := pack_byteVec_hdr m ptr u.es r.capEs r.ptrEs hp0 hp.ves.hle hp.ves.hc63 hp.ves.hne hp.ves.hbnd
  have hek := pack_byteVec_hdr m (ptr + 0x18#64) u.ek r.capEk r.ptrEk hp18 hp.vek.hle hp.vek.hc63 hp.vek.hne hp.vek.hbnd
  have hct1 := pack_byteVec_hdr m (ptr + 0x30#64) u.ct1 r.capCt1 r.ptrCt1 hp30 hp.vct1.hle hp.vct1.hc63 hp.vct1.hne hp.vct1.hbnd
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hes hek hct1
  let tail40 := leBytes64 r.w1 ++ leBytes64 r.w2 ++ leBytes64 r.w3 ++ leBytes64 r.w4 ++ leBytes64 r.w5
  have ht40 : tail40.length = 40 := by simp [tail40]
  have h5u : (ptsToU64 (ptr + 0x50#64) .full r.w1 ∗ ptsToU64 (ptr + 0x58#64) .full r.w2 ∗
      ptsToU64 (ptr + 0x60#64) .full r.w3 ∗ ptsToU64 (ptr + 0x68#64) .full r.w4 ∗
      ptsToU64 (ptr + 0x70#64) .full r.w5) =
      ptsTo (ptr + 0x50#64) .full tail40 := by
    dsimp only [ptsToU64, tail40]
    simp only [← sepConj_assoc]
    rw [merge_pts_off (o1 := 0x50) (o2 := 0x58) (n1 := 8) (n2 := 8) _ _ (by simp) (by simp),
      merge_pts_off (o1 := 0x50) (o2 := 0x60) (n1 := 16) (n2 := 8) _ _ (by simp) (by simp),
      merge_pts_off (o1 := 0x50) (o2 := 0x68) (n1 := 24) (n2 := 8) _ _ (by simp) (by simp),
      merge_pts_off (o1 := 0x50) (o2 := 0x70) (n1 := 32) (n2 := 8) _ _ (by simp) (by simp)]
  have hauth : (ptsToU64 (ptr + 0x48#64) .full vecNoneNicheWord ∗ ptsTo (ptr + 0x50#64) .full tail40) ⊢
      OptProtoAuthenticatorOwn m.Block (ptr + 0x48#64) .full none := by
    dsimp only [OptProtoAuthenticatorOwn]
    rw [show (ptr + 0x48#64) + 8#64 = ptr + 0x50#64 by rw [BitVec.add_assoc]; rfl]
    refine Entails.trans (pure_sepConj_intro_left ⟨hp48, ht40⟩ Entails.rfl)
      (sepExists_intro (fun tail => ⌜(ptr + 0x48#64).toNat + 0x30 ≤ 2 ^ 64 ∧ tail.length = 40⌝ ∗
        ptsToU64 (ptr + 0x48#64) .full vecNoneNicheWord ∗ ptsTo (ptr + 0x50#64) .full tail) tail40)
  dsimp only [UcRaw.Slots, UcRaw.Heap, OptAuthHeap, UnchunkedCt1SentEkReceivedPBOwn, IteBuf]
  rw [hnone, hw0]
  dsimp only
  refine Entails.trans (show _ ⊢ ⌜vecNoneNicheWord = vecNoneNicheWord⌝ ∗
    ((ptsToU64 ptr .full (BitVec.ofNat 64 r.capEs) ∗ ptsToU64 (ptr + 8#64) .full r.ptrEs ∗
        ptsToU64 (ptr + 0x10#64) .full (BitVec.ofNat 64 u.es.length) ∗
        (if r.capEs = 0 then emp else ptsTo r.ptrEs .full u.es ∗
          ptsToUninit (r.ptrEs + BitVec.ofNat 64 u.es.length) (r.capEs - u.es.length) ∗ m.Block r.ptrEs r.capEs)) ∗
      (ptsToU64 (ptr + 0x18#64) .full (BitVec.ofNat 64 r.capEk) ∗ ptsToU64 (ptr + 0x20#64) .full r.ptrEk ∗
        ptsToU64 (ptr + 0x28#64) .full (BitVec.ofNat 64 u.ek.length) ∗
        (if r.capEk = 0 then emp else ptsTo r.ptrEk .full u.ek ∗
          ptsToUninit (r.ptrEk + BitVec.ofNat 64 u.ek.length) (r.capEk - u.ek.length) ∗ m.Block r.ptrEk r.capEk)) ∗
      (ptsToU64 (ptr + 0x30#64) .full (BitVec.ofNat 64 r.capCt1) ∗ ptsToU64 (ptr + 0x38#64) .full r.ptrCt1 ∗
        ptsToU64 (ptr + 0x40#64) .full (BitVec.ofNat 64 u.ct1.length) ∗
        (if r.capCt1 = 0 then emp else ptsTo r.ptrCt1 .full u.ct1 ∗
          ptsToUninit (r.ptrCt1 + BitVec.ofNat 64 u.ct1.length) (r.capCt1 - u.ct1.length) ∗ m.Block r.ptrCt1 r.capCt1)) ∗
      (ptsToU64 (ptr + 0x48#64) .full vecNoneNicheWord ∗
        (ptsToU64 (ptr + 0x50#64) .full r.w1 ∗ ptsToU64 (ptr + 0x58#64) .full r.w2 ∗
          ptsToU64 (ptr + 0x60#64) .full r.w3 ∗ ptsToU64 (ptr + 0x68#64) .full r.w4 ∗
          ptsToU64 (ptr + 0x70#64) .full r.w5)) ∗
      ptsToU64 (ptr + 0x78#64) .full u.epoch) by sep_perm) ?_
  apply pure_sepConj_elim_left; intro _
  rw [h5u]; sep_rw [hes]; sep_rw [hek]; sep_rw [hct1]; sep_rw [hauth]
  refine pure_sepConj_intro_left hptr ?_
  sep_perm

/-! ## 4. Context Bundles & Shared `0x1060` Error Exit -/

structure Arm8Env {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 : MachineRegs) (pbPtr sretPtr : BitVec 64) (pb : V1State)
    (v : V1State.Chunked.EkReceivedCt1Sampled) (pa0 sa0 : Nat) : Prop where
  hpl   : SpqrStatesFromPbPlacement pl
  hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl
  hb    : ArmEntryBounds deps rb0 pbPtr sretPtr pb pa0 sa0
  hpb   : pb.innerState = some (.ekReceivedCt1Sampled v)

structure Arm8AuthEnv {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 : MachineRegs) (pbPtr sretPtr : BitVec 64) (pb : V1State)
    (v : V1State.Chunked.EkReceivedCt1Sampled) (u : V1State.Unchunked.Ct1SentEkReceived)
    (a : ProtoAuthenticator) (src48 : List (BitVec 8)) (pa0 sa0 : Nat) : Prop where
  env     : Arm8Env deps rb0 pbPtr sretPtr pb v pa0 sa0
  huc     : v.uc = some u
  hes_len : u.es.length = 2080
  hct_len : u.ct1.length = 960
  hek_len : u.ek.length = 1152
  hauth   : u.auth = some a
  hrk_max : a.rootKey.length ≤ MAX_MALLOC_REQ
  hmk_max : a.macKey.length ≤ MAX_MALLOC_REQ
  h48     : src48.length = 48

abbrev Arm8Goal {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 : MachineRegs) (pbPtr sretPtr : BitVec 64) (pb : V1State) (pa0 sa0 : Nat) :=
  StatesPostGoal F m rb0 pbPtr sretPtr pb pa0 sa0
    (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)

theorem arm8_err_1060 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.EkReceivedCt1Sampled} {pa0 sa0 : Nat}
    (e : Arm8Env deps rb0 pbPtr sretPtr pb v pa0 sa0) (rb : MachineRegs) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = 0#64)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1060#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa sa)
      (Arm8Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  have hcode := e.hcode
  have hrb : rb = { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr, x20 := 0#64 } := by
    cases rb; subst hsp hx19 hx20; rfl
  conv in regsOwn _ => rw [hrb]
  rw [ptsToUninit_add (addr := sretPtr) (m := 0x20) (n := 0x380) (by decide)]
  have hwit := spqrErrWitness_stateDecode vecNoneNicheWord rb.x21
  refine reaches_rw_in
    (Entails.trans (Entails.of_eq (emp_sepConj (ptsToUninit pbPtr 0xe0)).symm)
      (sepConj_mono_left _ hwit))
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x286c
  have hpack := pack_spqrErr_3u64 (sretPtr + 8#64) 0#64 vecNoneNicheWord rb.x21 .stateDecode
    (add_ofNat_bound e.hb.hsret_bnd (by decide))
  simp only [ptsTo_leBytes64_pair, BitVec.add_assoc] at hpack ⊢
  refine reaches_rw_in hpack (by sep_frame; exact Entails.rfl) ?_
  exact jump_join
    (exec_err_286c m rb0 _ pbPtr sretPtr pb .stateDecode pa0 sa0
      (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps) pa sa
      hcode e.hb.hsp0 e.hb.hsp980 e.hb.hsret_bnd herr (csStatesFrame_step hcsF _) rfl rfl rfl hpa hsa)
    (by sep_perm)

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm8a
