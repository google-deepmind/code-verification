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
# SPQR v1.6.0 `States::from_pb` Arm 10 Part A: Sub-Atoms, Pure Helpers, & Error Exits (`StatesFromPbArm10a`)

Proves reloc-free sub-atom slices, byte/bit reassembly lemmas, `OptPolyEncoderPBOwn` relocation, and
shared error exits (`0x07e8`, `0x1644`, `0x1c38`, `0x1c1c`, `0x1628`) for jump-table Arm `10`
(`ct2Sampled`) in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm10a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved emp ptsTo ptsToU32
  ptsToU64 ptsToUninit regsOwn StackBelow Reaches emp_sepConj sepConj_mono_right sepExists_intro
  sepExists_elim sepExists_sepConj_left sepExists_sepConj_right pure_sepConj_intro_left
  pure_sepConj_elim_left ptsTo_append)
open Carbon.Pure (readSlice writeSlice readSlice_length)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator PolyEncoder PolynomialEncoder V1State
  States pbToProtoPolyEncoder spqrPolyApi spqrAuthApi)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord ProtoPolyEncoderOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptPolyEncoderPBOwn PolynomialEncoderPBOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (dropGlueSpec_frameX16 dropGlueSpec_frameX30)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (statesFromPbAtom SpqrStatesFromPbPlacement
  SpqrStatesFromPbDeps freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_ok leBytes64_inj add_ofNat_bound ofNat64_ne_nicheMinus1)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (pure_sepConj_eq_exists reaches_bupd_in
  reaches_rw_in reaches_merge_uninit_in forget_u64 forget_optNiche_none cbz_zero_of_lt cbz_ne_zero
  cbnz_zero_of_lt cbnz_ne_zero cmn_minus1_beq_iff jump_join)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (statesFromPbPhysNeed statesFromPbSlotsNeed
  statesSubStackNeed CsStatesFrame StatesCalleeSavedSlots StatesPostGoal spqrErrWitness_stateDecode
  csStatesFrame_step csStatesFrame_after_call)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (polyEncTag64 polyEncTag32
  ProtoPolyEncHeap unpack_protoPolyEncoderOwn repack_protoPolyEncoderOwn)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (readSlice_adj_append x28_bytes7_eq)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (ArmEntryBounds ClonedVecBuf merge_pb_uninit
  reclaim_clonedVecBuf exec_err_07fc)
open LibsignalBinary.Proofs.Spqr.StatesFromPbSlice (shiftStatesAt flatMap_leBytes32_len
  statesCodeAtomLoaded_subslice)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueSpec_frameX16 dropGlueSpec_frameX30

/-! ## 1. Reloc-Free Sub-Atom Slices (`0x0638..0x0690`, `0x15d0..0x1618`, `0x1ed0..0x1fd4`) -/

@[expose] def sub0638Words : List (BitVec 32) :=
  [0xaa1c03f7#32, 0xf8408ef6#32, 0xf9401ef8#32, 0xb1000b1f#32, 0x54000d00#32, 0xb100071f#32, 0x54000cc0#32,
   0x39411ee8#32, 0x784452e9#32, 0x394022ea#32, 0xa944e6fb#32, 0xf94036f5#32, 0x2a084128#32, 0xb84412e9#32,
   0xb900ebea#32, 0x394102ea#32, 0xaa088128#32, 0xa945a6eb#32, 0xaa082154#32, 0xf9007feb#32, 0xf81f83a9#32,
   0xb400733b#32]
@[expose] def sub0638Atom : CodeAtom :=
  { id := { unit := "_spqr_sub0638", idx := 0 }, align := 4,
    bytes := sub0638Words.flatMap leBytes32, relocs := [] }
set_option maxRecDepth 65536 in
theorem codeAtomLoaded_sub0638 {pl : LinkPlacement} :
    CodeAtomLoaded statesFromPbAtom pl ⊢ CodeAtomLoaded sub0638Atom (shiftStatesAt pl 0x638#64) :=
  statesCodeAtomLoaded_subslice (off := 0x638) (nw := 22) (by omega) rfl rfl
    (flatMap_leBytes32_len sub0638Words) (by decide) (by omega) (by decide)

@[expose] def sub15d0Words : List (BitVec 32) :=
  [0xb100077f#32, 0x54000400#32, 0xb10006df#32, 0x54003200#32, 0xf9401f88#32, 0x3cc28380#32, 0x911403e9#32,
   0x911dc3e0#32, 0x911603e1#32, 0xf902c3f6#32, 0xf902dbe8#32, 0xb940ebe8#32, 0x3d816be0#32, 0x3cc11380#32,
   0x391623e8#32, 0xf9401388#32, 0x3c889120#32, 0xf902cfe8#32]
@[expose] def sub15d0Atom : CodeAtom :=
  { id := { unit := "_spqr_sub15d0", idx := 0 }, align := 4,
    bytes := sub15d0Words.flatMap leBytes32, relocs := [] }
set_option maxRecDepth 65536 in
theorem codeAtomLoaded_sub15d0 {pl : LinkPlacement} :
    CodeAtomLoaded statesFromPbAtom pl ⊢ CodeAtomLoaded sub15d0Atom (shiftStatesAt pl 0x15d0#64) :=
  statesCodeAtomLoaded_subslice (off := 0x15d0) (nw := 18) (by omega) rfl rfl
    (flatMap_leBytes32_len sub15d0Words) (by decide) (by omega) (by decide)

@[expose] def ok1ed0Words : List (BitVec 32) :=
  [0x911dc3ea#32, 0x3dc237e1#32, 0x3dc23be2#32, 0x3cc89140#32, 0x395f3fe8#32, 0x910d83f7#32, 0x7845d149#32,
   0xad198be1#32, 0x52800194#32, 0x3d80dbe0#32, 0x3dc227e0#32, 0xaa1b03f8#32, 0x3dc22be1#32, 0x2a084128#32,
   0xb8459149#32, 0x3dc233e2#32, 0x3dc21be4#32, 0x910943f9#32, 0xad1787e0#32, 0x3dc22fe0#32, 0xaa08813c#32,
   0xf94407e8#32, 0x3dc213e1#32, 0x3dc223e3#32, 0xad188be0#32, 0x3dc217e2#32, 0xf847114a#32, 0xf800f2e8#32,
   0x395fe3e8#32, 0x3dc20fe0#32, 0xad150be1#32, 0x3dc21fe1#32, 0x3dc207e2#32, 0xb900bfe8#32, 0xf85f83a8#32,
   0xf943bfee#32, 0xad1607e4#32, 0x3dc20be1#32, 0xf943f7eb#32, 0xf9447be9#32, 0xf90063e8#32, 0xf943c3ec#32,
   0x3d80bbe3#32, 0xf943c7fe#32, 0xf943cbf0#32, 0xf943cfe7#32, 0xf943d3ed#32, 0xf943d7ef#32, 0xf943dbe1#32,
   0xf943dfe0#32, 0xf943e3e3#32, 0x395f23e6#32, 0xf901c3ea#32, 0xf943fbe4#32, 0x3dc1f7e3#32, 0x395f83f5#32,
   0xf9447fe5#32, 0xf9406bea#32, 0x3d809fe2#32, 0xf80272eb#32, 0xaa1b03eb#32, 0xad1403e1#32, 0xf901abe9#32,
   0xaa0e03e9#32, 0x140001c0#32]
@[expose] def ok1ed0Atom : CodeAtom :=
  { id := { unit := "_spqr_ok1ed0", idx := 0 }, align := 4,
    bytes := ok1ed0Words.flatMap leBytes32, relocs := [] }
set_option maxRecDepth 65536 in
theorem codeAtomLoaded_ok1ed0 {pl : LinkPlacement} :
    CodeAtomLoaded statesFromPbAtom pl ⊢ CodeAtomLoaded ok1ed0Atom (shiftStatesAt pl 0x1ed0#64) :=
  statesCodeAtomLoaded_subslice (off := 0x1ed0) (nw := 65) (by omega) rfl rfl
    (flatMap_leBytes32_len ok1ed0Words) (by decide) (by omega) (by decide)

/-! ## 2. Pure Byte/Bit Reassembly & Unpacked `OptPolyEncoderPBOwn` Helpers -/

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

theorem ws_split_at7 (wA b7 wB : List (BitVec 8))
    (hwA : wA.length = 8) (hb7 : b7.length = 7) (hwB : wB.length = 8) :
    writeSlice wA 7 (readSlice wB 0 1) ++ writeSlice b7 0 (readSlice wB 1 7) = wA.take 7 ++ wB := by
  have hr1 : (readSlice wB 0 1).length = 1 := readSlice_length (by omega)
  have hr7 : (readSlice wB 1 7).length = 7 := readSlice_length (by omega)
  have hwa : writeSlice wA 7 (readSlice wB 0 1) = wA.take 7 ++ readSlice wB 0 1 := by
    unfold writeSlice; rw [hr1, List.drop_eq_nil_of_le (by omega), List.append_nil]
  have hwb : writeSlice b7 0 (readSlice wB 1 7) = readSlice wB 1 7 := by
    unfold writeSlice; rw [List.take_zero, List.nil_append, Nat.zero_add, hr7,
      List.drop_eq_nil_of_le (by omega), List.append_nil]
  have hread : readSlice wB 0 1 ++ readSlice wB 1 7 = wB := by
    rw [readSlice_adj_append wB 0 1 7 (by omega)]
    unfold readSlice; rw [List.drop_zero, List.take_of_length_le (by omega)]
  rw [hwa, hwb, List.append_assoc, hread]

theorem byte_getD_readSlice1 (bs : List (BitVec 8)) (off : Nat) (h : off + 1 ≤ bs.length) :
    [(readSlice bs off 1).getD 0 0#8] = readSlice bs off 1 := by
  have hl : (readSlice bs off 1).length = 1 := readSlice_length h
  rcases hr : readSlice bs off 1 with _ | ⟨b0, _ | _⟩ <;> simp [hr] at hl ⊢

theorem u64_reassemble_0680 (w : BitVec 64) :
    BitVec.zeroExtend 64 ((readSlice (leBytes64 w) 0 1).getD 0 0#8) |||
      ((BitVec.zeroExtend 64 (word32OfBytesLE (readSlice (leBytes64 w) 1 4) 0) |||
        (BitVec.zeroExtend 64
          ((word16OfBytesLE (readSlice (leBytes64 w) 5 2) 0).zeroExtend 32 |||
            (((readSlice (leBytes64 w) 7 1).getD 0 0#8).zeroExtend 32 <<< 16)) <<< 32)) <<< 8) = w := by
  dsimp only [leBytes64, readSlice, List.drop, List.take, List.getD, Option.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, word16OfBytesLE, word32OfBytesLE]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.zeroExtend, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true,
    Bool.true_and]
  rcases (show i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨
      (24 ≤ i ∧ i < 32) ∨ (32 ≤ i ∧ i < 40) ∨
      (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ 56 ≤ i by omega) with
    h | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | hlo <;>
  · repeat (first
      | rw [Bool.not_true] | rw [Bool.not_false]
      | rw [Bool.true_and] | rw [Bool.false_and] | rw [Bool.and_true] | rw [Bool.and_false]
      | rw [Bool.true_or] | rw [Bool.false_or] | rw [Bool.or_true] | rw [Bool.or_false]
      | rw [decide_eq_true (by omega)] | rw [decide_eq_false (by omega)])
    (try split_ifs) <;> repeat (first | rw [Bool.false_or] | rw [Bool.or_false])
    all_goals first | omega | rfl | (apply congrArg; omega)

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
      | rw [Bool.true_and] | rw [Bool.false_and] | rw [Bool.and_true] | rw [Bool.and_false]
      | rw [Bool.true_or] | rw [Bool.false_or] | rw [Bool.or_true] | rw [Bool.or_false]
      | rw [decide_eq_true (by omega)] | rw [decide_eq_false (by omega)])
    try (apply congrArg; omega))

theorem pack_x28_bytes7 (bs : List (BitVec 8)) (off : Nat) (h : off + 7 ≤ bs.length) :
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
    rw [Carbon.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (Nat.le_of_eq hl)]
  have hr2 : leBytes16 (word16OfBytesLE (readSlice bs (off + 4) 2) 0) = readSlice bs (off + 4) 2 := by
    have hl : (readSlice bs (off + 4) 2).length = 2 := readSlice_length (by omega)
    rw [Carbon.Pure.leBytes16_word16OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (Nat.le_of_eq hl)]
  rw [ht32, ht16, ht8, hr4, hr2, byte_getD_readSlice1 bs (off + 6) (by omega),
    readSlice_adj_append bs off 4 2 (by omega), readSlice_adj_append bs off 6 1 (by omega)]

theorem src48_slices_eq (src48 : List (BitVec 8)) (h : src48.length = 48) :
    [(readSlice src48 0 1).getD 0 0#8] ++ ((readSlice src48 1 16).take 15 ++ readSlice src48 16 8) ++
      readSlice src48 24 16 ++ readSlice src48 40 8 = src48 := by
  have ht15 : (readSlice src48 1 16).take 15 = readSlice src48 1 15 := by
    unfold readSlice; simp [List.take_take]
  rw [byte_getD_readSlice1 src48 0 (by omega), ht15,
    readSlice_adj_append src48 1 15 8 (by omega), readSlice_adj_append src48 0 1 23 (by omega),
    readSlice_adj_append src48 0 24 16 (by omega), readSlice_adj_append src48 0 40 8 (by omega)]
  unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq h)]

theorem s360_arm10_eq (src392 u377 u38f : List (BitVec 8))
    (h392 : src392.length = 392) (hu377 : u377.length = 9) (hu38f : u38f.length = 1) :
    let s360 := ((readSlice src392 0x81 16).take 15 ++ readSlice src392 0x90 8) ++ u377 ++
      ((readSlice src392 0x69 8).take 7 ++ readSlice src392 0x70 8) ++ u38f
    s360.length = 0x30 ∧ s360.take 23 = readSlice src392 0x81 23 ∧
      readSlice s360 0x20 15 = readSlice src392 0x69 15 := by
  intro s360
  have h81 : (readSlice src392 0x81 16).take 15 ++ readSlice src392 0x90 8 = readSlice src392 0x81 23 := by
    have ht : (readSlice src392 0x81 16).take 15 = readSlice src392 0x81 15 := by
      unfold readSlice; simp [List.take_take]
    rw [ht, readSlice_adj_append src392 0x81 15 8 (by omega)]
  have h69 : (readSlice src392 0x69 8).take 7 ++ readSlice src392 0x70 8 = readSlice src392 0x69 15 := by
    have ht : (readSlice src392 0x69 8).take 7 = readSlice src392 0x69 7 := by
      unfold readSlice; simp [List.take_take]
    rw [ht, readSlice_adj_append src392 0x69 7 8 (by omega)]
  have hl23 : (readSlice src392 0x81 23).length = 23 := readSlice_length (by omega)
  have hl15 : (readSlice src392 0x69 15).length = 15 := readSlice_length (by omega)
  dsimp only [s360]; rw [h81, h69]
  refine ⟨by simp [hl23, hl15, hu377, hu38f], ?_, ?_⟩
  · simp only [List.append_assoc]; rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  · change (((readSlice src392 0x81 23 ++ u377) ++ readSlice src392 0x69 15 ++ u38f).drop 0x20).take 15 =
      readSlice src392 0x69 15
    rw [List.append_assoc (readSlice src392 0x81 23 ++ u377),
      List.drop_append_of_le_length (by simp [hl23, hu377]),
      List.drop_eq_nil_of_le (by simp [hl23, hu377]), List.nil_append,
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

@[expose] def OptEncHeap (block : BitVec 64 → Nat → SepProp)
    (opt : Option PolynomialEncoder) (w22 : BitVec 64) (src48 : List (BitVec 8)) : SepProp :=
  match opt with
  | none => ⌜w22 = vecNoneNicheWord⌝
  | some epb => ∃ₛ cap0 : Nat,
      ⌜cap0 < 2 ^ 63 ∧ w22 = BitVec.ofNat 64 cap0⌝ ∗
      ProtoPolyEncHeap block (pbToProtoPolyEncoder epb) cap0 (src48.take 44)

theorem unpack_optPolyEncPB (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (opt : Option PolynomialEncoder) :
    OptPolyEncoderPBOwn block ptr .full opt ⊢
      ∃ₛ w22 : BitVec 64, ∃ₛ src48 : List (BitVec 8),
        ⌜ptr.toNat + 0x38 ≤ 2 ^ 64 ∧ src48.length = 48⌝ ∗
        ptsToU64 ptr .full w22 ∗ ptsTo (ptr + 8#64) .full src48 ∗ OptEncHeap block opt w22 src48 := by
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
    (dst : BitVec 64) (epb : PolynomialEncoder) (w22 : BitVec 64) (src48 : List (BitVec 8))
    (hdst : dst.toNat + 0x38 ≤ 2 ^ 64) (h48 : src48.length = 48) :
    (ptsToU64 dst .full w22 ∗ ptsTo (dst + 8#64) .full src48 ∗
      OptEncHeap block (some epb) w22 src48) ⊢
      ProtoPolyEncoderOwn block dst .full (pbToProtoPolyEncoder epb) := by
  dsimp only [OptEncHeap]; conv_lhs => simp only [pure_sepConj_eq_exists, sepExists_sepConj_right]
  apply sepExists_elim; intro cap0; apply sepExists_elim; intro ⟨_, hw22⟩; subst hw22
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

/-! ## 3. Context Bundles, Frame Abbreviations, & Shared Error Exits -/

structure Arm10Env {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 : MachineRegs) (pbPtr sretPtr : BitVec 64) (pb : V1State) (v : V1State.Chunked.Ct2Sampled)
    (pa0 sa0 : Nat) : Prop where
  hpl   : SpqrStatesFromPbPlacement pl
  hcode : ctx ⊢ CodeAtomLoaded statesFromPbAtom pl
  hb    : ArmEntryBounds deps rb0 pbPtr sretPtr pb pa0 sa0
  hpb   : pb.innerState = some (.ct2Sampled v)

structure Arm10AuthEnv {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 : MachineRegs) (pbPtr sretPtr : BitVec 64) (pb : V1State) (v : V1State.Chunked.Ct2Sampled)
    (u : V1State.Unchunked.Ct2Sent) (a : ProtoAuthenticator) (src48 : List (BitVec 8))
    (pa0 sa0 : Nat) : Prop where
  env     : Arm10Env deps rb0 pbPtr sretPtr pb v pa0 sa0
  huc     : v.uc = some u
  hauth   : u.auth = some a
  hrk_max : a.rootKey.length ≤ MAX_MALLOC_REQ
  hmk_max : a.macKey.length ≤ MAX_MALLOC_REQ
  h48     : src48.length = 48

structure VecProps (ptr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) : Prop where
  hle  : bs.length ≤ cap
  hc63 : cap < 2 ^ 63
  hne  : ptr ≠ 0#64
  hbnd : ptr.toNat + cap ≤ 2 ^ 64

abbrev Arm10Goal {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 : MachineRegs) (pbPtr sretPtr : BitVec 64) (pb : V1State) (pa0 sa0 : Nat) :=
  StatesPostGoal F m rb0 pbPtr sretPtr pb pa0 sa0
    (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)

abbrev ErrStackPre (rb0 : MachineRegs) (sretPtr pbPtr dstRk dstMk w918 : BitVec 64)
    (subSN : Nat) : SepProp :=
  let sp0 := rb0.sp - 0x980#64
  StackBelow sp0 subSN ∗ ptsToUninit sretPtr 0x3a0 ∗
    ptsToUninit sp0 0xd0 ∗ ptsToU64 (sp0 + 0xd0#64) .full dstMk ∗
    ptsToUninit (sp0 + 0xd8#64) 0x18 ∗ ptsToU64 (sp0 + 0xf0#64) .full dstRk ∗
    ptsToUninit (sp0 + 0xf8#64) 0x818 ∗ ptsToU64 (sp0 + 0x918#64) .full w918 ∗
    StatesCalleeSavedSlots rb0 sp0 ∗ ptsToUninit pbPtr 0xe0

abbrev IteBuf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) : SepProp :=
  if cap = 0 then emp
  else ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ m.Block ptr cap

abbrev MidBase {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (rb0 : MachineRegs) (sretPtr pbPtr dstRk w22 : BitVec 64)
    (src48 : List (BitVec 8)) (v : V1State.Chunked.Ct2Sampled) (a : ProtoAuthenticator)
    (subSN : Nat) : SepProp :=
  let sp0 := rb0.sp - 0x980#64
  StackBelow sp0 subSN ∗ ptsToUninit sretPtr 0x3a0 ∗
    ptsToUninit sp0 0xd0 ∗ ptsToUninit (sp0 + 0xd8#64) 0x10 ∗
    ptsToU32 (sp0 + 0xe8#64) .full (((readSlice src48 0 1).getD 0 0#8).zeroExtend 32) ∗
    ptsToUninit (sp0 + 0xec#64) 4 ∗ ptsToU64 (sp0 + 0xf0#64) .full dstRk ∗
    ptsToU64 (sp0 + 0x918#64) .full (BitVec.ofNat 64 a.macKey.length) ∗
    StatesCalleeSavedSlots rb0 sp0 ∗ ClonedVecBuf m dstRk a.rootKey ∗
    ptsToUninit pbPtr 0x10 ∗ ptsTo (pbPtr + 0x10#64) .full src48 ∗
    OptEncHeap m.Block v.sendingCt2 w22 src48 ∗ ptsToUninit (pbPtr + 0x40#64) 0xa0

theorem arm10_err_07e8 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.Ct2Sampled} {pa0 sa0 : Nat}
    (e : Arm10Env deps rb0 pbPtr sretPtr pb v pa0 sa0) (rb : MachineRegs)
    (w22 : BitVec 64) (src48 : List (BitVec 8))
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (h48 : src48.length = 48) (hcsF : CsStatesFrame rb0 rb)
    (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hx22 : rb.x22 = w22) (hx23 : rb.x23 = pbPtr + 8#64) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x07e8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
        ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗
        ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗ ptsToUninit pbPtr 8 ∗
        ptsToU64 (pbPtr + 8#64) .full w22 ∗ ptsTo (pbPtr + 0x10#64) .full src48 ∗
        OptEncHeap m.Block v.sendingCt2 w22 src48 ∗ ptsToUninit (pbPtr + 0x40#64) 0xa0 ∗
        m.Heap pa0 sa0)
      (Arm10Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  have hcode := e.hcode
  have hp8_bnd : (pbPtr + 8#64).toNat + 0x38 ≤ 2 ^ 64 := add_ofNat_bound e.hb.hpb_bnd (by decide)
  have hrb : rb = { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr, x22 := w22, x23 := pbPtr + 8#64 } := by
    cases rb; dsimp only at hsp hx19 hx22 hx23 ⊢; subst hsp hx19 hx22; rw [hx23]
  conv in regsOwn _ => rw [hrb]
  rcases hsnd : v.sendingCt2 with _ | epb
  · dsimp only [OptEncHeap]
    refine Reaches.mono_pre (show _ ⊢ ⌜w22 = vecNoneNicheWord⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun hw22 => ?_)
    subst hw22; sym_steps to 0x07fc
    refine reaches_bupd_in
      (forget_optNiche_none (pbPtr + 8#64) vecNoneNicheWord src48 0x38 (by decide) (by omega))
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    have hmpb := merge_pb_uninit pbPtr 0x38 0xa0; simp only [Nat.reduceAdd] at hmpb
    refine reaches_rw_in (Entails.of_eq hmpb) (by sep_frame; exact Entails.rfl) ?_
    have hwit := spqrErrWitness_stateDecode vecNoneNicheWord rb.x20
    exact jump_join (exec_err_07fc m rb0 _ pbPtr sretPtr pb .stateDecode pa0 sa0
        (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)
        pa0 sa0 hcode e.hb.hsp0 e.hb.hsp980 e.hb.hsret_bnd herr (csStatesFrame_step hcsF _)
        rfl rfl (by omega) (by omega))
      (by sep_rw [← emp_sepConj (ptsToUninit pbPtr 0xe0)]; sep_rw [hwit]; sep_perm)
  · have hpack := repack_optPolyEnc_some m.Block (pbPtr + 8#64) epb w22 src48 hp8_bnd h48
    dsimp only [OptEncHeap]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun cap0 => Reaches.mono_pre
      (show _ ⊢ ⌜cap0 < 2 ^ 63 ∧ w22 = BitVec.ofNat 64 cap0⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun ⟨hc0, hw22⟩ => ?_)
    subst hw22
    have hsn : deps.dropProtoEncSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
    have _hven := e.hpl.ven_states_from_pb 0x07f8 (by decide)
    have hsp0_16 := e.hb.sp0_align16
    sym_steps to 0x07f0; sym_branch hcond
    · exfalso; exact ofNat64_ne_nicheMinus1 hc0 ((cmn_minus1_beq_iff _).mp hcond)
    · have hpack0 : (ptsToU64 (pbPtr + 8#64) .full (BitVec.ofNat 64 cap0) ∗
          ptsTo (pbPtr + 0x10#64) .full src48 ∗
          ProtoPolyEncHeap m.Block (pbToProtoPolyEncoder epb) cap0 (src48.take 44)) ⊢
          ProtoPolyEncoderOwn m.Block (pbPtr + 8#64) .full (pbToProtoPolyEncoder epb) := by
        refine Entails.trans ?_ hpack; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        refine sepConj_mono_right _ (sepConj_mono_right _ ?_); dsimp only [OptEncHeap]
        refine Entails.trans ?_ (sepExists_intro _ cap0)
        exact pure_sepConj_intro_left ⟨hc0, rfl⟩ Entails.rfl
      refine reaches_rw_in hpack0 (by sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x07f8
      sym_call (deps.drop_proto_poly_enc_ok (pbPtr + 8#64) (pbToProtoPolyEncoder epb) pa0 sa0)
      have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine Reaches.exists_left fun physAfter => Reaches.mono_pre
        (show _ ⊢ ⌜pa0 ≤ physAfter⌝ ∗ _ by sep_frame; exact Entails.rfl)
        (Reaches.pure_left fun hpa_after => ?_)
      have hmpb := merge_pb_uninit pbPtr 0x38 0xa0; simp only [Nat.reduceAdd] at hmpb
      refine reaches_rw_in (Entails.of_eq hmpb) (by sep_frame; exact Entails.rfl) ?_
      have hwit := spqrErrWitness_stateDecode vecNoneNicheWord rb.x20
      exact jump_join (exec_err_07fc m rb0 _ pbPtr sretPtr pb .stateDecode pa0 sa0
          (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)
          physAfter sa0 hcode e.hb.hsp0 e.hb.hsp980 e.hb.hsret_bnd herr hcs1 rfl rfl (by omega) (by omega))
        (by sep_rw [← emp_sepConj (ptsToUninit pbPtr 0xe0)]; sep_rw [hwit]; sep_perm)

private theorem arm10_err_1644 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.Ct2Sampled} {pa0 sa0 : Nat}
    (e : Arm10Env deps rb0 pbPtr sretPtr pb v pa0 sa0) (rb : MachineRegs)
    (dstRk dstMk w918 : BitVec 64) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1644#64)
      (ctx ∗ regsOwn rb ∗ ErrStackPre rb0 sretPtr pbPtr dstRk dstMk w918 (statesSubStackNeed deps) ∗
        m.Heap pa sa)
      (Arm10Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [ErrStackPre]; set sp0 := rb0.sp - 0x980#64; have hcode := e.hcode
  have hrb : rb = { rb with sp := sp0, x19 := sretPtr } := by cases rb; subst hsp hx19; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x07fc
  refine reaches_bupd_in (forget_u64 (sp0 + 0xd0#64) dstMk) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_u64 (sp0 + 0xf0#64) dstRk) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_u64 (sp0 + 0x918#64) w918) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in sp0 0xd0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in sp0 0xd8 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in sp0 0xf0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in sp0 0xf8 0x818 (by decide) (by sep_frame; exact Entails.rfl) ?_
  have hwit := spqrErrWitness_stateDecode vecNoneNicheWord rb.x20
  exact jump_join (exec_err_07fc m rb0 _ pbPtr sretPtr pb .stateDecode pa0 sa0
      (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)
      pa sa hcode e.hb.hsp0 e.hb.hsp980 e.hb.hsret_bnd herr (csStatesFrame_step hcsF _) rfl rfl hpa hsa)
    (by sep_rw [← emp_sepConj (ptsToUninit pbPtr 0xe0)]; sep_rw [hwit]; sep_perm)

private theorem arm10_err_1c38 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.Ct2Sampled} {pa0 sa0 : Nat}
    (e : Arm10Env deps rb0 pbPtr sretPtr pb v pa0 sa0) (rb : MachineRegs)
    (dstRk dstMk : BitVec 64) (a : ProtoAuthenticator) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hmk_ne : a.macKey.length ≠ 0) (hcsF : CsStatesFrame rb0 rb)
    (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = BitVec.ofNat 64 a.macKey.length)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1c38#64)
      (ctx ∗ regsOwn rb ∗
        ErrStackPre rb0 sretPtr pbPtr dstRk dstMk (BitVec.ofNat 64 a.macKey.length)
          (statesSubStackNeed deps) ∗
        ClonedVecBuf m dstMk a.macKey ∗ m.Heap pa sa)
      (Arm10Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [ErrStackPre]; set sp0 := rb0.sp - 0x980#64
  have hcode := e.hcode; have hsp0_16 := e.hb.sp0_align16
  have hd0_bnd : (sp0 + 0xd0#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound e.hb.sp0_bound (by decide)
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have _hven := e.hpl.ven_states_from_pb 0x1c44 (by decide)
  refine reaches_bupd_in (reclaim_clonedVecBuf m dstMk a.macKey) (by sep_frame; exact Entails.rfl) ?_
  simp only [hmk_ne, ↓reduceIte]
  refine Reaches.mono_pre
    (show _ ⊢ ⌜dstMk ≠ 0#64 ∧ dstMk.toNat + a.macKey.length ≤ 2 ^ 64 ∧ a.macKey.length < 2 ^ 63⌝ ∗ _
      by sep_frame; exact Entails.rfl)
    (Reaches.pure_left fun ⟨_hdst_ne, _, _⟩ => ?_)
  have hrb : rb = { rb with sp := sp0, x19 := sretPtr, x20 := BitVec.ofNat 64 a.macKey.length } := by
    cases rb; subst hsp hx19 hx20; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x1c44
  sym_call (dealloc_no_refund_ok deps dstMk a.macKey.length pa sa)
  have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
  sym_steps to 0x07fc
  refine reaches_bupd_in (forget_u64 (sp0 + 0xd0#64) dstMk) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_u64 (sp0 + 0xf0#64) dstRk) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_u64 (sp0 + 0x918#64) (BitVec.ofNat 64 a.macKey.length))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in sp0 0xd0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in sp0 0xd8 0x18 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in sp0 0xf0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in sp0 0xf8 0x818 (by decide) (by sep_frame; exact Entails.rfl) ?_
  have hwit := spqrErrWitness_stateDecode vecNoneNicheWord (BitVec.ofNat 64 a.macKey.length)
  exact jump_join (exec_err_07fc m rb0 _ pbPtr sretPtr pb .stateDecode pa0 sa0
      (statesFromPbPhysNeed deps pb) (statesFromPbSlotsNeed deps pb) (statesSubStackNeed deps)
      pa sa hcode e.hb.hsp0 e.hb.hsp980 e.hb.hsret_bnd herr (csStatesFrame_step hcs1 _) rfl rfl hpa hsa)
    (by sep_rw [← emp_sepConj (ptsToUninit pbPtr 0xe0)]; sep_rw [hwit]; sep_perm)

private theorem arm10_err_1c30 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.Ct2Sampled} {pa0 sa0 : Nat}
    (e : Arm10Env deps rb0 pbPtr sretPtr pb v pa0 sa0) (rb : MachineRegs)
    (dstRk dstMk : BitVec 64) (a : ProtoAuthenticator) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hmk63 : a.macKey.length < 2 ^ 63) (hcsF : CsStatesFrame rb0 rb)
    (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1c30#64)
      (ctx ∗ regsOwn rb ∗
        ErrStackPre rb0 sretPtr pbPtr dstRk dstMk (BitVec.ofNat 64 a.macKey.length)
          (statesSubStackNeed deps) ∗
        ClonedVecBuf m dstMk a.macKey ∗ m.Heap pa sa)
      (Arm10Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [ErrStackPre]; set sp0 := rb0.sp - 0x980#64; have hcode := e.hcode
  have h918_bnd : (sp0 + 0x918#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound e.hb.sp0_bound (by decide)
  have h920_sub : (sp0 + 0x920#64) - 8#64 = sp0 + 0x918#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have hrb : rb = { rb with sp := sp0, x19 := sretPtr, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only at hsp hx19 hx29 ⊢; subst hsp hx19 hx29; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x1c34; sym_branch hcond
  · have hmk0 : a.macKey.length = 0 := cbz_zero_of_lt hmk63 hcond
    dsimp only [ClonedVecBuf]; simp only [hmk0, ↓reduceIte]
    refine Reaches.mono_pre (show _ ⊢ ⌜dstMk ≠ 0#64 ∧ dstMk.toNat + 0 ≤ 2 ^ 64 ∧ 0 < 2 ^ 63⌝ ∗ _
        by sep_frame; exact Entails.rfl) (Reaches.pure_left fun _ => ?_)
    exact jump_join (arm10_err_1644 e _ dstRk dstMk 0#64 pa sa herr (csStatesFrame_step hcsF _) rfl rfl hpa hsa)
      (by dsimp only [ErrStackPre]; sep_perm)
  · exact jump_join (arm10_err_1c38 e _ dstRk dstMk a pa sa herr (cbz_ne_zero hcond)
        (csStatesFrame_step hcsF _) rfl rfl rfl hpa hsa) (by dsimp only [ErrStackPre]; sep_perm)

private theorem arm10_err_1640 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.Ct2Sampled} {pa0 sa0 : Nat}
    (e : Arm10Env deps rb0 pbPtr sretPtr pb v pa0 sa0) (rb : MachineRegs)
    (dstRk dstMk : BitVec 64) (a : ProtoAuthenticator) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hmk63 : a.macKey.length < 2 ^ 63) (hcsF : CsStatesFrame rb0 rb)
    (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = BitVec.ofNat 64 a.macKey.length)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1640#64)
      (ctx ∗ regsOwn rb ∗
        ErrStackPre rb0 sretPtr pbPtr dstRk dstMk (BitVec.ofNat 64 a.macKey.length)
          (statesSubStackNeed deps) ∗
        ClonedVecBuf m dstMk a.macKey ∗ m.Heap pa sa)
      (Arm10Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  have hcode := e.hcode
  have hrb : rb = { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr, x20 := BitVec.ofNat 64 a.macKey.length } := by
    cases rb; subst hsp hx19 hx20; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x1640; sym_branch hcond
  · exact jump_join (arm10_err_1c38 e _ dstRk dstMk a pa sa herr (cbnz_ne_zero hcond)
        (csStatesFrame_step hcsF _) rfl rfl rfl hpa hsa) (by sep_perm)
  · have hmk0 : a.macKey.length = 0 := cbnz_zero_of_lt hmk63 hcond
    dsimp only [ClonedVecBuf, ErrStackPre]; simp only [hmk0, ↓reduceIte]
    refine Reaches.mono_pre (show _ ⊢ ⌜dstMk ≠ 0#64 ∧ dstMk.toNat + 0 ≤ 2 ^ 64 ∧ 0 < 2 ^ 63⌝ ∗ _
        by sep_frame; exact Entails.rfl) (Reaches.pure_left fun _ => ?_)
    exact jump_join (arm10_err_1644 e _ dstRk dstMk 0#64 pa sa herr (csStatesFrame_step hcsF _) rfl rfl hpa hsa)
      (by dsimp only [ErrStackPre]; sep_perm)

theorem arm10_err_1c1c {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.Ct2Sampled} {pa0 sa0 : Nat}
    (e : Arm10Env deps rb0 pbPtr sretPtr pb v pa0 sa0) (rb : MachineRegs)
    (dstRk dstMk : BitVec 64) (a : ProtoAuthenticator) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hmk63 : a.macKey.length < 2 ^ 63) (hcsF : CsStatesFrame rb0 rb)
    (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hx27 : rb.x27 = BitVec.ofNat 64 a.rootKey.length)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1c1c#64)
      (ctx ∗ regsOwn rb ∗
        ErrStackPre rb0 sretPtr pbPtr dstRk dstMk (BitVec.ofNat 64 a.macKey.length)
          (statesSubStackNeed deps) ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗ m.Heap pa sa)
      (Arm10Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [ErrStackPre]; set sp0 := rb0.sp - 0x980#64
  have hcode := e.hcode; have hsp0_16 := e.hb.sp0_align16
  have hf0_bnd : (sp0 + 0xf0#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound e.hb.sp0_bound (by decide)
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  refine reaches_bupd_in (reclaim_clonedVecBuf m dstRk a.rootKey) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre
    (show _ ⊢ ⌜dstRk ≠ 0#64 ∧ dstRk.toNat + a.rootKey.length ≤ 2 ^ 64 ∧ a.rootKey.length < 2 ^ 63⌝ ∗ _
      by sep_frame; exact Entails.rfl)
    (Reaches.pure_left fun ⟨_hdst_ne, _, hrk63⟩ => ?_)
  have hrb : rb = { rb with sp := sp0, x19 := sretPtr, x27 := BitVec.ofNat 64 a.rootKey.length, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only at hsp hx19 hx27 hx29 ⊢; subst hsp hx19 hx27 hx29; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x1c1c; sym_branch hcond
  · simp only [cbz_zero_of_lt hrk63 hcond, ↓reduceIte, emp_sepConj]
    exact jump_join (arm10_err_1c30 e _ dstRk dstMk a pa sa herr hmk63 (csStatesFrame_step hcsF _) rfl rfl rfl hpa hsa)
      (by dsimp only [ErrStackPre]; sep_perm)
  · simp only [cbz_ne_zero hcond, ↓reduceIte]
    have _hven := e.hpl.ven_states_from_pb 0x1c2c (by decide)
    sym_steps to 0x1c2c
    sym_call (dealloc_no_refund_ok deps dstRk a.rootKey.length pa sa)
    have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    exact jump_join (arm10_err_1c30 e _ dstRk dstMk a pa sa herr hmk63 hcs1 rfl rfl rfl hpa hsa)
      (by dsimp only [ErrStackPre]; sep_perm)

theorem arm10_err_1628 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.Ct2Sampled} {pa0 sa0 : Nat}
    (e : Arm10Env deps rb0 pbPtr sretPtr pb v pa0 sa0) (rb : MachineRegs)
    (dstRk dstMk : BitVec 64) (a : ProtoAuthenticator) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hmk63 : a.macKey.length < 2 ^ 63) (hcsF : CsStatesFrame rb0 rb)
    (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hx27 : rb.x27 = BitVec.ofNat 64 a.rootKey.length)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa)
    (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1628#64)
      (ctx ∗ regsOwn rb ∗
        ErrStackPre rb0 sretPtr pbPtr dstRk dstMk (BitVec.ofNat 64 a.macKey.length)
          (statesSubStackNeed deps) ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗ m.Heap pa sa)
      (Arm10Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [ErrStackPre]; set sp0 := rb0.sp - 0x980#64
  have hcode := e.hcode; have hsp0_16 := e.hb.sp0_align16
  have hf0_bnd : (sp0 + 0xf0#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound e.hb.sp0_bound (by decide)
  have h918_bnd : (sp0 + 0x918#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound e.hb.sp0_bound (by decide)
  have h920_sub : (sp0 + 0x920#64) - 8#64 = sp0 + 0x918#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  refine reaches_bupd_in (reclaim_clonedVecBuf m dstRk a.rootKey) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre
    (show _ ⊢ ⌜dstRk ≠ 0#64 ∧ dstRk.toNat + a.rootKey.length ≤ 2 ^ 64 ∧ a.rootKey.length < 2 ^ 63⌝ ∗ _
      by sep_frame; exact Entails.rfl)
    (Reaches.pure_left fun ⟨_hdst_ne, _, hrk63⟩ => ?_)
  have hrb : rb = { rb with sp := sp0, x19 := sretPtr, x27 := BitVec.ofNat 64 a.rootKey.length, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only at hsp hx19 hx27 hx29 ⊢; subst hsp hx19 hx27 hx29; rfl
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x162c; sym_branch hcond
  · simp only [cbz_zero_of_lt hrk63 hcond, ↓reduceIte, emp_sepConj]
    exact jump_join (arm10_err_1640 e _ dstRk dstMk a pa sa herr hmk63 (csStatesFrame_step hcsF _) rfl rfl rfl hpa hsa)
      (by dsimp only [ErrStackPre]; sep_perm)
  · simp only [cbz_ne_zero hcond, ↓reduceIte]
    have _hven := e.hpl.ven_states_from_pb 0x163c (by decide)
    sym_steps to 0x163c
    sym_call (dealloc_no_refund_ok deps dstRk a.rootKey.length pa sa)
    have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    exact jump_join (arm10_err_1640 e _ dstRk dstMk a pa sa herr hmk63 hcs1 rfl rfl rfl hpa hsa)
      (by dsimp only [ErrStackPre]; sep_perm)

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm10a
