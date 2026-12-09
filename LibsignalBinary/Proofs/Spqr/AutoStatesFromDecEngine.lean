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
public import LibsignalBinary.Proofs.Spqr.StatesFromPbReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoStatesFromEngine -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import LibsignalBinary.Proofs.Spqr.StatesFromPbOk

/-!
# Shared Decoder / Dual-Arm Engine for `States::from_pb` (`AutoStatesFromDecEngine`)

Companion to `AutoStatesFromEngine` providing `OptDecHeap` / `Ct1SentPBHeap` relocation,
`PolyDecoderFromPbOutOwn` error cleanup, and shared BitVec/slice helpers for Arms `2`, `7`, and `9`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.AutoStatesFromDecEngine

open Arm64
open AtomSep (SepProp Entails emp ptsTo ptsToU8 ptsToU64 ptsToUninit
  sepConj_emp sepConj_comm sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  pure_intro pure_sepConj_intro_left pure_sepConj_elim_left ptsTo_append
  ptsTo_uninit_of_full ptsToUninit_add bupd_mono)
open AtomSep.Pure (readSlice readSlice_length)
open CryptoVerification.LibsignalSpqrV1 (PolynomialDecoder PolynomialError V1State pbToProtoPolyDecoder)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord ProtoPolyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (nicheMinus2Word OptPolyDecoderPBOwn
  PolynomialDecoderPBOwn UnchunkedCt1SentPBOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (PolyDecoderFromPbOutOwn polyErrTagByte)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (leBytes64_length ptsTo_leBytes64_pair
  add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (pure_sepConj_eq_exists forget_u64)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (NestedVecHeap ProtoPolyDecHeap
  unpack_protoPolyDecoderOwn repack_protoPolyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (readSlice_adj_append)
open LibsignalBinary.Proofs.Spqr.AutoStatesFromEngine (pure_sep_eq bupd_sep bupd_uninit_pts
  merge_pts_off byte_getD_readSlice1 ByteVecHeap OptProtoAuthHeap unpack_byteVecOwn
  unpack_byteVecOwn24 repack_byteVecOwn unpack_optProtoAuth repack_optProtoAuth)

/-! ## 1. Pure BitVec & Slice Helpers -/

theorem bfi_8_56_trunc8 (w23 w26 : BitVec 64) :
    (w23 &&& 0xff#64 ||| ((w26 &&& 0x00ffffffffffffff#64) <<< 8)).truncate 8 = w23.truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hff : (0xff#8 : BitVec 8).getLsbD i = true := by interval_cases i <;> rfl
  simp [BitVec.truncate, hi, hff]

theorem src32_slices_eq (src32 : List (BitVec 8)) (h : src32.length = 32) :
    [(readSlice src32 0 1).getD 0 0#8] ++ ((readSlice src32 1 16).take 15 ++ readSlice src32 16 8) ++
      readSlice src32 24 8 = src32 := by
  have ht15 : (readSlice src32 1 16).take 15 = readSlice src32 1 15 := by
    unfold readSlice; simp [List.take_take]
  rw [byte_getD_readSlice1 src32 0 (by omega), ht15,
    readSlice_adj_append src32 1 15 8 (by omega), readSlice_adj_append src32 0 1 23 (by omega),
    readSlice_adj_append src32 0 24 8 (by omega)]
  unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq h)]

theorem lsr8_reconstruct_u64 (w : BitVec 64) :
    [w.truncate 8] ++ (leBytes64 (w >>> 8)).take 7 = leBytes64 w := by
  have h0 : w.truncate 8 = w.extractLsb' 0 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have hk : ∀ k : Nat, (w >>> 8).extractLsb' k 8 = w.extractLsb' (8 + k) 8 := fun k => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]; congr 1; omega
  unfold leBytes64; simp only [List.take, h0, hk, Nat.reduceAdd, List.singleton_append]

theorem hle128_hi (q : BitVec 128) :
    BitVec.extractLsb' 64 64 q = word64OfBytesLE (readSlice (leBytes128 q) 8 8) 0 := by
  have h8 : readSlice (leBytes128 q) 8 8 = leBytes64 (BitVec.extractLsb' 64 64 q) := by
    unfold leBytes128 readSlice
    rw [List.drop_append_of_le_length (by rw [leBytes64_length]),
      List.drop_eq_nil_of_le (by rw [leBytes64_length]), List.nil_append,
      List.take_of_length_le (by rw [leBytes64_length])]
  rw [h8, AtomSep.Pure.word64OfBytesLE_leBytes64]

theorem u64_reassemble_2450 (w : BitVec 64) :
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
  rcases (show i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
      (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ 56 ≤ i by omega) with
    h | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | hlo <;>
  · repeat (first
      | rw [Bool.not_true] | rw [Bool.not_false]
      | rw [Bool.true_and] | rw [Bool.false_and]
      | rw [Bool.false_or] | rw [Bool.or_false]
      | rw [decide_eq_true (by omega)] | rw [decide_eq_false (by omega)])
    (try split_ifs) <;> repeat (rw [Bool.false_or])
    all_goals first | omega | (apply congrArg; omega)

theorem s360_arm2_eq (src392 u377 u38f : List (BitVec 8))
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
  · change (((readSlice src392 0x81 23 ++ u377) ++ readSlice src392 0x69 15 ++ u38f).drop 0x20).take 15 = _
    rw [List.append_assoc (readSlice src392 0x81 23 ++ u377),
      List.drop_append_of_le_length (by simp [hl23, hu377]),
      List.drop_eq_nil_of_le (by simp [hl23, hu377]), List.nil_append,
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

theorem cmn_minus2_iff (w : BitVec 64) : w + 2#64 = 0#64 ↔ w = nicheMinus2Word := by
  constructor
  · intro h; calc w = (w + 2#64) - 2#64 := (BitVec.add_sub_cancel w 2#64).symm
      _ = 0#64 - 2#64 := by rw [h]
      _ = nicheMinus2Word := rfl
  · rintro rfl; rfl

theorem ofNat64_xor_msb_ge_11 {n : Nat} (hn : n < 2 ^ 63) :
    11 ≤ (BitVec.ofNat 64 n ^^^ 0x8000000000000000#64).toNat := by
  set x := BitVec.ofNat 64 n ^^^ 0x8000000000000000#64
  suffices h63 : 2 ^ 63 ≤ x.toNat by omega
  by_contra hlt
  have htb : x.getLsbD 63 = false := Nat.testBit_lt_two_pow (Nat.lt_of_not_le hlt)
  have hx : x.getLsbD 63 = true := by
    dsimp only [x]; rw [BitVec.getLsbD_xor]
    have ha : (BitVec.ofNat 64 n).getLsbD 63 = false := by
      change (BitVec.ofNat 64 n).toNat.testBit 63 = false
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact Nat.testBit_lt_two_pow hn
    rw [ha, show (0x8000000000000000#64 : BitVec 64).getLsbD 63 = true by decide]; rfl
  rw [hx] at htb; exact Bool.noConfusion htb

@[expose] def arm7BfiWord (x21 x23 : BitVec 64) : BitVec 64 :=
  (x21 &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1) <<< 8)) |||
    ((x23 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1)) <<< 8)

theorem arm7BfiWord_truncate8 (x21 x23 : BitVec 64) :
    (arm7BfiWord x21 x23).truncate 8 = x21.truncate 8 := by
  unfold arm7BfiWord; apply BitVec.eq_of_getLsbD_eq; intro i hi; interval_cases i <;> simp

theorem arm7BfiWord_reconstruct (w0 : BitVec 64) :
    arm7BfiWord (BitVec.zeroExtend 64 (w0.truncate 32)) (w0 >>> 8) = w0 := by
  unfold arm7BfiWord; apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h8 : i < 8
  · interval_cases i <;> simp
  · have hlow : (255#64 : BitVec 64).getLsbD i = false := by
      change (255 : Nat).testBit i = false
      exact Nat.testBit_lt_two_pow (calc 255 < 2 ^ 8 := by decide
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h8))
    have hmask : (72057594037927935#64 : BitVec 64).getLsbD (i - 8) = true := by
      change (2 ^ 56 - 1 : Nat).testBit (i - 8) = true
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
    change (((BitVec.zeroExtend 64 (w0.truncate 32) &&& 255#64) |||
        (((w0 >>> 8) &&& 72057594037927935#64) <<< 8)).getLsbD i) = w0.getLsbD i
    rw [BitVec.getLsbD_or, BitVec.getLsbD_and, hlow, Bool.and_false, Bool.false_or,
      BitVec.getLsbD_shiftLeft, decide_eq_true hi, Bool.true_and, decide_eq_false h8,
      Bool.not_false, Bool.true_and, BitVec.getLsbD_and, hmask, Bool.and_true,
      BitVec.getLsbD_ushiftRight, show 8 + (i - 8) = i by omega]

theorem forget_vec_hdr24_nb (addr w0 w1 w2 : BitVec 64) :
    (ptsToU64 addr .full w0 ∗ ptsToU64 (addr + 8#64) .full w1 ∗ ptsToU64 (addr + 16#64) .full w2) ⊢
      |==> ptsToUninit addr 24 := by
  refine Entails.trans
    (bupd_sep (forget_u64 addr w0) (bupd_sep (forget_u64 (addr + 8#64) w1) (forget_u64 (addr + 16#64) w2)))
    (bupd_mono (Entails.of_eq ?_))
  rw [show addr + 16#64 = (addr + 8#64) + 8#64 by rw [BitVec.add_assoc]; rfl,
    ← ptsToUninit_add (addr := addr + 8#64) (m := 8) (n := 8) (by decide),
    ← ptsToUninit_add (addr := addr) (m := 8) (n := 16) (by decide)]

theorem polyDecOut_err_to_uninit (ptr : BitVec 64) (err : PolynomialError) :
    (ptsToU64 ptr .full vecNoneNicheWord ∗ ptsToU8 (ptr + 8#64) .full (polyErrTagByte err) ∗
      ptsToUninit (ptr + 9#64) 391) ⊢ |==> ptsToUninit ptr 0x190 := by
  refine Entails.trans
    (bupd_sep (forget_u64 ptr vecNoneNicheWord)
      (bupd_sep (bupd_uninit_pts (ptr + 8#64) [polyErrTagByte err] 1 rfl) (AtomSep.bupd_intro _)))
    (bupd_mono (Entails.of_eq ?_))
  rw [show ptr + 9#64 = (ptr + 8#64) + 1#64 by rw [BitVec.add_assoc]; rfl,
    ← ptsToUninit_add (addr := ptr + 8#64) (m := 1) (n := 391) (by decide),
    ← ptsToUninit_add (addr := ptr) (m := 8) (n := 392) (by decide)]

/-! ## 2. Pointer-Independent `OptPolyDecoderPBOwn` Relocation (`OptDecHeap`) -/

@[expose] def OptDecHeap (block : BitVec 64 → Nat → SepProp)
    (opt : Option PolynomialDecoder) (w22 : BitVec 64) (src32 : List (BitVec 8)) : SepProp :=
  match opt with
  | none => ⌜w22 = vecNoneNicheWord⌝
  | some dpb => ∃ₛ cap0 : Nat,
      ⌜cap0 < 2 ^ 63 ∧ w22 = BitVec.ofNat 64 cap0⌝ ∗
      ProtoPolyDecHeap block (pbToProtoPolyDecoder dpb) cap0 (src32.take 25)

theorem unpack_optPolyDecPB (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (opt : Option PolynomialDecoder) :
    OptPolyDecoderPBOwn block ptr .full opt ⊢
      ∃ₛ w22 : BitVec 64, ∃ₛ src32 : List (BitVec 8),
        ⌜ptr.toNat + 0x28 ≤ 2 ^ 64 ∧ src32.length = 32⌝ ∗
        ptsToU64 ptr .full w22 ∗ ptsTo (ptr + 8#64) .full src32 ∗
        OptDecHeap block opt w22 src32 := by
  cases opt with
  | none =>
    dsimp only [OptPolyDecoderPBOwn, OptDecHeap]
    apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro ⟨hbnd, htail⟩
    refine Entails.trans ?_ (sepExists_intro _ vecNoneNicheWord)
    refine Entails.trans ?_ (sepExists_intro _ tail)
    refine pure_sepConj_intro_left ⟨hbnd, htail⟩ ?_
    sep_rw [← sepConj_emp (ptsTo (ptr + 8#64) .full tail)]
    sep_rw [pure_intro (P := emp) (rfl : vecNoneNicheWord = vecNoneNicheWord)]; sep_perm
  | some dpb =>
    dsimp only [OptPolyDecoderPBOwn, PolynomialDecoderPBOwn, OptDecHeap]
    refine Entails.trans (unpack_protoPolyDecoderOwn block ptr (pbToProtoPolyDecoder dpb)) ?_
    apply sepExists_elim; intro cap0; apply sepExists_elim; intro mid25; apply sepExists_elim; intro pad7
    apply pure_sepConj_elim_left; intro ⟨hbnd, hc0, hmid, hpad⟩
    have hm : ptsTo (ptr + 8#64) .full (mid25 ++ pad7) =
        (ptsTo (ptr + 8#64) .full mid25 ∗ ptsTo (ptr + 0x21#64) .full pad7) := by
      rw [ptsTo_append (by simp [hmid, hpad]), hmid,
        show (ptr + 8#64) + BitVec.ofNat 64 25 = ptr + 0x21#64 by rw [BitVec.add_assoc]; rfl]
    have htake : (mid25 ++ pad7).take 25 = mid25 := by
      rw [List.take_append_of_le_length (Nat.le_of_eq hmid.symm), List.take_of_length_le (Nat.le_of_eq hmid)]
    refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 cap0))
    refine Entails.trans ?_ (sepExists_intro _ (mid25 ++ pad7))
    rw [htake, hm]; refine pure_sepConj_intro_left ⟨hbnd, by simp [hmid, hpad]⟩ ?_
    refine Entails.trans (show _ ⊢ ptsToU64 ptr .full (BitVec.ofNat 64 cap0) ∗
      (ptsTo (ptr + 8#64) .full mid25 ∗ ptsTo (ptr + 0x21#64) .full pad7) ∗
      ProtoPolyDecHeap block (pbToProtoPolyDecoder dpb) cap0 mid25 by sep_perm) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ cap0)
    exact pure_sepConj_intro_left ⟨hc0, rfl⟩ Entails.rfl

theorem repack_optPolyDec_some (block : BitVec 64 → Nat → SepProp)
    (dst : BitVec 64) (dpb : PolynomialDecoder) (w22 : BitVec 64) (src32 : List (BitVec 8))
    (hdst : dst.toNat + 0x28 ≤ 2 ^ 64) (h32 : src32.length = 32) :
    (ptsToU64 dst .full w22 ∗ ptsTo (dst + 8#64) .full src32 ∗
      OptDecHeap block (some dpb) w22 src32) ⊢
      ProtoPolyDecoderOwn block dst .full (pbToProtoPolyDecoder dpb) := by
  dsimp only [OptDecHeap]; conv_lhs => simp only [pure_sepConj_eq_exists, sepExists_sepConj_right]
  apply sepExists_elim; intro cap0; apply sepExists_elim; intro ⟨_, hw⟩; subst hw
  have hsp : src32 = src32.take 25 ++ src32.drop 25 := (List.take_append_drop 25 src32).symm
  have ht25 : (src32.take 25).length = 25 := by simp [List.length_take, h32]
  have hd7 : (src32.drop 25).length = 7 := by simp [List.length_drop, h32]
  conv in ptsTo (dst + 8#64) .full src32 => rw [hsp]
  rw [ptsTo_append (by simp [ht25, hd7]), ht25,
    show (dst + 8#64) + BitVec.ofNat 64 25 = dst + 0x21#64 by rw [BitVec.add_assoc]; rfl]
  refine Entails.trans (show _ ⊢ ptsToU64 dst .full (BitVec.ofNat 64 cap0) ∗
    ptsTo (dst + 8#64) .full (src32.take 25) ∗ ptsTo (dst + 0x21#64) .full (src32.drop 25) ∗
    ProtoPolyDecHeap block (pbToProtoPolyDecoder dpb) cap0 (src32.take 25) by sep_perm) ?_
  exact repack_protoPolyDecoderOwn block dst (pbToProtoPolyDecoder dpb) cap0
    (src32.take 25) (src32.drop 25) hdst hd7

theorem optDec_some_pure (block : BitVec 64 → Nat → SepProp)
    (dpb : PolynomialDecoder) (w22 : BitVec 64) (src32 : List (BitVec 8)) :
    OptDecHeap block (some dpb) w22 src32 ⊢
      ⌜∃ cap0 : Nat, cap0 < 2 ^ 63 ∧ w22 = BitVec.ofNat 64 cap0 ∧
        word32OfBytesLE (readSlice src32 16 4) 0 = dpb.ptsNeeded⌝ ∗
      OptDecHeap block (some dpb) w22 src32 := by
  dsimp only [OptDecHeap, ProtoPolyDecHeap, pbToProtoPolyDecoder]
  apply sepExists_elim; intro cap0; apply pure_sepConj_elim_left; intro ⟨hc0, hw22⟩
  apply sepExists_elim; intro buf0; apply pure_sepConj_elim_left; intro ⟨_, ht25⟩
  have hslice : readSlice src32 16 4 = leBytes32 dpb.ptsNeeded := by
    have hr : readSlice src32 16 4 = ((src32.take 25).drop 16).take 4 := by
      unfold readSlice; rw [List.drop_take]; simp [List.take_take]
    have h16 : (leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 dpb.pts.length)).length = 16 := by simp
    have hrest : src32.take 25 =
        (leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 dpb.pts.length)) ++
          (leBytes32 dpb.ptsNeeded ++ (leBytes32 dpb.polys ++ [if dpb.isComplete = true then 1#8 else 0#8])) := by
      simpa [List.append_assoc] using ht25
    rw [hr, hrest, List.drop_append_of_le_length (Nat.le_of_eq h16.symm),
      List.drop_eq_nil_of_le (Nat.le_of_eq h16), List.nil_append,
      List.take_append_of_le_length (by simp [leBytes32]), List.take_of_length_le (by simp [leBytes32])]
  refine pure_sepConj_intro_left ⟨cap0, hc0, hw22, by rw [hslice]; exact AtomSep.Pure.word32OfBytesLE_leBytes32 _⟩ ?_
  refine Entails.trans ?_ (sepExists_intro _ cap0)
  refine pure_sepConj_intro_left ⟨hc0, hw22⟩ ?_
  refine Entails.trans ?_ (sepExists_intro _ buf0)
  exact pure_sepConj_intro_left ⟨hc0, ht25⟩ Entails.rfl

theorem unpack_optDec_some_drop (block : BitVec 64 → Nat → SepProp)
    (addr : BitVec 64) (dpb : PolynomialDecoder) (w22 : BitVec 64) (src32 : List (BitVec 8))
    (h32 : src32.length = 32) :
    (ptsTo addr .full src32 ∗ OptDecHeap block (some dpb) w22 src32) ⊢
      ∃ₛ cap0 : Nat, ∃ₛ buf0 : BitVec 64,
        ⌜cap0 < 2 ^ 63 ∧ w22 = BitVec.ofNat 64 cap0⌝ ∗
        ptsToU64 addr .full buf0 ∗
        ptsToU64 (addr + 8#64) .full (BitVec.ofNat 64 dpb.pts.length) ∗
        ptsTo (addr + 16#64) .full (src32.drop 16) ∗
        NestedVecHeap block dpb.pts cap0 buf0 := by
  dsimp only [OptDecHeap, ProtoPolyDecHeap, pbToProtoPolyDecoder]
  rw [sepExists_sepConj_right]; apply sepExists_elim; intro cap0
  conv_lhs => rw [sepConj_comm]; simp only [sepConj_assoc]
  apply pure_sepConj_elim_left; intro ⟨hc0, hw22⟩
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro buf0
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro ⟨_, ht25⟩
  have ht16 : src32.take 16 = leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 dpb.pts.length) := by
    have h1 : src32.take 16 = (src32.take 25).take 16 := by simp [List.take_take]
    have hrest : src32.take 25 =
        (leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 dpb.pts.length)) ++
          (leBytes32 dpb.ptsNeeded ++ (leBytes32 dpb.polys ++ [if dpb.isComplete = true then 1#8 else 0#8])) := by
      simpa [List.append_assoc] using ht25
    rw [h1, hrest, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  have hm : ptsTo addr .full src32 =
      (ptsToU64 addr .full buf0 ∗ ptsToU64 (addr + 8#64) .full (BitVec.ofNat 64 dpb.pts.length) ∗
        ptsTo (addr + 16#64) .full (src32.drop 16)) := by
    conv_lhs => rw [(List.take_append_drop 16 src32).symm, ht16]
    rw [ptsTo_append (by simp [List.length_drop, h32]),
      show (leBytes64 buf0 ++ leBytes64 (BitVec.ofNat 64 dpb.pts.length)).length = 16 by simp,
      ptsTo_leBytes64_pair, sepConj_assoc]
  rw [hm]
  refine Entails.trans ?_ (sepExists_intro _ cap0)
  refine Entails.trans ?_ (sepExists_intro _ buf0)
  exact pure_sepConj_intro_left ⟨hc0, hw22⟩ (by sep_perm)

/-! ## 3. Pointer-Independent `UnchunkedCt1SentPBOwn` Relocation (`Ct1SentPBHeap`) -/

@[expose] def Ct1SentPBHeap (block : BitVec 64 → Nat → SepProp)
    (u : V1State.Unchunked.Ct1Sent) (capHdr : Nat) (mid120 : List (BitVec 8)) : SepProp :=
  ∃ₛ hdr16 es24 ct1_24 auth48 : List (BitVec 8),
    ⌜capHdr < 2 ^ 63 ∧ hdr16.length = 16 ∧ es24.length = 24 ∧
      ct1_24.length = 24 ∧ auth48.length = 48 ∧
      mid120 = hdr16 ++ (es24 ++ (ct1_24 ++ (auth48 ++ leBytes64 u.epoch)))⌝ ∗
    ByteVecHeap block u.hdr (leBytes64 (BitVec.ofNat 64 capHdr) ++ hdr16) ∗
    ByteVecHeap block u.es es24 ∗
    ByteVecHeap block u.ct1 ct1_24 ∗
    OptProtoAuthHeap block u.auth auth48

theorem unpack_unchunkedCt1SentPB (block : BitVec 64 → Nat → SepProp)
    (src : BitVec 64) (u : V1State.Unchunked.Ct1Sent) :
    UnchunkedCt1SentPBOwn block src .full u ⊢
      ∃ₛ capHdr : Nat, ∃ₛ mid120 : List (BitVec 8),
        ⌜src.toNat + 0x80 ≤ 2 ^ 64 ∧ capHdr < 2 ^ 63 ∧ mid120.length = 120⌝ ∗
        ptsToU64 src .full (BitVec.ofNat 64 capHdr) ∗
        ptsTo (src + 8#64) .full mid120 ∗
        Ct1SentPBHeap block u capHdr mid120 := by
  unfold UnchunkedCt1SentPBOwn Ct1SentPBHeap
  apply pure_sepConj_elim_left; intro hsrc
  sep_rw [unpack_byteVecOwn block src u.hdr]
  sep_rw [unpack_byteVecOwn24 block (src + 0x18#64) u.es]
  sep_rw [unpack_byteVecOwn24 block (src + 0x30#64) u.ct1]
  sep_rw [unpack_optProtoAuth block (src + 0x48#64) u.auth]
  conv_lhs => simp only [pure_sep_eq, sepExists_sepConj_left, sepExists_sepConj_right]
  apply sepExists_elim; intro capHdr; apply sepExists_elim; intro hdr16
  apply sepExists_elim; intro ⟨hc63, hhdr16⟩
  apply sepExists_elim; intro es24; apply sepExists_elim; intro hes24
  apply sepExists_elim; intro ct1_24; apply sepExists_elim; intro hct1_24
  apply sepExists_elim; intro auth48; apply sepExists_elim; intro hauth48
  set mid120 := hdr16 ++ (es24 ++ (ct1_24 ++ (auth48 ++ leBytes64 u.epoch)))
  have hmid : ptsTo (src + 8#64) .full mid120 =
      (ptsTo (src + 8#64) .full hdr16 ∗ ptsTo (src + 0x18#64) .full es24 ∗
        ptsTo (src + 0x30#64) .full ct1_24 ∗ ptsTo (src + 0x48#64) .full auth48 ∗
        ptsToU64 (src + 0x78#64) .full u.epoch) := by
    dsimp only [mid120]
    rw [ptsTo_append (by simp [hhdr16, hes24, hct1_24, hauth48]), hhdr16,
      ptsTo_append (by simp [hes24, hct1_24, hauth48]), hes24,
      ptsTo_append (by simp [hct1_24, hauth48]), hct1_24,
      ptsTo_append (by simp [hauth48]), hauth48]
    simp only [BitVec.add_assoc]; rfl
  refine Entails.trans ?_ (sepExists_intro _ capHdr)
  refine Entails.trans ?_ (sepExists_intro _ mid120)
  refine pure_sepConj_intro_left ⟨hsrc, hc63, by simp [mid120, hhdr16, hes24, hct1_24, hauth48]⟩ ?_
  rw [hmid]
  refine Entails.trans (show _ ⊢ ptsToU64 src .full (BitVec.ofNat 64 capHdr) ∗
    (ptsTo (src + 8#64) .full hdr16 ∗ ptsTo (src + 0x18#64) .full es24 ∗
      ptsTo (src + 0x30#64) .full ct1_24 ∗ ptsTo (src + 0x48#64) .full auth48 ∗
      ptsToU64 (src + 0x78#64) .full u.epoch) ∗
    (ByteVecHeap block u.hdr (leBytes64 (BitVec.ofNat 64 capHdr) ++ hdr16) ∗
      ByteVecHeap block u.es es24 ∗ ByteVecHeap block u.ct1 ct1_24 ∗
      OptProtoAuthHeap block u.auth auth48) by sep_perm) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
  refine Entails.trans ?_ (sepExists_intro _ hdr16)
  refine Entails.trans ?_ (sepExists_intro _ es24)
  refine Entails.trans ?_ (sepExists_intro _ ct1_24)
  refine Entails.trans ?_ (sepExists_intro _ auth48)
  exact pure_sepConj_intro_left ⟨hc63, hhdr16, hes24, hct1_24, hauth48, rfl⟩ Entails.rfl

theorem repack_unchunkedCt1SentPB (block : BitVec 64 → Nat → SepProp)
    (dst : BitVec 64) (u : V1State.Unchunked.Ct1Sent) (capHdr : Nat) (mid120 : List (BitVec 8))
    (hdst : dst.toNat + 0x80 ≤ 2 ^ 64) :
    (ptsToU64 dst .full (BitVec.ofNat 64 capHdr) ∗
      ptsTo (dst + 8#64) .full mid120 ∗
      Ct1SentPBHeap block u capHdr mid120) ⊢
      UnchunkedCt1SentPBOwn block dst .full u := by
  unfold Ct1SentPBHeap UnchunkedCt1SentPBOwn
  conv_lhs => simp only [pure_sep_eq, sepExists_sepConj_right]
  apply sepExists_elim; intro hdr16; apply sepExists_elim; intro es24
  apply sepExists_elim; intro ct1_24; apply sepExists_elim; intro auth48
  apply sepExists_elim; intro ⟨_, hhdr16, hes24, hct1_24, hauth48, hmid⟩; subst hmid
  have hm0 : (ptsToU64 dst .full (BitVec.ofNat 64 capHdr) ∗ ptsTo (dst + 8#64) .full hdr16) =
      ptsTo dst .full (leBytes64 (BitVec.ofNat 64 capHdr) ++ hdr16) := by
    rw [ptsTo_append (by simp [hhdr16]), leBytes64_length]; rfl
  rw [ptsTo_append (by simp [hhdr16, hes24, hct1_24, hauth48]), hhdr16,
    ptsTo_append (by simp [hes24, hct1_24, hauth48]), hes24,
    ptsTo_append (by simp [hct1_24, hauth48]), hct1_24,
    ptsTo_append (by simp [hauth48]), hauth48]
  simp only [BitVec.add_assoc]
  refine pure_sepConj_intro_left hdst ?_
  refine Entails.trans (show _ ⊢
    ((ptsToU64 dst .full (BitVec.ofNat 64 capHdr) ∗ ptsTo (dst + 8#64) .full hdr16) ∗
      ByteVecHeap block u.hdr (leBytes64 (BitVec.ofNat 64 capHdr) ++ hdr16)) ∗
    (ptsTo (dst + 24#64) .full es24 ∗ ByteVecHeap block u.es es24) ∗
    (ptsTo (dst + 48#64) .full ct1_24 ∗ ByteVecHeap block u.ct1 ct1_24) ∗
    (ptsTo (dst + 72#64) .full auth48 ∗ OptProtoAuthHeap block u.auth auth48) ∗
    ptsToU64 (dst + 120#64) .full u.epoch by sep_perm) ?_
  rw [hm0]
  refine (sepConj_mono_left _ (repack_byteVecOwn block dst u.hdr _ (by omega))).trans (sepConj_mono_right _ ?_)
  refine (sepConj_mono_left _ (repack_byteVecOwn block (dst + 0x18#64) u.es es24 (add_ofNat_bound hdst (by decide)))).trans (sepConj_mono_right _ ?_)
  refine (sepConj_mono_left _ (repack_byteVecOwn block (dst + 0x30#64) u.ct1 ct1_24 (add_ofNat_bound hdst (by decide)))).trans (sepConj_mono_right _ ?_)
  exact sepConj_mono_left _ (repack_optProtoAuth block (dst + 0x48#64) u.auth auth48 (add_ofNat_bound hdst (by decide)))

end LibsignalBinary.Proofs.Spqr.AutoStatesFromDecEngine
