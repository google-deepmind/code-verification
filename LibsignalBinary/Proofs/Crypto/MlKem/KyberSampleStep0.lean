/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0 -- proof-setup: allow-public-import

/-!
# Memory-Slice Combinators & Relocation-Free Segment Step Lemmas (`KyberSampleStep0`)

Provides stack pointer alignment helpers, `8`-byte rate-21 squeeze-lane folding
(`rate21LanesAt`, `fold_rate21LanesAt`, `fold_rate21_three`), `16`-byte polynomial slot-word
folding (`slot34WordsAt`, `poly32WordsAt`, `unfold_slot544_to_words34`, `fold_words32_to_take512`),
and relocation-free segment memory step theorems (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep0

open Arm64 (leBytes16 leBytes32 leBytes64 leBytes128 word32OfBytesLE word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac MachineRegs Reaches
  regsOwn ptsTo ptsToUninit emp
)
open AtomSep.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (lane64)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState unpackLane64 keccakExtractRate
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (leBytes64_eq_unpackLane64)

/-! ## 1. Pointer Alignment & Byte-Slice Decomposition Lemmas -/

private theorem testBit_16m_11 (m k : Nat) (hk : k < 4) :
    ((16 * m).testBit k || (11).testBit k) = (16 * m + 11).testBit k := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · have h1 : 16 * m / 2 ^ 0 % 2 = 0 := by omega
    have h2 : (16 * m + 11) / 2 ^ 0 % 2 = 1 := by omega
    simp only [Nat.testBit_eq_decide_div_mod_eq, h1, h2]; decide
  · have h1 : 16 * m / 2 ^ 1 % 2 = 0 := by omega
    have h2 : (16 * m + 11) / 2 ^ 1 % 2 = 1 := by omega
    simp only [Nat.testBit_eq_decide_div_mod_eq, h1, h2]; decide
  · have h1 : 16 * m / 2 ^ 2 % 2 = 0 := by omega
    have h2 : (16 * m + 11) / 2 ^ 2 % 2 = 0 := by omega
    simp only [Nat.testBit_eq_decide_div_mod_eq, h1, h2]; decide
  · have h1 : 16 * m / 2 ^ 3 % 2 = 0 := by omega
    have h2 : (16 * m + 11) / 2 ^ 3 % 2 = 1 := by omega
    simp only [Nat.testBit_eq_decide_div_mod_eq, h1, h2]; decide

theorem bv64_aligned16_orr_11 {sp off : BitVec 64}
    (hsp16 : sp.toNat % 16 = 0) (hoff16 : off.toNat % 16 = 0) :
    (sp + off) ||| 11#64 = (sp + off) + 11#64 := by
  set v := sp + off
  have hv16 : v.toNat % 16 = 0 := by rw [BitVec.toNat_add]; omega
  set m := v.toNat / 16
  have hvm : v.toNat = 16 * m := by omega
  have hm_lt : m < 2 ^ 60 := by have := v.isLt; omega
  have hadd : (v + 11#64).toNat = 16 * m + 11 := by
    rw [BitVec.toNat_add, hvm]
    change (16 * m + 11) % 2 ^ 64 = 16 * m + 11
    omega
  ext k hk
  rw [BitVec.getElem_or, BitVec.getElem_eq_testBit_toNat v k hk,
      BitVec.getElem_eq_testBit_toNat (11#64) k hk,
      BitVec.getElem_eq_testBit_toNat (v + 11#64) k hk,
      hvm, hadd, show (11#64).toNat = 11 from rfl]
  by_cases hk4 : k < 4
  · exact testBit_16m_11 m k hk4
  · obtain ⟨j, rfl⟩ : ∃ j, k = 4 + j := ⟨k - 4, by omega⟩
    have hp : 2 ^ (4 + j) = 16 * 2 ^ j := by rw [Nat.pow_add]
    have hd1 : (16 * m) / (16 * 2 ^ j) = m / 2 ^ j := by
      rw [← Nat.div_div_eq_div_mul]; congr 1; omega
    have hd2 : (16 * m + 11) / (16 * 2 ^ j) = m / 2 ^ j := by
      rw [← Nat.div_div_eq_div_mul]; congr 1; omega
    have hd3 : 11 / (16 * 2 ^ j) = 0 := by
      have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      exact Nat.div_eq_of_lt (by omega)
    simp only [Nat.testBit_eq_decide_div_mod_eq, hp, hd1, hd2, hd3, Nat.zero_mod,
      Nat.reduceEqDiff, decide_false, Bool.or_false]

theorem sp_off_no_wrap {sp : BitVec 64} {maxEnd off sz : Nat}
    (hbnd : sp.toNat + maxEnd ≤ 2 ^ 64) (hle : off + sz ≤ maxEnd) :
    (sp + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  by_cases hsz : sz = 0
  · subst hsz; have := (sp + BitVec.ofNat 64 off).isLt; omega
  · have hoff_lt : off < 2 ^ 64 := by omega
    have htn : (BitVec.ofNat 64 off).toNat = off := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff_lt]
    rw [BitVec.toNat_add, htn, Nat.mod_eq_of_lt (by omega)]
    omega

@[simp] theorem truncate64_eq_lane64_0 (v : BitVec 128) :
    v.truncate 64 = lane64 v ⟨0, by decide⟩ := by
  ext k hk; simp [lane64]

theorem leBytes128_eq_lanes64 (v : BitVec 128) :
    leBytes128 v = leBytes64 (lane64 v ⟨0, by decide⟩) ++ leBytes64 (lane64 v ⟨1, by decide⟩) := rfl

/-! ## 2. Uninitialized Ranges, Rate-21 Squeeze Folding, & `544`-Byte Slot Word Folding -/

@[expose] def uninit8Range (sp : BitVec 64) (startOff : Nat) : Nat → SepProp
  | 0 => emp
  | 1 => ptsToUninit (sp + BitVec.ofNat 64 startOff) 8
  | k + 2 =>
    ptsToUninit (sp + BitVec.ofNat 64 startOff) 8 ∗
      uninit8Range sp (startOff + 8) (k + 1)

theorem ptsToUninit_eq_uninit8Range {sp : BitVec 64} (startOff : Nat) :
    ∀ (count : Nat), 8 * count ≤ 2 ^ 64 →
      ptsToUninit (sp + BitVec.ofNat 64 startOff) (8 * count) =
        uninit8Range sp startOff count
  | 0, _ => AtomSep.ptsToUninit_zero _
  | 1, _ => by simp [uninit8Range]
  | k + 2, hbnd => by
    have hmul : 8 * (k + 2) = 8 + 8 * (k + 1) := by omega
    rw [hmul, AtomSep.ptsToUninit_add (m := 8) (n := 8 * (k + 1)) (by omega),
        AtomSep.atomAddr_add_off_add sp startOff 8,
        ptsToUninit_eq_uninit8Range (startOff + 8) (k + 1) (by omega)]
    rfl

@[expose] def uninit16Range (sp : BitVec 64) (startOff : Nat) : Nat → SepProp
  | 0 => emp
  | 1 => ptsToUninit (sp + BitVec.ofNat 64 startOff) 16
  | k + 2 =>
    ptsToUninit (sp + BitVec.ofNat 64 startOff) 16 ∗
      uninit16Range sp (startOff + 16) (k + 1)

theorem ptsToUninit_eq_uninit16Range {sp : BitVec 64} (startOff : Nat) :
    ∀ (count : Nat), 16 * count ≤ 2 ^ 64 →
      ptsToUninit (sp + BitVec.ofNat 64 startOff) (16 * count) =
        uninit16Range sp startOff count
  | 0, _ => AtomSep.ptsToUninit_zero _
  | 1, _ => by simp [uninit16Range]
  | k + 2, hbnd => by
    have hmul : 16 * (k + 2) = 16 + 16 * (k + 1) := by omega
    rw [hmul, AtomSep.ptsToUninit_add (m := 16) (n := 16 * (k + 1)) (by omega),
        AtomSep.atomAddr_add_off_add sp startOff 16,
        ptsToUninit_eq_uninit16Range (startOff + 16) (k + 1) (by omega)]
    rfl

@[expose] def rate21LanesFrom (sp : BitVec 64) (startOff : Nat) (s : KeccakState) :
    Nat → Nat → SepProp
  | _, 0 => emp
  | idx, 1 => ptsTo (sp + BitVec.ofNat 64 startOff) .full (leBytes64 (s.getD idx 0#64))
  | idx, k + 2 =>
    ptsTo (sp + BitVec.ofNat 64 startOff) .full (leBytes64 (s.getD idx 0#64)) ∗
      rate21LanesFrom sp (startOff + 8) s (idx + 1) (k + 1)

@[expose] def rate21LanesAt (sp : BitVec 64) (startOff : Nat) (s : KeccakState) : SepProp :=
  rate21LanesFrom sp startOff s 0 21

private theorem map_range_flatten_len8 {α : Type} (f : Nat → List α)
    (hf : ∀ j, (f j).length = 8) :
    ∀ n : Nat, (((List.range n).map f).flatten).length = 8 * n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.flatten_append, List.length_append,
        map_range_flatten_len8 f hf n, List.map_cons, List.map_nil,
        List.flatten_cons, List.flatten_nil, List.append_nil, hf n]
    omega

private theorem fold_rate21LanesFrom_bytes {sp : BitVec 64} (startOff idx : Nat) (s : KeccakState) :
    ∀ (cnt : Nat), 8 * cnt ≤ 2 ^ 64 →
      rate21LanesFrom sp startOff s idx cnt =
        ptsTo (sp + BitVec.ofNat 64 startOff) .full
          (((List.range cnt).map fun j => leBytes64 (s.getD (idx + j) 0#64)).flatten)
  | 0, _ => (AtomSep.ptsTo_nil _ _).symm
  | 1, _ => by simp [rate21LanesFrom]
  | k + 2, hbnd => by
    have ih := fold_rate21LanesFrom_bytes (sp := sp) (startOff + 8) (idx + 1) s (k + 1) (by omega)
    dsimp only [rate21LanesFrom]
    rw [ih, List.range_succ_eq_map (n := k + 1)]
    simp only [List.map_cons, Nat.add_zero, List.flatten_cons, List.map_map, Function.comp_def,
      Nat.succ_eq_add_one]
    have hfn :
        (fun x => leBytes64 (s.getD (idx + (x + 1)) 0#64)) =
          (fun j => leBytes64 (s.getD (idx + 1 + j) 0#64)) := by
      funext x; congr 2; omega
    rw [hfn]
    have hlen8 : (leBytes64 (s.getD idx 0#64)).length = 8 := AtomSep.length_leBytes64 _
    have hrest_len :
        (((List.range (k + 1)).map fun j => leBytes64 (s.getD (idx + 1 + j) 0#64)).flatten).length =
          8 * (k + 1) :=
      map_range_flatten_len8 _ (fun j => AtomSep.length_leBytes64 _) (k + 1)
    rw [AtomSep.ptsTo_append (by rw [hlen8, hrest_len]; omega), hlen8,
        AtomSep.atomAddr_add_off_add sp startOff 8]

theorem fold_rate21LanesAt {sp : BitVec 64} {startOff : Nat} (s : KeccakState) :
    rate21LanesAt sp startOff s =
      ptsTo (sp + BitVec.ofNat 64 startOff) .full (keccakExtractRate 21 s) := by
  rw [rate21LanesAt, fold_rate21LanesFrom_bytes (sp := sp) startOff 0 s 21 (by decide)]
  apply congrArg (ptsTo (sp + BitVec.ofNat 64 startOff) .full)
  unfold keccakExtractRate
  simp only [Nat.zero_add, leBytes64_eq_unpackLane64]

theorem keccakExtractRate_21_len (s : KeccakState) :
    (keccakExtractRate 21 s).length = 168 := by
  unfold keccakExtractRate
  have hfn : (fun i => unpackLane64 (s.getD i 0#64)) =
      (fun i => leBytes64 (s.getD i 0#64)) := by
    funext i; exact (leBytes64_eq_unpackLane64 _).symm
  rw [hfn, map_range_flatten_len8 _ (fun j => AtomSep.length_leBytes64 _) 21]

theorem fold_rate21_three {sp : BitVec 64} {startOff : Nat} (b0 b1 b2 : KeccakState) :
    (ptsTo (sp + BitVec.ofNat 64 startOff) .full (keccakExtractRate 21 b0) ∗
      (ptsTo (sp + BitVec.ofNat 64 (startOff + 168)) .full (keccakExtractRate 21 b1) ∗
        ptsTo (sp + BitVec.ofNat 64 (startOff + 336)) .full (keccakExtractRate 21 b2))) =
      ptsTo (sp + BitVec.ofNat 64 startOff) .full
        (keccakExtractRate 21 b0 ++ keccakExtractRate 21 b1 ++ keccakExtractRate 21 b2) := by
  have h0 := keccakExtractRate_21_len b0
  have h1 := keccakExtractRate_21_len b1
  have h2 := keccakExtractRate_21_len b2
  symm
  rw [List.append_assoc,
      AtomSep.ptsTo_append (by rw [List.length_append, h0, h1, h2]; decide), h0,
      AtomSep.atomAddr_add_off_add sp startOff 168,
      AtomSep.ptsTo_append (by rw [h1, h2]; decide), h1,
      AtomSep.atomAddr_add_off_add sp (startOff + 168) 168]

private theorem leBytes128_word128OfBytesLE_len16 (c : List (BitVec 8)) (hc : c.length = 16) :
    leBytes128 (word128OfBytesLE c 0) = c := by
  rcases c with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7,
    _ | ⟨x8, _ | ⟨x9, _ | ⟨x10, _ | ⟨x11, _ | ⟨x12, _ | ⟨x13, _ | ⟨x14, _ | ⟨x15, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals first | (simp only [List.length_cons, List.length_nil] at hc; omega) | (
    dsimp only [leBytes128, leBytes64, leBytes32, leBytes16,
      word128OfBytesLE, word64OfBytesLE, word32OfBytesLE,
      List.append_cons, List.nil_append,
      List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
    refine List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_,
      List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_,
      List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_,
      List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_,
      List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_, List.cons_eq_cons.mpr ⟨?_,
      List.cons_eq_cons.mpr ⟨?_, rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals (
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i8 <;>
        first | omega | (simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; rfl)))

private theorem word128OfBytesLE_eq_slice16 (bs : List (BitVec 8)) (off : Nat) :
    word128OfBytesLE bs off = word128OfBytesLE ((bs.drop off).take 16) 0 := by
  have hgd : ∀ k < 16, bs.getD (off + k) 0#8 = ((bs.drop off).take 16).getD k 0#8 := by
    intro k hk
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt hk, List.getElem?_drop]
  simp only [word128OfBytesLE, word64OfBytesLE, word32OfBytesLE, Nat.zero_add, Nat.add_assoc]
  rw [show bs.getD off 0#8 = bs.getD (off + 0) 0#8 by simp,
      hgd 0 (by decide), hgd 1 (by decide), hgd 2 (by decide), hgd 3 (by decide),
      hgd 4 (by decide), hgd 5 (by decide), hgd 6 (by decide), hgd 7 (by decide),
      hgd 8 (by decide), hgd 9 (by decide), hgd 10 (by decide), hgd 11 (by decide),
      hgd 12 (by decide), hgd 13 (by decide), hgd 14 (by decide), hgd 15 (by decide)]

private theorem leBytes128_word128_slice {bs : List (BitVec 8)} {off : Nat}
    (hoff : off + 16 ≤ bs.length) :
    leBytes128 (word128OfBytesLE bs off) = (bs.drop off).take 16 := by
  rw [word128OfBytesLE_eq_slice16 bs off]
  exact leBytes128_word128OfBytesLE_len16 _ (by simp; omega)

@[expose] def slotWordsFrom (sp : BitVec 64) (startOff : Nat) (bs : List (BitVec 8)) :
    Nat → Nat → SepProp
  | _, 0 => emp
  | byteOff, 1 =>
    ptsTo (sp + BitVec.ofNat 64 startOff) .full (leBytes128 (word128OfBytesLE bs byteOff))
  | byteOff, k + 2 =>
    ptsTo (sp + BitVec.ofNat 64 startOff) .full (leBytes128 (word128OfBytesLE bs byteOff)) ∗
      slotWordsFrom sp (startOff + 16) bs (byteOff + 16) (k + 1)

theorem slotWordsFrom_eq_ptsTo_slice {sp : BitVec 64} (startOff : Nat) (bs : List (BitVec 8)) :
    ∀ (byteOff cnt : Nat),
      byteOff + 16 * cnt ≤ bs.length →
      16 * cnt ≤ 2 ^ 64 →
      slotWordsFrom sp startOff bs byteOff cnt =
        ptsTo (sp + BitVec.ofNat 64 startOff) .full ((bs.drop byteOff).take (16 * cnt))
  | _, 0, _, _ => by simp [slotWordsFrom, AtomSep.ptsTo_nil]
  | byteOff, 1, hlen, _ => by
    simp only [slotWordsFrom, Nat.mul_one]
    rw [leBytes128_word128_slice hlen]
  | byteOff, k + 2, hlen, hbnd => by
    have ih := slotWordsFrom_eq_ptsTo_slice (sp := sp) (startOff + 16) bs (byteOff + 16) (k + 1)
      (by omega) (by omega)
    dsimp only [slotWordsFrom]
    rw [ih, leBytes128_word128_slice (by omega)]
    have hsplit : (bs.drop byteOff).take (16 * (k + 2)) =
        (bs.drop byteOff).take 16 ++ (bs.drop (byteOff + 16)).take (16 * (k + 1)) := by
      have hmul : 16 * (k + 2) = 16 + 16 * (k + 1) := by omega
      rw [hmul, ← List.take_append_drop 16 ((bs.drop byteOff).take (16 + 16 * (k + 1))),
          List.take_take, Nat.min_eq_left (by omega),
          List.drop_take, List.drop_drop, Nat.add_sub_cancel_left]
    have h16 : ((bs.drop byteOff).take 16).length = 16 := by simp; omega
    have hrest : ((bs.drop (byteOff + 16)).take (16 * (k + 1))).length = 16 * (k + 1) := by
      simp; omega
    rw [hsplit, AtomSep.ptsTo_append (by rw [h16, hrest]; omega), h16,
        AtomSep.atomAddr_add_off_add sp startOff 16]

@[expose] def slot34WordsAt (sp : BitVec 64) (startOff : Nat) (bs : List (BitVec 8)) : SepProp :=
  slotWordsFrom sp startOff bs 0 34

@[expose] def poly32WordsAt (sp : BitVec 64) (startOff : Nat) (bs : List (BitVec 8)) : SepProp :=
  slotWordsFrom sp startOff bs 0 32

theorem unfold_slot544_to_words34 {sp : BitVec 64} {startOff : Nat} {bs : List (BitVec 8)}
    (hlen : bs.length = 544) :
    ptsTo (sp + BitVec.ofNat 64 startOff) .full bs = slot34WordsAt sp startOff bs := by
  rw [slot34WordsAt, slotWordsFrom_eq_ptsTo_slice startOff bs 0 34 (by omega) (by decide)]
  simp [List.take_of_length_le (by omega : bs.length ≤ 16 * 34)]

theorem fold_words32_to_take512 {sp : BitVec 64} {startOff : Nat} {bs : List (BitVec 8)}
    (hlen : 512 ≤ bs.length) :
    poly32WordsAt sp startOff bs = ptsTo (sp + BitVec.ofNat 64 startOff) .full (bs.take 512) := by
  rw [poly32WordsAt, slotWordsFrom_eq_ptsTo_slice startOff bs 0 32 (by omega) (by decide)]
  simp

/-! ## 3. Relocation-Free Paired & `8`-Byte Memory Segment Step Lemmas -/

private theorem checkMemSPAligned_strSimd_of_mod16 (sz : Arm64.SimdMemSize) (vt : Arm64.VReg)
    (addr : Arm64.AddrMode) {rb : MachineRegs} (hsp16 : rb.sp.toNat % 16 = 0) :
    AtomSep.checkMemSPAligned (.strSimd sz vt addr) rb = true := by
  have hal : rb.spAligned = true := AtomSep.spAligned_of_mod16 hsp16
  cases addr with
  | Offset r _ | PreIndex r _ | PostIndex r _ | UnscaledOffset r _ | RegOffset r _ _ _ =>
    cases r <;> first | exact hal | rfl

private theorem checkMemSPAligned_stpSimd_of_mod16 (sz : Arm64.SimdMemSize) (vt1 vt2 : Arm64.VReg)
    (addr : Arm64.AddrMode) {rb : MachineRegs} (hsp16 : rb.sp.toNat % 16 = 0) :
    AtomSep.checkMemSPAligned (.stpSimd sz vt1 vt2 addr) rb = true := by
  have hal : rb.spAligned = true := AtomSep.spAligned_of_mod16 hsp16
  cases addr with
  | Offset r _ | PreIndex r _ | PostIndex r _ | UnscaledOffset r _ | RegOffset r _ _ _ =>
    cases r <;> first | exact hal | rfl

theorem bupd_uninit16_at_tail {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C R rTail RAfter : SepProp} {addr : BitVec 64} {oldVal : BitVec 128}
    {post : BitVec 64 → SepProp}
    (hpull : rTail = ptsTo addr .full (leBytes128 oldVal) ∗ RAfter)
    (hnext : Reaches onExit pc (C ∗ (R ∗ (ptsToUninit addr 16 ∗ RAfter))) post) :
    Reaches onExit pc (C ∗ (R ∗ rTail)) post := by
  rw [hpull]
  have hb : (C ∗ (R ∗ (ptsTo addr .full (leBytes128 oldVal) ∗ RAfter))) ⊢
      |==> (C ∗ (R ∗ (ptsToUninit addr 16 ∗ RAfter))) := by
    have h1 := AtomSep.ptsTo_uninit_of_full addr (leBytes128 oldVal)
    rw [AtomSep.length_leBytes128] at h1
    exact (AtomSep.sepConj_mono_right C (AtomSep.sepConj_mono_right R
      ((AtomSep.sepConj_mono_left RAfter h1).trans (AtomSep.bupd_frame_r _ _)))).trans
      ((AtomSep.sepConj_mono_right C (AtomSep.bupd_frame_l R _)).trans (AtomSep.bupd_frame_l C _))
  exact AtomSep.Reaches.bupd_left hb hnext

theorem bupd_uninit8_at_tail {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C R rTail RAfter : SepProp} {addr : BitVec 64} {oldVal : BitVec 64}
    {post : BitVec 64 → SepProp}
    (hpull : rTail = ptsTo addr .full (leBytes64 oldVal) ∗ RAfter)
    (hnext : Reaches onExit pc (C ∗ (R ∗ (ptsToUninit addr 8 ∗ RAfter))) post) :
    Reaches onExit pc (C ∗ (R ∗ rTail)) post := by
  rw [hpull]
  have hb : (C ∗ (R ∗ (ptsTo addr .full (leBytes64 oldVal) ∗ RAfter))) ⊢
      |==> (C ∗ (R ∗ (ptsToUninit addr 8 ∗ RAfter))) := by
    have h1 := AtomSep.ptsTo_uninit_of_full addr (leBytes64 oldVal)
    rw [AtomSep.length_leBytes64] at h1
    exact (AtomSep.sepConj_mono_right C (AtomSep.sepConj_mono_right R
      ((AtomSep.sepConj_mono_left RAfter h1).trans (AtomSep.bupd_frame_r _ _)))).trans
      ((AtomSep.sepConj_mono_right C (AtomSep.bupd_frame_l R _)).trans (AtomSep.bupd_frame_l C _))
  exact AtomSep.Reaches.bupd_left hb hnext

theorem step_seg_ldp128_sp {onExit : ProcessOutcome → Prop} {rTail RAfter : SepProp}
    {atom : CodeAtom} {pl : LinkPlacement} {len off off4 : Nat} {w : BitVec 32}
    {vt1 vt2 : Arm64.VReg} {imm imm16 : BitVec 64} {dq : Dfrac} {val1 val2 : BitVec 128}
    {rb rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (hlen : atom.bytes.length = len) (hnorel : atom.relocs = [])
    (hal_atom : Nat.max atom.align 4 % 4 = 0)
    (hoff_al : off % 4 = 0) (hoff_bnd : off + 4 ≤ len) (hoff4 : off + 4 = off4)
    (hw : word32OfBytesLE atom.bytes off = w)
    (hdec : Arm64.decode w = some (.ldpSimd .Q128 vt1 vt2 (.Offset .sp imm)))
    (hsp16 : rb.sp.toNat % 16 = 0)
    (himm16 : imm + 16#64 = imm16)
    (hrb' : (rb.writeVReg128 vt1 val1).writeVReg128 vt2 val2 = rb')
    (hpull : rTail = ptsTo (rb.sp + imm) dq (leBytes128 val1) ∗
      (ptsTo (rb.sp + imm16) dq (leBytes128 val2) ∗ RAfter))
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off4)
      (CodeAtomLoaded atom pl ∗ regsOwn rb' ∗
        (ptsTo (rb.sp + imm) dq (leBytes128 val1) ∗
          (ptsTo (rb.sp + imm16) dq (leBytes128 val2) ∗ RAfter))) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ rTail) post := by
  have hjoin :
      (ptsTo (rb.sp + imm) dq (leBytes128 val1) ∗ ptsTo (rb.sp + imm16) dq (leBytes128 val2)) =
        ptsTo (rb.sp + imm) dq (leBytes128 val1 ++ leBytes128 val2) := by
    rw [AtomSep.ptsTo_append (by rw [AtomSep.length_leBytes128, AtomSep.length_leBytes128]; decide),
        AtomSep.length_leBytes128, BitVec.add_assoc, show BitVec.ofNat 64 16 = 16#64 from rfl, himm16]
  rw [hpull, ← AtomSep.sepConj_assoc (ptsTo (rb.sp + imm) dq (leBytes128 val1)), hjoin]
  have hrel_none : AtomSep.ObjLink.relocSiteAt atom.relocs off = none := by rw [hnorel]; rfl
  have hdec' : Arm64.decode (word32OfBytesLE atom.bytes off) =
      some (.ldpSimd .Q128 vt1 vt2 (.Offset .sp imm)) := by rw [hw]; exact hdec
  have hspAl : AtomSep.checkMemSPAligned (.ldpSimd .Q128 vt1 vt2 (.Offset .sp imm)) rb = true :=
    AtomSep.spAligned_of_mod16 hsp16
  have hblen : (leBytes128 val1 ++ leBytes128 val2).length = 32 := by
    rw [List.length_append, AtomSep.length_leBytes128, AtomSep.length_leBytes128]
  have hfin : AtomSep.evalMemReadFinish? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (.ldpSimd .Q128 vt1 vt2 (.Offset .sp imm)) rb (leBytes128 val1 ++ leBytes128 val2) =
      some ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64, rb') := by
    dsimp only [AtomSep.evalMemReadFinish?, AtomSep.evalAddrModePure, MachineRegs.readReg64,
      AtomSep.decodeSimdSizedPure, AtomSep.applyAddrWritebackPure, Arm64.SimdMemSize.bytes]
    rw [AtomSep.word128OfBytesLE_append_leBytes128_zero,
        AtomSep.word128OfBytesLE_append_leBytes128_sixteen,
        AtomSep.Pure.word128OfBytesLE_leBytes128, hrb']
  refine AtomSep.step_atom_memRead_noReloc (AtomSep.Entails.refl _) hoff_al (by omega)
    hrel_none hal_atom hdec' hspAl rfl hblen hfin ?_
  rw [AtomSep.atomAddr_add_off_add4, hoff4, ← hjoin, AtomSep.sepConj_assoc]
  exact hcont

theorem step_seg_stp128_uninit_sp {onExit : ProcessOutcome → Prop} {rTail RAfter : SepProp}
    {atom : CodeAtom} {pl : LinkPlacement} {len off off4 : Nat} {w : BitVec 32}
    {vt1 vt2 : Arm64.VReg} {imm imm16 : BitVec 64} {val1 val2 : BitVec 128}
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hlen : atom.bytes.length = len) (hnorel : atom.relocs = [])
    (hal_atom : Nat.max atom.align 4 % 4 = 0)
    (hoff_al : off % 4 = 0) (hoff_bnd : off + 4 ≤ len) (hoff4 : off + 4 = off4)
    (hw : word32OfBytesLE atom.bytes off = w)
    (hdec : Arm64.decode w = some (.stpSimd .Q128 vt1 vt2 (.Offset .sp imm)))
    (hsp16 : rb.sp.toNat % 16 = 0)
    (himm16 : imm + 16#64 = imm16)
    (hv1 : rb.readVReg128 vt1 = val1) (hv2 : rb.readVReg128 vt2 = val2)
    (hpull : rTail = ptsToUninit (rb.sp + imm) 16 ∗ (ptsToUninit (rb.sp + imm16) 16 ∗ RAfter))
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off4)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗
        (ptsTo (rb.sp + imm) .full (leBytes128 val1) ∗
          (ptsTo (rb.sp + imm16) .full (leBytes128 val2) ∗ RAfter))) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ rTail) post := by
  have hu : (ptsToUninit (rb.sp + imm) 16 ∗ ptsToUninit (rb.sp + imm16) 16) =
      ptsToUninit (rb.sp + imm) (leBytes128 val1 ++ leBytes128 val2).length := by
    rw [List.length_append, AtomSep.length_leBytes128, AtomSep.length_leBytes128,
        AtomSep.ptsToUninit_add (addr := rb.sp + imm) (m := 16) (n := 16) (by decide),
        BitVec.add_assoc, show BitVec.ofNat 64 16 = 16#64 from rfl, himm16]
  have hp : ptsTo (rb.sp + imm) .full (leBytes128 val1 ++ leBytes128 val2) =
      (ptsTo (rb.sp + imm) .full (leBytes128 val1) ∗ ptsTo (rb.sp + imm16) .full (leBytes128 val2)) := by
    rw [AtomSep.ptsTo_append (by rw [AtomSep.length_leBytes128, AtomSep.length_leBytes128]; decide),
        AtomSep.length_leBytes128, BitVec.add_assoc, show BitVec.ofNat 64 16 = 16#64 from rfl, himm16]
  rw [hpull, ← AtomSep.sepConj_assoc (ptsToUninit (rb.sp + imm) 16), hu]
  have hrel_none : AtomSep.ObjLink.relocSiteAt atom.relocs off = none := by rw [hnorel]; rfl
  have hdec' : Arm64.decode (word32OfBytesLE atom.bytes off) =
      some (.stpSimd .Q128 vt1 vt2 (.Offset .sp imm)) := by rw [hw]; exact hdec
  have hspAl : AtomSep.checkMemSPAligned (.stpSimd .Q128 vt1 vt2 (.Offset .sp imm)) rb = true :=
    AtomSep.spAligned_of_mod16 hsp16
  have hev : AtomSep.evalMemWrite? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (.stpSimd .Q128 vt1 vt2 (.Offset .sp imm)) rb =
      some (rb.sp + imm, leBytes128 val1 ++ leBytes128 val2,
        (pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64, rb) := by
    dsimp only [AtomSep.evalMemWrite?, AtomSep.evalAddrModePure, MachineRegs.readReg64,
      AtomSep.encodeSimdSizedPure, AtomSep.applyAddrWritebackPure]
    rw [hv1, hv2]
  refine AtomSep.step_atom_memWrite_uninit_noReloc (AtomSep.Entails.refl _) hoff_al (by omega)
    hrel_none hal_atom hdec' hspAl hev ?_
  rw [AtomSep.atomAddr_add_off_add4, hoff4, hp, AtomSep.sepConj_assoc]
  exact hcont

theorem step_seg_ldrx_sp {onExit : ProcessOutcome → Prop} {rTail RAfter : SepProp}
    {atom : CodeAtom} {pl : LinkPlacement} {len off off4 : Nat} {w : BitVec 32}
    {rt : Arm64.Reg} {imm : BitVec 64} {dq : Dfrac} {val : BitVec 64}
    {rb rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (hlen : atom.bytes.length = len) (hnorel : atom.relocs = [])
    (hal_atom : Nat.max atom.align 4 % 4 = 0)
    (hoff_al : off % 4 = 0) (hoff_bnd : off + 4 ≤ len) (hoff4 : off + 4 = off4)
    (hw : word32OfBytesLE atom.bytes off = w)
    (hdec : Arm64.decode w = some (.ldr .W64 .X64 false rt (.Offset .sp imm)))
    (hsp16 : rb.sp.toNat % 16 = 0)
    (hrb' : rb.writeReg .W64 rt val = rb')
    (hpull : rTail = ptsTo (rb.sp + imm) dq (leBytes64 val) ∗ RAfter)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off4)
      (CodeAtomLoaded atom pl ∗ regsOwn rb' ∗
        (ptsTo (rb.sp + imm) dq (leBytes64 val) ∗ RAfter)) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ rTail) post := by
  rw [hpull]
  have hrel_none : AtomSep.ObjLink.relocSiteAt atom.relocs off = none := by rw [hnorel]; rfl
  have hdec' : Arm64.decode (word32OfBytesLE atom.bytes off) =
      some (.ldr .W64 .X64 false rt (.Offset .sp imm)) := by rw [hw]; exact hdec
  have hspAl : AtomSep.checkMemSPAligned (.ldr .W64 .X64 false rt (.Offset .sp imm)) rb = true :=
    AtomSep.spAligned_of_mod16 hsp16
  have hfin : AtomSep.evalMemReadFinish? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (.ldr .W64 .X64 false rt (.Offset .sp imm)) rb (leBytes64 val) =
      some ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64, rb') := by
    dsimp only [AtomSep.evalMemReadFinish?, AtomSep.evalAddrModePure, MachineRegs.readReg64,
      AtomSep.decodeMemSizedPure, AtomSep.applyAddrWritebackPure]
    rw [AtomSep.Pure.word64OfBytesLE_leBytes64, hrb']
  refine AtomSep.step_atom_memRead_noReloc (AtomSep.Entails.refl _) hoff_al (by omega)
    hrel_none hal_atom hdec' hspAl rfl (AtomSep.length_leBytes64 val) hfin ?_
  rw [AtomSep.atomAddr_add_off_add4, hoff4]; exact hcont

theorem step_seg_strx_uninit8_sp {onExit : ProcessOutcome → Prop} {rTail RAfter : SepProp}
    {atom : CodeAtom} {pl : LinkPlacement} {len off off4 : Nat} {w : BitVec 32}
    {rt : Arm64.Reg} {imm : BitVec 64} {val : BitVec 64}
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hlen : atom.bytes.length = len) (hnorel : atom.relocs = [])
    (hal_atom : Nat.max atom.align 4 % 4 = 0)
    (hoff_al : off % 4 = 0) (hoff_bnd : off + 4 ≤ len) (hoff4 : off + 4 = off4)
    (hw : word32OfBytesLE atom.bytes off = w)
    (hdec : Arm64.decode w = some (.str .X64 rt (.Offset .sp imm)))
    (hsp16 : rb.sp.toNat % 16 = 0)
    (hval : rb.readReg64 rt = val)
    (hpull : rTail = ptsToUninit (rb.sp + imm) 8 ∗ RAfter)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off4)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗
        (ptsTo (rb.sp + imm) .full (leBytes64 val) ∗ RAfter)) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ rTail) post := by
  rw [hpull, ← AtomSep.length_leBytes64 val]
  have hrel_none : AtomSep.ObjLink.relocSiteAt atom.relocs off = none := by rw [hnorel]; rfl
  have hdec' : Arm64.decode (word32OfBytesLE atom.bytes off) =
      some (.str .X64 rt (.Offset .sp imm)) := by rw [hw]; exact hdec
  have hspAl : AtomSep.checkMemSPAligned (.str .X64 rt (.Offset .sp imm)) rb = true :=
    AtomSep.spAligned_of_mod16 hsp16
  have hev : AtomSep.evalMemWrite? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (.str .X64 rt (.Offset .sp imm)) rb =
      some (rb.sp + imm, leBytes64 val, (pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64, rb) := by
    dsimp only [AtomSep.evalMemWrite?, AtomSep.evalAddrModePure,
      AtomSep.encodeMemSizedPure, AtomSep.applyAddrWritebackPure]
    rw [hval]; rfl
  refine AtomSep.step_atom_memWrite_uninit_noReloc (AtomSep.Entails.refl _) hoff_al (by omega)
    hrel_none hal_atom hdec' hspAl hev ?_
  rw [AtomSep.atomAddr_add_off_add4, hoff4]; exact hcont

theorem step_seg_strd_uninit8_sp {onExit : ProcessOutcome → Prop} {rTail RAfter : SepProp}
    {atom : CodeAtom} {pl : LinkPlacement} {len off off4 : Nat} {w : BitVec 32}
    {vt : Arm64.VReg} {imm : BitVec 64} {val : BitVec 128}
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hlen : atom.bytes.length = len) (hnorel : atom.relocs = [])
    (hal_atom : Nat.max atom.align 4 % 4 = 0)
    (hoff_al : off % 4 = 0) (hoff_bnd : off + 4 ≤ len) (hoff4 : off + 4 = off4)
    (hw : word32OfBytesLE atom.bytes off = w)
    (hdec : Arm64.decode w = some (.strSimd .D64 vt (.Offset .sp imm)))
    (hsp16 : rb.sp.toNat % 16 = 0)
    (hval : rb.readVReg128 vt = val)
    (hpull : rTail = ptsToUninit (rb.sp + imm) 8 ∗ RAfter)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off4)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗
        (ptsTo (rb.sp + imm) .full (leBytes64 (lane64 val ⟨0, by decide⟩)) ∗ RAfter)) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ rTail) post := by
  rw [hpull, ← AtomSep.length_leBytes64 (val.truncate 64)]
  have hrel_none : AtomSep.ObjLink.relocSiteAt atom.relocs off = none := by rw [hnorel]; rfl
  have hdec' : Arm64.decode (word32OfBytesLE atom.bytes off) =
      some (.strSimd .D64 vt (.Offset .sp imm)) := by rw [hw]; exact hdec
  have hspAl : AtomSep.checkMemSPAligned (.strSimd .D64 vt (.Offset .sp imm)) rb = true :=
    AtomSep.spAligned_of_mod16 hsp16
  have hev : AtomSep.evalMemWrite? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (.strSimd .D64 vt (.Offset .sp imm)) rb =
      some (rb.sp + imm, leBytes64 (val.truncate 64),
        (pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64, rb) := by
    dsimp only [AtomSep.evalMemWrite?, AtomSep.evalAddrModePure, MachineRegs.readReg64,
      AtomSep.encodeSimdSizedPure, AtomSep.applyAddrWritebackPure]
    rw [hval]
  refine AtomSep.step_atom_memWrite_uninit_noReloc (AtomSep.Entails.refl _) hoff_al (by omega)
    hrel_none hal_atom hdec' hspAl hev ?_
  rw [AtomSep.atomAddr_add_off_add4, hoff4, truncate64_eq_lane64_0]; exact hcont

theorem step_seg_strq_uninit8_addr {onExit : ProcessOutcome → Prop} {rTail RAfter : SepProp}
    {atom : CodeAtom} {pl : LinkPlacement} {len off off4 : Nat} {w : BitVec 32}
    {vt : Arm64.VReg} {addr : Arm64.AddrMode} {off0 off8 : BitVec 64} {val : BitVec 128}
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hlen : atom.bytes.length = len) (hnorel : atom.relocs = [])
    (hal_atom : Nat.max atom.align 4 % 4 = 0)
    (hoff_al : off % 4 = 0) (hoff_bnd : off + 4 ≤ len) (hoff4 : off + 4 = off4)
    (hw : word32OfBytesLE atom.bytes off = w)
    (hdec : Arm64.decode w = some (.strSimd .Q128 vt addr))
    (hsp16 : rb.sp.toNat % 16 = 0)
    (hea : AtomSep.evalAddrModePure rb addr = (rb.sp + off0, none))
    (hoff8 : off0 + 8#64 = off8)
    (hval : rb.readVReg128 vt = val)
    (hpull : rTail = ptsToUninit (rb.sp + off0) 8 ∗ (ptsToUninit (rb.sp + off8) 8 ∗ RAfter))
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off4)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗
        (ptsTo (rb.sp + off0) .full (leBytes64 (lane64 val ⟨0, by decide⟩)) ∗
          (ptsTo (rb.sp + off8) .full (leBytes64 (lane64 val ⟨1, by decide⟩)) ∗ RAfter))) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ rTail) post := by
  have hu : (ptsToUninit (rb.sp + off0) 8 ∗ ptsToUninit (rb.sp + off8) 8) =
      ptsToUninit (rb.sp + off0) (leBytes128 val).length := by
    rw [AtomSep.length_leBytes128,
        AtomSep.ptsToUninit_add (addr := rb.sp + off0) (m := 8) (n := 8) (by decide),
        BitVec.add_assoc, show BitVec.ofNat 64 8 = 8#64 from rfl, hoff8]
  have hp : ptsTo (rb.sp + off0) .full (leBytes128 val) =
      (ptsTo (rb.sp + off0) .full (leBytes64 (lane64 val ⟨0, by decide⟩)) ∗
        ptsTo (rb.sp + off8) .full (leBytes64 (lane64 val ⟨1, by decide⟩))) := by
    rw [leBytes128_eq_lanes64,
        AtomSep.ptsTo_append (by rw [AtomSep.length_leBytes64, AtomSep.length_leBytes64]; decide),
        AtomSep.length_leBytes64, BitVec.add_assoc, show BitVec.ofNat 64 8 = 8#64 from rfl, hoff8]
  rw [hpull, ← AtomSep.sepConj_assoc (ptsToUninit (rb.sp + off0) 8), hu]
  have hrel_none : AtomSep.ObjLink.relocSiteAt atom.relocs off = none := by rw [hnorel]; rfl
  have hdec' : Arm64.decode (word32OfBytesLE atom.bytes off) =
      some (.strSimd .Q128 vt addr) := by rw [hw]; exact hdec
  have hspAl := checkMemSPAligned_strSimd_of_mod16 .Q128 vt addr hsp16
  have hev : AtomSep.evalMemWrite? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (.strSimd .Q128 vt addr) rb =
      some (rb.sp + off0, leBytes128 val,
        (pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64, rb) := by
    dsimp only [AtomSep.evalMemWrite?, AtomSep.encodeSimdSizedPure]
    rw [hea, hval]; rfl
  refine AtomSep.step_atom_memWrite_uninit_noReloc (AtomSep.Entails.refl _) hoff_al (by omega)
    hrel_none hal_atom hdec' hspAl hev ?_
  rw [AtomSep.atomAddr_add_off_add4, hoff4, hp, AtomSep.sepConj_assoc]; exact hcont

theorem step_seg_stpq_uninit8_addr {onExit : ProcessOutcome → Prop} {rTail RAfter : SepProp}
    {atom : CodeAtom} {pl : LinkPlacement} {len off off4 : Nat} {w : BitVec 32}
    {vt1 vt2 : Arm64.VReg} {addr : Arm64.AddrMode} {off0 off8 off16 off24 : BitVec 64}
    {val1 val2 : BitVec 128} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hlen : atom.bytes.length = len) (hnorel : atom.relocs = [])
    (hal_atom : Nat.max atom.align 4 % 4 = 0)
    (hoff_al : off % 4 = 0) (hoff_bnd : off + 4 ≤ len) (hoff4 : off + 4 = off4)
    (hw : word32OfBytesLE atom.bytes off = w)
    (hdec : Arm64.decode w = some (.stpSimd .Q128 vt1 vt2 addr))
    (hsp16 : rb.sp.toNat % 16 = 0)
    (hea : AtomSep.evalAddrModePure rb addr = (rb.sp + off0, none))
    (hoff8 : off0 + 8#64 = off8) (hoff16 : off0 + 16#64 = off16) (hoff24 : off0 + 24#64 = off24)
    (hv1 : rb.readVReg128 vt1 = val1) (hv2 : rb.readVReg128 vt2 = val2)
    (hpull : rTail = ptsToUninit (rb.sp + off0) 8 ∗
      (ptsToUninit (rb.sp + off8) 8 ∗
        (ptsToUninit (rb.sp + off16) 8 ∗ (ptsToUninit (rb.sp + off24) 8 ∗ RAfter))))
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off4)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗
        (ptsTo (rb.sp + off0) .full (leBytes64 (lane64 val1 ⟨0, by decide⟩)) ∗
          (ptsTo (rb.sp + off8) .full (leBytes64 (lane64 val1 ⟨1, by decide⟩)) ∗
            (ptsTo (rb.sp + off16) .full (leBytes64 (lane64 val2 ⟨0, by decide⟩)) ∗
              (ptsTo (rb.sp + off24) .full (leBytes64 (lane64 val2 ⟨1, by decide⟩)) ∗ RAfter))))) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ rTail) post := by
  have hoff16_8 : off16 + 8#64 = off24 := by
    rw [← hoff16, BitVec.add_assoc]; exact hoff24
  have hu0 : (ptsToUninit (rb.sp + off0) 8 ∗ ptsToUninit (rb.sp + off8) 8) =
      ptsToUninit (rb.sp + off0) 16 := by
    rw [AtomSep.ptsToUninit_add (addr := rb.sp + off0) (m := 8) (n := 8) (by decide),
        BitVec.add_assoc, show BitVec.ofNat 64 8 = 8#64 from rfl, hoff8]
  have hu16 : (ptsToUninit (rb.sp + off16) 8 ∗ ptsToUninit (rb.sp + off24) 8) =
      ptsToUninit (rb.sp + off16) 16 := by
    rw [AtomSep.ptsToUninit_add (addr := rb.sp + off16) (m := 8) (n := 8) (by decide),
        BitVec.add_assoc, show BitVec.ofNat 64 8 = 8#64 from rfl, hoff16_8]
  have hu : (ptsToUninit (rb.sp + off0) 8 ∗
      (ptsToUninit (rb.sp + off8) 8 ∗
        (ptsToUninit (rb.sp + off16) 8 ∗ (ptsToUninit (rb.sp + off24) 8 ∗ RAfter)))) =
      (ptsToUninit (rb.sp + off0) (leBytes128 val1 ++ leBytes128 val2).length ∗ RAfter) := by
    rw [← AtomSep.sepConj_assoc (ptsToUninit (rb.sp + off16) 8), hu16,
        ← AtomSep.sepConj_assoc (ptsToUninit (rb.sp + off0) 8), hu0,
        ← AtomSep.sepConj_assoc (ptsToUninit (rb.sp + off0) 16),
        List.length_append, AtomSep.length_leBytes128, AtomSep.length_leBytes128,
        AtomSep.ptsToUninit_add (addr := rb.sp + off0) (m := 16) (n := 16) (by decide),
        BitVec.add_assoc, show BitVec.ofNat 64 16 = 16#64 from rfl, hoff16]
  have hp0 : ptsTo (rb.sp + off0) .full (leBytes128 val1) =
      (ptsTo (rb.sp + off0) .full (leBytes64 (lane64 val1 ⟨0, by decide⟩)) ∗
        ptsTo (rb.sp + off8) .full (leBytes64 (lane64 val1 ⟨1, by decide⟩))) := by
    rw [leBytes128_eq_lanes64,
        AtomSep.ptsTo_append (by rw [AtomSep.length_leBytes64, AtomSep.length_leBytes64]; decide),
        AtomSep.length_leBytes64, BitVec.add_assoc, show BitVec.ofNat 64 8 = 8#64 from rfl, hoff8]
  have hp16 : ptsTo (rb.sp + off16) .full (leBytes128 val2) =
      (ptsTo (rb.sp + off16) .full (leBytes64 (lane64 val2 ⟨0, by decide⟩)) ∗
        ptsTo (rb.sp + off24) .full (leBytes64 (lane64 val2 ⟨1, by decide⟩))) := by
    rw [leBytes128_eq_lanes64,
        AtomSep.ptsTo_append (by rw [AtomSep.length_leBytes64, AtomSep.length_leBytes64]; decide),
        AtomSep.length_leBytes64, BitVec.add_assoc, show BitVec.ofNat 64 8 = 8#64 from rfl, hoff16_8]
  have hp : ptsTo (rb.sp + off0) .full (leBytes128 val1 ++ leBytes128 val2) =
      (ptsTo (rb.sp + off0) .full (leBytes64 (lane64 val1 ⟨0, by decide⟩)) ∗
        (ptsTo (rb.sp + off8) .full (leBytes64 (lane64 val1 ⟨1, by decide⟩)) ∗
          (ptsTo (rb.sp + off16) .full (leBytes64 (lane64 val2 ⟨0, by decide⟩)) ∗
            ptsTo (rb.sp + off24) .full (leBytes64 (lane64 val2 ⟨1, by decide⟩))))) := by
    rw [AtomSep.ptsTo_append (by rw [AtomSep.length_leBytes128, AtomSep.length_leBytes128]; decide),
        AtomSep.length_leBytes128, BitVec.add_assoc, show BitVec.ofNat 64 16 = 16#64 from rfl, hoff16,
        hp0, hp16, AtomSep.sepConj_assoc]
  rw [hpull, hu]
  have hrel_none : AtomSep.ObjLink.relocSiteAt atom.relocs off = none := by rw [hnorel]; rfl
  have hdec' : Arm64.decode (word32OfBytesLE atom.bytes off) =
      some (.stpSimd .Q128 vt1 vt2 addr) := by rw [hw]; exact hdec
  have hspAl := checkMemSPAligned_stpSimd_of_mod16 .Q128 vt1 vt2 addr hsp16
  have hev : AtomSep.evalMemWrite? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (.stpSimd .Q128 vt1 vt2 addr) rb =
      some (rb.sp + off0, leBytes128 val1 ++ leBytes128 val2,
        (pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64, rb) := by
    dsimp only [AtomSep.evalMemWrite?, AtomSep.encodeSimdSizedPure]
    rw [hea, hv1, hv2]; rfl
  refine AtomSep.step_atom_memWrite_uninit_noReloc (AtomSep.Entails.refl _) hoff_al (by omega)
    hrel_none hal_atom hdec' hspAl hev ?_
  rw [AtomSep.atomAddr_add_off_add4, hoff4, hp]
  simp only [AtomSep.sepConj_assoc] at hcont ⊢
  exact hcont

end LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep0
