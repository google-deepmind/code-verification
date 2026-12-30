/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Base64SimdX86.Spec.Base64
public import CaseStudies.Base64SimdX86.Proofs.StreamContract
public import CaseStudies.Base64SimdX86.Proofs.Base64SimdPure

/-!
# Pure Loop-Invariant & Duff's-Device Stream Bridges (`Base64StreamBridge`)

Pure scalar-table, Duff's-device tail, and SSSE3/AVX2 loop-step bridge lemmas connecting
`aklomp/base64` v0.6.0's compiled loops (`enc_loop_64`, `enc_loop_32`, `dec_loop_32`,
`stream_enc.h`, `stream_dec.h`, `enc_loop_ssse3`, `dec_loop_ssse3`, `enc_loop_avx2`,
`dec_loop_avx2`) directly to `StreamContract` and `Base64`.
-/

set_option autoImplicit false

namespace CaseStudies.Base64SimdX86.Proofs.Base64StreamBridge

open CaseStudies.Base64SimdX86.Base64
open CaseStudies.Base64SimdX86.Proofs
open CaseStudies.Base64SimdX86.Proofs.Base64SimdPure
open ProofLib.V4

/-! ## 0. Private BitVec & List-Slicing Helpers -/

private theorem extractLsb'_self {n : Nat} (v : BitVec n) : v.extractLsb' 0 n = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
private theorem extractLsb'_nested {n : Nat} (v : BitVec n) (s1 w1 s2 w2 : Nat)
    (h : s2 + w2 ≤ w1) : (v.extractLsb' s1 w1).extractLsb' s2 w2 = v.extractLsb' (s1 + s2) w2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, show s2 + i < w1 by omega, Nat.add_assoc]
private theorem extractLsb'_append_lo {n m : Nat} (hi : BitVec n) (lo : BitVec m) (s w : Nat)
    (h : s + w ≤ m) : (hi ++ lo).extractLsb' s w = lo.extractLsb' s w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hlt
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hlt, decide_true, Bool.true_and, show s + i < m by omega, ↓reduceIte]
private theorem extractLsb'_append_hi {n m : Nat} (hi : BitVec n) (lo : BitVec m) (s w : Nat)
    (h : m ≤ s) : (hi ++ lo).extractLsb' s w = hi.extractLsb' (s - m) w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hlt
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hlt, decide_true, Bool.true_and,
    show ¬(s + i < m) by omega, ↓reduceIte, show s + i - m = s - m + i by omega]
private theorem extractLsb'_append3_lo {n : Nat} (a : BitVec n) (b3 b4 b5 : BitVec 8) (s w : Nat)
    (h : s + w ≤ 24) : (a ++ b3 ++ b4 ++ b5).extractLsb' s w = (b3 ++ b4 ++ b5).extractLsb' s w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hlt
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hlt, decide_true, Bool.true_and]
  split; · rfl
  · split; · rfl
    · simp only [show s + i - 8 - 8 < 8 by omega, ↓reduceIte]
private theorem drop_eq_take_append_drop {α : Type} (xs : List α) (off k : Nat) :
    xs.drop off = (xs.drop off).take k ++ xs.drop (off + k) := by
  have h := (List.take_append_drop k (xs.drop off)).symm; rw [List.drop_drop] at h; exact h
private theorem take_add_eq_append {α : Type} (xs : List α) (off k : Nat) :
    xs.take (off + k) = xs.take off ++ (xs.drop off).take k := by
  induction xs generalizing off with
  | nil => simp
  | cons a t ih => cases off with
    | zero => simp
    | succ n => simp only [Nat.succ_add, List.take_succ_cons, List.drop_succ_cons, List.cons_append]; exact congrArg (a :: ·) (ih n)
private theorem list_len4 {α : Type} {xs : List α} (h : xs.length = 4) : ∃ a0 a1 a2 a3, xs = [a0, a1, a2, a3] := by
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> first | exact ⟨a0, a1, a2, a3, rfl⟩ | simp at h
private theorem list_len8 {α : Type} {xs : List α} (h : xs.length = 8) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7, xs = [a0, a1, a2, a3, a4, a5, a6, a7] := by
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    first | exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩ | simp at h
private theorem drop_take_getD {xs : List (BitVec 8)} {off k j : Nat} (hj : j < k) (hb : off + k ≤ xs.length) :
    ((xs.drop off).take k).getD j 0#8 = xs.getD (off + j) 0#8 := by
  have h1 : j < ((xs.drop off).take k).length := by simp; omega
  have h2 : off + j < xs.length := by omega
  simp only [List.getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.getD_some, List.getElem_take, List.getElem_drop]

/-- Generic encode loop step for any `k`-byte chunk with `3 ∣ k` (`k = 3, 6, 12, 24`). -/
public theorem enc_slice_step {src : List (BitVec 8)} {off k : Nat} (hk3 : k % 3 = 0) (hoff : off + k ≤ src.length) :
    streamEncodePrefix (src.drop off) = encode ((src.drop off).take k) ++ streamEncodePrefix (src.drop (off + k)) ∧
    streamEncodeCarry (src.drop off) = streamEncodeCarry (src.drop (off + k)) ∧
    streamEncodeRemBytes (src.drop off) = streamEncodeRemBytes (src.drop (off + k)) := by
  have h3 : ((src.drop off).take k).length % 3 = 0 := by rw [show ((src.drop off).take k).length = k by simp; omega]; exact hk3
  have hsplit := drop_eq_take_append_drop src off k
  refine ⟨?_, ?_, by simp only [streamEncodeRemBytes, List.length_drop]; omega⟩
  · conv => lhs; rw [hsplit]
    exact streamEncodePrefix_append_triplets _ _ h3
  · conv => lhs; rw [hsplit]
    exact streamEncodeCarry_append_triplets _ _ h3

/-! ## 1. Scalar 64-bit (`enc_loop_64`) & 32-bit (`enc_loop_32`) Encode Steps -/

/-- Byte-swapping a 32-bit LE word loaded from `b0 :: b1 :: b2 :: b3 :: rest` yields big-endian concatenation. -/
public theorem bvBswap_w32_word32OfBytesLE (b0 b1 b2 b3 : BitVec 8) {rest : List (BitVec 8)} :
    bvBswap .w32 (AsmCore.word32OfBytesLE (b0 :: b1 :: b2 :: b3 :: rest) 0) = b0 ++ b1 ++ b2 ++ b3 := by
  simp only [bvBswap, AsmCore.word32OfBytesLE, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  repeat first | rw [extractLsb'_append_lo _ _ _ 8 (by omega)] | rw [extractLsb'_append_hi _ _ _ 8 (by omega)] | rw [extractLsb'_self]

/-- Byte-swapping a 64-bit LE word loaded from `b0 :: ... :: b7 :: rest` yields big-endian concatenation. -/
public theorem bvBswap_w64_word64OfBytesLE (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) {rest : List (BitVec 8)} :
    bvBswap .w64 (AsmCore.word64OfBytesLE (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) 0) =
      b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 := by
  simp only [bvBswap, AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  repeat first | rw [extractLsb'_append_lo _ _ _ 8 (by omega)] | rw [extractLsb'_append_hi _ _ _ 8 (by omega)] | rw [extractLsb'_self]

/-- Masking a shifted word with `0xFFF` before truncating to 12 bits equals `extractLsb' k 12`. -/
public theorem enc12Bit_idx_eq {n : Nat} (hn : 12 ≤ n) (be : BitVec n) (k : Nat) :
    ((be >>> k) &&& BitVec.ofNat n 0xFFF).truncate 12 = be.extractLsb' k 12 ∧ (be >>> k).truncate 12 = be.extractLsb' k 12 := by
  have hm : ∀ j : Fin 12, Nat.testBit 0xFFF j.1 = true := by decide
  constructor <;> (
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    try simp only [show i < n by omega, decide_true, hm ⟨i, hi⟩, Bool.and_true]
    try rw [Nat.add_comm])

/-- Core `enc_loop_generic_64_inner`: 8-byte LE load + bswap64 + 4 `enc12BitTable` lookups = `encode [b0..b5]`. -/
public theorem enc12Bit_step64 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) {rest : List (BitVec 8)} :
    let be : BitVec 64 := bvBswap .w64 (AsmCore.word64OfBytesLE (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) 0)
    AsmCore.leBytes16 (enc12BitTable (((be >>> 52) &&& 0xFFF#64).truncate 12)) ++
      AsmCore.leBytes16 (enc12BitTable (((be >>> 40) &&& 0xFFF#64).truncate 12)) ++
      AsmCore.leBytes16 (enc12BitTable (((be >>> 28) &&& 0xFFF#64).truncate 12)) ++
      AsmCore.leBytes16 (enc12BitTable (((be >>> 16) &&& 0xFFF#64).truncate 12)) = encode [b0, b1, b2, b3, b4, b5] := by
  dsimp only
  rw [bvBswap_w64_word64OfBytesLE, (enc12Bit_idx_eq (by omega) _ 52).1, (enc12Bit_idx_eq (by omega) _ 40).1,
    (enc12Bit_idx_eq (by omega) _ 28).1, (enc12Bit_idx_eq (by omega) _ 16).1]
  rw [show (b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7).extractLsb' 52 12 = (b0 ++ b1 ++ b2).extractLsb' 12 12 by repeat rw [extractLsb'_append_hi _ _ _ 12 (by omega)],
    show (b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7).extractLsb' 40 12 = (b0 ++ b1 ++ b2).extractLsb' 0 12 by repeat rw [extractLsb'_append_hi _ _ _ 12 (by omega)],
    show (b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7).extractLsb' 28 12 = (b3 ++ b4 ++ b5).extractLsb' 12 12 by rw [extractLsb'_append_hi _ _ 28 12 (by omega), extractLsb'_append_hi _ _ 20 12 (by omega), extractLsb'_append3_lo _ _ _ _ 12 12 (by omega)],
    show (b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7).extractLsb' 16 12 = (b3 ++ b4 ++ b5).extractLsb' 0 12 by rw [extractLsb'_append_hi _ _ 16 12 (by omega), extractLsb'_append_hi _ _ 8 12 (by omega), extractLsb'_append3_lo _ _ _ _ 0 12 (by omega)]]
  have ht0 := enc12Bit_triplet b0 b1 b2; have ht1 := enc12Bit_triplet b3 b4 b5
  simp only [AsmCore.leBytes16, List.cons_append, List.nil_append]
  rw [encode, encode, encode, List.append_nil, ← ht0, ← ht1]; simp only [List.cons_append, List.nil_append]

/-- Core `enc_loop_generic_32_inner` identity (used as `accel2_fn` in SSSE3 and AVX2). -/
public theorem enc12Bit_step32 (b0 b1 b2 b3 : BitVec 8) {rest : List (BitVec 8)} :
    let be : BitVec 32 := bvBswap .w32 (AsmCore.word32OfBytesLE (b0 :: b1 :: b2 :: b3 :: rest) 0)
    AsmCore.leBytes16 (enc12BitTable (((be >>> 20) &&& 0xFFF#32).truncate 12)) ++
      AsmCore.leBytes16 (enc12BitTable (((be >>> 8) &&& 0xFFF#32).truncate 12)) = encode [b0, b1, b2] := by
  dsimp only
  rw [bvBswap_w32_word32OfBytesLE, (enc12Bit_idx_eq (by omega) _ 20).1, (enc12Bit_idx_eq (by omega) _ 8).1,
    extractLsb'_append_hi _ _ 20 12 (by omega), extractLsb'_append_hi _ _ 8 12 (by omega)]
  have ht := enc12Bit_triplet b0 b1 b2
  simp only [AsmCore.leBytes16, List.cons_append, List.nil_append]; rw [encode, encode, List.append_nil, ← ht]

/-- List-slicing loop-step wrapper for `enc_loop_generic_64_inner` (`off + 8 ≤ src.length`). -/
public theorem enc12Bit_step64_slice {src : List (BitVec 8)} {off : Nat} (hoff : off + 8 ≤ src.length) :
    let be : BitVec 64 := bvBswap .w64 (AsmCore.word64OfBytesLE ((src.drop off).take 8) 0)
    let out8 := AsmCore.leBytes16 (enc12BitTable ((be >>> 52).truncate 12)) ++
      AsmCore.leBytes16 (enc12BitTable (((be >>> 40) &&& 0xFFF#64).truncate 12)) ++
      AsmCore.leBytes16 (enc12BitTable (((be >>> 28) &&& 0xFFF#64).truncate 12)) ++
      AsmCore.leBytes16 (enc12BitTable (((be >>> 16) &&& 0xFFF#64).truncate 12))
    out8 = encode ((src.drop off).take 6) ∧ streamEncodePrefix (src.drop off) = out8 ++ streamEncodePrefix (src.drop (off + 6)) ∧
    streamEncodeCarry (src.drop off) = streamEncodeCarry (src.drop (off + 6)) ∧ streamEncodeRemBytes (src.drop off) = streamEncodeRemBytes (src.drop (off + 6)) := by
  intro be out8
  rcases list_len8 (xs := (src.drop off).take 8) (by simp; omega) with ⟨b0, b1, b2, b3, b4, b5, b6, b7, h8⟩
  have h6 : (src.drop off).take 6 = [b0, b1, b2, b3, b4, b5] := by rw [← show ((src.drop off).take 8).take 6 = (src.drop off).take 6 by rw [List.take_take]; simp, h8]; rfl
  have hout : out8 = encode ((src.drop off).take 6) := by
    dsimp only [out8, be]; rw [h8, h6]
    have h52 := enc12Bit_idx_eq (n := 64) (by decide) (bvBswap .w64 (AsmCore.word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0)) 52
    rw [h52.2, ← h52.1]; exact enc12Bit_step64 b0 b1 b2 b3 b4 b5 b6 b7
  have hstep := enc_slice_step (src := src) (off := off) (k := 6) (by decide) (by omega)
  exact ⟨hout, by rw [hout]; exact hstep.1, hstep.2.1, hstep.2.2⟩

/-- List-slicing loop-step wrapper for `enc_loop_generic_32_inner` (`off + 4 ≤ src.length`). -/
public theorem enc12Bit_step32_slice {src : List (BitVec 8)} {off : Nat} (hoff : off + 4 ≤ src.length) :
    let be : BitVec 32 := bvBswap .w32 (AsmCore.word32OfBytesLE ((src.drop off).take 4) 0)
    let out4 := AsmCore.leBytes16 (enc12BitTable ((be >>> 20).truncate 12)) ++ AsmCore.leBytes16 (enc12BitTable (((be >>> 8) &&& 0xFFF#32).truncate 12))
    out4 = encode ((src.drop off).take 3) ∧ streamEncodePrefix (src.drop off) = out4 ++ streamEncodePrefix (src.drop (off + 3)) ∧
    streamEncodeCarry (src.drop off) = streamEncodeCarry (src.drop (off + 3)) ∧ streamEncodeRemBytes (src.drop off) = streamEncodeRemBytes (src.drop (off + 3)) := by
  intro be out4
  rcases list_len4 (xs := (src.drop off).take 4) (by simp; omega) with ⟨b0, b1, b2, b3, h4⟩
  have h3 : (src.drop off).take 3 = [b0, b1, b2] := by rw [← show ((src.drop off).take 4).take 3 = (src.drop off).take 3 by rw [List.take_take]; simp, h4]; rfl
  have hout : out4 = encode ((src.drop off).take 3) := by
    dsimp only [out4, be]; rw [h4, h3]
    have h20 := enc12Bit_idx_eq (n := 32) (by decide) (bvBswap .w32 (AsmCore.word32OfBytesLE [b0, b1, b2, b3] 0)) 20
    rw [h20.2, ← h20.1]; exact enc12Bit_step32 b0 b1 b2 b3
  have hstep := enc_slice_step (src := src) (off := off) (k := 3) (by decide) (by omega)
  exact ⟨hout, by rw [hout]; exact hstep.1, hstep.2.1, hstep.2.2⟩

/-! ## 2. Duff's-Device Bytewise Encode Tail (`stream_enc.h`) -/

/-- Exact `state->carry` left by `stream_enc.h`'s Duff's-device loop from `c0` at `bytes = 0`. -/
@[expose] public def duffEncodeCarry (c0 : BitVec 8) : List (BitVec 8) → BitVec 8
  | [] => c0
  | [b0] => (b0 <<< 4) &&& 0x30#8
  | [_, b1] => (b1 <<< 2) &&& 0x3C#8
  | _ :: b1 :: _ :: rest => duffEncodeCarry ((b1 <<< 2) &&& 0x3C#8) rest
public theorem duffEncodeCarry_eq_streamEncodeCarry (c0 : BitVec 8) (src : List (BitVec 8))
    (hrem : streamEncodeRemBytes src ≠ 0) : duffEncodeCarry c0 src = streamEncodeCarry src := by
  match src with
  | [] => simp [streamEncodeRemBytes] at hrem
  | [_] | [_, _] => rfl
  | _ :: _ :: _ :: rest => exact duffEncodeCarry_eq_streamEncodeCarry _ rest (by simp [streamEncodeRemBytes] at hrem ⊢; omega)
public theorem enc6BitTableBytes_getD_eq (x : BitVec 8) (hx : x.toNat < 64) :
    enc6BitTableBytes.getD x.toNat 0#8 = encode6Bit (x.truncate 6) := by
  have hmod : (x.truncate 6).toNat = x.toNat := by rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt hx
  rw [← hmod]; exact enc6BitTable_eq_encode6Bit (x.truncate 6)
private theorem duffEnc_byte_facts :
    (∀ b : BitVec 8, ((b <<< 4) &&& 0x30#8) = ((b &&& 0x03#8) <<< 4)) ∧ (∀ b : BitVec 8, ((b <<< 2) &&& 0x3C#8) = ((b &&& 0x0F#8) <<< 2)) ∧
    (∀ b : BitVec 8, ((b <<< 4) &&& 0x30#8).toNat < 64) ∧ (∀ b : BitVec 8, ((b <<< 2) &&& 0x3C#8).toNat < 64) ∧
    (∀ b : BitVec 8, (b &&& 0x3F#8).toNat < 64) := by decide
/-- All four byte-width index expressions in `stream_enc.h` stay strictly below `64`. -/
public theorem duffEncode_idx_bounds (b0 b1 b2 : BitVec 8) :
    (b0 >>> 2).toNat < 64 ∧ (((b0 <<< 4) &&& 0x30#8) ||| (b1 >>> 4)).toNat < 64 ∧
    (((b1 <<< 2) &&& 0x3C#8) ||| (b2 >>> 6)).toNat < 64 ∧ (b2 &&& 0x3F#8).toNat < 64 := by
  have h0 : (b0 >>> 2).toNat < 64 := by simp [BitVec.toNat_ushiftRight]; omega
  have h1r : (b1 >>> 4).toNat < 64 := by simp [BitVec.toNat_ushiftRight]; omega
  have h2r : (b2 >>> 6).toNat < 64 := by simp [BitVec.toNat_ushiftRight]; omega
  refine ⟨h0, ?_, ?_, duffEnc_byte_facts.2.2.2.2 b2⟩
  · rw [BitVec.toNat_or]; exact Nat.or_lt_two_pow (n := 6) (duffEnc_byte_facts.2.2.1 b0) h1r
  · rw [BitVec.toNat_or]; exact Nat.or_lt_two_pow (n := 6) (duffEnc_byte_facts.2.2.2.1 b1) h2r

public theorem duffEncode_step0 :
    streamEncodePrefix [] = [] ∧ streamEncodeRemBytes [] = 0 ∧ streamEncodeCarry [] = 0#8 := ⟨rfl, rfl, rfl⟩
public theorem duffEncode_step1 (b0 : BitVec 8) :
    streamEncodePrefix [b0] = [enc6BitTable ((b0 >>> 2).truncate 6)] ∧
    streamEncodeRemBytes [b0] = 1 ∧ streamEncodeCarry [b0] = ((b0 <<< 4) &&& 0x30#8) := by
  simp [streamEncodePrefix, streamEncodeRemBytes, streamEncodeCarry, enc6BitTable_eq_encode6Bit]
public theorem duffEncode_step2 (b0 b1 : BitVec 8) :
    let c1 := (b0 <<< 4) &&& 0x30#8
    streamEncodePrefix [b0, b1] = [enc6BitTable ((b0 >>> 2).truncate 6), enc6BitTable ((c1 ||| (b1 >>> 4)).truncate 6)] ∧
    streamEncodeRemBytes [b0, b1] = 2 ∧ streamEncodeCarry [b0, b1] = ((b1 <<< 2) &&& 0x3C#8) := by
  simp [streamEncodePrefix, streamEncodeRemBytes, streamEncodeCarry, enc6BitTable_eq_encode6Bit, duffEnc_byte_facts.1]
public theorem duffEncode_step3 (b0 b1 b2 : BitVec 8) (rest : List (BitVec 8)) :
    let c1 := (b0 <<< 4) &&& 0x30#8; let c2 := (b1 <<< 2) &&& 0x3C#8
    let out4 := [enc6BitTable ((b0 >>> 2).truncate 6), enc6BitTable ((c1 ||| (b1 >>> 4)).truncate 6),
      enc6BitTable ((c2 ||| (b2 >>> 6)).truncate 6), enc6BitTable ((b2 &&& 0x3F#8).truncate 6)]
    out4 = encodeTriplet b0 b1 b2 ∧
    streamEncodePrefix (b0 :: b1 :: b2 :: rest) = out4 ++ streamEncodePrefix rest ∧
    streamEncodeRemBytes (b0 :: b1 :: b2 :: rest) = streamEncodeRemBytes rest ∧
    streamEncodeCarry (b0 :: b1 :: b2 :: rest) = streamEncodeCarry rest := by
  intro c1 c2 out4
  have hout : out4 = encodeTriplet b0 b1 b2 := by
    simp [out4, c1, c2, encodeTriplet, enc6BitTable_eq_encode6Bit, duffEnc_byte_facts.1, duffEnc_byte_facts.2.1]
  exact ⟨hout, by rw [streamEncodePrefix, hout], by simp only [streamEncodeRemBytes, List.length_cons]; omega, rfl⟩

/-! ## 3. Scalar 32-bit Decode Step (`dec_loop_32`) -/

public theorem dec32Quad_d1_d0_eq (c0 c1 c2 c3 : BitVec 8) :
    dec32BitD1 c1 ||| dec32BitD0 c0 ||| dec32BitD2 c2 ||| dec32BitD3 c3 = dec32Quad c0 c1 c2 c3 := by
  simp only [dec32Quad, BitVec.or_comm (dec32BitD1 c1)]
/-- All sign-bit tests (`msb`, `& 0x80000000`, `slt · 0#32`) on `dec32Quad` match `decode6Bit?`. -/
public theorem dec32Quad_valid_iff (c0 c1 c2 c3 : BitVec 8) :
    let w := dec32Quad c0 c1 c2 c3
    (w.msb = false ↔ ∃ v0 v1 v2 v3, decode6Bit? c0 = some v0 ∧ decode6Bit? c1 = some v1 ∧ decode6Bit? c2 = some v2 ∧ decode6Bit? c3 = some v3) ∧
    ((w &&& 0x80000000#32) = 0#32 ↔ w.msb = false) ∧ (BitVec.slt w 0#32 = false ↔ w.msb = false) := by
  refine ⟨?_, by rw [dec32Quad_and_sign_eq_zero_iff, dec32Quad_msb_false_iff], by simp [BitVec.slt_zero_eq_msb]⟩
  rw [dec32Quad_msb_false_iff]
  exact ⟨fun ⟨h0, h1, h2, h3⟩ => let ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp h0; let ⟨v1, hv1⟩ := Option.isSome_iff_exists.mp h1
    let ⟨v2, hv2⟩ := Option.isSome_iff_exists.mp h2; let ⟨v3, hv3⟩ := Option.isSome_iff_exists.mp h3
    ⟨v0, v1, v2, v3, hv0, hv1, hv2, hv3⟩, fun ⟨_, _, _, _, h0, h1, h2, h3⟩ => by simp [h0, h1, h2, h3]⟩
/-- When `dec32Quad c0 c1 c2 c3` has bit 31 clear, its 4 LE bytes are `decodeQuadBytes ++ [0#8]`. -/
public theorem dec32Quad_leBytes32_valid {c0 c1 c2 c3 : BitVec 8} (hvalid : (dec32Quad c0 c1 c2 c3).msb = false) :
    let w := dec32Quad c0 c1 c2 c3
    AsmCore.leBytes32 w = (AsmCore.leBytes32 w).take 3 ++ [0#8] ∧ decodeValidQuads [c0, c1, c2, c3] = some ((AsmCore.leBytes32 w).take 3) ∧
    ∃ v0 v1 v2 v3, decode6Bit? c0 = some v0 ∧ decode6Bit? c1 = some v1 ∧ decode6Bit? c2 = some v2 ∧ decode6Bit? c3 = some v3 ∧
      (AsmCore.leBytes32 w).take 3 = decodeQuadBytes v0 v1 v2 v3 := by
  rcases (dec32Quad_valid_iff c0 c1 c2 c3).1.mp hvalid with ⟨v0, v1, v2, v3, h0, h1, h2, h3⟩
  rcases dec32Quad_valid c0 c1 c2 c3 v0 v1 v2 v3 h0 h1 h2 h3 with ⟨_, hbytes, htop⟩
  exact ⟨by simp [AsmCore.leBytes32, htop], by simp [decodeValidQuads, h0, h1, h2, h3, AsmCore.leBytes32, hbytes],
    v0, v1, v2, v3, h0, h1, h2, h3, by simpa [AsmCore.leBytes32] using hbytes⟩

/-- List-slicing loop-step wrapper for `dec_loop_generic_32_inner` (`off + 4 ≤ src.length`). -/
public theorem dec32_step_slice {src outPfx : List (BitVec 8)} {off : Nat}
    (hoff : off + 4 ≤ src.length) (hPfx : decodeValidQuads (src.take off) = some outPfx)
    (hOk : (dec32Quad (src.getD off 0#8) (src.getD (off + 1) 0#8) (src.getD (off + 2) 0#8) (src.getD (off + 3) 0#8)).msb = false) :
    let w := dec32Quad (src.getD off 0#8) (src.getD (off + 1) 0#8) (src.getD (off + 2) 0#8) (src.getD (off + 3) 0#8)
    decodeValidQuads (src.take (off + 4)) = some (outPfx ++ (AsmCore.leBytes32 w).take 3) ∧ AsmCore.leBytes32 w = (AsmCore.leBytes32 w).take 3 ++ [0#8] := by
  rcases list_len4 (xs := (src.drop off).take 4) (by simp; omega) with ⟨a0, a1, a2, a3, h4⟩
  have htake4 : (src.drop off).take 4 = [src.getD off 0#8, src.getD (off + 1) 0#8, src.getD (off + 2) 0#8, src.getD (off + 3) 0#8] := by
    have e0 := drop_take_getD (xs := src) (off := off) (k := 4) (j := 0) (by omega) hoff
    have e1 := drop_take_getD (xs := src) (off := off) (k := 4) (j := 1) (by omega) hoff
    have e2 := drop_take_getD (xs := src) (off := off) (k := 4) (j := 2) (by omega) hoff
    have e3 := drop_take_getD (xs := src) (off := off) (k := 4) (j := 3) (by omega) hoff
    rw [h4] at e0 e1 e2 e3; simp only [Nat.add_zero, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at e0 e1 e2 e3
    rw [h4, e0, e1, e2, e3]; rfl
  rcases dec32Quad_leBytes32_valid hOk with ⟨hle, hq, _⟩
  exact ⟨by rw [take_add_eq_append, htake4]; exact decodeValidQuads_append hPfx hq, hle⟩

/-- Falling through from any fast decode loop at `off` preserves `Base64.decode`. -/
public theorem dec_fallthrough_preserves_decode {src outPfx : List (BitVec 8)} {off : Nat}
    (hPfx : decodeValidQuads (src.take off) = some outPfx) : decode src = (decode (src.drop off)).map (outPfx ++ ·) := by
  conv => lhs; rw [← List.take_append_drop off src]
  exact decode_append_validQuads hPfx

/-! ## 4. Duff's-Device Bytewise Decode Tail (`stream_dec.h`) -/

/-- Exact pure model of `stream_dec.h`'s bytewise Duff's-device loop from `bytes = 0, flags = 0`. -/
@[expose] public def duffDecode : List (BitVec 8) → Bool × BitVec 32 × List (BitVec 8)
  | [] => (true, 0#32, [])
  | [c0] => if 254 ≤ (dec8BitTable c0).toNat then (false, 0#32, []) else (true, 1#32, [])
  | [c0, c1] =>
    let q0 := dec8BitTable c0; let q1 := dec8BitTable c1
    if 254 ≤ q0.toNat then (false, 0#32, []) else if 254 ≤ q1.toNat then (false, 1#32, [])
    else (true, 2#32, [(q0 <<< 2) ||| (q1 >>> 4)])
  | [c0, c1, c2] =>
    let q0 := dec8BitTable c0; let q1 := dec8BitTable c1; let q2 := dec8BitTable c2
    if 254 ≤ q0.toNat then (false, 0#32, []) else if 254 ≤ q1.toNat then (false, 1#32, [])
    else let out0 := (q0 <<< 2) ||| (q1 >>> 4)
      if q2 == 255#8 then (false, 2#32, [out0]) else if q2 == 254#8 then (true, 3#32, [out0])
      else (true, 3#32, [out0, (q1 <<< 4) ||| (q2 >>> 2)])
  | c0 :: c1 :: c2 :: c3 :: rest =>
    let q0 := dec8BitTable c0; let q1 := dec8BitTable c1; let q2 := dec8BitTable c2; let q3 := dec8BitTable c3
    if 254 ≤ q0.toNat then (false, 0#32, []) else if 254 ≤ q1.toNat then (false, 1#32, [])
    else let out0 := (q0 <<< 2) ||| (q1 >>> 4)
      if q2 == 255#8 then (false, 2#32, [out0])
      else if q2 == 254#8 then if q3 == 254#8 then (rest.isEmpty, 0#32, [out0]) else (false, 3#32, [out0])
      else let out1 := (q1 <<< 4) ||| (q2 >>> 2)
        if q3 == 255#8 then (false, 3#32, [out0, out1])
        else if q3 == 254#8 then (rest.isEmpty, 0#32, [out0, out1])
        else let r := duffDecode rest; (r.1, r.2.1, out0 :: out1 :: ((q2 <<< 6) ||| q3) :: r.2.2)

private theorem dec8BitTable_not_ge_254_iff (b : BitVec 8) :
    ¬ (254 ≤ (dec8BitTable b).toNat) ↔ ∃ v : BitVec 6, decode6Bit? b = some v := by
  rw [show (¬ (254 ≤ (dec8BitTable b).toNat)) ↔ (dec8BitTable b).toNat < 254 by omega, dec8BitTable_lt_254_iff, Option.isSome_iff_exists]
private theorem decode6Bit_none_of_ge_254 {c : BitVec 8} (h : 254 ≤ (dec8BitTable c).toNat) : decode6Bit? c = none := by
  cases hc : decode6Bit? c with | none => rfl | some _ => exact absurd ((dec8BitTable_lt_254_iff c).mpr (by simp [hc])) (by omega)
private theorem dec8BitTable_not_254_255_iff (b : BitVec 8) :
    (dec8BitTable b ≠ 255#8 ∧ dec8BitTable b ≠ 254#8) ↔ ∃ v : BitVec 6, decode6Bit? b = some v := by
  rw [← dec8BitTable_not_ge_254_iff]; have hlt := (dec8BitTable b).isLt
  refine ⟨fun ⟨h255, h254⟩ hge => ?_, fun h => ⟨fun e => h (by simp [e]), fun e => h (by simp [e])⟩⟩
  rcases (by omega : (dec8BitTable b).toNat = 254 ∨ (dec8BitTable b).toNat = 255) with h | h
  · exact h254 (BitVec.eq_of_toNat_eq h)
  · exact h255 (BitVec.eq_of_toNat_eq h)
private theorem decode6Bit_padByte_none : decode6Bit? padByte = none := by decide

/-- `duffDecode` never writes more than `decodedBufCap src.length` bytes, even on invalid input. -/
public theorem duffDecode_length_le (src : List (BitVec 8)) : (duffDecode src).2.2.length ≤ decodedBufCap src.length := by
  match src with
  | [] => simp [duffDecode, decodedBufCap]
  | [_] => simp only [duffDecode, decodedBufCap, List.length_singleton]; split <;> simp
  | [_, _] | [_, _, _] => simp only [duffDecode, decodedBufCap, List.length_cons, List.length_nil]; repeat (first | split | simp)
  | _ :: _ :: _ :: _ :: rest =>
    have ih := duffDecode_length_le rest; simp only [duffDecode, decodedBufCap, List.length_cons] at ih ⊢
    repeat (first | split | (simp only [List.length_cons, List.length_nil]; omega))

/-- Single valid-quad step for `duffDecode`. -/
public theorem duffDecode_quad_valid {c0 c1 c2 c3 : BitVec 8} {v0 v1 v2 v3 : BitVec 6}
    (h0 : decode6Bit? c0 = some v0) (h1 : decode6Bit? c1 = some v1)
    (h2 : decode6Bit? c2 = some v2) (h3 : decode6Bit? c3 = some v3) (rest : List (BitVec 8)) :
    duffDecode (c0 :: c1 :: c2 :: c3 :: rest) =
      ((duffDecode rest).1, (duffDecode rest).2.1, decodeQuadBytes v0 v1 v2 v3 ++ (duffDecode rest).2.2) := by
  have n0 := (dec8BitTable_not_ge_254_iff c0).mpr ⟨v0, h0⟩; have n1 := (dec8BitTable_not_ge_254_iff c1).mpr ⟨v1, h1⟩
  have ⟨n255, n254⟩ := (dec8BitTable_not_254_255_iff c2).mpr ⟨v2, h2⟩
  have ⟨m255, m254⟩ := (dec8BitTable_not_254_255_iff c3).mpr ⟨v3, h3⟩
  simp only [duffDecode, beq_iff_eq, n0, n1, n255, n254, m255, m254, ↓reduceIte]
  simp only [(dec8BitTable_eq_some_iff c0 v0).mp h0, (dec8BitTable_eq_some_iff c1 v1).mp h1,
    (dec8BitTable_eq_some_iff c2 v2).mp h2, (dec8BitTable_eq_some_iff c3 v3).mp h3,
    decodeQuadBytes, List.cons_append, List.nil_append]

/-- Prefix concatenation lemma connecting `duffDecode` with `decodeValidQuads`. -/
public theorem duffDecode_append_validQuads {pfx rest outPfx : List (BitVec 8)} (h : decodeValidQuads pfx = some outPfx) :
    duffDecode (pfx ++ rest) = ((duffDecode rest).1, (duffDecode rest).2.1, outPfx ++ (duffDecode rest).2.2) := by
  match pfx with
  | [] => simp only [decodeValidQuads, Option.some.injEq] at h; subst h; simp
  | [_] | [_, _] | [_, _, _] => simp [decodeValidQuads] at h
  | c0 :: c1 :: c2 :: c3 :: pRest =>
    simp only [decodeValidQuads] at h; split at h
    · rename_i v0 v1 v2 v3 h0 h1 h2 h3
      cases hR : decodeValidQuads pRest with
      | none => simp [hR] at h
      | some outR =>
        simp only [hR, Option.map_some, Option.some.injEq] at h; subst h; simp only [List.cons_append]
        rw [duffDecode_quad_valid h0 h1 h2 h3, duffDecode_append_validQuads hR, List.append_assoc]
    · simp at h

/-- Master equivalence: `duffDecode src = (true, 0#32, out)` iff `Base64.decode src = some out`. -/
public theorem duffDecode_eq_true_zero_iff (src out : List (BitVec 8)) :
    duffDecode src = (true, 0#32, out) ↔ decode src = some out := by
  match src with
  | [] => simp [duffDecode, decode]
  | [_] | [_, _] | [_, _, _] => simp only [duffDecode, decode]; repeat (first | split | simp)
  | c0 :: c1 :: c2 :: c3 :: rest =>
    by_cases h0 : 254 ≤ (dec8BitTable c0).toNat
    · cases rest <;> simp [duffDecode, decode, h0, decode6Bit_none_of_ge_254 h0]
    · rcases (dec8BitTable_not_ge_254_iff c0).mp h0 with ⟨v0, hv0⟩; have hq0 := (dec8BitTable_eq_some_iff c0 v0).mp hv0
      by_cases h1 : 254 ≤ (dec8BitTable c1).toNat
      · cases rest <;> simp [duffDecode, decode, h0, h1, hv0, decode6Bit_none_of_ge_254 h1]
      · rcases (dec8BitTable_not_ge_254_iff c1).mp h1 with ⟨v1, hv1⟩; have hq1 := (dec8BitTable_eq_some_iff c1 v1).mp hv1
        by_cases h2_255 : dec8BitTable c2 = 255#8
        · rcases (dec8BitTable_eq_255_iff c2).mp h2_255 with ⟨h2n, h2np⟩
          cases rest <;> simp [duffDecode, decode, h0, h1, h2_255, hv0, hv1, h2n, h2np]
        · by_cases h2_254 : dec8BitTable c2 = 254#8
          · have h2p := (dec8BitTable_eq_254_iff c2).mp h2_254
            cases rest with
            | nil =>
              by_cases h3_254 : dec8BitTable c3 = 254#8
              · have h3p := (dec8BitTable_eq_254_iff c3).mp h3_254
                simp only [duffDecode, List.isEmpty_nil, beq_iff_eq, h0, h1, h2_254, h3_254, ↓reduceIte]; simp [decode, hv0, hv1, h2p, h3p, hq0, hq1]
              · have h3np : c3 ≠ padByte := fun h => h3_254 ((dec8BitTable_eq_254_iff c3).mpr h)
                simp only [duffDecode, beq_iff_eq, h0, h1, h2_254, h3_254, ↓reduceIte]; simp [decode, hv0, hv1, h2p, h3np]
            | cons c4 r' =>
              simp only [duffDecode, List.isEmpty_cons, beq_iff_eq, h0, h1, h2_254, ↓reduceIte]
              split <;> simp [decode, hv0, hv1, h2p, decode6Bit_padByte_none]; split <;> simp
          · rcases (dec8BitTable_not_254_255_iff c2).mp ⟨h2_255, h2_254⟩ with ⟨v2, hv2⟩
            have hq2 := (dec8BitTable_eq_some_iff c2 v2).mp hv2
            have h2np : c2 ≠ padByte := fun h => h2_254 ((dec8BitTable_eq_254_iff c2).mpr h)
            by_cases h3_255 : dec8BitTable c3 = 255#8
            · rcases (dec8BitTable_eq_255_iff c3).mp h3_255 with ⟨h3n, h3np⟩
              cases rest <;> (simp only [duffDecode, beq_iff_eq, h0, h1, h2_255, h2_254, h3_255, ↓reduceIte]
                              simp [decode, hv0, hv1, hv2, h2np, h3n, h3np])
            · by_cases h3_254 : dec8BitTable c3 = 254#8
              · have h3p := (dec8BitTable_eq_254_iff c3).mp h3_254
                cases rest with
                | nil => simp only [duffDecode, List.isEmpty_nil, beq_iff_eq, h0, h1, h2_255, h2_254, h3_254, ↓reduceIte]; simp [decode, hv0, hv1, hv2, h2np, h3p, hq0, hq1, hq2]
                | cons c4 r' => simp only [duffDecode, List.isEmpty_cons, beq_iff_eq, h0, h1, h2_255, h2_254, h3_254, ↓reduceIte]; simp [decode, hv0, hv1, hv2, h3p, decode6Bit_padByte_none]
              · rcases (dec8BitTable_not_254_255_iff c3).mp ⟨h3_255, h3_254⟩ with ⟨v3, hv3⟩
                have h3np : c3 ≠ padByte := fun h => h3_254 ((dec8BitTable_eq_254_iff c3).mpr h)
                rw [duffDecode_quad_valid hv0 hv1 hv2 hv3]
                cases rest with
                | nil => simp [duffDecode, decode, hv0, hv1, hv2, hv3, h2np, h3np]
                | cons c4 r' =>
                  simp only [decode, hv0, hv1, hv2, hv3]; constructor
                  · intro h; rcases Prod.mk.inj h with ⟨hret, h2⟩; rcases Prod.mk.inj h2 with ⟨hbytes, hout⟩
                    have hr : duffDecode (c4 :: r') = (true, 0#32, (duffDecode (c4 :: r')).2.2) := by
                      cases hd : duffDecode (c4 :: r') with | mk r p => cases p with | mk b o => simp only [hd] at hret hbytes; subst hret; subst hbytes; rfl
                    simp [(duffDecode_eq_true_zero_iff (c4 :: r') _).mp hr, hout]
                  · intro h; cases hd : decode (c4 :: r') with
                    | none => simp [hd] at h
                    | some outR => simp only [hd, Option.map_some, Option.some.injEq] at h; simp [(duffDecode_eq_true_zero_iff (c4 :: r') outR).mpr hd, h]

/-- Master `duffDecode` theorem on valid Base64 inputs. -/
public theorem duffDecode_of_decode_some {src out : List (BitVec 8)} (h : decode src = some out) :
    duffDecode src = (true, 0#32, out) ∧ out.length ≤ decodedBufCap src.length := by
  have heq := (duffDecode_eq_true_zero_iff src out).mpr h; exact ⟨heq, by simpa [heq] using duffDecode_length_le src⟩
/-- Master `duffDecode` theorem on invalid Base64 inputs. -/
public theorem duffDecode_of_decode_none {src : List (BitVec 8)} (h : decode src = none) :
    ((duffDecode src).1 = false ∨ (duffDecode src).2.1 ≠ 0#32) ∧ (duffDecode src).2.2.length ≤ decodedBufCap src.length := by
  refine ⟨?_, duffDecode_length_le src⟩
  by_cases hret : (duffDecode src).1 = false; · exact Or.inl hret
  · by_cases hb : (duffDecode src).2.1 = 0#32
    · exfalso; have htrue : (duffDecode src).1 = true := by cases h1 : (duffDecode src).1 <;> simp_all
      have heq : duffDecode src = (true, 0#32, (duffDecode src).2.2) := by
        cases hd : duffDecode src with | mk r p => cases p with | mk b o => simp only [hd] at htrue hb; subst htrue; subst hb; rfl
      have hsome := (duffDecode_eq_true_zero_iff src _).mp heq; simp [h] at hsome
    · exact Or.inr hb
/-- One-line postcondition closer combining a valid-quads prefix with `duffDecode` on `src.drop off`. -/
public theorem decode_pfx_duffDecode_tail {src outPfx : List (BitVec 8)} {off : Nat}
    (hoff : off ≤ src.length) (hPfx : decodeValidQuads (src.take off) = some outPfx) :
    outPfx.length + (duffDecode (src.drop off)).2.2.length ≤ decodedBufCap src.length ∧
    (∀ out, decode src = some out → ∃ outRest, out = outPfx ++ outRest ∧ duffDecode (src.drop off) = (true, 0#32, outRest)) ∧
    (decode src = none → (duffDecode (src.drop off)).1 = false ∨ (duffDecode (src.drop off)).2.1 ≠ 0#32) := by
  have hdec := dec_fallthrough_preserves_decode hPfx
  have ⟨h4, houtLen⟩ := decodeValidQuads_length hPfx; rw [List.length_take_of_le hoff] at h4 houtLen
  refine ⟨by have htail := duffDecode_length_le (src.drop off); simp only [decodedBufCap, List.length_drop] at htail ⊢; omega, ?_, ?_⟩
  · intro out hsome; rw [hdec] at hsome
    cases hd : decode (src.drop off) with
    | none => simp [hd] at hsome
    | some outRest => simp only [hd, Option.map_some, Option.some.injEq] at hsome; exact ⟨outRest, hsome.symm, (duffDecode_of_decode_some hd).1⟩
  · intro hnone; rw [hdec] at hnone
    exact (duffDecode_of_decode_none (by cases hr : decode (src.drop off) with | none => rfl | some _ => simp [hr] at hnone)).1

/-! ## 5. SSSE3 & AVX2 Loop-Step Wrappers & Capacity Bounds -/

public theorem xmmBytes_eq_leBytes128 (v : BitVec 128) : xmmBytes v = AsmCore.leBytes128 v := by
  simp only [xmmBytes, AsmCore.leBytes128, AsmCore.leBytes64, X86.xmmLane, List.cons_append, List.nil_append]
  repeat rw [extractLsb'_nested _ _ _ _ _ (by omega)]
public theorem xmmLow12Bytes_eq_take (v : BitVec 128) : xmmLow12Bytes v = (xmmBytes v).take 12 := rfl
public theorem xmmHigh12Bytes_eq_drop (v : BitVec 128) : xmmHigh12Bytes v = (xmmBytes v).drop 4 := rfl
public theorem xmmBytes_word128OfBytesLE {bs : List (BitVec 8)} (h : bs.length = 16) :
    xmmBytes (AsmCore.word128OfBytesLE bs 0) = bs := by
  rw [xmmBytes_eq_leBytes128]; exact ProofLib.X86.V4.leBytes128_word128OfBytesLE h
public theorem ymmBytes_eq_leBytes128 (v : BitVec 256) :
    ymmBytes v = AsmCore.leBytes128 (v.extractLsb' 0 128) ++ AsmCore.leBytes128 (v.extractLsb' 128 128) := by
  simp [ymmBytes, xmmBytes_eq_leBytes128]
public theorem ymmLow24Bytes_eq_take (v : BitVec 256) : ymmLow24Bytes v = (ymmBytes v).take 24 := by
  simp only [ymmLow24Bytes, ymmBytes, xmmBytes, X86.ymmLane, X86.xmmLane,
    List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero]
  repeat rw [extractLsb'_nested _ _ _ _ _ (by omega)]
public theorem ymmMid24Bytes_eq_drop_take (v : BitVec 256) : ymmMid24Bytes v = ((ymmBytes v).drop 4).take 24 := by
  simp [ymmMid24Bytes, ymmBytes, xmmHigh12Bytes, xmmLow12Bytes, xmmBytes]
public theorem ymmBytes_append_word128 {lo hi : List (BitVec 8)} (hlo : lo.length = 16) (hhi : hi.length = 16) :
    ymmBytes (AsmCore.word128OfBytesLE hi 0 ++ AsmCore.word128OfBytesLE lo 0) = lo ++ hi := by
  rw [ymmBytes, extractLsb'_append_lo _ _ 0 128 (by omega), extractLsb'_append_hi _ _ 128 128 (by omega),
    extractLsb'_self, extractLsb'_self, xmmBytes_word128OfBytesLE hlo, xmmBytes_word128OfBytesLE hhi]

private theorem xmmBytes_all_valid {v : BitVec 128} (h : ∀ i < 16, (decode6Bit? (X86.xmmLane v 8 i)).isSome) :
    ∀ b ∈ xmmBytes v, (decode6Bit? b).isSome := by
  intro b hb; simp only [xmmBytes, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact h _ (by omega)

/-- When every byte of a 4-aligned list passes `decode6Bit?`, `decodeValidQuads` equals `decode`. -/
public theorem decodeValidQuads_eq_decode_of_all_valid {xs : List (BitVec 8)}
    (h4 : xs.length % 4 = 0) (hall : ∀ b ∈ xs, (decode6Bit? b).isSome) : decodeValidQuads xs = decode xs := by
  match xs with
  | [] => rfl
  | [_] | [_, _] | [_, _, _] => simp at h4
  | c0 :: c1 :: c2 :: c3 :: rest =>
    rcases Option.isSome_iff_exists.mp (hall c0 (by simp)) with ⟨v0, hv0⟩; rcases Option.isSome_iff_exists.mp (hall c1 (by simp)) with ⟨v1, hv1⟩
    rcases Option.isSome_iff_exists.mp (hall c2 (by simp)) with ⟨v2, hv2⟩; rcases Option.isSome_iff_exists.mp (hall c3 (by simp)) with ⟨v3, hv3⟩
    cases rest with
    | nil =>
      have hp2 : c2 ≠ padByte := fun h => by rw [h, decode6Bit_padByte_none] at hv2; cases hv2
      have hp3 : c3 ≠ padByte := fun h => by rw [h, decode6Bit_padByte_none] at hv3; cases hv3
      simp [decodeValidQuads, decode, hv0, hv1, hv2, hv3, hp2, hp3]
    | cons c4 r' =>
      have ih := decodeValidQuads_eq_decode_of_all_valid (xs := c4 :: r') (by simp only [List.length_cons] at h4 ⊢; omega) (fun b hb => hall b (by simp [hb]))
      simp [decodeValidQuads, decode, hv0, hv1, hv2, hv3, ih]

/-- SSSE3 encode loop step (`enc_loop_ssse3_inner`): 16-byte load at `off`, consuming 12 bytes. -/
public theorem ssse3_enc_step_slice {src : List (BitVec 8)} {off : Nat} (hoff : off + 16 ≤ src.length)
    {v : BitVec 128} (hv : xmmBytes v = (src.drop off).take 16) :
    let out := encTranslate128 (encReshuffle128 encShufMaskLo0 v)
    AsmCore.leBytes128 out = encode ((src.drop off).take 12) ∧ streamEncodePrefix (src.drop off) = AsmCore.leBytes128 out ++ streamEncodePrefix (src.drop (off + 12)) ∧
    streamEncodeCarry (src.drop off) = streamEncodeCarry (src.drop (off + 12)) ∧ streamEncodeRemBytes (src.drop off) = streamEncodeRemBytes (src.drop (off + 12)) := by
  have hout : AsmCore.leBytes128 (encTranslate128 (encReshuffle128 encShufMaskLo0 v)) = encode ((src.drop off).take 12) := by
    rw [← xmmBytes_eq_leBytes128, encKernel128_lo0_eq_encode, xmmLow12Bytes_eq_take, hv, List.take_take]; simp
  have hstep := enc_slice_step (src := src) (off := off) (k := 12) (by decide) (by omega)
  exact ⟨hout, by rw [hout]; exact hstep.1, hstep.2.1, hstep.2.2⟩

/-- SSSE3 `pmovmskb (pcmpgtb (decValidMask128 ...) 0) = 0` implies `decValidMask128 = 0`. -/
public theorem decValidMask128_eq_zero_of_pmovmskb (hiMask loMask str : BitVec 128)
    (hhi : hiMask = decMask2F ∨ hiMask = decMaskHiElf) (hlo : loMask = decMask2F ∨ loMask = decMask0F)
    (hmask : X86.computePmovmskbAux (X86.computePackedInt (.pcmpgt .b8) (decValidMask128 hiMask loMask str) 0#128) 16 0#64 = 0#64) :
    decValidMask128 hiMask loMask str = 0#128 :=
  (decValidMask128_eq_zero_iff hiMask loMask str hhi hlo).mpr ((decPmovmskb_eq_zero_iff hiMask loMask str hhi hlo).mp hmask)

/-- SSSE3 decode loop step (`dec_loop_ssse3_inner`): 16-byte load at `off`, consuming 16 bytes. -/
public theorem ssse3_dec_step_slice {src outPfx : List (BitVec 8)} {off : Nat} (hPfx : decodeValidQuads (src.take off) = some outPfx)
    {hiMask loMask shufMask v : BitVec 128} (hv : xmmBytes v = (src.drop off).take 16)
    (hhi : hiMask = decMask2F ∨ hiMask = decMaskHiElf) (hlo : loMask = decMask2F ∨ loMask = decMask0F)
    (hshuf : shufMask = decShufMask ∨ shufMask = decShufMaskC ∨ shufMask = decShufMaskAvx2Elf) (hvalid : decValidMask128 hiMask loMask v = 0#128) :
    let res := decReshuffle128 shufMask (decTranslate128 hiMask v)
    decodeValidQuads ((src.drop off).take 16) = some (xmmLow12Bytes res) ∧
    decodeValidQuads (src.take (off + 16)) = some (outPfx ++ xmmLow12Bytes res) ∧ (AsmCore.leBytes128 res).take 12 = xmmLow12Bytes res := by
  have hallMem := xmmBytes_all_valid ((decValidMask128_eq_zero_iff hiMask loMask v hhi hlo).mp hvalid)
  have hq : decodeValidQuads ((src.drop off).take 16) = some (xmmLow12Bytes (decReshuffle128 shufMask (decTranslate128 hiMask v))) := by
    rw [← hv, decodeValidQuads_eq_decode_of_all_valid (by simp [xmmBytes]) hallMem, decKernel128_eq_decode hiMask loMask shufMask v hhi hlo hshuf hvalid]
  exact ⟨hq, by rw [take_add_eq_append]; exact decodeValidQuads_append hPfx hq, by rw [← xmmBytes_eq_leBytes128, xmmLow12Bytes_eq_take]⟩

/-- AVX2 first encode step (`enc_loop_avx2_inner_first`, ELF `vpermq 0x94` lowering). -/
public theorem avx2_enc_first_vpermq94_step_slice {src : List (BitVec 8)} (h32 : 32 ≤ src.length)
    {v : BitVec 256} (hv : ymmBytes v = src.take 32) :
    let out := encKernel256FirstElf (vpermq256 v 0x94#8)
    ymmBytes out = encode (src.take 24) ∧ streamEncodePrefix src = ymmBytes out ++ streamEncodePrefix (src.drop 24) ∧
    streamEncodeCarry src = streamEncodeCarry (src.drop 24) ∧ streamEncodeRemBytes src = streamEncodeRemBytes (src.drop 24) := by
  have hout : ymmBytes (encKernel256FirstElf (vpermq256 v 0x94#8)) = encode (src.take 24) := by
    rw [encKernel256_first_vpermq94_eq_encode, ymmLow24Bytes_eq_take, hv, List.take_take]; simp
  have hstep := enc_slice_step (src := src) (off := 0) (k := 24) (by decide) (by omega)
  simp only [List.drop_zero, Nat.zero_add] at hstep; exact ⟨hout, by rw [hout]; exact hstep.1, hstep.2.1, hstep.2.2⟩

/-- AVX2 main encode step (`enc_loop_avx2_inner`): 32-byte load at `off - 4`, consuming 24 bytes at `off`. -/
public theorem avx2_enc_step_slice {src : List (BitVec 8)} {off : Nat} (h4 : 4 ≤ off) (hoff : off + 28 ≤ src.length)
    {v : BitVec 256} (hv : ymmBytes v = (src.drop (off - 4)).take 32) :
    let out := encKernel256 v
    ymmBytes out = encode ((src.drop off).take 24) ∧ streamEncodePrefix (src.drop off) = ymmBytes out ++ streamEncodePrefix (src.drop (off + 24)) ∧
    streamEncodeCarry (src.drop off) = streamEncodeCarry (src.drop (off + 24)) ∧ streamEncodeRemBytes (src.drop off) = streamEncodeRemBytes (src.drop (off + 24)) := by
  have h24 : ymmMid24Bytes v = (src.drop off).take 24 := by
    rw [ymmMid24Bytes_eq_drop_take, hv, List.drop_take, List.take_take, List.drop_drop, show min 24 (32 - 4) = 24 by decide, show off - 4 + 4 = off by omega]
  have hout : ymmBytes (encKernel256 v) = encode ((src.drop off).take 24) := by rw [encKernel256_eq_encode, h24]
  have hstep := enc_slice_step (src := src) (off := off) (k := 24) (by decide) (by omega)
  exact ⟨hout, by rw [hout]; exact hstep.1, hstep.2.1, hstep.2.2⟩

/-- AVX2 decode loop step (`dec_loop_avx2_inner`): 32-byte load at `off`, consuming 32 bytes. -/
public theorem avx2_dec_step_slice {src outPfx : List (BitVec 8)} {off : Nat} (hPfx : decodeValidQuads (src.take off) = some outPfx)
    {hiMask loMask : BitVec 128} {v : BitVec 256} (hv : ymmBytes v = (src.drop off).take 32)
    (hhi : hiMask = decMask2F ∨ hiMask = decMaskHiElf) (hlo : loMask = decMask2F ∨ loMask = decMask0F)
    (hvalid : (decValidMask128 hiMask loMask (v.extractLsb' 128 128) ++ decValidMask128 hiMask loMask (v.extractLsb' 0 128)) = 0#256) :
    let outC := vpermd256 avx2DecPackPermIdx (decReshuffle128 decShufMask (decTranslate128 hiMask (v.extractLsb' 128 128)) ++
      decReshuffle128 decShufMask (decTranslate128 hiMask (v.extractLsb' 0 128)))
    let outElf := vpblendd256 (vpermd256 avx2DecPackPermIdxElf (decReshuffle128 decShufMaskAvx2Elf (decTranslate128 hiMask (v.extractLsb' 128 128)) ++
      decReshuffle128 decShufMaskAvx2Elf (decTranslate128 hiMask (v.extractLsb' 0 128)))) 0#256 0xC0#8
    decodeValidQuads (src.take (off + 32)) = some (outPfx ++ ymmLow24Bytes outElf) ∧
    decodeValidQuads (src.take (off + 32)) = some (outPfx ++ ymmLow24Bytes outC) ∧
    (ymmBytes outElf).take 24 = ymmLow24Bytes outElf ∧ (ymmBytes outC).take 24 = ymmLow24Bytes outC := by
  have hall32 := (decValidMask256_eq_zero_iff hiMask loMask v hhi hlo).mp hvalid
  have hallMem : ∀ b ∈ ymmBytes v, (decode6Bit? b).isSome := by
    intro b hb; rw [ymmBytes, List.mem_append] at hb; rcases hb with hb | hb
    · exact xmmBytes_all_valid (fun i hi => by simp only [X86.xmmLane]; rw [extractLsb'_nested _ _ _ _ _ (by omega), Nat.zero_add]; exact hall32 i (by omega)) b hb
    · exact xmmBytes_all_valid (fun i hi => by simp only [X86.xmmLane]; rw [extractLsb'_nested _ _ _ _ _ (by omega), show 128 + i * 8 = (i + 16) * 8 by omega]; exact hall32 (i + 16) (by omega)) b hb
  rcases decKernel256_eq_decode hiMask loMask v hhi hlo hvalid with ⟨hdecC, _, _, hdecElf, _, _⟩
  have hdvq : decodeValidQuads ((src.drop off).take 32) = decode (ymmBytes v) := by
    rw [← hv, decodeValidQuads_eq_decode_of_all_valid (by simp [ymmBytes, xmmBytes]) hallMem]
  exact ⟨by rw [take_add_eq_append]; exact decodeValidQuads_append hPfx (hdvq.trans hdecElf),
    by rw [take_add_eq_append]; exact decodeValidQuads_append hPfx (hdvq.trans hdecC),
    (ymmLow24Bytes_eq_take _).symm, (ymmLow24Bytes_eq_take _).symm⟩

/-- Buffer-capacity slack bounds for `dec_loop_32`, `dec_loop_ssse3`, and `dec_loop_avx2`. -/
public theorem decode_write_bounds {n off : Nat} (h4 : off % 4 = 0) :
    (off + 8 ≤ n → (off / 4) * 3 + 4 ≤ decodedBufCap n) ∧ (off + 24 ≤ n → (off / 4) * 3 + 16 ≤ decodedBufCap n) ∧
    (off + 45 ≤ n → (off / 4) * 3 + 32 ≤ decodedBufCap n) := by
  simp only [decodedBufCap]; exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega⟩

/-- Buffer-capacity bounds for `enc_loop_32`, `enc_loop_64`, `enc_loop_ssse3`, and `enc_loop_avx2`. -/
public theorem encode_write_bounds {n off : Nat} (h3 : off % 3 = 0) :
    (off + 4 ≤ n → (off / 3) * 4 + 4 ≤ encodedLen n) ∧ (off + 8 ≤ n → (off / 3) * 4 + 8 ≤ encodedLen n) ∧
    (off + 16 ≤ n → (off / 3) * 4 + 16 ≤ encodedLen n) ∧ (off + 28 ≤ n → (off / 3) * 4 + 32 ≤ encodedLen n) := by
  simp only [encodedLen]; exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega⟩

end CaseStudies.Base64SimdX86.Proofs.Base64StreamBridge
