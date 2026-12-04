/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `EkSentCt1Received::recv_ct2_chunk` Stack & Output Byte-Shuffle Lemmas (`ChunkedRecvEkCt2Stack`)

Error envelope matching, `Authenticator` 6-word header packing, unaligned `writeSlice` byte-shuffle
evaluation/reassembly, and `PolyDecoderOwn` (`ptsNeeded = 48`) output-slot folding for
`EkSentCt1Received::recv_ct2_chunk` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Stack

open Arm64
open Carbon (
  SepProp Dfrac Entails
  ptsTo ptsToU64 ptsToUninit
  sepConj_assoc
  ptsTo_append ptsToUninit_add
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrErrorBytesMatch PolyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase (
  emptyPolyDecoder ptsTo_emptyPolyDecoderOwn
)

/-! ## 1. Opaque `writeSlice` Indexing & Byte-Word Slice Equivalence -/

theorem writeSlice_length (bs : List (BitVec 8)) (off : Nat) (val : List (BitVec 8))
    (hoff : off + val.length ≤ bs.length) :
    (Carbon.Pure.writeSlice bs off val).length = bs.length := by
  simp [Carbon.Pure.writeSlice]; omega

theorem getElem_writeSlice (bs : List (BitVec 8)) (off : Nat) (val : List (BitVec 8))
    (hoff : off + val.length ≤ bs.length) (i : Nat)
    (hi : i < (Carbon.Pure.writeSlice bs off val).length) :
    (Carbon.Pure.writeSlice bs off val)[i] =
      if h1 : off ≤ i then
        if h2 : i < off + val.length then val[i - off]'(by omega)
        else bs[i]'(by rw [writeSlice_length bs off val hoff] at hi; exact hi)
      else bs[i]'(by rw [writeSlice_length bs off val hoff] at hi; exact hi) := by
  dsimp only [Carbon.Pure.writeSlice] at hi ⊢
  have ht_len : (bs.take off).length = off := by simp; omega
  by_cases h1 : off ≤ i
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : i < off + val.length
    · simp only [h2, ↓reduceDIte]
      rw [List.getElem_append_left (by rw [List.length_append, ht_len]; omega),
          List.getElem_append_right (by rw [ht_len]; omega)]
      simp only [ht_len]
    · simp only [h2, ↓reduceDIte]
      rw [List.getElem_append_right (by rw [List.length_append, ht_len]; omega)]
      simp only [List.length_append, ht_len, List.getElem_drop]
      congr 1; omega
  · simp only [h1, ↓reduceDIte]
    rw [List.getElem_append_left (by rw [List.length_append, ht_len]; omega),
        List.getElem_append_left (by rw [ht_len]; omega)]
    simp only [List.getElem_take]

attribute [local irreducible] Carbon.Pure.writeSlice

theorem word64OfBytesLE_eq_of_slice_eq {xs ys : List (BitVec 8)} {ox oy : Nat}
    (hx : ox + 8 ≤ xs.length) (hy : oy + 8 ≤ ys.length)
    (heq : (xs.drop ox).take 8 = (ys.drop oy).take 8) :
    word64OfBytesLE xs ox = word64OfBytesLE ys oy := by
  have h := congrArg (fun l => word64OfBytesLE l 0)
    ((Carbon.Pure.leBytes64_word64OfBytesLE hx).trans
      (heq.trans (Carbon.Pure.leBytes64_word64OfBytesLE hy).symm))
  simpa only [Carbon.Pure.word64OfBytesLE_leBytes64] using h

theorem word128OfBytesLE_eq_of_slice_eq {xs ys : List (BitVec 8)} {ox oy : Nat}
    (hx : ox + 16 ≤ xs.length) (hy : oy + 16 ≤ ys.length)
    (heq : (xs.drop ox).take 16 = (ys.drop oy).take 16) :
    word128OfBytesLE xs ox = word128OfBytesLE ys oy := by
  have h := congrArg (fun l => word128OfBytesLE l 0)
    ((Carbon.Pure.leBytes128_word128OfBytesLE hx).trans
      (heq.trans (Carbon.Pure.leBytes128_word128OfBytesLE hy).symm))
  simpa only [Carbon.Pure.word128OfBytesLE_leBytes128] using h

private theorem getElem_leBytes64_word64 (bs : List (BitVec 8)) (off k : Nat)
    (h : off + 8 ≤ bs.length) (hk : k < (leBytes64 (word64OfBytesLE bs off)).length) :
    (leBytes64 (word64OfBytesLE bs off))[k]'hk =
      bs[off + k]'(by simp at hk; omega) := by
  have hk8 : k < 8 := by simpa using hk
  have hs := Carbon.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := off) h
  have hg := congrArg (fun l => l[k]?.getD 0#8) hs
  rw [List.getElem?_eq_getElem hk,
      List.getElem?_eq_getElem (by simp; omega)] at hg
  simpa [List.getElem_take, List.getElem_drop] using hg

private theorem getElem_leBytes128_word128 (bs : List (BitVec 8)) (off k : Nat)
    (h : off + 16 ≤ bs.length) (hk : k < (leBytes128 (word128OfBytesLE bs off)).length) :
    (leBytes128 (word128OfBytesLE bs off))[k]'hk =
      bs[off + k]'(by simp at hk; omega) := by
  have hk16 : k < 16 := by simpa using hk
  have hs := Carbon.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := off) h
  have hg := congrArg (fun l => l[k]?.getD 0#8) hs
  rw [List.getElem?_eq_getElem hk,
      List.getElem?_eq_getElem (by simp; omega)] at hg
  simpa [List.getElem_take, List.getElem_drop] using hg

/-! ## 2. Error Envelope & `Authenticator` 6-Word Header Packing -/

theorem err_out24_bytes_match (out24 : List (BitVec 8)) (hout : out24.length = 24)
    (q0 : BitVec 128) (x8 : BitVec 64) :
    SpqrErrorBytesMatch
      (Carbon.Pure.writeSlice
        (Carbon.Pure.writeSlice
          (Carbon.Pure.writeSlice out24 0 [3#8]) 1 (leBytes128 q0)) 16 (leBytes64 x8))
      .macVerifyFailed := by
  have h1 : (Carbon.Pure.writeSlice out24 0 [3#8]).length = 24 := by
    rw [writeSlice_length _ _ _ (by simp [hout])]; exact hout
  have h2 : (Carbon.Pure.writeSlice (Carbon.Pure.writeSlice out24 0 [3#8]) 1 (leBytes128 q0)).length = 24 := by
    rw [writeSlice_length _ _ _ (by simp [h1])]; exact h1
  have h3 : (Carbon.Pure.writeSlice
      (Carbon.Pure.writeSlice (Carbon.Pure.writeSlice out24 0 [3#8]) 1 (leBytes128 q0))
      16 (leBytes64 x8)).length = 24 := by
    rw [writeSlice_length _ _ _ (by simp [h2])]; exact h2
  refine ⟨h3, ?_, trivial⟩
  rw [List.getElem?_eq_getElem (by omega)]
  congr 1
  rw [getElem_writeSlice _ 16 _ (by simp [h2]) 0 (by omega)]
  simp only [show ¬ (16 ≤ 0) by decide, ↓reduceDIte]
  rw [getElem_writeSlice _ 1 _ (by simp [h1]) 0 (by omega)]
  simp only [show ¬ (1 ≤ 0) by decide, ↓reduceDIte]
  rw [getElem_writeSlice _ 0 _ (by simp [hout]) 0 (by omega)]
  rfl

@[expose] def authHdr6 (w0 w1 w2 w3 w4 w5 : BitVec 64) : List (BitVec 8) :=
  leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ (leBytes64 w3 ++ (leBytes64 w4 ++ leBytes64 w5))))

theorem authHdr6_length (w0 w1 w2 w3 w4 w5 : BitVec 64) :
    (authHdr6 w0 w1 w2 w3 w4 w5).length = 48 := by
  simp [authHdr6]

theorem authHdr6_word0 (w0 w1 w2 w3 w4 w5 : BitVec 64) :
    word64OfBytesLE (authHdr6 w0 w1 w2 w3 w4 w5) 0 = w0 := by
  have heq : word64OfBytesLE (authHdr6 w0 w1 w2 w3 w4 w5) 0 = word64OfBytesLE (leBytes64 w0) 0 := by
    refine word64OfBytesLE_eq_of_slice_eq (by simp [authHdr6_length]) (by simp) ?_
    unfold authHdr6
    simp
  rw [heq, Carbon.Pure.word64OfBytesLE_leBytes64]

theorem ptsTo_auth6_eq (p w0 w1 w2 w3 w4 w5 : BitVec 64) :
    (ptsToU64 p .full w0 ∗
      ptsToU64 (p + 8#64) .full w1 ∗
      ptsToU64 (p + 16#64) .full w2 ∗
      ptsToU64 (p + 24#64) .full w3 ∗
      ptsToU64 (p + 32#64) .full w4 ∗
      ptsToU64 (p + 40#64) .full w5) =
      ptsTo p .full (authHdr6 w0 w1 w2 w3 w4 w5) := by
  dsimp only [authHdr6]
  change (ptsTo p .full (leBytes64 w0) ∗ ptsTo (p + 8#64) .full (leBytes64 w1) ∗
    ptsTo (p + 16#64) .full (leBytes64 w2) ∗ ptsTo (p + 24#64) .full (leBytes64 w3) ∗
    ptsTo (p + 32#64) .full (leBytes64 w4) ∗ ptsTo (p + 40#64) .full (leBytes64 w5)) = _
  rw [ptsTo_append (addr := p) (bs1 := leBytes64 w0) (by simp),
      Carbon.Pure.leBytes64_length,
      ptsTo_append (addr := p + 8#64) (bs1 := leBytes64 w1) (by simp),
      Carbon.Pure.leBytes64_length,
      ptsTo_append (addr := (p + 8#64) + 8#64) (bs1 := leBytes64 w2) (by simp),
      Carbon.Pure.leBytes64_length,
      ptsTo_append (addr := ((p + 8#64) + 8#64) + 8#64) (bs1 := leBytes64 w3) (by simp),
      Carbon.Pure.leBytes64_length,
      ptsTo_append (addr := (((p + 8#64) + 8#64) + 8#64) + 8#64) (bs1 := leBytes64 w4) (by simp)]
  simp only [Carbon.Pure.leBytes64_length, BitVec.add_assoc, BitVec.reduceAdd]

/-! ## 3. Unaligned `writeSlice` Stack & Output Byte-Shuffle Lemmas -/

/-- Evaluates the 3 unaligned reads (`0x6e0..0x6e8`) from the `48`-byte stack slot `[sp + 0x210]`
populated by `0x654..0x658`. -/
theorem ok_s210_reads (a s210 : List (BitVec 8)) (ha : a.length = 48) (hs : s210.length = 48) :
    let s210' := Carbon.Pure.writeSlice
      (Carbon.Pure.writeSlice s210 0
        (leBytes128 (word128OfBytesLE a 9) ++ leBytes128 (word128OfBytesLE a 25)))
      31 (leBytes64 (word64OfBytesLE a 40))
    word64OfBytesLE s210' 15 = word64OfBytesLE a 24 ∧
    word128OfBytesLE s210' 0 = word128OfBytesLE a 9 ∧
    word128OfBytesLE s210' 23 = word128OfBytesLE a 32 := by
  intro s210'
  have hs1_len : (Carbon.Pure.writeSlice s210 0
      (leBytes128 (word128OfBytesLE a 9) ++ leBytes128 (word128OfBytesLE a 25))).length = 48 := by
    rw [writeSlice_length _ _ _ (by simp [hs])]; exact hs
  have hs'_len : s210'.length = 48 := by
    dsimp only [s210']; rw [writeSlice_length _ _ _ (by simp [hs1_len])]; exact hs1_len
  have hbyte : ∀ (j : Nat) (hj : j < 39),
      s210'[j]'(by rw [hs'_len]; omega) = a[9 + j]'(by rw [ha]; omega) := by
    intro j hj
    have hj' : j < s210'.length := by rw [hs'_len]; omega
    dsimp only [s210'] at hj' ⊢
    rw [getElem_writeSlice _ 31 _ (by simp [hs1_len]) j hj']
    by_cases h31 : 31 ≤ j
    · have hj39 : j < 31 + (leBytes64 (word64OfBytesLE a 40)).length := by simp; omega
      simp only [h31, hj39, ↓reduceDIte]
      rw [getElem_leBytes64_word64 a 40 (j - 31) (by omega)]
      congr 1; omega
    · simp only [h31, ↓reduceDIte]
      rw [getElem_writeSlice s210 0 _ (by simp [hs]) j (by omega)]
      have hj32 : j < 0 + (leBytes128 (word128OfBytesLE a 9) ++ leBytes128 (word128OfBytesLE a 25)).length := by
        simp; omega
      simp only [Nat.zero_le, hj32, ↓reduceDIte, Nat.sub_zero]
      by_cases h16 : j < 16
      · rw [List.getElem_append_left (by simp; omega),
            getElem_leBytes128_word128 a 9 j (by omega)]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [Carbon.Pure.leBytes128_length]
        rw [getElem_leBytes128_word128 a 25 (j - 16) (by omega)]
        congr 1; omega
  refine ⟨?_, ?_, ?_⟩
  · refine word64OfBytesLE_eq_of_slice_eq (by omega) (by omega) ?_
    refine List.ext_getElem (by simp [hs'_len, ha]) fun k hk1 _ => ?_
    simp only [List.getElem_take, List.getElem_drop]
    have hk8 : k < 8 := by simp [hs'_len] at hk1; omega
    simpa [show 9 + (15 + k) = 24 + k by omega] using hbyte (15 + k) (by omega)
  · refine word128OfBytesLE_eq_of_slice_eq (by omega) (by omega) ?_
    refine List.ext_getElem (by simp [hs'_len, ha]) fun k hk1 _ => ?_
    simp only [List.getElem_take, List.getElem_drop, Nat.zero_add]
    have hk16 : k < 16 := by simp [hs'_len] at hk1; omega
    exact hbyte k (by omega)
  · refine word128OfBytesLE_eq_of_slice_eq (by omega) (by omega) ?_
    refine List.ext_getElem (by simp [hs'_len, ha]) fun k hk1 _ => ?_
    simp only [List.getElem_take, List.getElem_drop]
    have hk16 : k < 16 := by simp [hs'_len] at hk1; omega
    simpa [show 9 + (23 + k) = 32 + k by omega] using hbyte (23 + k) (by omega)

/-- Evaluates the `32`-byte overlapping `16 + 8`-byte scratch shuffles at `[sp + 0x1f0]`
(`0x6f0..0x6fc`) and `[sp + 0x260]` (`0x708..0x76c`). -/
theorem ok_s32_reads (a s32 : List (BitVec 8)) (ha : a.length = 48) (hs : s32.length = 32) :
    let s1 := Carbon.Pure.writeSlice
      (Carbon.Pure.writeSlice s32 15 (leBytes64 (word64OfBytesLE a 24)))
      0 (leBytes128 (word128OfBytesLE a 9))
    let s2 := Carbon.Pure.writeSlice
      (Carbon.Pure.writeSlice s32 0 (leBytes128 (word128OfBytesLE a 9)))
      15 (leBytes64 (word64OfBytesLE a 24))
    word128OfBytesLE s1 0 = word128OfBytesLE a 9 ∧
    word64OfBytesLE s1 15 = word64OfBytesLE a 24 ∧
    word128OfBytesLE s2 0 = word128OfBytesLE a 9 ∧
    word64OfBytesLE s2 15 = word64OfBytesLE a 24 := by
  intro s1 s2
  have hs1a_len : (Carbon.Pure.writeSlice s32 15 (leBytes64 (word64OfBytesLE a 24))).length = 32 := by
    rw [writeSlice_length _ _ _ (by simp [hs])]; exact hs
  have hs1_len : s1.length = 32 := by
    dsimp only [s1]; rw [writeSlice_length _ _ _ (by simp [hs1a_len])]; exact hs1a_len
  have hs2a_len : (Carbon.Pure.writeSlice s32 0 (leBytes128 (word128OfBytesLE a 9))).length = 32 := by
    rw [writeSlice_length _ _ _ (by simp [hs])]; exact hs
  have hs2_len : s2.length = 32 := by
    dsimp only [s2]; rw [writeSlice_length _ _ _ (by simp [hs2a_len])]; exact hs2a_len
  have hb1 : ∀ (j : Nat) (hj : j < 23),
      s1[j]'(by rw [hs1_len]; omega) = a[9 + j]'(by rw [ha]; omega) := by
    intro j hj
    have hj1 : j < s1.length := by rw [hs1_len]; omega
    dsimp only [s1] at hj1 ⊢
    rw [getElem_writeSlice _ 0 _ (by simp [hs1a_len]) j hj1]
    by_cases h16 : j < 16
    · have hj16 : j < 0 + (leBytes128 (word128OfBytesLE a 9)).length := by simp; omega
      simp only [Nat.zero_le, hj16, ↓reduceDIte, Nat.sub_zero]
      exact getElem_leBytes128_word128 a 9 j (by omega) _
    · have hj16 : ¬ (j < 0 + (leBytes128 (word128OfBytesLE a 9)).length) := by simp; omega
      simp only [Nat.zero_le, hj16, ↓reduceDIte]
      rw [getElem_writeSlice s32 15 _ (by simp [hs]) j (by omega)]
      have h15 : 15 ≤ j := by omega
      have hj23 : j < 15 + (leBytes64 (word64OfBytesLE a 24)).length := by simp; omega
      simp only [h15, hj23, ↓reduceDIte]
      rw [getElem_leBytes64_word64 a 24 (j - 15) (by omega)]
      congr 1; omega
  have hb2 : ∀ (j : Nat) (hj : j < 23),
      s2[j]'(by rw [hs2_len]; omega) = a[9 + j]'(by rw [ha]; omega) := by
    intro j hj
    have hj2 : j < s2.length := by rw [hs2_len]; omega
    dsimp only [s2] at hj2 ⊢
    rw [getElem_writeSlice _ 15 _ (by simp [hs2a_len]) j hj2]
    by_cases h15 : 15 ≤ j
    · have hj23 : j < 15 + (leBytes64 (word64OfBytesLE a 24)).length := by simp; omega
      simp only [h15, hj23, ↓reduceDIte]
      rw [getElem_leBytes64_word64 a 24 (j - 15) (by omega)]
      congr 1; omega
    · simp only [h15, ↓reduceDIte]
      rw [getElem_writeSlice s32 0 _ (by simp [hs]) j (by omega)]
      have hj16 : j < 0 + (leBytes128 (word128OfBytesLE a 9)).length := by simp; omega
      simp only [Nat.zero_le, hj16, ↓reduceDIte, Nat.sub_zero]
      exact getElem_leBytes128_word128 a 9 j (by omega) _
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine word128OfBytesLE_eq_of_slice_eq (by omega) (by omega) ?_
    refine List.ext_getElem (by simp [hs1_len, ha]) fun k hk1 _ => ?_
    simp only [List.getElem_take, List.getElem_drop, Nat.zero_add]
    have hk16 : k < 16 := by simp [hs1_len] at hk1; omega
    exact hb1 k (by omega)
  · refine word64OfBytesLE_eq_of_slice_eq (by omega) (by omega) ?_
    refine List.ext_getElem (by simp [hs1_len, ha]) fun k hk1 _ => ?_
    simp only [List.getElem_take, List.getElem_drop]
    have hk8 : k < 8 := by simp [hs1_len] at hk1; omega
    simpa [show 9 + (15 + k) = 24 + k by omega] using hb1 (15 + k) (by omega)
  · refine word128OfBytesLE_eq_of_slice_eq (by omega) (by omega) ?_
    refine List.ext_getElem (by simp [hs2_len, ha]) fun k hk1 _ => ?_
    simp only [List.getElem_take, List.getElem_drop, Nat.zero_add]
    have hk16 : k < 16 := by simp [hs2_len] at hk1; omega
    exact hb2 k (by omega)
  · refine word64OfBytesLE_eq_of_slice_eq (by omega) (by omega) ?_
    refine List.ext_getElem (by simp [hs2_len, ha]) fun k hk1 _ => ?_
    simp only [List.getElem_take, List.getElem_drop]
    have hk8 : k < 8 := by simp [hs2_len] at hk1; omega
    simpa [show 9 + (15 + k) = 24 + k by omega] using hb2 (15 + k) (by omega)

/-- Reassembles the 5 unaligned writes (`0x720, 0x72c, 0x768, 0x784, 0x804`) into `[outPtr .. outPtr + 56)`
into `leBytes64 vecNoneNicheWord ++ a`. -/
theorem ok_out56_reassemble (a out56 : List (BitVec 8)) (ha : a.length = 48) (hout : out56.length = 56) :
    Carbon.Pure.writeSlice
      (Carbon.Pure.writeSlice
        (Carbon.Pure.writeSlice
          (Carbon.Pure.writeSlice
            (Carbon.Pure.writeSlice out56 17 (leBytes128 (word128OfBytesLE a 9)))
            40 (leBytes128 (word128OfBytesLE a 32)))
          0 (leBytes64 vecNoneNicheWord ++ leBytes64 (word64OfBytesLE a 0)))
        32 (leBytes64 (word64OfBytesLE a 24)))
      16 [a.getD 8 0#8] =
      leBytes64 vecNoneNicheWord ++ a := by
  have hl1 : (Carbon.Pure.writeSlice out56 17 (leBytes128 (word128OfBytesLE a 9))).length = 56 := by
    rw [writeSlice_length _ _ _ (by simp [hout])]; exact hout
  have hl2 : (Carbon.Pure.writeSlice
      (Carbon.Pure.writeSlice out56 17 (leBytes128 (word128OfBytesLE a 9)))
      40 (leBytes128 (word128OfBytesLE a 32))).length = 56 := by
    rw [writeSlice_length _ _ _ (by simp [hl1])]; exact hl1
  have hl3 : (Carbon.Pure.writeSlice
      (Carbon.Pure.writeSlice
        (Carbon.Pure.writeSlice out56 17 (leBytes128 (word128OfBytesLE a 9)))
        40 (leBytes128 (word128OfBytesLE a 32)))
      0 (leBytes64 vecNoneNicheWord ++ leBytes64 (word64OfBytesLE a 0))).length = 56 := by
    rw [writeSlice_length _ _ _ (by simp [hl2])]; exact hl2
  have hl4 : (Carbon.Pure.writeSlice
      (Carbon.Pure.writeSlice
        (Carbon.Pure.writeSlice
          (Carbon.Pure.writeSlice out56 17 (leBytes128 (word128OfBytesLE a 9)))
          40 (leBytes128 (word128OfBytesLE a 32)))
        0 (leBytes64 vecNoneNicheWord ++ leBytes64 (word64OfBytesLE a 0)))
      32 (leBytes64 (word64OfBytesLE a 24))).length = 56 := by
    rw [writeSlice_length _ _ _ (by simp [hl3])]; exact hl3
  have hl5 : (Carbon.Pure.writeSlice
      (Carbon.Pure.writeSlice
        (Carbon.Pure.writeSlice
          (Carbon.Pure.writeSlice
            (Carbon.Pure.writeSlice out56 17 (leBytes128 (word128OfBytesLE a 9)))
            40 (leBytes128 (word128OfBytesLE a 32)))
          0 (leBytes64 vecNoneNicheWord ++ leBytes64 (word64OfBytesLE a 0)))
        32 (leBytes64 (word64OfBytesLE a 24)))
      16 [a.getD 8 0#8]).length = 56 := by
    rw [writeSlice_length _ _ _ (by simp [hl4])]; exact hl4
  refine List.ext_getElem (by rw [hl5]; simp [ha]) fun i hi1 hi2 => ?_
  have hi56 : i < 56 := by simp [ha] at hi2; omega
  rw [getElem_writeSlice _ 16 _ (by simp [hl4]) i hi1]
  by_cases h_eq16 : i = 16
  · subst h_eq16
    rw [List.getElem_append_right (by simp)]
    simp [List.getD_eq_getElem?_getD, show (8 : Nat) < a.length by omega]
  · by_cases h16_le : 16 ≤ i
    · have h17 : ¬ (i < 16 + [a.getD 8 0#8].length) := by simp; omega
      simp only [h16_le, h17, ↓reduceDIte]
      rw [getElem_writeSlice _ 32 _ (by simp [hl3]) i (by omega)]
      by_cases h32 : 32 ≤ i
      · simp only [h32, ↓reduceDIte]
        by_cases h40 : i < 32 + (leBytes64 (word64OfBytesLE a 24)).length
        · simp only [h40, ↓reduceDIte]
          rw [getElem_leBytes64_word64 a 24 (i - 32) (by omega),
              List.getElem_append_right (by simp; omega)]
          simp only [Carbon.Pure.leBytes64_length]
          congr 1; omega
        · simp only [h40, ↓reduceDIte]
          have hi40 : 40 ≤ i := by simp at h40; omega
          rw [getElem_writeSlice _ 0 _ (by simp [hl2]) i (by omega)]
          have hn16 : ¬ (i < 0 + (leBytes64 vecNoneNicheWord ++ leBytes64 (word64OfBytesLE a 0)).length) := by
            simp; omega
          simp only [Nat.zero_le, hn16, ↓reduceDIte]
          rw [getElem_writeSlice _ 40 _ (by simp [hl1]) i (by omega)]
          have hi56' : i < 40 + (leBytes128 (word128OfBytesLE a 32)).length := by simp; omega
          simp only [hi40, hi56', ↓reduceDIte]
          rw [getElem_leBytes128_word128 a 32 (i - 40) (by omega),
              List.getElem_append_right (by simp; omega)]
          simp only [Carbon.Pure.leBytes64_length]
          congr 1; omega
      · simp only [h32, ↓reduceDIte]
        rw [getElem_writeSlice _ 0 _ (by simp [hl2]) i (by omega)]
        have hn16 : ¬ (i < 0 + (leBytes64 vecNoneNicheWord ++ leBytes64 (word64OfBytesLE a 0)).length) := by
          simp; omega
        simp only [Nat.zero_le, hn16, ↓reduceDIte]
        rw [getElem_writeSlice _ 40 _ (by simp [hl1]) i (by omega)]
        have hn40 : ¬ (40 ≤ i) := by omega
        simp only [hn40, ↓reduceDIte]
        rw [getElem_writeSlice out56 17 _ (by simp [hout]) i (by omega)]
        have h17_le : 17 ≤ i := by omega
        have hi33 : i < 17 + (leBytes128 (word128OfBytesLE a 9)).length := by simp; omega
        simp only [h17_le, hi33, ↓reduceDIte]
        rw [getElem_leBytes128_word128 a 9 (i - 17) (by omega),
            List.getElem_append_right (by simp; omega)]
        simp only [Carbon.Pure.leBytes64_length]
        congr 1; omega
    · simp only [h16_le, ↓reduceDIte]
      rw [getElem_writeSlice _ 32 _ (by simp [hl3]) i (by omega)]
      have hn32 : ¬ (32 ≤ i) := by omega
      simp only [hn32, ↓reduceDIte]
      rw [getElem_writeSlice _ 0 _ (by simp [hl2]) i (by omega)]
      have hi16 : i < 0 + (leBytes64 vecNoneNicheWord ++ leBytes64 (word64OfBytesLE a 0)).length := by
        simp; omega
      simp only [Nat.zero_le, hi16, ↓reduceDIte, Nat.sub_zero]
      by_cases h8 : i < 8
      · rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega)]
      · rw [List.getElem_append_right (by simp; omega),
            List.getElem_append_right (by simp; omega)]
        simp only [Carbon.Pure.leBytes64_length]
        rw [getElem_leBytes64_word64 a 0 (i - 8) (by omega)]
        simp only [Nat.zero_add]

/-! ## 4. `PolyDecoder` (`ptsNeeded = 48`) Uninit Pre-Splits & Folding -/

/-- Pre-splits `ptsToUninit (outPtr + 0x48#64) 385` into the exact `29` store targets of
`0x738..0x80c` when initializing `nhr.receiving_hdr` (`ptsNeeded = 48`). -/
theorem ptsToUninit_385_slots (outPtr : BitVec 64) :
    ptsToUninit (outPtr + 0x48#64) 385 =
      (ptsToUninit (outPtr + 0x48#64) 8 ∗
       ptsToUninit (outPtr + 0x50#64) 16 ∗
       ptsToUninit (outPtr + 0x60#64) 8 ∗
       ptsToUninit (outPtr + 0x68#64) 16 ∗
       ptsToUninit (outPtr + 0x78#64) 8 ∗
       ptsToUninit (outPtr + 0x80#64) 16 ∗
       ptsToUninit (outPtr + 0x90#64) 8 ∗
       ptsToUninit (outPtr + 0x98#64) 16 ∗
       ptsToUninit (outPtr + 0xa8#64) 8 ∗
       ptsToUninit (outPtr + 0xb0#64) 16 ∗
       ptsToUninit (outPtr + 0xc0#64) 8 ∗
       ptsToUninit (outPtr + 0xc8#64) 16 ∗
       ptsToUninit (outPtr + 0xd8#64) 8 ∗
       ptsToUninit (outPtr + 0xe0#64) 16 ∗
       ptsToUninit (outPtr + 0xf0#64) 8 ∗
       ptsToUninit (outPtr + 0xf8#64) 16 ∗
       ptsToUninit (outPtr + 0x108#64) 16 ∗
       ptsToUninit (outPtr + 0x118#64) 16 ∗
       ptsToUninit (outPtr + 0x128#64) 16 ∗
       ptsToUninit (outPtr + 0x138#64) 16 ∗
       ptsToUninit (outPtr + 0x148#64) 16 ∗
       ptsToUninit (outPtr + 0x158#64) 16 ∗
       ptsToUninit (outPtr + 0x168#64) 16 ∗
       ptsToUninit (outPtr + 0x178#64) 16 ∗
       ptsToUninit (outPtr + 0x188#64) 16 ∗
       ptsToUninit (outPtr + 0x198#64) 16 ∗
       ptsToUninit (outPtr + 0x1a8#64) 16 ∗
       ptsToUninit (outPtr + 0x1b8#64) 16 ∗
       ptsToUninit (outPtr + 0x1c8#64) 1) := by
  have split_step : ∀ (p : BitVec 64) (a b : Nat) (p' : BitVec 64),
      a + b ≤ 2 ^ 64 → p + BitVec.ofNat 64 a = p' →
      ptsToUninit p (a + b) = (ptsToUninit p a ∗ ptsToUninit p' b) := by
    intro p a b p' hab hp'
    rw [ptsToUninit_add hab, hp']
  rw [split_step (outPtr + 0x48#64) 8 377 (outPtr + 0x50#64) (by decide) (by rw [BitVec.add_assoc]; rfl),
      split_step (outPtr + 0x50#64) 16 361 (outPtr + 0x60#64) (by decide) (by rw [BitVec.add_assoc]; rfl),
      split_step (outPtr + 0x60#64) 8 353 (outPtr + 0x68#64) (by decide) (by rw [BitVec.add_assoc]; rfl),
      split_step (outPtr + 0x68#64) 16 337 (outPtr + 0x78#64) (by decide) (by rw [BitVec.add_assoc]; rfl),
      split_step (outPtr + 0x78#64) 8 329 (outPtr + 0x80#64) (by decide) (by rw [BitVec.add_assoc]; rfl),
      split_step (outPtr + 0x80#64) 16 313 (outPtr + 0x90#64) (by decide) (by rw [BitVec.add_assoc]; rfl),
      split_step (outPtr + 0x90#64) 8 305 (outPtr + 0x98#64) (by decide) (by rw [BitVec.add_assoc]; rfl),
      split_step (outPtr + 0x98#64) 16 289 (outPtr + 0xa8#64) (by decide) (by rw [BitVec.add_assoc]; rfl),
      split_step (outPtr + 0xa8#64) 8 281 (outPtr + 0xb0#64) (by decide) (by rw [BitVec.add_assoc]; rfl),
      split_step (outPtr + 0xb0#64) 16 265 (outPtr + 0xc0#64) (by decide) (by rw [BitVec.add_assoc]; rfl),
      split_step (outPtr + 0xc0#64) 8 257 (outPtr + 0xc8#64) (by decide) (by rw [BitVec.add_assoc]; rfl),
      split_step (outPtr + 0xc8#64) 16 241 (outPtr + 0xd8#64) (by decide) (by rw [BitVec.add_assoc]; rfl),
      split_step (outPtr + 0xd8#64) 8 233 (outPtr + 0xe0#64) (by decide) (by rw [BitVec.add_assoc]; rfl),
      split_step (outPtr + 0xe0#64) 16 217 (outPtr + 0xf0#64) (by decide) (by rw [BitVec.add_assoc]; rfl),
      split_step (outPtr + 0xf0#64) 8 209 (outPtr + 0xf8#64) (by decide) (by rw [BitVec.add_assoc]; rfl),
      split_step (outPtr + 0xf8#64) 16 193 (outPtr + 0x108#64) (by decide) (by rw [BitVec.add_assoc]; rfl),
      split_step (outPtr + 0x108#64) 16 177 (outPtr + 0x118#64) (by decide) (by rw [BitVec.add_assoc]; rfl),
      split_step (outPtr + 0x118#64) 16 161 (outPtr + 0x128#64) (by decide) (by rw [BitVec.add_assoc]; rfl),
      split_step (outPtr + 0x128#64) 16 145 (outPtr + 0x138#64) (by decide) (by rw [BitVec.add_assoc]; rfl),
      split_step (outPtr + 0x138#64) 16 129 (outPtr + 0x148#64) (by decide) (by rw [BitVec.add_assoc]; rfl),
      split_step (outPtr + 0x148#64) 16 113 (outPtr + 0x158#64) (by decide) (by rw [BitVec.add_assoc]; rfl),
      split_step (outPtr + 0x158#64) 16 97 (outPtr + 0x168#64) (by decide) (by rw [BitVec.add_assoc]; rfl),
      split_step (outPtr + 0x168#64) 16 81 (outPtr + 0x178#64) (by decide) (by rw [BitVec.add_assoc]; rfl),
      split_step (outPtr + 0x178#64) 16 65 (outPtr + 0x188#64) (by decide) (by rw [BitVec.add_assoc]; rfl),
      split_step (outPtr + 0x188#64) 16 49 (outPtr + 0x198#64) (by decide) (by rw [BitVec.add_assoc]; rfl),
      split_step (outPtr + 0x198#64) 16 33 (outPtr + 0x1a8#64) (by decide) (by rw [BitVec.add_assoc]; rfl),
      split_step (outPtr + 0x1a8#64) 16 17 (outPtr + 0x1b8#64) (by decide) (by rw [BitVec.add_assoc]; rfl),
      split_step (outPtr + 0x1b8#64) 16 1 (outPtr + 0x1c8#64) (by decide) (by rw [BitVec.add_assoc]; rfl)]

/-- Folds the `30` initialized output slots at `outPtr + 0x40..+0x1d0` (written by `0x738..0x80c`)
into `PolyDecoderOwn block (outPtr + 0x40#64) .full (emptyPolyDecoder 48)`. -/
theorem ptsTo_doneEmptyDecoderOwn (block : BitVec 64 → Nat → SepProp) (outPtr : BitVec 64)
    (pad7 : List (BitVec 8))
    (hbnd : (outPtr + 0x40#64).toNat + 0x190 ≤ 2 ^ 64) (hpad : pad7.length = 7) :
    (ptsTo (outPtr + 0x40#64) .full (leBytes64 0#64) ∗
     ptsTo (outPtr + 0x48#64) .full (leBytes64 2#64) ∗
     ptsTo (outPtr + 0x50#64) .full (leBytes128 0#128) ∗
     ptsTo (outPtr + 0x60#64) .full (leBytes64 2#64) ∗
     ptsTo (outPtr + 0x68#64) .full (leBytes128 0#128) ∗
     ptsTo (outPtr + 0x78#64) .full (leBytes64 2#64) ∗
     ptsTo (outPtr + 0x80#64) .full (leBytes128 0#128) ∗
     ptsTo (outPtr + 0x90#64) .full (leBytes64 2#64) ∗
     ptsTo (outPtr + 0x98#64) .full (leBytes128 0#128) ∗
     ptsTo (outPtr + 0xa8#64) .full (leBytes64 2#64) ∗
     ptsTo (outPtr + 0xb0#64) .full (leBytes128 0#128) ∗
     ptsTo (outPtr + 0xc0#64) .full (leBytes64 2#64) ∗
     ptsTo (outPtr + 0xc8#64) .full (leBytes128 0#128) ∗
     ptsTo (outPtr + 0xd8#64) .full (leBytes64 2#64) ∗
     ptsTo (outPtr + 0xe0#64) .full (leBytes128 0#128) ∗
     ptsTo (outPtr + 0xf0#64) .full (leBytes64 2#64) ∗
     ptsTo (outPtr + 0xf8#64) .full (leBytes128 0#128) ∗
     ptsTo (outPtr + 0x108#64) .full (leBytes64 2#64 ++ leBytes64 0#64) ∗
     ptsTo (outPtr + 0x118#64) .full (leBytes64 0#64 ++ leBytes64 2#64) ∗
     ptsTo (outPtr + 0x128#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (outPtr + 0x138#64) .full (leBytes64 2#64 ++ leBytes64 0#64) ∗
     ptsTo (outPtr + 0x148#64) .full (leBytes64 0#64 ++ leBytes64 2#64) ∗
     ptsTo (outPtr + 0x158#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (outPtr + 0x168#64) .full (leBytes64 2#64 ++ leBytes64 0#64) ∗
     ptsTo (outPtr + 0x178#64) .full (leBytes64 0#64 ++ leBytes64 2#64) ∗
     ptsTo (outPtr + 0x188#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
     ptsTo (outPtr + 0x198#64) .full (leBytes64 2#64 ++ leBytes64 0#64) ∗
     ptsTo (outPtr + 0x1a8#64) .full (leBytes64 0#64 ++ leBytes64 2#64) ∗
     ptsTo (outPtr + 0x1b8#64) .full (leBytes64 0#64 ++ leBytes64 48#64) ∗
     ptsTo (outPtr + 0x1c8#64) .full [0#8] ∗
     ptsTo (outPtr + 0x1c9#64) .full pad7) ⊢
      PolyDecoderOwn block (outPtr + 0x40#64) .full (emptyPolyDecoder 48) := by
  have hz128 : leBytes128 0#128 = leBytes64 0#64 ++ leBytes64 0#64 := by decide
  have hmerge : ∀ (p : BitVec 64) (a b : BitVec 64) (p8 : BitVec 64),
      p + 8#64 = p8 →
      (ptsTo p .full (leBytes64 a) ∗ ptsTo p8 .full (leBytes64 b)) =
        ptsTo p .full (leBytes64 a ++ leBytes64 b) := by
    intro p a b p8 hp8
    have h8 : (leBytes64 a).length = 8 := by simp
    rw [← hp8, ptsTo_append (bs1 := leBytes64 a) (by simp), h8]
  have hsplit0 : ∀ (p : BitVec 64) (p8 : BitVec 64),
      p + 8#64 = p8 →
      ptsTo p .full (leBytes128 0#128) =
        (ptsTo p .full (leBytes64 0#64) ∗ ptsTo p8 .full (leBytes64 0#64)) := by
    intro p p8 hp8
    have h8 : (leBytes64 0#64).length = 8 := by simp
    rw [hz128, ptsTo_append (bs1 := leBytes64 0#64) (by simp), h8, hp8]
  have split16 : ∀ (p : BitVec 64) (a b : BitVec 64) (p8 : BitVec 64),
      p + 8#64 = p8 →
      ptsTo p .full (leBytes64 a ++ leBytes64 b) =
        (ptsTo p .full (leBytes64 a) ∗ ptsTo p8 .full (leBytes64 b)) :=
    fun p a b p8 hp8 => (hmerge p a b p8 hp8).symm
  have hmerge_rest : ∀ (p : BitVec 64) (a b : BitVec 64) (p8 : BitVec 64) (R : SepProp),
      p + 8#64 = p8 →
      (ptsTo p .full (leBytes64 a) ∗ (ptsTo p8 .full (leBytes64 b) ∗ R)) =
        (ptsTo p .full (leBytes64 a ++ leBytes64 b) ∗ R) := by
    intro p a b p8 R hp8
    rw [← sepConj_assoc, hmerge p a b p8 hp8]
  rw [hsplit0 (outPtr + 0x68#64) (outPtr + 0x70#64) (by rw [BitVec.add_assoc]; rfl),
      hsplit0 (outPtr + 0x98#64) (outPtr + 0xa0#64) (by rw [BitVec.add_assoc]; rfl),
      hsplit0 (outPtr + 0xc8#64) (outPtr + 0xd0#64) (by rw [BitVec.add_assoc]; rfl),
      hsplit0 (outPtr + 0xf8#64) (outPtr + 0x100#64) (by rw [BitVec.add_assoc]; rfl),
      hz128,
      split16 (outPtr + 0x108#64) 2#64 0#64 (outPtr + 0x110#64) (by rw [BitVec.add_assoc]; rfl),
      split16 (outPtr + 0x118#64) 0#64 2#64 (outPtr + 0x120#64) (by rw [BitVec.add_assoc]; rfl),
      split16 (outPtr + 0x128#64) 0#64 0#64 (outPtr + 0x130#64) (by rw [BitVec.add_assoc]; rfl),
      split16 (outPtr + 0x138#64) 2#64 0#64 (outPtr + 0x140#64) (by rw [BitVec.add_assoc]; rfl),
      split16 (outPtr + 0x148#64) 0#64 2#64 (outPtr + 0x150#64) (by rw [BitVec.add_assoc]; rfl),
      split16 (outPtr + 0x158#64) 0#64 0#64 (outPtr + 0x160#64) (by rw [BitVec.add_assoc]; rfl),
      split16 (outPtr + 0x168#64) 2#64 0#64 (outPtr + 0x170#64) (by rw [BitVec.add_assoc]; rfl),
      split16 (outPtr + 0x178#64) 0#64 2#64 (outPtr + 0x180#64) (by rw [BitVec.add_assoc]; rfl),
      split16 (outPtr + 0x188#64) 0#64 0#64 (outPtr + 0x190#64) (by rw [BitVec.add_assoc]; rfl),
      split16 (outPtr + 0x198#64) 2#64 0#64 (outPtr + 0x1a0#64) (by rw [BitVec.add_assoc]; rfl),
      split16 (outPtr + 0x1a8#64) 0#64 2#64 (outPtr + 0x1b0#64) (by rw [BitVec.add_assoc]; rfl),
      split16 (outPtr + 0x1b8#64) 0#64 48#64 (outPtr + 0x1c0#64) (by rw [BitVec.add_assoc]; rfl)]
  simp only [sepConj_assoc]
  rw [hmerge_rest (outPtr + 0x40#64) 0#64 2#64 (outPtr + 0x48#64) _ (by rw [BitVec.add_assoc]; rfl),
      hmerge_rest (outPtr + 0x60#64) 2#64 0#64 (outPtr + 0x68#64) _ (by rw [BitVec.add_assoc]; rfl),
      hmerge_rest (outPtr + 0x70#64) 0#64 2#64 (outPtr + 0x78#64) _ (by rw [BitVec.add_assoc]; rfl),
      hmerge_rest (outPtr + 0x90#64) 2#64 0#64 (outPtr + 0x98#64) _ (by rw [BitVec.add_assoc]; rfl),
      hmerge_rest (outPtr + 0xa0#64) 0#64 2#64 (outPtr + 0xa8#64) _ (by rw [BitVec.add_assoc]; rfl),
      hmerge_rest (outPtr + 0xc0#64) 2#64 0#64 (outPtr + 0xc8#64) _ (by rw [BitVec.add_assoc]; rfl),
      hmerge_rest (outPtr + 0xd0#64) 0#64 2#64 (outPtr + 0xd8#64) _ (by rw [BitVec.add_assoc]; rfl),
      hmerge_rest (outPtr + 0xf0#64) 2#64 0#64 (outPtr + 0xf8#64) _ (by rw [BitVec.add_assoc]; rfl),
      hmerge_rest (outPtr + 0x100#64) 0#64 2#64 (outPtr + 0x108#64) _ (by rw [BitVec.add_assoc]; rfl),
      hmerge_rest (outPtr + 0x110#64) 0#64 0#64 (outPtr + 0x118#64) _ (by rw [BitVec.add_assoc]; rfl),
      hmerge_rest (outPtr + 0x120#64) 2#64 0#64 (outPtr + 0x128#64) _ (by rw [BitVec.add_assoc]; rfl),
      hmerge_rest (outPtr + 0x130#64) 0#64 2#64 (outPtr + 0x138#64) _ (by rw [BitVec.add_assoc]; rfl),
      hmerge_rest (outPtr + 0x140#64) 0#64 0#64 (outPtr + 0x148#64) _ (by rw [BitVec.add_assoc]; rfl),
      hmerge_rest (outPtr + 0x150#64) 2#64 0#64 (outPtr + 0x158#64) _ (by rw [BitVec.add_assoc]; rfl),
      hmerge_rest (outPtr + 0x160#64) 0#64 2#64 (outPtr + 0x168#64) _ (by rw [BitVec.add_assoc]; rfl),
      hmerge_rest (outPtr + 0x170#64) 0#64 0#64 (outPtr + 0x178#64) _ (by rw [BitVec.add_assoc]; rfl),
      hmerge_rest (outPtr + 0x180#64) 2#64 0#64 (outPtr + 0x188#64) _ (by rw [BitVec.add_assoc]; rfl),
      hmerge_rest (outPtr + 0x190#64) 0#64 2#64 (outPtr + 0x198#64) _ (by rw [BitVec.add_assoc]; rfl),
      hmerge_rest (outPtr + 0x1a0#64) 0#64 0#64 (outPtr + 0x1a8#64) _ (by rw [BitVec.add_assoc]; rfl),
      hmerge_rest (outPtr + 0x1b0#64) 2#64 0#64 (outPtr + 0x1b8#64) _ (by rw [BitVec.add_assoc]; rfl)]
  have hemp := ptsTo_emptyPolyDecoderOwn block (outPtr + 0x40#64) 48 pad7 hbnd (by decide) hpad
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hemp
  exact Entails.trans (by sep_cancel) hemp

end LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Stack
