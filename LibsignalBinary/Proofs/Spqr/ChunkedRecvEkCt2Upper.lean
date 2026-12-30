/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `EkSentCt1Received::recv_ct2_chunk` Shared Quad-SIMD & ByteVec Helpers (`ChunkedRecvEkCt2Upper`)

Retains the shared `word128_readSlice32_{0,16}`, `sp_frame_sub`, `u64_triple_uninit`,
`spqrByteVecOwn_eq`, and `ptsTo_128_{split,quad_eq}` helpers imported by
`LinkSpqrPanicsEkCt2` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Upper

open Arm64
open AtomSep (
  SepProp Dfrac Entails emp ptsTo ptsToU64 ptsToUninit
  bupd_intro ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn)

private theorem getD_readSlice32 (bs : List (BitVec 8)) (off k : Nat) (hk : k < 32) :
    (AtomSep.Pure.readSlice bs off 32).getD k 0#8 = bs.getD (off + k) 0#8 := by
  simp [AtomSep.Pure.readSlice, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk]

theorem word128_readSlice32_0 (bs : List (BitVec 8)) (off : Nat) :
    word128OfBytesLE (AtomSep.Pure.readSlice bs off 32) 0 = word128OfBytesLE bs off := by
  unfold word128OfBytesLE word64OfBytesLE word32OfBytesLE; simp only [Nat.zero_add]
  repeat rw [getD_readSlice32 bs off _ (by decide)]
  simp only [Nat.add_zero, Nat.add_assoc, Nat.reduceAdd]

theorem word128_readSlice32_16 (bs : List (BitVec 8)) :
    word128OfBytesLE (AtomSep.Pure.readSlice bs 0 32) 16 = word128OfBytesLE bs 16 := by
  unfold word128OfBytesLE word64OfBytesLE word32OfBytesLE
  repeat rw [getD_readSlice32 bs 0 _ (by decide)]

theorem sp_frame_sub (sp a b : BitVec 64) :
    sp + a - b = sp + (a - b) := by
  simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem u64_triple_uninit (p : BitVec 64) (v0 v1 v2 : BitVec 64) :
    (ptsToU64 p .full v0 ∗ ptsToU64 (p + 8#64) .full v1 ∗ ptsToU64 (p + 16#64) .full v2) ⊢
      |==> ptsToUninit p 24 := by
  have h0 := ptsTo_uninit_of_full p (leBytes64 v0)
  have h1 := ptsTo_uninit_of_full (p + 8#64) (leBytes64 v1)
  have h2 := ptsTo_uninit_of_full (p + 16#64) (leBytes64 v2)
  simp only [AtomSep.Pure.leBytes64_length] at h0 h1 h2
  change (ptsTo p .full _ ∗ ptsTo (p + 8#64) .full _ ∗ ptsTo (p + 16#64) .full _) ⊢ _
  sep_rw [h0, h1, h2]
  have hm1 := (ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 8) (by decide)).symm
  have hm2 := (ptsToUninit_add (addr := p) (m := 8) (n := 16) (by decide)).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm1 hm2
  sep_rw [Entails.of_eq hm1, Entails.of_eq hm2]; exact bupd_intro _

theorem spqrByteVecOwn_eq (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    SpqrByteVecOwn block hdrPtr dq bs =
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧
          bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗
        ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗
        ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
        (if cap = 0 then emp
         else ptsTo bufPtr dq bs ∗
           (if dq = .full then
              ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
              block bufPtr cap
            else emp)) := rfl

theorem ptsTo_128_split (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 128) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 32) ∗
       ptsTo (p + 32#64) .full ((bs.drop 32).take 32) ∗
       ptsTo (p + 64#64) .full ((bs.drop 64).take 32) ∗
       ptsTo (p + 96#64) .full (bs.drop 96)) := by
  have h1 : bs = bs.take 32 ++ bs.drop 32 := (List.take_append_drop 32 bs).symm
  have h2 : bs.drop 32 = (bs.drop 32).take 32 ++ bs.drop 64 := by
    simpa [List.drop_drop] using (List.take_append_drop 32 (bs.drop 32)).symm
  have h3 : bs.drop 64 = (bs.drop 64).take 32 ++ bs.drop 96 := by
    simpa [List.drop_drop] using (List.take_append_drop 32 (bs.drop 64)).symm
  conv_lhs => rw [h1, h2, h3]
  rw [ptsTo_append (addr := p) (bs1 := bs.take 32) (by simp [h]),
      show (bs.take 32).length = 32 by simp [h],
      ptsTo_append (addr := p + 32#64) (bs1 := (bs.drop 32).take 32) (by simp [h]),
      show ((bs.drop 32).take 32).length = 32 by simp [h],
      ptsTo_append (addr := (p + 32#64) + 32#64) (bs1 := (bs.drop 64).take 32) (by simp [h]),
      show ((bs.drop 64).take 32).length = 32 by simp [h]]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem ptsTo_128_quad_eq (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 128) :
    (ptsTo p .full (leBytes128 (word128OfBytesLE (bs.take 32) 0) ++
       leBytes128 (word128OfBytesLE (bs.take 32) 16)) ∗
     ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 32).take 32) 0) ++
       leBytes128 (word128OfBytesLE ((bs.drop 32).take 32) 16)) ∗
     ptsTo (p + 64#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 64).take 32) 0) ++
       leBytes128 (word128OfBytesLE ((bs.drop 64).take 32) 16)) ∗
     ptsTo (p + 96#64) .full (leBytes128 (word128OfBytesLE (bs.drop 96) 0) ++
       leBytes128 (word128OfBytesLE (bs.drop 96) 16))) =
      ptsTo p .full bs := by
  have h32 : ∀ s : List (BitVec 8), s.length = 32 →
      leBytes128 (word128OfBytesLE s 0) ++ leBytes128 (word128OfBytesLE s 16) = s := by
    intro s hs
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
        AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]
    simp only [List.drop_zero,
      show (s.drop 16).take 16 = s.drop 16 from List.take_of_length_le (by simp [hs])]
    exact List.take_append_drop 16 s
  rw [h32 (bs.take 32) (by simp [h]),
      h32 ((bs.drop 32).take 32) (by simp [h]),
      h32 ((bs.drop 64).take 32) (by simp [h]),
      h32 (bs.drop 96) (by simp [h])]
  exact (ptsTo_128_split p h).symm

end LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Upper
