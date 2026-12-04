/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RelocOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraidAck -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.RawVecBase
import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement

/-!
# SPQR v1.6.0 Pure & Byte-Slicing Helpers for `Ct1Acknowledged::recv_ek_chunk`

Provides byte-splitting, `UnchunkedCt1SentEkReceivedOwn` non-niche relocation, `PolyDecoderOwn`
drop unpacking, and pure spec unfolding helpers for `ChunkedRecvCtBraid` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraidPure

open Arm64
open Carbon (
  SepProp Entails emp ptsTo ptsToU64 ptsToUninit
  sepConj_assoc sepConj_mono ptsTo_append
  sepExists_intro sepExists_elim pure_sepConj_elim_left
)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch Chunk PolyDecoder MlKem spqrPolyApi spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (
  Ct1Sent Ct1SentEkReceived
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn AuthenticatorOwn
  SortedSetSliceOwn PolyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  Relocatable add_ofNat_bound relocatable_ptsToU64 relocatable_spqrByteVecOwn ptsToUninit_split2
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  UnchunkedCt1SentEkReceivedOwn
)
open LibsignalBinary.Proofs.Spqr.RawVecBase (
  ptsToU64_pair_eq
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  cap_ne_niche_words
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraidAck (
  pull_front pure_intro_left
)

theorem take_drop_step (bs : List (BitVec 8)) (off a b : Nat) :
    (bs.drop off).take (a + b) = (bs.drop off).take a ++ (bs.drop (off + a)).take b := by
  rw [List.take_add, List.drop_drop]

theorem ptsTo_pair16 (p : BitVec 64) {bs : List (BitVec 8)} (off : Nat)
    (hlen : off + 32 ≤ bs.length) :
    ptsTo p .full ((bs.drop off).take 32) =
      ptsTo p .full
        (leBytes128 (word128OfBytesLE bs off) ++ leBytes128 (word128OfBytesLE bs (off + 16))) := by
  rw [show (32 : Nat) = 16 + 16 from rfl, take_drop_step bs off 16 16,
      ← Carbon.Pure.leBytes128_word128OfBytesLE (by omega),
      ← Carbon.Pure.leBytes128_word128OfBytesLE (by omega)]

theorem ptsTo_128_split4 (p : BitVec 64) {bs : List (BitVec 8)}
    (_hbnd : p.toNat + 128 ≤ 2 ^ 64) (hlen : bs.length = 128) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (p + 0x20#64) .full
         (leBytes128 (word128OfBytesLE bs 32) ++ leBytes128 (word128OfBytesLE bs 48)) ∗
       ptsTo (p + 0x40#64) .full
         (leBytes128 (word128OfBytesLE bs 64) ++ leBytes128 (word128OfBytesLE bs 80)) ∗
       ptsTo (p + 0x60#64) .full
         (leBytes128 (word128OfBytesLE bs 96) ++ leBytes128 (word128OfBytesLE bs 112))) := by
  have hbs : bs = (bs.drop 0).take 32 ++ ((bs.drop 32).take 32 ++
      ((bs.drop 64).take 32 ++ (bs.drop 96).take 32)) := by
    have h128 : bs = (bs.drop 0).take 128 := by
      rw [List.drop_zero, List.take_of_length_le (by omega)]
    conv_lhs => rw [h128]
    rw [show (128 : Nat) = 32 + 96 from rfl, take_drop_step bs 0 32 96,
        show (96 : Nat) = 32 + 64 from rfl, take_drop_step bs 32 32 64,
        show (64 : Nat) = 32 + 32 from rfl, take_drop_step bs 64 32 32]
  conv_lhs => rw [hbs]
  have h1 := ptsTo_append (addr := p) (dq := .full)
    (bs1 := (bs.drop 0).take 32)
    (bs2 := (bs.drop 32).take 32 ++ ((bs.drop 64).take 32 ++ (bs.drop 96).take 32))
    (by simp [hlen])
  have h2 := ptsTo_append (addr := p + 32#64) (dq := .full)
    (bs1 := (bs.drop 32).take 32) (bs2 := (bs.drop 64).take 32 ++ (bs.drop 96).take 32)
    (by simp [hlen])
  have h3 := ptsTo_append (addr := p + 64#64) (dq := .full)
    (bs1 := (bs.drop 64).take 32) (bs2 := (bs.drop 96).take 32)
    (by simp [hlen])
  have hl0 : ((bs.drop 0).take 32).length = 32 := by simp [hlen]
  have hl32 : ((bs.drop 32).take 32).length = 32 := by simp [hlen]
  have hl64 : ((bs.drop 64).take 32).length = 32 := by simp [hlen]
  rw [h1, hl0, h2, hl32]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [h3, hl64]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ptsTo_pair16 p 0 (by omega), ptsTo_pair16 (p + 32#64) 32 (by omega),
      ptsTo_pair16 (p + 64#64) 64 (by omega), ptsTo_pair16 (p + 96#64) 96 (by omega)]
  try simp only [Nat.zero_add, sepConj_assoc]

theorem ptsTo_64_split2 (p : BitVec 64) {bs : List (BitVec 8)}
    (_hbnd : p.toNat + 64 ≤ 2 ^ 64) (hlen : bs.length = 64) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (p + 0x20#64) .full
         (leBytes128 (word128OfBytesLE bs 32) ++ leBytes128 (word128OfBytesLE bs 48))) := by
  have hbs : bs = (bs.drop 0).take 32 ++ (bs.drop 32).take 32 := by
    have h64 : bs = (bs.drop 0).take 64 := by
      rw [List.drop_zero, List.take_of_length_le (by omega)]
    conv_lhs => rw [h64]
    rw [show (64 : Nat) = 32 + 32 from rfl, take_drop_step bs 0 32 32]
  conv_lhs => rw [hbs]
  rw [ptsTo_append (by simp [hlen])]
  have hl0 : ((bs.drop 0).take 32).length = 32 := by simp [hlen]
  rw [hl0, ptsTo_pair16 p 0 (by omega), ptsTo_pair16 (p + 32#64) 32 (by omega)]
  try simp only [Nat.zero_add]

theorem ptsTo_24_split (p : BitVec 64) {bs : List (BitVec 8)}
    (_hbnd : p.toNat + 24 ≤ 2 ^ 64) (hlen : bs.length = 24) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (p + 16#64) .full (leBytes64 (word64OfBytesLE bs 16))) := by
  have hbs : bs = leBytes128 (word128OfBytesLE bs 0) ++ leBytes64 (word64OfBytesLE bs 16) := by
    rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega),
        Carbon.Pure.leBytes64_word64OfBytesLE (by omega)]
    have hdrop : bs.drop 16 = (bs.drop 16).take 8 := by
      rw [List.take_of_length_le (by simp [hlen])]
    rw [← hdrop]
    exact (List.take_append_drop 16 bs).symm
  conv_lhs => rw [hbs]
  rw [ptsTo_append (by simp only [Carbon.length_leBytes128, Carbon.length_leBytes64]; omega)]
  simp only [Carbon.length_leBytes128]

theorem ptsTo_120_split_uc (p : BitVec 64) {t : List (BitVec 8)}
    (_hbnd : p.toNat + 120 ≤ 2 ^ 64) (hlen : t.length = 120) :
    ptsTo p .full t =
      (ptsTo p .full (leBytes128 (word128OfBytesLE t 0)) ∗
       ptsTo (p + 16#64) .full (leBytes64 (word64OfBytesLE t 16)) ∗
       ptsTo (p + 24#64) .full
         (leBytes128 (word128OfBytesLE t 24) ++ leBytes128 (word128OfBytesLE t 40)) ∗
       ptsTo (p + 56#64) .full
         (leBytes128 (word128OfBytesLE t 56) ++ leBytes128 (word128OfBytesLE t 72)) ∗
       ptsTo (p + 88#64) .full
         (leBytes128 (word128OfBytesLE t 88) ++ leBytes128 (word128OfBytesLE t 104))) := by
  have ht : t = t.take 24 ++ ((t.drop 24).take 32 ++ ((t.drop 56).take 32 ++ (t.drop 88).take 32)) := by
    have h120 : t = (t.drop 0).take 120 := by
      rw [List.drop_zero, List.take_of_length_le (by omega)]
    conv_lhs => rw [h120]
    rw [show (120 : Nat) = 24 + 96 from rfl, take_drop_step t 0 24 96,
        show (96 : Nat) = 32 + 64 from rfl, take_drop_step t 24 32 64,
        show (64 : Nat) = 32 + 32 from rfl, take_drop_step t 56 32 32]
    simp only [List.drop_zero]
  conv_lhs => rw [ht]
  have ha1 := ptsTo_append (addr := p) (dq := .full) (bs1 := t.take 24)
    (bs2 := (t.drop 24).take 32 ++ ((t.drop 56).take 32 ++ (t.drop 88).take 32))
    (by simp [hlen])
  have ha2 := ptsTo_append (addr := p + 24#64) (dq := .full) (bs1 := (t.drop 24).take 32)
    (bs2 := (t.drop 56).take 32 ++ (t.drop 88).take 32)
    (by simp [hlen])
  have ha3 := ptsTo_append (addr := p + 56#64) (dq := .full) (bs1 := (t.drop 56).take 32)
    (bs2 := (t.drop 88).take 32)
    (by simp [hlen])
  have hl1 : (t.take 24).length = 24 := by simp [hlen]
  have hl2 : ((t.drop 24).take 32).length = 32 := by simp [hlen]
  have hl3 : ((t.drop 56).take 32).length = 32 := by simp [hlen]
  rw [ha1, hl1, ha2, hl2]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ha3, hl3]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have ht24 : ptsTo p .full (t.take 24) =
      (ptsTo p .full (leBytes128 (word128OfBytesLE t 0)) ∗
       ptsTo (p + 16#64) .full (leBytes64 (word64OfBytesLE t 16))) := by
    rw [ptsTo_24_split p (by omega) hl1,
        Carbon.Pure.leBytes128_word128OfBytesLE (by omega),
        Carbon.Pure.leBytes64_word64OfBytesLE (by omega),
        Carbon.Pure.leBytes128_word128OfBytesLE (by omega),
        Carbon.Pure.leBytes64_word64OfBytesLE (by omega)]
    simp [List.take_take, List.drop_take]
  rw [ht24, ptsTo_pair16 (p + 24#64) 24 (by omega), ptsTo_pair16 (p + 56#64) 56 (by omega),
      ptsTo_pair16 (p + 88#64) 88 (by omega)]
  try simp only [sepConj_assoc]

theorem ptsTo_16_pair_split (p : BitVec 64) {bs : List (BitVec 8)} (off : Nat)
    (_hbnd : p.toNat + 32 ≤ 2 ^ 64) (hlen : off + 32 ≤ bs.length) :
    ptsTo p .full ((bs.drop off).take 32) =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs off)) ∗
       ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs (off + 16)))) := by
  rw [ptsTo_pair16 p off hlen,
      ptsTo_append (by simp only [Carbon.length_leBytes128]; omega)]
  simp only [Carbon.length_leBytes128]

theorem ptsTo_120_split_self (p : BitVec 64) {t : List (BitVec 8)}
    (_hbnd : p.toNat + 120 ≤ 2 ^ 64) (hlen : t.length = 120) :
    ptsTo p .full t =
      (ptsTo p .full (leBytes128 (word128OfBytesLE t 0)) ∗
       ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE t 16)) ∗
       ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE t 32)) ∗
       ptsTo (p + 48#64) .full (leBytes128 (word128OfBytesLE t 48)) ∗
       ptsTo (p + 64#64) .full (leBytes128 (word128OfBytesLE t 64)) ∗
       ptsTo (p + 80#64) .full (leBytes128 (word128OfBytesLE t 80)) ∗
       ptsTo (p + 96#64) .full (leBytes128 (word128OfBytesLE t 96)) ∗
       ptsTo (p + 112#64) .full (leBytes64 (word64OfBytesLE t 112))) := by
  have ht : t = (t.drop 0).take 32 ++ ((t.drop 32).take 32 ++
      ((t.drop 64).take 32 ++ t.drop 96)) := by
    have h120 : t = (t.drop 0).take 120 := by
      rw [List.drop_zero, List.take_of_length_le (by omega)]
    conv_lhs => rw [h120]
    rw [show (120 : Nat) = 32 + 88 from rfl, take_drop_step t 0 32 88,
        show (88 : Nat) = 32 + 56 from rfl, take_drop_step t 32 32 56,
        show (56 : Nat) = 32 + 24 from rfl, take_drop_step t 64 32 24]
    simp only [Nat.reduceAdd]
    rw [List.take_of_length_le (l := t.drop 96) (by simp [hlen])]
  conv_lhs => rw [ht]
  have ha1 := ptsTo_append (addr := p) (dq := .full) (bs1 := (t.drop 0).take 32)
    (bs2 := (t.drop 32).take 32 ++ ((t.drop 64).take 32 ++ t.drop 96)) (by simp [hlen])
  have ha2 := ptsTo_append (addr := p + 32#64) (dq := .full) (bs1 := (t.drop 32).take 32)
    (bs2 := (t.drop 64).take 32 ++ t.drop 96) (by simp [hlen])
  have ha3 := ptsTo_append (addr := p + 64#64) (dq := .full) (bs1 := (t.drop 64).take 32)
    (bs2 := t.drop 96) (by simp [hlen])
  have hl1 : ((t.drop 0).take 32).length = 32 := by simp [hlen]
  have hl2 : ((t.drop 32).take 32).length = 32 := by simp [hlen]
  have hl3 : ((t.drop 64).take 32).length = 32 := by simp [hlen]
  rw [ha1, hl1, ha2, hl2]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ha3, hl3]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hd24 : ptsTo (p + 96#64) .full (t.drop 96) =
      (ptsTo (p + 96#64) .full (leBytes128 (word128OfBytesLE t 96)) ∗
       ptsTo ((p + 96#64) + 16#64) .full (leBytes64 (word64OfBytesLE t 112))) := by
    rw [ptsTo_24_split (p + 96#64) (add_ofNat_bound (n1 := 96) (n2 := 24) (by omega)) (by simp [hlen]),
        Carbon.Pure.leBytes128_word128OfBytesLE (by simp [hlen]),
        Carbon.Pure.leBytes64_word64OfBytesLE (by simp [hlen]),
        Carbon.Pure.leBytes128_word128OfBytesLE (by omega),
        Carbon.Pure.leBytes64_word64OfBytesLE (by omega)]
    simp [List.drop_drop]
  rw [ptsTo_16_pair_split p 0 (by omega) (by omega),
      ptsTo_16_pair_split (p + 32#64) 32 (add_ofNat_bound (n1 := 32) (n2 := 32) (by omega)) (by omega),
      ptsTo_16_pair_split (p + 64#64) 64 (add_ofNat_bound (n1 := 64) (n2 := 32) (by omega)) (by omega),
      hd24]
  simp only [Nat.zero_add, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, sepConj_assoc]

private theorem relocatable_ct1SentEkRecvTail104 {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (u : Ct1SentEkReceived (spqrAuthApi F)) :
    Relocatable 104 (fun q =>
      SpqrByteVecOwn block q .full u.auth.macKey ∗
      SpqrByteVecOwn block (q + 24#64) .full u.es ∗
      SpqrByteVecOwn block (q + 48#64) .full u.ek ∗
      SpqrByteVecOwn block (q + 72#64) .full u.ct1 ∗
      ptsToU64 (q + 96#64) .full u.epoch) := by
  have h1 := Relocatable.seq (relocatable_spqrByteVecOwn block u.auth.macKey)
    (relocatable_spqrByteVecOwn block u.es)
  have h2 := Relocatable.seq h1 (relocatable_spqrByteVecOwn block u.ek)
  have h3 := Relocatable.seq h2 (relocatable_spqrByteVecOwn block u.ct1)
  have h4 := Relocatable.seq h3 (relocatable_ptsToU64 u.epoch)
  refine Relocatable.congr (fun q _ => ⟨?_, ?_⟩) h4
  · change ((((SpqrByteVecOwn block q .full u.auth.macKey ∗
      SpqrByteVecOwn block (q + 24#64) .full u.es) ∗
      SpqrByteVecOwn block (q + 48#64) .full u.ek) ∗
      SpqrByteVecOwn block (q + 72#64) .full u.ct1) ∗
      ptsToU64 (q + 96#64) .full u.epoch) ⊢ _
    sep_perm
  · change _ ⊢ ((((SpqrByteVecOwn block q .full u.auth.macKey ∗
      SpqrByteVecOwn block (q + 24#64) .full u.es) ∗
      SpqrByteVecOwn block (q + 48#64) .full u.ek) ∗
      SpqrByteVecOwn block (q + 72#64) .full u.ct1) ∗
      ptsToU64 (q + 96#64) .full u.epoch)
    sep_perm

theorem unchunkedCt1SentEkRecv_reloc_nonneg {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (src : BitVec 64)
    (u : Ct1SentEkReceived (spqrAuthApi F)) (_hsrc : src.toNat + 0x80 ≤ 2 ^ 64) :
    UnchunkedCt1SentEkReceivedOwn block src .full u ⊢
      ∃ₛ w0 : BitVec 64, ∃ₛ tail120 : List (BitVec 8), ∃ₛ H : SepProp,
        ⌜w0 ≠ vecNoneNicheWord ∧ tail120.length = 120 ∧
          (∀ dst, dst.toNat + 0x80 ≤ 2 ^ 64 →
            (ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full tail120 ∗ H) ⊢
              UnchunkedCt1SentEkReceivedOwn block dst .full u)⌝ ∗
        ptsToU64 src .full w0 ∗ ptsTo (src + 8#64) .full tail120 ∗ H := by
  have hrel_tail := relocatable_ct1SentEkRecvTail104 block u (src + 24#64)
    (add_ofNat_bound (ptr := src) (n1 := 24) (n2 := 104) (by omega))
  dsimp only at hrel_tail
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hrel_tail
  conv_lhs => unfold UnchunkedCt1SentEkReceivedOwn AuthenticatorOwn
  apply pure_sepConj_elim_left; intro _
  sep_rw [pull_front (⌜src.toNat + 48 ≤ 2 ^ 64⌝)]
  apply pure_sepConj_elim_left; intro _
  sep_rw [hrel_tail]
  rw [Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro restBs
  rw [Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro Hrest
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨hrest_len, hrest_rec⟩
  sep_rw [pull_front (SpqrByteVecOwn block src .full u.auth.rootKey)]
  conv_lhs => arg 1; unfold SpqrByteVecOwn
  rw [Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro rkCap
  rw [Carbon.sepExists_sepConj_left]; apply sepExists_elim; intro rkBuf
  sep_rw [pull_front (⌜src.toNat + 24 ≤ 2 ^ 64 ∧ u.auth.rootKey.length ≤ rkCap ∧
    rkCap < 2 ^ 63 ∧ rkBuf ≠ 0#64 ∧ rkBuf.toNat + rkCap ≤ 2 ^ 64⌝)]
  apply pure_sepConj_elim_left; rintro ⟨_, hrk_le, hrk_cap, hrk_ne, hrk_buf⟩
  let rkHeap : SepProp :=
    if rkCap = 0 then emp
    else ptsTo rkBuf .full u.auth.rootKey ∗
      (if (Carbon.Dfrac.full : Carbon.Dfrac) = .full then
        ptsToUninit (rkBuf + BitVec.ofNat 64 u.auth.rootKey.length)
          (rkCap - u.auth.rootKey.length) ∗ block rkBuf rkCap
       else emp)
  let rk16 := leBytes64 rkBuf ++ leBytes64 (BitVec.ofNat 64 u.auth.rootKey.length)
  let tail120 := rk16 ++ restBs
  let H := rkHeap ∗ Hrest
  have hne : BitVec.ofNat 64 rkCap ≠ vecNoneNicheWord := (cap_ne_niche_words hrk_cap).1
  have htlen : tail120.length = 120 := by
    simp [tail120, rk16, hrest_len]
  have hsrc16 : (ptsToU64 (src + 8#64) .full rkBuf ∗
      ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 u.auth.rootKey.length) ∗
      ptsTo (src + 24#64) .full restBs) = ptsTo (src + 8#64) .full tail120 := by
    have hp := ptsToU64_pair_eq (src + 8#64) rkBuf (BitVec.ofNat 64 u.auth.rootKey.length)
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hp
    rw [← sepConj_assoc, hp]
    simpa only [tail120, rk16, List.length_append, Carbon.length_leBytes64,
      BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] using
      (ptsTo_append (addr := src + 8#64) (dq := .full) (bs1 := rk16) (bs2 := restBs)
        (by simp [rk16, hrest_len])).symm
  have hrec_dst : ∀ dst : BitVec 64, dst.toNat + 0x80 ≤ 2 ^ 64 →
      (ptsToU64 dst .full (BitVec.ofNat 64 rkCap) ∗
        ptsTo (dst + 8#64) .full tail120 ∗ H) ⊢
        UnchunkedCt1SentEkReceivedOwn block dst .full u := by
    intro dst hdst
    have hdst_sp : ptsTo (dst + 8#64) .full tail120 =
        (ptsToU64 (dst + 8#64) .full rkBuf ∗
          ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 u.auth.rootKey.length) ∗
          ptsTo (dst + 24#64) .full restBs) := by
      have hp := ptsToU64_pair_eq (dst + 8#64) rkBuf (BitVec.ofNat 64 u.auth.rootKey.length)
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hp
      dsimp only [tail120]
      rw [ptsTo_append (by simp [rk16, hrest_len])]
      have hl16 : rk16.length = 16 := by simp [rk16]
      rw [hl16, ← hp]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, sepConj_assoc]
    rw [hdst_sp]; dsimp only [H]
    have hrest_d := hrest_rec (dst + 24#64)
      (add_ofNat_bound (ptr := dst) (n1 := 24) (n2 := 104) (by omega))
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hrest_d
    sep_rw [hrest_d]
    have hrk_pack :
        (ptsToU64 dst .full (BitVec.ofNat 64 rkCap) ∗
          ptsToU64 (dst + 8#64) .full rkBuf ∗
          ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 u.auth.rootKey.length) ∗
          rkHeap) ⊢
          SpqrByteVecOwn block dst .full u.auth.rootKey := by
      unfold SpqrByteVecOwn; dsimp only [rkHeap]
      apply Entails.trans _ (sepExists_intro _ rkCap)
      apply Entails.trans _ (sepExists_intro _ rkBuf)
      refine Entails.trans ?_ (pure_intro_left ⟨by omega, hrk_le, hrk_cap, hrk_ne, hrk_buf⟩)
      sep_perm
    sep_rw [hrk_pack]
    unfold UnchunkedCt1SentEkReceivedOwn AuthenticatorOwn
    refine Entails.trans ?_ (pure_intro_left hdst)
    refine Entails.trans ?_ (sepConj_mono (pure_intro_left (by omega)) Entails.rfl)
    sep_perm
  change (ptsToU64 src .full (BitVec.ofNat 64 rkCap) ∗
    ptsToU64 (src + 8#64) .full rkBuf ∗
    ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 u.auth.rootKey.length) ∗
    rkHeap ∗ ptsTo (src + 24#64) .full restBs ∗ Hrest) ⊢ _
  have hperm_src :
      (ptsToU64 src .full (BitVec.ofNat 64 rkCap) ∗
        ptsToU64 (src + 8#64) .full rkBuf ∗
        ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 u.auth.rootKey.length) ∗
        rkHeap ∗ ptsTo (src + 24#64) .full restBs ∗ Hrest) ⊢
      (ptsToU64 src .full (BitVec.ofNat 64 rkCap) ∗
        (ptsToU64 (src + 8#64) .full rkBuf ∗
          ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 u.auth.rootKey.length) ∗
          ptsTo (src + 24#64) .full restBs) ∗ H) := by
    dsimp only [H]; sep_perm
  refine Entails.trans hperm_src ?_
  rw [hsrc16]
  apply Entails.trans _ (sepExists_intro _ (BitVec.ofNat 64 rkCap))
  apply Entails.trans _ (sepExists_intro _ tail120)
  apply Entails.trans _ (sepExists_intro _ H)
  exact pure_intro_left ⟨hne, htlen, hrec_dst⟩

theorem polyDecoder_drop_ready (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (dec : PolyDecoder) :
    PolyDecoderOwn block p .full dec ⊢
      |==> ∃ₛ sets : List CryptoVerification.LibsignalSpqrV1.SortedSetPt,
        ⌜sets.length = 16⌝ ∗
        SortedSetSliceOwn block p .full sets ∗
        ptsToUninit (p + 0x180#64) 16 := by
  unfold PolyDecoderOwn
  apply sepExists_elim; intro _pad
  apply pure_sepConj_elim_left; rintro ⟨_hbnd, hlen16, _, _hpad⟩
  apply Entails.trans _ (Carbon.bupd_mono (sepExists_intro _ dec.pts))
  refine Entails.trans ?_ (Carbon.bupd_mono (pure_intro_left hlen16))
  rw [ptsToUninit_split2 (p + 0x180#64) 8 8 (by decide),
      ptsToUninit_split2 ((p + 0x180#64) + 8#64) 1 7 (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  sep_frame

theorem recv_ek_ct1_eq {F : ShaCompress} {K : MlKem}
    {u : Ct1Sent (spqrAuthApi F)} {ep : Epoch} {ek : List (BitVec 8)}
    {uc' : Ct1SentEkReceived (spqrAuthApi F)}
    (h : u.recv_ek K ep ek = .ok uc') : uc'.ct1 = u.ct1 := by
  unfold Ct1Sent.recv_ek CryptoVerification.LibsignalSpqrV1.ek_matches_header at h
  split at h
  · simp at h
  · split at h <;> simp at h
    subst h; rfl

theorem ct1_ack_recv_ek_pure {F : ShaCompress} {K : MlKem}
    {self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged
      spqrPolyApi (spqrAuthApi F)}
    {ep : Epoch} {chunk : Chunk}
    (h : !(self.recv_ek_chunk K ep chunk).isPanic) :
    ∃ receivingEk optMsg,
      self.receiving_ek.addChunk chunk = .ok receivingEk ∧
      receivingEk.decodedMessage = .ok optMsg ∧
      match optMsg with
      | none =>
        self.recv_ek_chunk K ep chunk =
          .ok (.stillReceiving { uc := self.uc, receiving_ek := receivingEk })
      | some decoded =>
        !(self.uc.recv_ek K ep decoded).isPanic ∧
          match self.uc.recv_ek K ep decoded with
          | .error (.panic _) => False
          | .error (.err err) => self.recv_ek_chunk K ep chunk = .error (.err err)
          | .ok uc' =>
            ∃ uc2 ct2 mac enc,
              uc'.send_ct2 K = .ok (uc2, ct2, mac) ∧
              CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.send_ct2_encoder
                spqrPolyApi ct2 mac = .ok enc ∧
              self.recv_ek_chunk K ep chunk = .ok (.done { uc := uc2, sending_ct2 := enc }) := by
  unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.recv_ek_chunk at h ⊢
  have hadd_def : spqrPolyApi.add_chunk self.receiving_ek chunk =
      (self.receiving_ek.addChunk chunk).mapError
        CryptoVerification.LibsignalSpqrV1.PolyPanic.toSpqrPanic := rfl
  rw [hadd_def] at h ⊢
  rcases hadd : self.receiving_ek.addChunk chunk with _ | receivingEk
  · simp [hadd, Except.mapError, Bind.bind, Except.bind,
      CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
      CryptoVerification.LibsignalSpqrV1.StatesResult.isPanic,
      CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at h
  have hdec_def : spqrPolyApi.decoded_message receivingEk =
      receivingEk.decodedMessage.mapError
        CryptoVerification.LibsignalSpqrV1.PolyPanic.toSpqrPanic := rfl
  simp only [hadd, Except.mapError, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
    Bind.bind, Except.bind, hdec_def] at h ⊢
  rcases hdec : receivingEk.decodedMessage with _ | optMsg
  · simp [hdec, CryptoVerification.LibsignalSpqrV1.StatesResult.isPanic,
      CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at h
  simp only [hdec] at h ⊢
  refine ⟨receivingEk, optMsg, rfl, hdec, ?_⟩
  cases optMsg with
  | none => rfl
  | some decoded =>
    dsimp only at h ⊢
    rcases hrek : self.uc.recv_ek K ep decoded with ⟨err | p⟩ | uc'
    · simp [CryptoVerification.LibsignalSpqrV1.StatesResult.isPanic,
        CryptoVerification.LibsignalSpqrV1.StatesError.isPanic]
    · simp [hrek, CryptoVerification.LibsignalSpqrV1.StatesResult.isPanic,
        CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at h
    · simp only [hrek, CryptoVerification.LibsignalSpqrV1.StatesResult.isPanic,
         Bool.not_false] at h ⊢
      refine ⟨trivial, ?_⟩
      rcases hs : uc'.send_ct2 K with _ | ⟨uc2, ct2, mac⟩
      · simp [hs, CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at h
      simp only [hs] at h ⊢
      rcases he :
          CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.send_ct2_encoder spqrPolyApi ct2 mac
        with _ | enc
      · simp [he, CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at h
      exact ⟨uc2, ct2, mac, enc, rfl, he, rfl⟩

end LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraidPure
