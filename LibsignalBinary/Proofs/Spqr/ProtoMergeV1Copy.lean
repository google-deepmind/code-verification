/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateTag3Base -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ProtoMergeV1DropVec

/-!
# SPQR v1.6.0 `V1State::merge` SIMD/Word Copy, Uninit-Chunk, & Niche-Default Helpers (`ProtoMergeV1Copy`)

Provides parameterized `16`-byte NEON `qChunk` / `8`-byte `u64At` `ptsTo` decompositions,
list-driven `ptsToUninit` chunk splitting/merging (`ptsToUninit_eq_chunks`), stack `default`
niche materialization helpers for all 11 `Chunked` variants, and tagged `V1StatePBOwn` install
helpers for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeV1Copy

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp Dfrac Entails Reaches emp ptsTo ptsToU64 ptsToUninit
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_merge_step
  emp_sepConj sepConj_emp sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepExists_intro pure_sepConj_intro_left
  length_leBytes64 length_leBytes128)
open Carbon.Pure (leBytes64_word64OfBytesLE leBytes128_word128OfBytesLE)
open CryptoVerification.LibsignalSpqrV1 (V1State)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (nicheMinus2Word
  OptPolyEncoderPBOwn OptPolyDecoderPBOwn
  OptUnchunkedKeysUnsampledPBOwn OptUnchunkedHeaderSentPBOwn OptUnchunkedEkSentPBOwn
  OptUnchunkedEkSentCt1ReceivedPBOwn OptUnchunkedNoHeaderReceivedPBOwn
  OptUnchunkedHeaderReceivedPBOwn OptUnchunkedCt1SentPBOwn OptUnchunkedCt2SentPBOwn
  ChunkedKeysUnsampledPBOwn ChunkedKeysSampledPBOwn ChunkedHeaderSentPBOwn
  ChunkedCt1ReceivedPBOwn ChunkedEkSentCt1ReceivedPBOwn ChunkedNoHeaderReceivedPBOwn
  ChunkedHeaderReceivedPBOwn ChunkedCt1SampledPBOwn ChunkedEkReceivedCt1SampledPBOwn
  ChunkedCt1AcknowledgedPBOwn ChunkedCt2SampledPBOwn V1StatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateTag3Base (qChunk)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1DropVec (bupd_frame_right u64_to_uninit)

export LibsignalBinary.Proofs.Spqr.ProtoDecodeStateTag3Base (qChunk)

/-! ## 1. `stp` Normalization, `ptsToQ` (`16*k` / `16*k + 8` / `56` B), & `ptsToUninit` Chunks -/

@[expose] def u64At (bs : List (BitVec 8)) (off : Nat) : BitVec 64 :=
  word64OfBytesLE (bs.drop off) 0

theorem stp128_split (p : BitVec 64) (a b : BitVec 128) :
    ptsTo p .full (leBytes128 a ++ leBytes128 b) =
      (ptsTo p .full (leBytes128 a) ∗ ptsTo (p + 0x10#64) .full (leBytes128 b)) := by
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes128 a) (bs2 := leBytes128 b)
    (by rw [length_leBytes128, length_leBytes128]; decide)
  rw [length_leBytes128] at h; exact h

theorem stp64_split (p : BitVec 64) (a b : BitVec 64) :
    ptsTo p .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) := by
  unfold ptsToU64
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b)
    (by rw [length_leBytes64, length_leBytes64]; decide)
  rw [length_leBytes64] at h; exact h

@[expose] def ptsToQ (p : BitVec 64) (bs : List (BitVec 8)) : Nat → Nat → SepProp
  | 0, _ => emp
  | k + 1, i =>
    ptsTo (p + BitVec.ofNat 64 (16 * i)) .full (leBytes128 (qChunk bs i)) ∗
    ptsToQ p bs k (i + 1)

private theorem ptsTo_drop_eq_ptsToQ (p : BitVec 64) (bs : List (BitVec 8)) :
    ∀ (k i : Nat), k < 2 ^ 59 → (bs.drop (16 * i)).length = 16 * k →
      ptsTo (p + BitVec.ofNat 64 (16 * i)) .full (bs.drop (16 * i)) = ptsToQ p bs k i
  | 0, i, _, hlen => by
    have hnil : bs.drop (16 * i) = [] := List.eq_nil_of_length_eq_zero hlen
    rw [hnil]; exact Carbon.ptsTo_nil _ _
  | k + 1, i, hk, hlen => by
    let xs := bs.drop (16 * i)
    have h16 : 16 ≤ xs.length := by dsimp only [xs]; omega
    have htake : leBytes128 (qChunk bs i) = xs.take 16 := by
      dsimp only [qChunk, xs]
      simpa using leBytes128_word128OfBytesLE (xs := bs.drop (16 * i)) (off := 0) h16
    have hdrop : xs.drop 16 = bs.drop (16 * (i + 1)) := by
      dsimp only [xs]; rw [List.drop_drop, show 16 * i + 16 = 16 * (i + 1) by omega]
    have hsplit : ptsTo (p + BitVec.ofNat 64 (16 * i)) .full xs =
        (ptsTo (p + BitVec.ofNat 64 (16 * i)) .full (leBytes128 (qChunk bs i)) ∗
         ptsTo (p + BitVec.ofNat 64 (16 * (i + 1))) .full (bs.drop (16 * (i + 1)))) := by
      conv_lhs => rw [← List.take_append_drop 16 xs, ← htake, hdrop]
      have hap := ptsTo_append (addr := p + BitVec.ofNat 64 (16 * i)) (dq := .full)
        (bs1 := leBytes128 (qChunk bs i)) (bs2 := bs.drop (16 * (i + 1)))
        (by rw [length_leBytes128, ← hdrop, List.length_drop]; dsimp only [xs] at hlen ⊢; omega)
      rw [length_leBytes128, BitVec.add_assoc, ← BitVec.ofNat_add,
          show 16 * i + 16 = 16 * (i + 1) by omega] at hap
      exact hap
    dsimp only [ptsToQ]
    rw [← ptsTo_drop_eq_ptsToQ p bs k (i + 1) (by omega)
      (by rw [← hdrop, List.length_drop]; dsimp only [xs] at hlen ⊢; omega)]
    exact hsplit

theorem ptsTo_eq_ptsToQ (p : BitVec 64) (bs : List (BitVec 8)) (k : Nat)
    (hk : k < 2 ^ 59) (hbs : bs.length = 16 * k) :
    ptsTo p .full bs = ptsToQ p bs k 0 := by
  have h := ptsTo_drop_eq_ptsToQ p bs k 0 hk (by simpa using hbs)
  simpa using h

theorem ptsTo_eq_ptsToQ_u64 (p : BitVec 64) (bs : List (BitVec 8)) (k : Nat)
    (hk : k < 2 ^ 59) (hbs : bs.length = 16 * k + 8) :
    ptsTo p .full bs =
      (ptsToQ p bs k 0 ∗
       ptsToU64 (p + BitVec.ofNat 64 (16 * k)) .full (u64At bs (16 * k))) := by
  conv_lhs => rw [← List.take_append_drop (16 * k) bs]
  have htake_len : (bs.take (16 * k)).length = 16 * k := by simp [hbs]
  have hdrop_len : (bs.drop (16 * k)).length = 8 := by simp [hbs]
  have hap := ptsTo_append (addr := p) (dq := .full)
    (bs1 := bs.take (16 * k)) (bs2 := bs.drop (16 * k)) (by omega)
  rw [htake_len, ptsTo_eq_ptsToQ p (bs.take (16 * k)) k hk htake_len] at hap
  have hq_eq : ∀ (m i : Nat), i + m ≤ k → ptsToQ p (bs.take (16 * k)) m i = ptsToQ p bs m i := by
    intro m; induction m with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro i hi
      dsimp only [ptsToQ, qChunk]
      have ht : leBytes128 (word128OfBytesLE ((bs.take (16 * k)).drop (16 * i)) 0) =
          leBytes128 (word128OfBytesLE (bs.drop (16 * i)) 0) := by
        rw [leBytes128_word128OfBytesLE (by simp [hbs]; omega),
            leBytes128_word128OfBytesLE (by simp [hbs]; omega),
            List.drop_zero, List.drop_zero, List.drop_take, List.take_take,
            Nat.min_eq_left (by omega)]
      rw [ht, ih (i + 1) (by omega)]
  have hu64 : ptsTo (p + BitVec.ofNat 64 (16 * k)) .full (bs.drop (16 * k)) =
      ptsToU64 (p + BitVec.ofNat 64 (16 * k)) .full (u64At bs (16 * k)) := by
    unfold ptsToU64 u64At
    rw [leBytes64_word64OfBytesLE (xs := bs.drop (16 * k)) (off := 0) (by omega),
        List.drop_zero, List.take_of_length_le (by omega)]
  rw [hq_eq k 0 (by omega), hu64] at hap
  exact hap

theorem ptsTo_56_ku (p : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 56) :
    ptsTo p .full bs =
      (ptsToU64 p .full (u64At bs 0) ∗
       ptsToU64 (p + 8#64) .full (u64At bs 8) ∗
       ptsToU64 (p + 0x10#64) .full (u64At bs 16) ∗
       ptsToU64 (p + 0x18#64) .full (u64At bs 24) ∗
       ptsToU64 (p + 0x20#64) .full (u64At bs 32) ∗
       ptsTo (p + 0x28#64) .full (leBytes128 (word128OfBytesLE (bs.drop 40) 0))) := by
  have sp8 : ∀ (q : BitVec 64) (k : Nat), k + 8 ≤ 56 →
      ptsTo q .full (bs.drop k) =
        (ptsToU64 q .full (u64At bs k) ∗ ptsTo (q + 8#64) .full (bs.drop (k + 8))) := by
    intro q k hk
    unfold ptsToU64 u64At
    have htk : leBytes64 (word64OfBytesLE (bs.drop k) 0) = (bs.drop k).take 8 := by
      simpa using leBytes64_word64OfBytesLE (xs := bs.drop k) (off := 0) (by simp [hbs]; omega)
    conv_lhs => rw [← List.take_append_drop 8 (bs.drop k), ← htk, List.drop_drop]
    have h := ptsTo_append (addr := q) (dq := .full)
      (bs1 := leBytes64 (word64OfBytesLE (bs.drop k) 0)) (bs2 := bs.drop (k + 8))
      (by rw [length_leBytes64, List.length_drop, hbs]; omega)
    rw [length_leBytes64] at h; exact h
  have s0 := sp8 p 0 (by decide)
  have s1 := sp8 (p + 8#64) 8 (by decide)
  have s2 := sp8 (p + 0x10#64) 16 (by decide)
  have s3 := sp8 (p + 0x18#64) 24 (by decide)
  have s4 := sp8 (p + 0x20#64) 32 (by decide)
  have hlast : bs.drop 40 = leBytes128 (word128OfBytesLE (bs.drop 40) 0) := by
    rw [leBytes128_word128OfBytesLE (xs := bs.drop 40) (off := 0) (by simp [hbs]),
        List.drop_zero, List.take_of_length_le (by simp [hbs])]
  rw [List.drop_zero] at s0
  rw [BitVec.add_assoc, show (8#64 + 8#64 : BitVec 64) = 0x10#64 from rfl] at s1
  rw [BitVec.add_assoc, show (0x10#64 + 8#64 : BitVec 64) = 0x18#64 from rfl] at s2
  rw [BitVec.add_assoc, show (0x18#64 + 8#64 : BitVec 64) = 0x20#64 from rfl] at s3
  rw [BitVec.add_assoc, show (0x20#64 + 8#64 : BitVec 64) = 0x28#64 from rfl, hlast] at s4
  rw [s0, s1, s2, s3, s4]

@[expose] def uninitChunks (p : BitVec 64) : List Nat → Nat → SepProp
  | [], _ => emp
  | sz :: rest, off =>
    ptsToUninit (p + BitVec.ofNat 64 off) sz ∗ uninitChunks p rest (off + sz)

private theorem ptsToUninit_eq_chunks_aux (p : BitVec 64) :
    ∀ (szs : List Nat) (off : Nat), off + szs.sum < 2 ^ 64 →
      ptsToUninit (p + BitVec.ofNat 64 off) szs.sum = uninitChunks p szs off
  | [], off, _ => Carbon.ptsToUninit_zero _
  | sz :: rest, off, hlt => by
    rw [List.sum_cons] at hlt
    dsimp only [List.sum_cons, uninitChunks]
    have hm := (ptsToUninit_merge_step (base := p + BitVec.ofNat 64 off)
      (m := sz) (n := rest.sum) (by omega)).symm
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hm
    rw [hm, ptsToUninit_eq_chunks_aux p rest (off + sz) (by omega)]

theorem ptsToUninit_eq_chunks (p : BitVec 64) (szs : List Nat) (hsum : szs.sum < 2 ^ 64) :
    ptsToUninit p szs.sum = uninitChunks p szs 0 := by
  simpa using ptsToUninit_eq_chunks_aux p szs 0 (by simpa using hsum)

/-! ## 2. `Reaches` Bupd Uninit Cleanup & Niche-`None` Materialization Helpers -/

theorem reaches_uninit_ptsTo {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pre R : SepProp} {post : BitVec 64 → SepProp}
    (p : BitVec 64) (raw : List (BitVec 8)) (n : Nat) (hlen : raw.length = n)
    (hsplit : Pre ⊢ ptsTo p .full raw ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p n ∗ R) post) :
    Reaches onExit pc Pre post := by
  have hu : ptsTo p .full raw ⊢ |==> ptsToUninit p n := by
    simpa [hlen] using ptsTo_uninit_of_full p raw
  exact Reaches.bupd_left (Entails.trans hsplit (bupd_frame_right R hu)) hk

theorem reaches_uninit_u64 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pre R : SepProp} {post : BitVec 64 → SepProp}
    (p w : BitVec 64)
    (hsplit : Pre ⊢ ptsToU64 p .full w ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 8 ∗ R) post) :
    Reaches onExit pc Pre post :=
  Reaches.bupd_left (Entails.trans hsplit (bupd_frame_right R (u64_to_uninit p w))) hk

theorem reaches_build_tagged_v1 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pre P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (msgPtr tagWord : BitVec 64)
    (innerSz tailSz : Nat) (nextM : V1State)
    (hb : msgPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (hwrap : (∃ₛ tail : List (BitVec 8),
        ⌜msgPtr.toNat + 0xe0 ≤ 2 ^ 64 ∧ tail.length = tailSz⌝ ∗
        ptsToU64 msgPtr .full tagWord ∗ P ∗
        ptsTo (msgPtr + BitVec.ofNat 64 (8 + innerSz)) .full tail) ⊢
      V1StatePBOwn block msgPtr .full nextM)
    (hsplit : Pre ⊢ ptsToUninit (msgPtr + BitVec.ofNat 64 (8 + innerSz)) tailSz ∗
      (ptsToU64 msgPtr .full tagWord ∗ P ∗ R))
    (hk : Reaches onExit pc (V1StatePBOwn block msgPtr .full nextM ∗ R) post) :
    Reaches onExit pc Pre post := by
  refine Reaches.mono_pre hsplit
    (Reaches.materialize_uninit (msgPtr + BitVec.ofNat 64 (8 + innerSz)) tailSz fun tail htail => ?_)
  refine Reaches.mono_pre ?_ hk
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 msgPtr .full tagWord ∗ P ∗
     ptsTo (msgPtr + BitVec.ofNat 64 (8 + innerSz)) .full tail) ∗ R) ?_
  refine sepConj_mono_left R (Entails.trans ?_ hwrap)
  refine Entails.trans ?_ (sepExists_intro _ tail)
  exact pure_sepConj_intro_left (φ := msgPtr.toNat + 0xe0 ≤ 2 ^ 64 ∧ tail.length = tailSz)
    ⟨hb, htail⟩ Entails.rfl

private theorem mk_niche_none {p w : BitVec 64} {tail : List (BitVec 8)} {sz tailSz : Nat}
    (hb : p.toNat + sz ≤ 2 ^ 64) (htail : tail.length = tailSz) :
    (ptsToU64 p .full w ∗ ptsTo (p + 8#64) .full tail) ⊢
      ∃ₛ t : List (BitVec 8), ⌜p.toNat + sz ≤ 2 ^ 64 ∧ t.length = tailSz⌝ ∗
        ptsToU64 p .full w ∗ ptsTo (p + 8#64) .full t := by
  refine Entails.trans ?_ (sepExists_intro _ tail)
  exact pure_sepConj_intro_left ⟨hb, htail⟩ Entails.rfl

/-! ## 3. Stack `default` Initialization Helpers for All 11 `Chunked` Variants -/

theorem reaches_default_ku {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pre R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (hb : p.toNat + 0x38 ≤ 2 ^ 64)
    (hsplit : Pre ⊢ ptsToUninit (p + 8#64) 48 ∗ (ptsToU64 p .full nicheMinus2Word ∗ R))
    (hk : Reaches onExit pc (ChunkedKeysUnsampledPBOwn block p .full default ∗ R) post) :
    Reaches onExit pc Pre post := by
  refine Reaches.mono_pre hsplit (Reaches.materialize_uninit (p + 8#64) 48 fun t ht => ?_)
  refine Reaches.mono_pre ?_ hk
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToU64 p .full nicheMinus2Word ∗ ptsTo (p + 8#64) .full t) ∗ R) ?_
  exact sepConj_mono_left R (mk_niche_none hb ht)

private theorem reaches_default_2niche {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pre Own R : SepProp} {post : BitVec 64 → SepProp}
    (p : BitVec 64) (w1 w2 : BitVec 64) (sz sz1 t1 sz2 t2 : Nat)
    (hb : p.toNat + sz ≤ 2 ^ 64) (hsum : sz1 + sz2 = sz) (hpos : 0 < sz2)
    (hbuild : (⌜p.toNat + sz ≤ 2 ^ 64⌝ ∗
      (∃ₛ a : List (BitVec 8), ⌜p.toNat + sz1 ≤ 2 ^ 64 ∧ a.length = t1⌝ ∗
        ptsToU64 p .full w1 ∗ ptsTo (p + 8#64) .full a) ∗
      (∃ₛ b : List (BitVec 8), ⌜(p + BitVec.ofNat 64 sz1).toNat + sz2 ≤ 2 ^ 64 ∧ b.length = t2⌝ ∗
        ptsToU64 (p + BitVec.ofNat 64 sz1) .full w2 ∗
        ptsTo ((p + BitVec.ofNat 64 sz1) + 8#64) .full b)) ⊢ Own)
    (hsplit : Pre ⊢ ptsToUninit (p + 8#64) t1 ∗
      (ptsToUninit ((p + BitVec.ofNat 64 sz1) + 8#64) t2 ∗
       (ptsToU64 p .full w1 ∗ ptsToU64 (p + BitVec.ofNat 64 sz1) .full w2 ∗ R)))
    (hk : Reaches onExit pc (Own ∗ R) post) :
    Reaches onExit pc Pre post := by
  have hb1 : p.toNat + sz1 ≤ 2 ^ 64 := by omega
  have hb2 : (p + BitVec.ofNat 64 sz1).toNat + sz2 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  refine Reaches.mono_pre hsplit (Reaches.materialize_uninit (p + 8#64) t1 fun a ha => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (Reaches.materialize_uninit ((p + BitVec.ofNat 64 sz1) + 8#64) t2 fun b hb_len => ?_)
  refine Reaches.mono_pre ?_ hk
  refine Entails.trans (by sep_perm : _ ⊢
    ((ptsToU64 p .full w1 ∗ ptsTo (p + 8#64) .full a) ∗
     (ptsToU64 (p + BitVec.ofNat 64 sz1) .full w2 ∗
      ptsTo ((p + BitVec.ofNat 64 sz1) + 8#64) .full b)) ∗ R) ?_
  refine sepConj_mono_left R (Entails.trans ?_ hbuild)
  exact pure_sepConj_intro_left hb
    (Carbon.sepConj_mono (mk_niche_none hb1 ha) (mk_niche_none hb2 hb_len))

private theorem reaches_default_3niche {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pre Own R : SepProp} {post : BitVec 64 → SepProp}
    (p : BitVec 64) (sz sz1 t1 sz2 t2 o3 sz3 t3 : Nat)
    (hb : p.toNat + sz ≤ 2 ^ 64) (ho3 : sz1 + sz2 = o3) (hsum : o3 + sz3 = sz)
    (hp2 : 0 < sz2) (hp3 : 0 < sz3)
    (hbuild : (⌜p.toNat + sz ≤ 2 ^ 64⌝ ∗
      (∃ₛ a : List (BitVec 8), ⌜p.toNat + sz1 ≤ 2 ^ 64 ∧ a.length = t1⌝ ∗
        ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full a) ∗
      (∃ₛ b : List (BitVec 8), ⌜(p + BitVec.ofNat 64 sz1).toNat + sz2 ≤ 2 ^ 64 ∧ b.length = t2⌝ ∗
        ptsToU64 (p + BitVec.ofNat 64 sz1) .full vecNoneNicheWord ∗
        ptsTo ((p + BitVec.ofNat 64 sz1) + 8#64) .full b) ∗
      (∃ₛ c : List (BitVec 8), ⌜(p + BitVec.ofNat 64 o3).toNat + sz3 ≤ 2 ^ 64 ∧ c.length = t3⌝ ∗
        ptsToU64 (p + BitVec.ofNat 64 o3) .full vecNoneNicheWord ∗
        ptsTo ((p + BitVec.ofNat 64 o3) + 8#64) .full c)) ⊢ Own)
    (hsplit : Pre ⊢ ptsToUninit (p + 8#64) t1 ∗
      (ptsToUninit ((p + BitVec.ofNat 64 sz1) + 8#64) t2 ∗
       (ptsToUninit ((p + BitVec.ofNat 64 o3) + 8#64) t3 ∗
        (ptsToU64 p .full vecNoneNicheWord ∗
         ptsToU64 (p + BitVec.ofNat 64 sz1) .full vecNoneNicheWord ∗
         ptsToU64 (p + BitVec.ofNat 64 o3) .full vecNoneNicheWord ∗ R))))
    (hk : Reaches onExit pc (Own ∗ R) post) :
    Reaches onExit pc Pre post := by
  have hb1 : p.toNat + sz1 ≤ 2 ^ 64 := by omega
  have hb2 : (p + BitVec.ofNat 64 sz1).toNat + sz2 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hb3 : (p + BitVec.ofNat 64 o3).toNat + sz3 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  refine Reaches.mono_pre hsplit (Reaches.materialize_uninit (p + 8#64) t1 fun a ha => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (Reaches.materialize_uninit ((p + BitVec.ofNat 64 sz1) + 8#64) t2 fun b hb_len => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (Reaches.materialize_uninit ((p + BitVec.ofNat 64 o3) + 8#64) t3 fun c hc => ?_)
  refine Reaches.mono_pre ?_ hk
  refine Entails.trans (by sep_perm : _ ⊢
    ((ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full a) ∗
     (ptsToU64 (p + BitVec.ofNat 64 sz1) .full vecNoneNicheWord ∗
      ptsTo ((p + BitVec.ofNat 64 sz1) + 8#64) .full b) ∗
     (ptsToU64 (p + BitVec.ofNat 64 o3) .full vecNoneNicheWord ∗
      ptsTo ((p + BitVec.ofNat 64 o3) + 8#64) .full c)) ∗ R) ?_
  refine sepConj_mono_left R (Entails.trans ?_ hbuild)
  exact pure_sepConj_intro_left hb
    (Carbon.sepConj_mono (mk_niche_none hb1 ha)
      (Carbon.sepConj_mono (mk_niche_none hb2 hb_len) (mk_niche_none hb3 hc)))

theorem reaches_default_ks {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pre R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (hb : p.toNat + 0xa0 ≤ 2 ^ 64)
    (hsplit : Pre ⊢ ptsToUninit (p + 8#64) 96 ∗
      (ptsToUninit ((p + 0x68#64) + 8#64) 48 ∗
       (ptsToU64 p .full vecNoneNicheWord ∗ ptsToU64 (p + 0x68#64) .full vecNoneNicheWord ∗ R)))
    (hk : Reaches onExit pc (ChunkedKeysSampledPBOwn block p .full default ∗ R) post) :
    Reaches onExit pc Pre post :=
  reaches_default_2niche p vecNoneNicheWord vecNoneNicheWord 0xa0 0x68 96 0x38 48 hb rfl (by decide) Entails.rfl hsplit hk

theorem reaches_default_cr {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pre R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (hb : p.toNat + 0xa0 ≤ 2 ^ 64)
    (hsplit : Pre ⊢ ptsToUninit (p + 8#64) 96 ∗
      (ptsToUninit ((p + 0x68#64) + 8#64) 48 ∗
       (ptsToU64 p .full vecNoneNicheWord ∗ ptsToU64 (p + 0x68#64) .full vecNoneNicheWord ∗ R)))
    (hk : Reaches onExit pc (ChunkedCt1ReceivedPBOwn block p .full default ∗ R) post) :
    Reaches onExit pc Pre post :=
  reaches_default_2niche p vecNoneNicheWord vecNoneNicheWord 0xa0 0x68 96 0x38 48 hb rfl (by decide) Entails.rfl hsplit hk

theorem reaches_default_escr {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pre R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (hb : p.toNat + 0x90 ≤ 2 ^ 64)
    (hsplit : Pre ⊢ ptsToUninit (p + 8#64) 96 ∗
      (ptsToUninit ((p + 0x68#64) + 8#64) 32 ∗
       (ptsToU64 p .full vecNoneNicheWord ∗ ptsToU64 (p + 0x68#64) .full vecNoneNicheWord ∗ R)))
    (hk : Reaches onExit pc (ChunkedEkSentCt1ReceivedPBOwn block p .full default ∗ R) post) :
    Reaches onExit pc Pre post :=
  reaches_default_2niche p vecNoneNicheWord vecNoneNicheWord 0x90 0x68 96 0x28 32 hb rfl (by decide) Entails.rfl hsplit hk

theorem reaches_default_nhr {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pre R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (hb : p.toNat + 0x60 ≤ 2 ^ 64)
    (hsplit : Pre ⊢ ptsToUninit (p + 8#64) 32 ∗
      (ptsToUninit ((p + 0x28#64) + 8#64) 48 ∗
       (ptsToU64 p .full vecNoneNicheWord ∗ ptsToU64 (p + 0x28#64) .full nicheMinus2Word ∗ R)))
    (hk : Reaches onExit pc (ChunkedNoHeaderReceivedPBOwn block p .full default ∗ R) post) :
    Reaches onExit pc Pre post :=
  reaches_default_2niche p vecNoneNicheWord nicheMinus2Word 0x60 0x28 32 0x38 48 hb rfl (by decide) Entails.rfl hsplit hk

theorem reaches_default_hr {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pre R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (hb : p.toNat + 0x78 ≤ 2 ^ 64)
    (hsplit : Pre ⊢ ptsToUninit (p + 8#64) 72 ∗
      (ptsToUninit ((p + 0x50#64) + 8#64) 32 ∗
       (ptsToU64 p .full vecNoneNicheWord ∗ ptsToU64 (p + 0x50#64) .full vecNoneNicheWord ∗ R)))
    (hk : Reaches onExit pc (ChunkedHeaderReceivedPBOwn block p .full default ∗ R) post) :
    Reaches onExit pc Pre post :=
  reaches_default_2niche p vecNoneNicheWord vecNoneNicheWord 0x78 0x50 72 0x28 32 hb rfl (by decide) Entails.rfl hsplit hk

theorem reaches_default_ercs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pre R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (hb : p.toNat + 0xb8 ≤ 2 ^ 64)
    (hsplit : Pre ⊢ ptsToUninit (p + 8#64) 120 ∗
      (ptsToUninit ((p + 0x80#64) + 8#64) 48 ∗
       (ptsToU64 p .full vecNoneNicheWord ∗ ptsToU64 (p + 0x80#64) .full vecNoneNicheWord ∗ R)))
    (hk : Reaches onExit pc (ChunkedEkReceivedCt1SampledPBOwn block p .full default ∗ R) post) :
    Reaches onExit pc Pre post :=
  reaches_default_2niche p vecNoneNicheWord vecNoneNicheWord 0xb8 0x80 120 0x38 48 hb rfl (by decide) Entails.rfl hsplit hk

theorem reaches_default_ca {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pre R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (hb : p.toNat + 0xa8 ≤ 2 ^ 64)
    (hsplit : Pre ⊢ ptsToUninit (p + 8#64) 120 ∗
      (ptsToUninit ((p + 0x80#64) + 8#64) 32 ∗
       (ptsToU64 p .full vecNoneNicheWord ∗ ptsToU64 (p + 0x80#64) .full vecNoneNicheWord ∗ R)))
    (hk : Reaches onExit pc (ChunkedCt1AcknowledgedPBOwn block p .full default ∗ R) post) :
    Reaches onExit pc Pre post :=
  reaches_default_2niche p vecNoneNicheWord vecNoneNicheWord 0xa8 0x80 120 0x28 32 hb rfl (by decide) Entails.rfl hsplit hk

theorem reaches_default_c2s {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pre R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (hb : p.toNat + 0x70 ≤ 2 ^ 64)
    (hsplit : Pre ⊢ ptsToUninit (p + 8#64) 48 ∗
      (ptsToUninit ((p + 0x38#64) + 8#64) 48 ∗
       (ptsToU64 p .full vecNoneNicheWord ∗ ptsToU64 (p + 0x38#64) .full nicheMinus2Word ∗ R)))
    (hk : Reaches onExit pc (ChunkedCt2SampledPBOwn block p .full default ∗ R) post) :
    Reaches onExit pc Pre post :=
  reaches_default_2niche p vecNoneNicheWord nicheMinus2Word 0x70 0x38 48 0x38 48 hb rfl (by decide) Entails.rfl hsplit hk

theorem reaches_default_hs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pre R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (hb : p.toNat + 0xb0 ≤ 2 ^ 64)
    (hsplit : Pre ⊢ ptsToUninit (p + 8#64) 72 ∗
      (ptsToUninit ((p + 0x50#64) + 8#64) 48 ∗
       (ptsToUninit ((p + 0x88#64) + 8#64) 32 ∗
        (ptsToU64 p .full vecNoneNicheWord ∗
         ptsToU64 (p + 0x50#64) .full vecNoneNicheWord ∗
         ptsToU64 (p + 0x88#64) .full vecNoneNicheWord ∗ R))))
    (hk : Reaches onExit pc (ChunkedHeaderSentPBOwn block p .full default ∗ R) post) :
    Reaches onExit pc Pre post :=
  reaches_default_3niche p 0xb0 0x50 72 0x38 48 0x88 0x28 32 hb rfl rfl (by decide) (by decide) Entails.rfl hsplit hk

theorem reaches_default_cs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Pre R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (hb : p.toNat + 0xe0 ≤ 2 ^ 64)
    (hsplit : Pre ⊢ ptsToUninit (p + 8#64) 120 ∗
      (ptsToUninit ((p + 0x80#64) + 8#64) 48 ∗
       (ptsToUninit ((p + 0xb8#64) + 8#64) 32 ∗
        (ptsToU64 p .full vecNoneNicheWord ∗
         ptsToU64 (p + 0x80#64) .full vecNoneNicheWord ∗
         ptsToU64 (p + 0xb8#64) .full vecNoneNicheWord ∗ R))))
    (hk : Reaches onExit pc (ChunkedCt1SampledPBOwn block p .full default ∗ R) post) :
    Reaches onExit pc Pre post :=
  reaches_default_3niche p 0xe0 0x80 120 0x38 48 0xb8 0x28 32 hb rfl rfl (by decide) (by decide) Entails.rfl hsplit hk

end LibsignalBinary.Proofs.Spqr.ProtoMergeV1Copy
