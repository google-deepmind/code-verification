/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.StatesDefs
public import LibsignalBinary.Proofs.Spqr.MsgCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RelocOwn -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `spqr::recv` V1 Niche-Preserving Struct Relocation (`TopApiV1Reloc`)

Proves byte-8 / word-0 niche-preserving decompositions for `MessageOwn` (`48` B, plus uninit drop),
`ChainOwn` (`88` B, `w0 ≠ -1`), and `StatesOwn` (`928` B, `w0 ≠ -1`) in
([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.TopApiV1Reloc

open Arm64
open AtomSep (
  SepProp Dfrac Entails
  emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsTo_uninit_of_full
  sepConj_assoc sepConj_comm sepConj_mono
  sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Chain States Message Chunk spqrPolyApi spqrAuthApi
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn
  ChunkOwn MessageOwn VecDequeChainEpochOwn ChainOwn
  PolyDecoderOwn PolySliceOwn PointSliceOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  Relocatable add_ofNat_bound
  relocatable_ptsTo relocatable_ptsToU32 relocatable_ptsToU64
  relocatable_spqrByteVecOwn relocatable_authenticatorOwn
  relocatable_pointSliceOwn relocatable_polySliceOwn
  relocatable_polyEncoderOwn relocatable_polyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (PolyEncoderTag64Own
  UnchunkedKeysUnsampledOwn UnchunkedHeaderSentOwn UnchunkedEkSentOwn
  UnchunkedEkSentCt1ReceivedOwn UnchunkedNoHeaderReceivedOwn UnchunkedHeaderReceivedOwn
  UnchunkedCt1SentOwn UnchunkedCt1SentEkReceivedOwn UnchunkedCt2SentOwn
  ChunkedHeaderSentOwn ChunkedCt1ReceivedOwn ChunkedEkSentCt1ReceivedOwn
  ChunkedEkReceivedCt1SampledOwn ChunkedCt2SampledOwn StatesOwn)
open LibsignalBinary.Proofs.Spqr.MsgCodecDefs (MessageOwnCt1AckByte messageOwnCt1AckByte_to_MessageOwn)

private theorem pure_intro_left {φ : Prop} {P : SepProp} (hφ : φ) : P ⊢ ⌜φ⌝ ∗ P := by
  simpa using (pure_sepConj_intro_left hφ (Entails.rfl (P := P)))

theorem ofNat64_ne_niche {cap : Nat} (hcap : cap < 2 ^ 63) :
    BitVec.ofNat 64 cap ≠ vecNoneNicheWord := by
  intro heq
  have h1 := congrArg BitVec.toNat heq
  simp only [vecNoneNicheWord, BitVec.toNat_ofNat] at h1
  omega

/-! ## 1. `MessageOwn` Decomposition (`8 + 1 + 39` B) & Uninit Drop -/

private theorem chunkArm_to_tail39 (ptr : BitVec 64) (tag : BitVec 8) (c : Chunk) :
    (∃ₛ p0 p1 : List (BitVec 8),
      ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗
      ptsToU8 (ptr + 8#64) .full tag ∗ ptsTo (ptr + 9#64) .full p0 ∗
      ChunkOwn (ptr + 0x0a#64) .full c ∗ ptsTo (ptr + 0x2c#64) .full p1) ⊢
    ∃ₛ tail : List (BitVec 8),
      ⌜tail.length = 39 ∧
        (∀ dst : BitVec 64, dst.toNat + 0x30 ≤ 2 ^ 64 →
          (ptsToU8 (dst + 8#64) .full tag ∗ ptsTo (dst + 9#64) .full tail) ⊢
            ∃ₛ p0 p1 : List (BitVec 8),
              ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗
              ptsToU8 (dst + 8#64) .full tag ∗ ptsTo (dst + 9#64) .full p0 ∗
              ChunkOwn (dst + 0x0a#64) .full c ∗ ptsTo (dst + 0x2c#64) .full p1)⌝ ∗
      ptsToU8 (ptr + 8#64) .full tag ∗ ptsTo (ptr + 9#64) .full tail := by
  apply sepExists_elim; intro p0
  apply sepExists_elim; intro p1
  apply pure_sepConj_elim_left; rintro ⟨hp0, hp1⟩
  unfold ChunkOwn
  have hc_len : c.data.toList.length = 32 := c.data.toList_length
  let tail := p0 ++ (c.data.toList ++ (leBytes16 c.index ++ p1))
  have htail_len : tail.length = 39 := by simp [tail, hp0, hp1, hc_len, leBytes16]
  have hsplit_at : ∀ q : BitVec 64,
      ptsTo (q + 9#64) .full tail =
        (ptsTo (q + 9#64) .full p0 ∗
          ptsTo (q + 0x0a#64) .full c.data.toList ∗
          ptsToU16 ((q + 0x0a#64) + 0x20#64) .full c.index ∗
          ptsTo (q + 0x2c#64) .full p1) := fun q => by
    have h1a : (q + 9#64) + BitVec.ofNat 64 p0.length = q + 0x0a#64 := by
      rw [hp0, BitVec.add_assoc]; rfl
    have h2a : (q + 0x0a#64) + BitVec.ofNat 64 c.data.toList.length = q + 0x2a#64 := by
      rw [hc_len, BitVec.add_assoc]; rfl
    have h3a : (q + 0x2a#64) + BitVec.ofNat 64 (leBytes16 c.index).length = q + 0x2c#64 := by
      have h2 : (leBytes16 c.index).length = 2 := by simp [leBytes16]
      rw [h2, BitVec.add_assoc]; rfl
    have ha_idx : (q + 0x0a#64) + 0x20#64 = q + 0x2a#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha_idx]
    change ptsTo (q + 9#64) .full tail =
      (ptsTo (q + 9#64) .full p0 ∗ ptsTo (q + 0x0a#64) .full c.data.toList ∗
        ptsTo (q + 0x2a#64) .full (leBytes16 c.index) ∗ ptsTo (q + 0x2c#64) .full p1)
    dsimp only [tail]
    rw [ptsTo_append (by simp [hp0, hp1, hc_len, leBytes16]), h1a,
        ptsTo_append (by simp [hp1, hc_len, leBytes16]), h2a,
        ptsTo_append (by simp [hp1, leBytes16]), h3a]
  have hjoin_ptr :
      (ptsTo (ptr + 9#64) .full p0 ∗
        (⌜(ptr + 0x0a#64).toNat + 0x22 ≤ 2 ^ 64⌝ ∗
          ptsTo (ptr + 0x0a#64) .full c.data.toList ∗
          ptsToU16 (ptr + 0x0a#64 + 0x20#64) .full c.index) ∗
        ptsTo (ptr + 0x2c#64) .full p1) ⊢
      ptsTo (ptr + 9#64) .full tail := by
    rw [hsplit_at ptr]
    sep_cancel
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToU8 (ptr + 8#64) .full tag ∗
      (ptsTo (ptr + 9#64) .full p0 ∗
        (⌜(ptr + 0x0a#64).toNat + 0x22 ≤ 2 ^ 64⌝ ∗
          ptsTo (ptr + 0x0a#64) .full c.data.toList ∗
          ptsToU16 (ptr + 0x0a#64 + 0x20#64) .full c.index) ∗
        ptsTo (ptr + 0x2c#64) .full p1)) ?_
  refine Entails.trans (sepConj_mono Entails.rfl hjoin_ptr) ?_
  apply Entails.trans _ (sepExists_intro _ tail)
  refine pure_intro_left ⟨htail_len, fun dst hdst => ?_⟩
  have hcbnd : (dst + 0x0a#64).toNat + 0x22 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 0x0a) (n2 := 0x22) (by omega)
  rw [hsplit_at dst]
  apply Entails.trans _ (sepExists_intro _ p0)
  apply Entails.trans _ (sepExists_intro _ p1)
  refine pure_sepConj_intro_left ⟨hp0, hp1⟩ ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToU8 (dst + 8#64) .full tag ∗ ptsTo (dst + 9#64) .full p0 ∗
    (ptsTo (dst + 0x0a#64) .full c.data.toList ∗
      ptsToU16 (dst + 0x0a#64 + 0x20#64) .full c.index) ∗
    ptsTo (dst + 0x2c#64) .full p1) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono (pure_intro_left hcbnd) Entails.rfl))) ?_
  sep_perm

private theorem msg_simple_arm (ptr : BitVec 64) (ep : BitVec 64) (tag : BitVec 8)
    {P : BitVec 64 → SepProp}
    (hbnd : ptr.toNat + 0x30 ≤ 2 ^ 64) (htag : tag ≠ 0xff#8)
    (hP : ∀ q, q.toNat + 0x30 ≤ 2 ^ 64 →
      (ptsToU64 q .full ep ∗
        (∃ₛ tail : List (BitVec 8),
          ⌜tail.length = 39⌝ ∗ ptsToU8 (q + 8#64) .full tag ∗ ptsTo (q + 9#64) .full tail)) ⊢
      P q) :
    (ptsToU64 ptr .full ep ∗
      (∃ₛ tail : List (BitVec 8),
        ⌜tail.length = 39⌝ ∗ ptsToU8 (ptr + 8#64) .full tag ∗ ptsTo (ptr + 9#64) .full tail)) ⊢
    ∃ₛ (t : BitVec 8) (tail : List (BitVec 8)),
      ⌜ptr.toNat + 0x30 ≤ 2 ^ 64 ∧ t ≠ 0xff#8 ∧ tail.length = 39 ∧
        (∀ dst : BitVec 64, dst.toNat + 0x30 ≤ 2 ^ 64 →
          (ptsToU64 dst .full ep ∗ ptsToU8 (dst + 8#64) .full t ∗ ptsTo (dst + 9#64) .full tail) ⊢
          P dst)⌝ ∗
      ptsToU64 ptr .full ep ∗ ptsToU8 (ptr + 8#64) .full t ∗ ptsTo (ptr + 9#64) .full tail := by
  rw [sepConj_comm, sepExists_sepConj_left]; apply sepExists_elim; intro tail
  refine Entails.trans (by sep_perm : _ ⊢ ⌜tail.length = 39⌝ ∗
    (ptsToU64 ptr .full ep ∗ ptsToU8 (ptr + 8#64) .full tag ∗ ptsTo (ptr + 9#64) .full tail)) ?_
  apply pure_sepConj_elim_left; intro hlen
  apply Entails.trans _ (sepExists_intro _ tag)
  apply Entails.trans _ (sepExists_intro _ tail)
  refine pure_intro_left ⟨hbnd, htag, hlen, fun dst hdst => ?_⟩
  refine Entails.trans ?_ (hP dst hdst)
  refine sepConj_mono Entails.rfl ?_
  exact Entails.trans (pure_intro_left hlen)
    (sepExists_intro (fun y =>
      ⌜y.length = 39⌝ ∗ ptsToU8 (dst + 8#64) .full tag ∗ ptsTo (dst + 9#64) .full y) tail)

private theorem msg_chunk_arm (ptr : BitVec 64) (ep : BitVec 64) (tag : BitVec 8) (c : Chunk)
    {P : BitVec 64 → SepProp}
    (hbnd : ptr.toNat + 0x30 ≤ 2 ^ 64) (htag : tag ≠ 0xff#8)
    (hP : ∀ q, q.toNat + 0x30 ≤ 2 ^ 64 →
      (ptsToU64 q .full ep ∗
        (∃ₛ p0 p1 : List (BitVec 8),
          ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗
          ptsToU8 (q + 8#64) .full tag ∗ ptsTo (q + 9#64) .full p0 ∗
          ChunkOwn (q + 0x0a#64) .full c ∗ ptsTo (q + 0x2c#64) .full p1)) ⊢
      P q) :
    (ptsToU64 ptr .full ep ∗
      (∃ₛ p0 p1 : List (BitVec 8),
        ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗
        ptsToU8 (ptr + 8#64) .full tag ∗ ptsTo (ptr + 9#64) .full p0 ∗
        ChunkOwn (ptr + 0x0a#64) .full c ∗ ptsTo (ptr + 0x2c#64) .full p1)) ⊢
    ∃ₛ (t : BitVec 8) (tail : List (BitVec 8)),
      ⌜ptr.toNat + 0x30 ≤ 2 ^ 64 ∧ t ≠ 0xff#8 ∧ tail.length = 39 ∧
        (∀ dst : BitVec 64, dst.toNat + 0x30 ≤ 2 ^ 64 →
          (ptsToU64 dst .full ep ∗ ptsToU8 (dst + 8#64) .full t ∗ ptsTo (dst + 9#64) .full tail) ⊢
          P dst)⌝ ∗
      ptsToU64 ptr .full ep ∗ ptsToU8 (ptr + 8#64) .full t ∗ ptsTo (ptr + 9#64) .full tail := by
  refine Entails.trans (sepConj_mono Entails.rfl (chunkArm_to_tail39 ptr tag c)) ?_
  rw [sepConj_comm, sepExists_sepConj_left]; apply sepExists_elim; intro tail
  let φ := tail.length = 39 ∧
    ∀ dst : BitVec 64, dst.toNat + 0x30 ≤ 2 ^ 64 →
      (ptsToU8 (dst + 8#64) .full tag ∗ ptsTo (dst + 9#64) .full tail) ⊢
        ∃ₛ p0 p1 : List (BitVec 8),
          ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗
          ptsToU8 (dst + 8#64) .full tag ∗ ptsTo (dst + 9#64) .full p0 ∗
          ChunkOwn (dst + 0x0a#64) .full c ∗ ptsTo (dst + 0x2c#64) .full p1
  refine Entails.trans (by sep_perm :
    ((⌜φ⌝ ∗ ptsToU8 (ptr + 8#64) .full tag ∗ ptsTo (ptr + 9#64) .full tail) ∗
      ptsToU64 ptr .full ep) ⊢
    ⌜φ⌝ ∗ (ptsToU64 ptr .full ep ∗ ptsToU8 (ptr + 8#64) .full tag ∗ ptsTo (ptr + 9#64) .full tail)) ?_
  apply pure_sepConj_elim_left; rintro ⟨hlen, hrec⟩
  apply Entails.trans _ (sepExists_intro _ tag)
  apply Entails.trans _ (sepExists_intro _ tail)
  refine pure_intro_left ⟨hbnd, htag, hlen, fun dst hdst => ?_⟩
  refine Entails.trans ?_ (hP dst hdst)
  exact sepConj_mono Entails.rfl (hrec dst hdst)

theorem messageOwn_unpack_tag_tail39 (ptr : BitVec 64) (msg : Message spqrPolyApi) :
    MessageOwn ptr .full msg ⊢
      ∃ₛ (tag : BitVec 8) (tail : List (BitVec 8)),
        ⌜ptr.toNat + 0x30 ≤ 2 ^ 64 ∧ tag ≠ 0xff#8 ∧ tail.length = 39 ∧
          (∀ dst : BitVec 64, dst.toNat + 0x30 ≤ 2 ^ 64 →
            (ptsToU64 dst .full msg.epoch ∗ ptsToU8 (dst + 8#64) .full tag ∗
              ptsTo (dst + 9#64) .full tail) ⊢ MessageOwn dst .full msg)⌝ ∗
        ptsToU64 ptr .full msg.epoch ∗ ptsToU8 (ptr + 8#64) .full tag ∗
        ptsTo (ptr + 9#64) .full tail := by
  unfold MessageOwn; apply pure_sepConj_elim_left; intro hbnd
  cases hp : msg.payload with
  | none => exact msg_simple_arm ptr msg.epoch 0#8 hbnd (by decide) fun _ h => pure_intro_left h
  | ct1Ack _ => exact msg_simple_arm ptr msg.epoch 4#8 hbnd (by decide) fun _ h => pure_intro_left h
  | hdr c => exact msg_chunk_arm ptr msg.epoch 1#8 c hbnd (by decide) fun _ h => pure_intro_left h
  | ek c => exact msg_chunk_arm ptr msg.epoch 2#8 c hbnd (by decide) fun _ h => pure_intro_left h
  | ekCt1Ack c => exact msg_chunk_arm ptr msg.epoch 3#8 c hbnd (by decide) fun _ h => pure_intro_left h
  | ct1 c => exact msg_chunk_arm ptr msg.epoch 5#8 c hbnd (by decide) fun _ h => pure_intro_left h
  | ct2 c => exact msg_chunk_arm ptr msg.epoch 6#8 c hbnd (by decide) fun _ h => pure_intro_left h

theorem messageOwn_to_uninit (ptr : BitVec 64) (msg : Message spqrPolyApi) :
    MessageOwn ptr .full msg ⊢ |==> ptsToUninit ptr 0x30 := by
  refine Entails.trans (messageOwn_unpack_tag_tail39 ptr msg) ?_
  apply sepExists_elim; intro tag; apply sepExists_elim; intro tail
  apply pure_sepConj_elim_left; rintro ⟨_, _, hlen, _⟩
  have he8 : (leBytes64 msg.epoch).length = 8 := by simp [leBytes64]
  have ha9 : (ptr + 8#64) + 1#64 = ptr + 9#64 := by rw [BitVec.add_assoc]; rfl
  have hjoin : (ptsToU64 ptr .full msg.epoch ∗ ptsToU8 (ptr + 8#64) .full tag ∗
      ptsTo (ptr + 9#64) .full tail) = ptsTo ptr .full (leBytes64 msg.epoch ++ ([tag] ++ tail)) := by
    change (ptsTo ptr .full (leBytes64 msg.epoch) ∗
      ptsTo (ptr + 8#64) .full [tag] ∗ ptsTo (ptr + 9#64) .full tail) = _
    rw [ptsTo_append (by simp [he8, hlen]), he8, ptsTo_append (by simp [hlen]),
        List.length_singleton, ha9]
  have htot : (leBytes64 msg.epoch ++ ([tag] ++ tail)).length = 0x30 := by simp [he8, hlen]
  rw [hjoin, ← htot]; exact ptsTo_uninit_of_full ptr (leBytes64 msg.epoch ++ ([tag] ++ tail))

theorem messageOwnCt1AckByte_unpack_tag_tail39 (ptr : BitVec 64) (msg : Message spqrPolyApi) :
    MessageOwnCt1AckByte ptr .full msg ⊢
      ∃ₛ (tag : BitVec 8) (tail : List (BitVec 8)),
        ⌜ptr.toNat + 0x30 ≤ 2 ^ 64 ∧ tag ≠ 0xff#8 ∧ tail.length = 39 ∧
          (∀ dst : BitVec 64, dst.toNat + 0x30 ≤ 2 ^ 64 →
            (ptsToU64 dst .full msg.epoch ∗ ptsToU8 (dst + 8#64) .full tag ∗
              ptsTo (dst + 9#64) .full tail) ⊢ MessageOwnCt1AckByte dst .full msg)⌝ ∗
        ptsToU64 ptr .full msg.epoch ∗ ptsToU8 (ptr + 8#64) .full tag ∗
        ptsTo (ptr + 9#64) .full tail := by
  unfold MessageOwnCt1AckByte
  rcases hpay : msg.payload with _ | _ | _ | _ | ⟨b⟩ | _ | _ <;>
    try (simpa only [hpay] using messageOwn_unpack_tag_tail39 ptr msg)
  apply pure_sepConj_elim_left; intro hbnd
  rw [sepConj_comm, sepExists_sepConj_left]; apply sepExists_elim; intro t38
  refine Entails.trans (by sep_perm : _ ⊢ ⌜t38.length = 38⌝ ∗
    (ptsToU64 ptr .full msg.epoch ∗ ptsToU8 (ptr + 8#64) .full 4#8 ∗
      (ptsToU8 (ptr + 9#64) .full (if b then 1#8 else 0#8) ∗ ptsTo (ptr + 0x0a#64) .full t38))) ?_
  apply pure_sepConj_elim_left; intro h38
  have hm : ∀ q : BitVec 64,
      (ptsToU8 (q + 9#64) .full (if b then 1#8 else 0#8) ∗ ptsTo (q + 0x0a#64) .full t38) =
      ptsTo (q + 9#64) .full ((if b then 1#8 else 0#8) :: t38) := fun q => by
    dsimp [ptsToU8]; rw [show q + 0x0a#64 = (q + 9#64) + 1#64 by rw [BitVec.add_assoc]; rfl]
    exact (ptsTo_append (by simp [h38])).symm
  rw [hm ptr]
  apply Entails.trans _ (sepExists_intro _ 4#8)
  apply Entails.trans _ (sepExists_intro _ ((if b then 1#8 else 0#8) :: t38))
  refine pure_intro_left ⟨hbnd, by decide, by simp [h38], fun dst hdst => ?_⟩
  rw [← hm dst]; dsimp only
  refine (pure_intro_left hdst).trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
  exact Entails.trans (pure_intro_left h38) (sepExists_intro (fun y =>
    ⌜y.length = 38⌝ ∗ ptsToU8 (dst + 8#64) .full 4#8 ∗
      ptsToU8 (dst + 9#64) .full (if b then 1#8 else 0#8) ∗ ptsTo (dst + 0x0a#64) .full y) t38)

theorem messageOwnCt1AckByte_to_uninit (ptr : BitVec 64) (msg : Message spqrPolyApi) :
    MessageOwnCt1AckByte ptr .full msg ⊢ |==> ptsToUninit ptr 0x30 :=
  Entails.trans (messageOwnCt1AckByte_to_MessageOwn ptr .full msg) (messageOwn_to_uninit ptr msg)

/-! ## 2. `ChainOwn` & `StatesOwn` Niche-Preserving Word-0 Relocation -/

theorem chainOwn_unpack_word0 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (ch : Chain) :
    ChainOwn block ptr .full ch ⊢
      ∃ₛ (w0 : BitVec 64) (bsTail : List (BitVec 8)) (H : SepProp),
        ⌜ptr.toNat + 0x58 ≤ 2 ^ 64 ∧ w0 ≠ vecNoneNicheWord ∧ bsTail.length = 80 ∧
          (∀ dst : BitVec 64, dst.toNat + 0x58 ≤ 2 ^ 64 →
            (ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bsTail ∗ H) ⊢
              ChainOwn block dst .full ch)⌝ ∗
        ptsToU64 ptr .full w0 ∗ ptsTo (ptr + 8#64) .full bsTail ∗ H := by
  unfold ChainOwn VecDequeChainEpochOwn
  apply sepExists_elim; intro pad
  apply pure_sepConj_elim_left; rintro ⟨hbnd, hpad⟩
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro cap
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro head
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro bufPtr
  let vdPure := ptr.toNat + 0x20 ≤ 2 ^ 64 ∧
    ch.links.length ≤ cap ∧ cap * 112 < 2 ^ 63 ∧
    (cap = 0 → head = 0) ∧ (0 < cap → head < cap) ∧
    bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + cap * 112 ≤ 2 ^ 64
  let vdBuf : SepProp :=
    if cap = 0 then emp
    else if head + ch.links.length ≤ cap then
      Defs.ChainEpochSliceOwn block (bufPtr + BitVec.ofNat 64 (head * 112)) .full ch.links ∗
      (if (Dfrac.full : Dfrac) = .full then
         ptsToUninit bufPtr (head * 112) ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 ((head + ch.links.length) * 112))
           ((cap - (head + ch.links.length)) * 112) ∗
         block bufPtr (cap * 112)
       else emp)
    else
      let firstLen := cap - head
      let wrapLen := ch.links.length - firstLen
      Defs.ChainEpochSliceOwn block (bufPtr + BitVec.ofNat 64 (head * 112)) .full
        (ch.links.take firstLen) ∗
      Defs.ChainEpochSliceOwn block bufPtr .full (ch.links.drop firstLen) ∗
      (if (Dfrac.full : Dfrac) = .full then
         ptsToUninit (bufPtr + BitVec.ofNat 64 (wrapLen * 112)) ((head - wrapLen) * 112) ∗
         block bufPtr (cap * 112)
       else emp)
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜vdPure⌝ ∗ ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ vdBuf ∗
    ((((((((ptsToU64 (ptr + 8#64) .full bufPtr ∗
      ptsToU64 (ptr + 0x10#64) .full (BitVec.ofNat 64 head)) ∗
      ptsToU64 (ptr + 0x18#64) .full (BitVec.ofNat 64 ch.links.length)) ∗
      SpqrByteVecOwn block (ptr + 0x20#64) .full ch.nextRoot) ∗
      ptsToU64 (ptr + 0x38#64) .full ch.currentEpoch) ∗
      ptsToU64 (ptr + 0x40#64) .full ch.sendEpoch) ∗
      ptsToU32 (ptr + 0x48#64) .full ch.params.maxJump) ∗
      ptsToU32 (ptr + 0x4c#64) .full ch.params.maxOooKeys) ∗
      (ptsToU32 (ptr + 0x50#64) .full ch.dir.toI32 ∗
        ptsTo (ptr + 0x54#64) .full pad))) ?_
  apply pure_sepConj_elim_left; rintro ⟨_, hle, hcap112, hc0, hcp, hbnz, hbal, hbbnd⟩
  let ChainTail80 : BitVec 64 → SepProp := fun q =>
    (((((((ptsToU64 q .full bufPtr ∗
      ptsToU64 (q + 8#64) .full (BitVec.ofNat 64 head)) ∗
      ptsToU64 (q + 16#64) .full (BitVec.ofNat 64 ch.links.length)) ∗
      SpqrByteVecOwn block (q + 24#64) .full ch.nextRoot) ∗
      ptsToU64 (q + 48#64) .full ch.currentEpoch) ∗
      ptsToU64 (q + 56#64) .full ch.sendEpoch) ∗
      ptsToU32 (q + 64#64) .full ch.params.maxJump) ∗
      ptsToU32 (q + 68#64) .full ch.params.maxOooKeys) ∗
      (ptsToU32 (q + 72#64) .full ch.dir.toI32 ∗
        ptsTo (q + 76#64) .full pad)
  have hrel80 : Relocatable 80 ChainTail80 := by
    refine Relocatable.congr (fun q _ => ?_)
      (Relocatable.seq
        (Relocatable.seq
          (Relocatable.seq
            (Relocatable.seq
              (Relocatable.seq
                (Relocatable.seq
                  (Relocatable.seq
                    (Relocatable.seq (relocatable_ptsToU64 bufPtr)
                      (relocatable_ptsToU64 (BitVec.ofNat 64 head)))
                    (relocatable_ptsToU64 (BitVec.ofNat 64 ch.links.length)))
                  (relocatable_spqrByteVecOwn block ch.nextRoot))
                (relocatable_ptsToU64 ch.currentEpoch))
              (relocatable_ptsToU64 ch.sendEpoch))
            (relocatable_ptsToU32 ch.params.maxJump))
          (relocatable_ptsToU32 ch.params.maxOooKeys))
        (Relocatable.seq (relocatable_ptsToU32 ch.dir.toI32) (relocatable_ptsTo pad hpad)))
    have h76 : q + BitVec.ofNat 64 (8 + 8 + 8 + 24 + 8 + 8 + 4 + 4) + 4#64 = q + 76#64 := by
      rw [BitVec.add_assoc]; rfl
    dsimp only [ChainTail80]
    rw [h76]
    exact ⟨Entails.rfl, Entails.rfl⟩
  have hchain_at : ∀ p : BitVec 64,
      ChainTail80 (p + 8#64) =
      ((((((((ptsToU64 (p + 8#64) .full bufPtr ∗
        ptsToU64 (p + 0x10#64) .full (BitVec.ofNat 64 head)) ∗
        ptsToU64 (p + 0x18#64) .full (BitVec.ofNat 64 ch.links.length)) ∗
        SpqrByteVecOwn block (p + 0x20#64) .full ch.nextRoot) ∗
        ptsToU64 (p + 0x38#64) .full ch.currentEpoch) ∗
        ptsToU64 (p + 0x40#64) .full ch.sendEpoch) ∗
        ptsToU32 (p + 0x48#64) .full ch.params.maxJump) ∗
        ptsToU32 (p + 0x4c#64) .full ch.params.maxOooKeys) ∗
        (ptsToU32 (p + 0x50#64) .full ch.dir.toI32 ∗
          ptsTo (p + 0x54#64) .full pad)) := fun p => by
    dsimp only [ChainTail80]
    simp only [BitVec.add_assoc]
    rfl
  have hstep80 := hrel80 (ptr + 8#64) (add_ofNat_bound (n1 := 8) (n2 := 80) hbnd)
  rw [hchain_at ptr] at hstep80
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl hstep80)) ?_
  rw [sepConj_comm vdBuf, sepExists_sepConj_left, sepConj_comm (ptsToU64 _ _ _),
      sepExists_sepConj_left]
  apply sepExists_elim; intro bsTail
  rw [sepExists_sepConj_left, sepExists_sepConj_left]
  apply sepExists_elim; intro Htail
  let φt := bsTail.length = 80 ∧
    ∀ dst : BitVec 64, dst.toNat + 80 ≤ 2 ^ 64 → (ptsTo dst .full bsTail ∗ Htail) ⊢ ChainTail80 dst
  refine Entails.trans (by sep_perm :
    (((⌜φt⌝ ∗ ptsTo (ptr + 8#64) .full bsTail ∗ Htail) ∗ vdBuf) ∗
      ptsToU64 ptr .full (BitVec.ofNat 64 cap)) ⊢
    ⌜φt⌝ ∗ (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsTo (ptr + 8#64) .full bsTail ∗
      (vdBuf ∗ Htail))) ?_
  apply pure_sepConj_elim_left; rintro ⟨hlen, hrec⟩
  have hw0_ne : BitVec.ofNat 64 cap ≠ vecNoneNicheWord := ofNat64_ne_niche (by omega)
  apply Entails.trans _ (sepExists_intro _ (BitVec.ofNat 64 cap))
  apply Entails.trans _ (sepExists_intro _ bsTail)
  apply Entails.trans _ (sepExists_intro _ (vdBuf ∗ Htail))
  refine pure_intro_left ⟨hbnd, hw0_ne, hlen, fun dst hdst => ?_⟩
  have hrec_d := hrec (dst + 8#64) (add_ofNat_bound (n1 := 8) (n2 := 80) hdst)
  rw [hchain_at dst] at hrec_d
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ vdBuf ∗
      (ptsTo (dst + 8#64) .full bsTail ∗ Htail)) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl hrec_d)) ?_
  apply Entails.trans _ (sepExists_intro _ pad)
  refine pure_sepConj_intro_left ⟨hdst, hpad⟩ ?_
  have hdst20 : dst.toNat + 0x20 ≤ 2 ^ 64 := by omega
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (dst + 8#64) .full bufPtr ∗
      ptsToU64 (dst + 0x10#64) .full (BitVec.ofNat 64 head) ∗
      ptsToU64 (dst + 0x18#64) .full (BitVec.ofNat 64 ch.links.length) ∗
      vdBuf) ∗
    SpqrByteVecOwn block (dst + 0x20#64) .full ch.nextRoot ∗
    ptsToU64 (dst + 0x38#64) .full ch.currentEpoch ∗
    ptsToU64 (dst + 0x40#64) .full ch.sendEpoch ∗
    ptsToU32 (dst + 0x48#64) .full ch.params.maxJump ∗
    ptsToU32 (dst + 0x4c#64) .full ch.params.maxOooKeys ∗
    ptsToU32 (dst + 0x50#64) .full ch.dir.toI32 ∗
    ptsTo (dst + 0x54#64) .full pad) ?_
  refine sepConj_mono ?_ Entails.rfl
  apply Entails.trans _ (sepExists_intro _ cap)
  apply Entails.trans _ (sepExists_intro _ head)
  apply Entails.trans _ (sepExists_intro _ bufPtr)
  exact pure_intro_left ⟨hdst20, hle, hcap112, hc0, hcp, hbnz, hbal, hbbnd⟩

private theorem reloc_bound2 {n1 n2 : Nat} {P1 P2 : BitVec 64 → SepProp}
    (h1 : Relocatable n1 P1) (h2 : Relocatable n2 P2) :
    Relocatable (n1 + n2) (fun p =>
      ⌜p.toNat + (n1 + n2) ≤ 2 ^ 64⌝ ∗ P1 p ∗ P2 (p + BitVec.ofNat 64 n1)) :=
  Relocatable.bound_left (Relocatable.seq h1 h2)

private theorem reloc_bound3 {n1 n2 n3 : Nat} (o2 : BitVec 64)
    {P1 P2 P3 : BitVec 64 → SepProp}
    (ho2 : BitVec.ofNat 64 (n1 + n2) = o2)
    (h1 : Relocatable n1 P1) (h2 : Relocatable n2 P2) (h3 : Relocatable n3 P3) :
    Relocatable (n1 + n2 + n3) (fun p =>
      ⌜p.toNat + (n1 + n2 + n3) ≤ 2 ^ 64⌝ ∗
        P1 p ∗ P2 (p + BitVec.ofNat 64 n1) ∗ P3 (p + o2)) := by
  refine Relocatable.congr (fun p _ => ?_)
    (Relocatable.bound_left (Relocatable.seq (Relocatable.seq h1 h2) h3))
  subst ho2
  simp only [sepConj_assoc, Entails.rfl, and_self]

private theorem reloc_bound4 {n1 n2 n3 n4 : Nat} (o2 o3 : BitVec 64)
    {P1 P2 P3 P4 : BitVec 64 → SepProp}
    (ho2 : BitVec.ofNat 64 (n1 + n2) = o2)
    (ho3 : BitVec.ofNat 64 (n1 + n2 + n3) = o3)
    (h1 : Relocatable n1 P1) (h2 : Relocatable n2 P2)
    (h3 : Relocatable n3 P3) (h4 : Relocatable n4 P4) :
    Relocatable (n1 + n2 + n3 + n4) (fun p =>
      ⌜p.toNat + (n1 + n2 + n3 + n4) ≤ 2 ^ 64⌝ ∗
        P1 p ∗ P2 (p + BitVec.ofNat 64 n1) ∗ P3 (p + o2) ∗ P4 (p + o3)) := by
  refine Relocatable.congr (fun p _ => ?_)
    (Relocatable.bound_left (Relocatable.seq (Relocatable.seq (Relocatable.seq h1 h2) h3) h4))
  subst ho2; subst ho3
  simp only [sepConj_assoc, Entails.rfl, and_self]

private theorem reloc_bound5 {n1 n2 n3 n4 n5 : Nat} (o2 o3 o4 : BitVec 64)
    {P1 P2 P3 P4 P5 : BitVec 64 → SepProp}
    (ho2 : BitVec.ofNat 64 (n1 + n2) = o2)
    (ho3 : BitVec.ofNat 64 (n1 + n2 + n3) = o3)
    (ho4 : BitVec.ofNat 64 (n1 + n2 + n3 + n4) = o4)
    (h1 : Relocatable n1 P1) (h2 : Relocatable n2 P2)
    (h3 : Relocatable n3 P3) (h4 : Relocatable n4 P4) (h5 : Relocatable n5 P5) :
    Relocatable (n1 + n2 + n3 + n4 + n5) (fun p =>
      ⌜p.toNat + (n1 + n2 + n3 + n4 + n5) ≤ 2 ^ 64⌝ ∗
        P1 p ∗ P2 (p + BitVec.ofNat 64 n1) ∗ P3 (p + o2) ∗ P4 (p + o3) ∗ P5 (p + o4)) := by
  refine Relocatable.congr (fun p _ => ?_)
    (Relocatable.bound_left
      (Relocatable.seq (Relocatable.seq (Relocatable.seq (Relocatable.seq h1 h2) h3) h4) h5))
  subst ho2; subst ho3; subst ho4
  simp only [sepConj_assoc, Entails.rfl, and_self]

private theorem reloc_uc_ku {F : ShaCompress} (b : BitVec 64 → Nat → SepProp) (u) :
    Relocatable 0x38 (fun p => UnchunkedKeysUnsampledOwn (F := F) b p .full u) :=
  reloc_bound2 (relocatable_authenticatorOwn b u.auth) (relocatable_ptsToU64 u.epoch)

private theorem reloc_uc_nhr {F : ShaCompress} (b : BitVec 64 → Nat → SepProp) (u) :
    Relocatable 0x38 (fun p => UnchunkedNoHeaderReceivedOwn (F := F) b p .full u) :=
  reloc_bound2 (relocatable_authenticatorOwn b u.auth) (relocatable_ptsToU64 u.epoch)

private theorem reloc_uc_ct2s {F : ShaCompress} (b : BitVec 64 → Nat → SepProp) (u) :
    Relocatable 0x38 (fun p => UnchunkedCt2SentOwn (F := F) b p .full u) :=
  reloc_bound2 (relocatable_authenticatorOwn b u.auth) (relocatable_ptsToU64 u.epoch)

private theorem reloc_uc_eks {F : ShaCompress} (b : BitVec 64 → Nat → SepProp) (u) :
    Relocatable 0x50 (fun p => UnchunkedEkSentOwn (F := F) b p .full u) :=
  reloc_bound3 0x48#64 rfl (relocatable_authenticatorOwn b u.auth)
    (relocatable_spqrByteVecOwn b u.dk) (relocatable_ptsToU64 u.epoch)

private theorem reloc_uc_hr {F : ShaCompress} (b : BitVec 64 → Nat → SepProp) (u) :
    Relocatable 0x50 (fun p => UnchunkedHeaderReceivedOwn (F := F) b p .full u) :=
  reloc_bound3 0x48#64 rfl (relocatable_authenticatorOwn b u.auth)
    (relocatable_spqrByteVecOwn b u.hdr) (relocatable_ptsToU64 u.epoch)

private theorem reloc_uc_hs {F : ShaCompress} (b : BitVec 64 → Nat → SepProp) (u) :
    Relocatable 0x68 (fun p => UnchunkedHeaderSentOwn (F := F) b p .full u) :=
  reloc_bound4 0x48#64 0x60#64 rfl rfl (relocatable_authenticatorOwn b u.auth)
    (relocatable_spqrByteVecOwn b u.ek) (relocatable_spqrByteVecOwn b u.dk)
    (relocatable_ptsToU64 u.epoch)

private theorem reloc_uc_eks_ct1r {F : ShaCompress} (b : BitVec 64 → Nat → SepProp) (u) :
    Relocatable 0x68 (fun p => UnchunkedEkSentCt1ReceivedOwn (F := F) b p .full u) :=
  reloc_bound4 0x48#64 0x60#64 rfl rfl (relocatable_authenticatorOwn b u.auth)
    (relocatable_spqrByteVecOwn b u.dk) (relocatable_spqrByteVecOwn b u.ct1)
    (relocatable_ptsToU64 u.epoch)

private theorem reloc_uc_ct1s {F : ShaCompress} (b : BitVec 64 → Nat → SepProp) (u) :
    Relocatable 0x80 (fun p => UnchunkedCt1SentOwn (F := F) b p .full u) :=
  reloc_bound5 0x48#64 0x60#64 0x78#64 rfl rfl rfl (relocatable_authenticatorOwn b u.auth)
    (relocatable_spqrByteVecOwn b u.hdr) (relocatable_spqrByteVecOwn b u.es)
    (relocatable_spqrByteVecOwn b u.ct1) (relocatable_ptsToU64 u.epoch)

private theorem reloc_uc_ct1s_ekr {F : ShaCompress} (b : BitVec 64 → Nat → SepProp) (u) :
    Relocatable 0x80 (fun p => UnchunkedCt1SentEkReceivedOwn (F := F) b p .full u) :=
  reloc_bound5 0x48#64 0x60#64 0x78#64 rfl rfl rfl (relocatable_authenticatorOwn b u.auth)
    (relocatable_spqrByteVecOwn b u.es) (relocatable_spqrByteVecOwn b u.ek)
    (relocatable_spqrByteVecOwn b u.ct1) (relocatable_ptsToU64 u.epoch)

private theorem reloc_ch_hs {F : ShaCompress} (b : BitVec 64 → Nat → SepProp) (s) :
    Relocatable 0x370 (fun p => ChunkedHeaderSentOwn (F := F) b p .full s) :=
  reloc_bound3 0x1e0#64 rfl (relocatable_polyEncoderOwn b s.sending_ek)
    (reloc_uc_eks b s.uc) (relocatable_polyDecoderOwn b s.receiving_ct1)

private theorem reloc_ch_ct1r {F : ShaCompress} (b : BitVec 64 → Nat → SepProp) (s) :
    Relocatable 0x1f8 (fun p => ChunkedCt1ReceivedOwn (F := F) b p .full s) :=
  reloc_bound2 (relocatable_polyEncoderOwn b s.sending_ek) (reloc_uc_eks_ct1r b s.uc)

private theorem reloc_ch_eks_ct1r {F : ShaCompress} (b : BitVec 64 → Nat → SepProp) (s) :
    Relocatable 0x1f8 (fun p => ChunkedEkSentCt1ReceivedOwn (F := F) b p .full s) :=
  reloc_bound2 (reloc_uc_eks_ct1r b s.uc) (relocatable_polyDecoderOwn b s.receiving_ct2)

private theorem reloc_ch_ekr_ct1s {F : ShaCompress} (b : BitVec 64 → Nat → SepProp) (s) :
    Relocatable 0x210 (fun p => ChunkedEkReceivedCt1SampledOwn (F := F) b p .full s) :=
  reloc_bound2 (relocatable_polyEncoderOwn b s.sending_ct1) (reloc_uc_ct1s_ekr b s.uc)

private theorem reloc_ch_ct2s {F : ShaCompress} (b : BitVec 64 → Nat → SepProp) (s) :
    Relocatable 0x1c8 (fun p => ChunkedCt2SampledOwn (F := F) b p .full s) :=
  reloc_bound2 (relocatable_polyEncoderOwn b s.sending_ct2) (reloc_uc_ct2s b s.uc)

private theorem tagged_arm_word0 (k m : Nat) (tag : BitVec 64) (ot : BitVec 64)
    {Body : BitVec 64 → SepProp} (ptr : BitVec 64)
    (htag : tag ≠ vecNoneNicheWord)
    (hkm : k + m = 920)
    (hot : 8#64 + BitVec.ofNat 64 k = ot)
    (hrel : Relocatable k Body) :
    (∃ₛ tail : List (BitVec 8),
      ⌜ptr.toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail.length = m⌝ ∗
      ptsToU64 ptr .full tag ∗
      Body (ptr + 8#64) ∗
      ptsTo (ptr + ot) .full tail) ⊢
    ∃ₛ (w0 : BitVec 64) (bsTail : List (BitVec 8)) (H : SepProp),
      ⌜ptr.toNat + 0x3a0 ≤ 2 ^ 64 ∧ w0 ≠ vecNoneNicheWord ∧ bsTail.length = 920 ∧
        (∀ dst : BitVec 64, dst.toNat + 0x3a0 ≤ 2 ^ 64 →
          (ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bsTail ∗ H) ⊢
          (∃ₛ tail : List (BitVec 8),
            ⌜dst.toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail.length = m⌝ ∗
            ptsToU64 dst .full tag ∗ Body (dst + 8#64) ∗ ptsTo (dst + ot) .full tail))⌝ ∗
      ptsToU64 ptr .full w0 ∗ ptsTo (ptr + 8#64) .full bsTail ∗ H := by
  apply sepExists_elim; intro tail
  apply pure_sepConj_elim_left; rintro ⟨hbnd, htail⟩
  have hrel920 : Relocatable (k + m) (fun q =>
      Body q ∗ ptsTo (q + BitVec.ofNat 64 k) .full tail) :=
    Relocatable.seq hrel (relocatable_ptsTo tail htail)
  rw [hkm] at hrel920
  have ha_ptr : (ptr + 8#64) + BitVec.ofNat 64 k = ptr + ot := by
    rw [BitVec.add_assoc, hot]
  have hstep := hrel920 (ptr + 8#64) (add_ofNat_bound (n1 := 8) (n2 := 920) hbnd)
  dsimp only [] at hstep
  rw [ha_ptr] at hstep
  refine Entails.trans (sepConj_mono Entails.rfl hstep) ?_
  rw [sepConj_comm, sepExists_sepConj_left]; apply sepExists_elim; intro bsTail
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro H
  let φ := bsTail.length = 920 ∧
    ∀ dst : BitVec 64, dst.toNat + 920 ≤ 2 ^ 64 →
      (ptsTo dst .full bsTail ∗ H) ⊢ (Body dst ∗ ptsTo (dst + BitVec.ofNat 64 k) .full tail)
  refine Entails.trans (by sep_perm :
    ((⌜φ⌝ ∗ ptsTo (ptr + 8#64) .full bsTail ∗ H) ∗ ptsToU64 ptr .full tag) ⊢
    ⌜φ⌝ ∗ (ptsToU64 ptr .full tag ∗ ptsTo (ptr + 8#64) .full bsTail ∗ H)) ?_
  apply pure_sepConj_elim_left; rintro ⟨hlen, hrec⟩
  apply Entails.trans _ (sepExists_intro _ tag)
  apply Entails.trans _ (sepExists_intro _ bsTail)
  apply Entails.trans _ (sepExists_intro _ H)
  refine pure_intro_left ⟨hbnd, htag, hlen, fun dst hdst => ?_⟩
  have ha_dst : (dst + 8#64) + BitVec.ofNat 64 k = dst + ot := by
    rw [BitVec.add_assoc, hot]
  have hrec_d := hrec (dst + 8#64) (add_ofNat_bound (n1 := 8) (n2 := 920) hdst)
  rw [ha_dst] at hrec_d
  refine Entails.trans (sepConj_mono Entails.rfl hrec_d) ?_
  apply Entails.trans _ (sepExists_intro _ tail)
  exact pure_intro_left ⟨hdst, htail⟩

private theorem ct1Sampled_arm_word0 {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (tag : BitVec 64) {Slice : BitVec 64 → SepProp} (idx : BitVec 32)
    (pad1 : List (BitVec 8)) {uc} {dec}
    {Out : BitVec 64 → SepProp}
    (hbnd : ptr.toNat + 0x3a0 ≤ 2 ^ 64)
    (htag : tag ≠ vecNoneNicheWord)
    (hpad1 : pad1.length = 4)
    (hslice : Relocatable 384 Slice)
    (huc : Relocatable 128 (fun p => UnchunkedCt1SentOwn (F := F) block p .full uc))
    (hdec : Relocatable 400 (fun p => PolyDecoderOwn block p .full dec))
    (hOut : ∀ dst, dst.toNat + 0x3a0 ≤ 2 ^ 64 →
      (ptsToU64 dst .full tag ∗ Slice (dst + 8#64) ∗
        ptsToU32 (dst + 0x188#64) .full idx ∗ ptsTo (dst + 0x18c#64) .full pad1 ∗
        UnchunkedCt1SentOwn (F := F) block (dst + 0x190#64) .full uc ∗
        PolyDecoderOwn block (dst + 0x210#64) .full dec) ⊢ Out dst) :
    (ptsToU64 ptr .full tag ∗
      ((((Slice (ptr + 8#64) ∗ ptsToU32 (ptr + 0x188#64) .full idx) ∗
        ptsTo (ptr + 0x18c#64) .full pad1) ∗
        UnchunkedCt1SentOwn (F := F) block (ptr + 0x190#64) .full uc) ∗
        PolyDecoderOwn block (ptr + 0x210#64) .full dec)) ⊢
    ∃ₛ (w0 : BitVec 64) (bsTail : List (BitVec 8)) (H : SepProp),
      ⌜ptr.toNat + 0x3a0 ≤ 2 ^ 64 ∧ w0 ≠ vecNoneNicheWord ∧ bsTail.length = 920 ∧
        (∀ dst : BitVec 64, dst.toNat + 0x3a0 ≤ 2 ^ 64 →
          (ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bsTail ∗ H) ⊢ Out dst)⌝ ∗
      ptsToU64 ptr .full w0 ∗ ptsTo (ptr + 8#64) .full bsTail ∗ H := by
  let Tail920 : BitVec 64 → SepProp := fun q =>
    (((Slice q ∗ ptsToU32 (q + 384#64) .full idx) ∗ ptsTo (q + 388#64) .full pad1) ∗
      UnchunkedCt1SentOwn (F := F) block (q + 392#64) .full uc) ∗
      PolyDecoderOwn block (q + 520#64) .full dec
  have hrel920 : Relocatable 920 Tail920 :=
    Relocatable.seq
      (Relocatable.seq
        (Relocatable.seq (Relocatable.seq hslice (relocatable_ptsToU32 idx))
          (relocatable_ptsTo pad1 hpad1))
        huc)
      hdec
  have hat : ∀ p : BitVec 64,
      Tail920 (p + 8#64) =
      ((((Slice (p + 8#64) ∗ ptsToU32 (p + 0x188#64) .full idx) ∗
        ptsTo (p + 0x18c#64) .full pad1) ∗
        UnchunkedCt1SentOwn (F := F) block (p + 0x190#64) .full uc) ∗
        PolyDecoderOwn block (p + 0x210#64) .full dec) := fun p => by
    dsimp only [Tail920]; simp only [BitVec.add_assoc]; rfl
  have hstep := hrel920 (ptr + 8#64) (add_ofNat_bound (n1 := 8) (n2 := 920) hbnd)
  rw [hat ptr] at hstep
  refine Entails.trans (sepConj_mono Entails.rfl hstep) ?_
  rw [sepConj_comm, sepExists_sepConj_left]; apply sepExists_elim; intro bsTail
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro H
  let φ := bsTail.length = 920 ∧
    ∀ dst : BitVec 64, dst.toNat + 920 ≤ 2 ^ 64 → (ptsTo dst .full bsTail ∗ H) ⊢ Tail920 dst
  refine Entails.trans (by sep_perm :
    ((⌜φ⌝ ∗ ptsTo (ptr + 8#64) .full bsTail ∗ H) ∗ ptsToU64 ptr .full tag) ⊢
    ⌜φ⌝ ∗ (ptsToU64 ptr .full tag ∗ ptsTo (ptr + 8#64) .full bsTail ∗ H)) ?_
  apply pure_sepConj_elim_left; rintro ⟨hlen, hrec⟩
  apply Entails.trans _ (sepExists_intro _ tag)
  apply Entails.trans _ (sepExists_intro _ bsTail)
  apply Entails.trans _ (sepExists_intro _ H)
  refine pure_intro_left ⟨hbnd, htag, hlen, fun dst hdst => ?_⟩
  have hrec_d := hrec (dst + 8#64) (add_ofNat_bound (n1 := 8) (n2 := 920) hdst)
  rw [hat dst] at hrec_d
  refine Entails.trans (sepConj_mono Entails.rfl hrec_d) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToU64 dst .full tag ∗ Slice (dst + 8#64) ∗
    ptsToU32 (dst + 0x188#64) .full idx ∗ ptsTo (dst + 0x18c#64) .full pad1 ∗
    UnchunkedCt1SentOwn (F := F) block (dst + 0x190#64) .full uc ∗
    PolyDecoderOwn block (dst + 0x210#64) .full dec) ?_
  exact hOut dst hdst

theorem statesOwn_unpack_word0 {F : ShaCompress} (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (st : States spqrPolyApi (spqrAuthApi F)) :
    StatesOwn block ptr .full st ⊢
      ∃ₛ (w0 : BitVec 64) (bsTail : List (BitVec 8)) (H : SepProp),
        ⌜ptr.toNat + 0x3a0 ≤ 2 ^ 64 ∧ w0 ≠ vecNoneNicheWord ∧ bsTail.length = 920 ∧
          (∀ dst : BitVec 64, dst.toNat + 0x3a0 ≤ 2 ^ 64 →
            (ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bsTail ∗ H) ⊢
              StatesOwn block dst .full st)⌝ ∗
        ptsToU64 ptr .full w0 ∗ ptsTo (ptr + 8#64) .full bsTail ∗ H := by
  cases st with
  | keysUnsampled s =>
    exact tagged_arm_word0 0x38 864 2#64 0x40#64 ptr (by decide) rfl rfl (reloc_uc_ku block s.uc)
  | keysSampled s =>
    have h := Relocatable.seq (relocatable_polyEncoderOwn block s.sending_hdr) (reloc_uc_hs block s.uc)
    have h' := tagged_arm_word0 (0x190 + 0x68) 416 3#64 0x200#64 ptr (by decide) rfl rfl h
    have ha : (8#64 : BitVec 64) + BitVec.ofNat 64 0x190 = 0x198#64 := rfl
    simpa only [StatesOwn, sepConj_assoc, BitVec.add_assoc, ha] using h'
  | headerSent s =>
    exact tagged_arm_word0 0x370 40 4#64 0x378#64 ptr (by decide) rfl rfl (reloc_ch_hs block s)
  | ct1Received s =>
    exact tagged_arm_word0 0x1f8 416 5#64 0x200#64 ptr (by decide) rfl rfl (reloc_ch_ct1r block s)
  | ekSentCt1Received s =>
    exact tagged_arm_word0 0x1f8 416 6#64 0x200#64 ptr (by decide) rfl rfl (reloc_ch_eks_ct1r block s)
  | noHeaderReceived s =>
    have h := Relocatable.seq (reloc_uc_nhr block s.uc) (relocatable_polyDecoderOwn block s.receiving_hdr)
    have h' := tagged_arm_word0 (0x38 + 0x190) 464 7#64 0x1d0#64 ptr (by decide) rfl rfl h
    have ha : (8#64 : BitVec 64) + BitVec.ofNat 64 0x38 = 0x40#64 := rfl
    simpa only [StatesOwn, sepConj_assoc, BitVec.add_assoc, ha] using h'
  | headerReceived s =>
    have h := Relocatable.seq (reloc_uc_hr block s.uc) (relocatable_polyDecoderOwn block s.receiving_ek)
    have h' := tagged_arm_word0 (0x50 + 0x190) 440 8#64 0x1e8#64 ptr (by decide) rfl rfl h
    have ha : (8#64 : BitVec 64) + BitVec.ofNat 64 0x50 = 0x58#64 := rfl
    simpa only [StatesOwn, sepConj_assoc, BitVec.add_assoc, ha] using h'
  | ekReceivedCt1Sampled s =>
    exact tagged_arm_word0 0x210 392 10#64 0x218#64 ptr (by decide) rfl rfl (reloc_ch_ekr_ct1s block s)
  | ct1Acknowledged s =>
    have h := Relocatable.seq (reloc_uc_ct1s block s.uc) (relocatable_polyDecoderOwn block s.receiving_ek)
    have h' := tagged_arm_word0 (0x80 + 0x190) 392 11#64 0x218#64 ptr (by decide) rfl rfl h
    have ha : (8#64 : BitVec 64) + BitVec.ofNat 64 0x80 = 0x88#64 := rfl
    simpa only [StatesOwn, sepConj_assoc, BitVec.add_assoc, ha] using h'
  | ct2Sampled s =>
    exact tagged_arm_word0 0x1c8 464 12#64 0x1d0#64 ptr (by decide) rfl rfl (reloc_ch_ct2s block s)
  | ct1Sampled s =>
    unfold StatesOwn PolyEncoderTag64Own
    apply pure_sepConj_elim_left; intro hbnd
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro pad1
    cases hs : s.sending_ct1.s with
    | points pts =>
      simp only []
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜ptr.toNat + 0x190 ≤ 2 ^ 64 ∧ pad1.length = 4⌝ ∗ ⌜pts.length = 16⌝ ∗
          (ptsToU64 ptr .full 0#64 ∗
            ((((PointSliceOwn block (ptr + 8#64) .full pts ∗
              ptsToU32 (ptr + 0x188#64) .full s.sending_ct1.idx) ∗
              ptsTo (ptr + 0x18c#64) .full pad1) ∗
              UnchunkedCt1SentOwn block (ptr + 0x190#64) .full s.uc) ∗
              PolyDecoderOwn block (ptr + 0x210#64) .full s.receiving_ek))) ?_
      apply pure_sepConj_elim_left; rintro ⟨_, hpad1⟩
      apply pure_sepConj_elim_left; intro hpts
      have hslice := relocatable_pointSliceOwn block pts; rw [hpts] at hslice
      exact ct1Sampled_arm_word0 block ptr 0#64 s.sending_ct1.idx pad1
        hbnd (by decide) hpad1 hslice (reloc_uc_ct1s block s.uc)
        (relocatable_polyDecoderOwn block s.receiving_ek) fun dst hdst => by
          refine pure_sepConj_intro_left hdst ?_
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsToU32 (dst + 0x188#64) .full s.sending_ct1.idx ∗
              ptsTo (dst + 0x18c#64) .full pad1 ∗
              (ptsToU64 dst .full 0#64 ∗ PointSliceOwn block (dst + 8#64) .full pts)) ∗
            UnchunkedCt1SentOwn block (dst + 0x190#64) .full s.uc ∗
            PolyDecoderOwn block (dst + 0x210#64) .full s.receiving_ek) ?_
          refine sepConj_mono ?_ Entails.rfl
          simp only [hs]
          apply Entails.trans _ (sepExists_intro _ pad1)
          refine pure_sepConj_intro_left ⟨by omega, hpad1⟩ ?_
          exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (pure_intro_left hpts))
    | polys ps =>
      simp only []
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜ptr.toNat + 0x190 ≤ 2 ^ 64 ∧ pad1.length = 4⌝ ∗ ⌜ps.length = 16⌝ ∗
          (ptsToU64 ptr .full 1#64 ∗
            ((((PolySliceOwn block (ptr + 8#64) .full ps ∗
              ptsToU32 (ptr + 0x188#64) .full s.sending_ct1.idx) ∗
              ptsTo (ptr + 0x18c#64) .full pad1) ∗
              UnchunkedCt1SentOwn block (ptr + 0x190#64) .full s.uc) ∗
              PolyDecoderOwn block (ptr + 0x210#64) .full s.receiving_ek))) ?_
      apply pure_sepConj_elim_left; rintro ⟨_, hpad1⟩
      apply pure_sepConj_elim_left; intro hps
      have hslice := relocatable_polySliceOwn block ps; rw [hps] at hslice
      exact ct1Sampled_arm_word0 block ptr 1#64 s.sending_ct1.idx pad1
        hbnd (by decide) hpad1 hslice (reloc_uc_ct1s block s.uc)
        (relocatable_polyDecoderOwn block s.receiving_ek) fun dst hdst => by
          refine pure_sepConj_intro_left hdst ?_
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsToU32 (dst + 0x188#64) .full s.sending_ct1.idx ∗
              ptsTo (dst + 0x18c#64) .full pad1 ∗
              (ptsToU64 dst .full 1#64 ∗ PolySliceOwn block (dst + 8#64) .full ps)) ∗
            UnchunkedCt1SentOwn block (dst + 0x190#64) .full s.uc ∗
            PolyDecoderOwn block (dst + 0x210#64) .full s.receiving_ek) ?_
          refine sepConj_mono ?_ Entails.rfl
          simp only [hs]
          apply Entails.trans _ (sepExists_intro _ pad1)
          refine pure_sepConj_intro_left ⟨by omega, hpad1⟩ ?_
          exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (pure_intro_left hps))

end LibsignalBinary.Proofs.Spqr.TopApiV1Reloc
