/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.TopApiJoin -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.TopApiRelocBase

/-!
# SPQR v1.6.0 `spqr::recv` Word-0 Niche Inspection & `RecvRelocFacts` (`TopApiReloc`)

Proves the `-3` niche word-0 decomposition `optPqInner_unpack_word0` for `OptPqRatchetInnerPBOwn`
and assembles `recvRelocFacts_ok` (`RecvRelocFacts F block`) in **Export 32** (`spqr::recv`) of
([LibsignalBinary](../../../README.md)).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.TopApiReloc

open Arm64
open AtomSep (
  SepProp Dfrac Entails emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  sepConj_mono sepExists_intro sepExists_elim pure_sepConj_elim_left
)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (V1State PqRatchetState)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus2Word nicheMinus3Word
  OptProtoAuthenticatorOwn OptPolyEncoderPBOwn OptPolyDecoderPBOwn
  UnchunkedCt1SentPBOwn OptUnchunkedCt1SentPBOwn
  ChunkedCt1SampledPBOwn V1StatePBOwn OptPqRatchetInnerPBOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  Relocatable add_ofNat_bound
  relocatable_ptsTo relocatable_ptsToU32 relocatable_ptsToU64 relocatable_spqrByteVecOwn
)
open LibsignalBinary.Proofs.Spqr.TopApiRelocBase (
  pure_intro_left reloc_bound_and_pure reloc_seq2 reloc_seq3 reloc_seq4 reloc_seq5 reloc_seq8
  reloc_tagged_tail reloc_tagged2_tail
  reloc_spqrErrorOwn reloc_optVersionNegotiationPB reloc_optChainPB
  reloc_optProtoAuth reloc_optPolyEncoderPB reloc_optPolyDecoderPB
  reloc_chunkedKeysUnsampledPB reloc_chunkedKeysSampledPB reloc_chunkedHeaderSentPB
  reloc_chunkedCt1ReceivedPB reloc_chunkedEkSentCt1ReceivedPB reloc_chunkedNoHeaderReceivedPB
  reloc_chunkedHeaderReceivedPB reloc_chunkedEkReceivedCt1SampledPB
  reloc_chunkedCt1AcknowledgedPB reloc_chunkedCt2SampledPB
  reloc_v1StatePB reloc_optPqRatchetInnerPB reloc_pqRatchetStatePB
)
open LibsignalBinary.Proofs.Spqr.TopApiJoin (RecvRelocFacts)

private def Word0Split (P : BitVec 64 → SepProp) : Prop :=
  ∀ ptr : BitVec 64, ptr.toNat + 0xe0 ≤ 2 ^ 64 →
    P ptr ⊢
      ∃ₛ (w0 : BitVec 64) (bsTail : List (BitVec 8)) (H : SepProp),
        ⌜bsTail.length = 216 ∧ w0 ≠ nicheMinus3Word ∧
          (∀ dst : BitVec 64, dst.toNat + 0xe0 ≤ 2 ^ 64 →
            (ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bsTail ∗ H) ⊢ P dst)⌝ ∗
        ptsToU64 ptr .full w0 ∗ ptsTo (ptr + 8#64) .full bsTail ∗ H

private theorem word0Split_congr {P Q : BitVec 64 → SepProp}
    (hPQ : ∀ p, p.toNat + 0xe0 ≤ 2 ^ 64 → (P p ⊢ Q p) ∧ (Q p ⊢ P p))
    (hP : Word0Split P) :
    Word0Split Q := by
  intro ptr hptr
  refine Entails.trans (hPQ ptr hptr).2 (Entails.trans (hP ptr hptr) ?_)
  apply sepExists_elim; intro w0
  apply sepExists_elim; intro bsTail
  apply sepExists_elim; intro H
  apply pure_sepConj_elim_left; rintro ⟨hlen, hne, hrec⟩
  apply Entails.trans _ (sepExists_intro _ w0)
  apply Entails.trans _ (sepExists_intro _ bsTail)
  apply Entails.trans _ (sepExists_intro _ H)
  exact pure_intro_left ⟨hlen, hne, fun dst hdst =>
    Entails.trans (hrec dst hdst) (hPQ dst hdst).1⟩

private theorem word0Split_sepExists {α : Type} {P : α → BitVec 64 → SepProp}
    (hP : ∀ x, Word0Split (P x)) :
    Word0Split (fun p => ∃ₛ x : α, P x p) := by
  intro ptr hptr
  apply sepExists_elim; intro x
  refine Entails.trans (hP x ptr hptr) ?_
  apply sepExists_elim; intro w0
  apply sepExists_elim; intro bsTail
  apply sepExists_elim; intro H
  apply pure_sepConj_elim_left; rintro ⟨hlen, hne, hrec⟩
  apply Entails.trans _ (sepExists_intro _ w0)
  apply Entails.trans _ (sepExists_intro _ bsTail)
  apply Entails.trans _ (sepExists_intro _ H)
  exact pure_intro_left ⟨hlen, hne, fun dst hdst =>
    Entails.trans (hrec dst hdst) (sepExists_intro (fun y => P y dst) x)⟩

private theorem word0Split_bound_and_pure {φ : Prop} {P : BitVec 64 → SepProp}
    (hP : φ → Word0Split P) :
    Word0Split (fun p => ⌜p.toNat + 0xe0 ≤ 2 ^ 64 ∧ φ⌝ ∗ P p) := by
  intro ptr hptr
  apply pure_sepConj_elim_left; rintro ⟨_, hφ⟩
  refine Entails.trans (hP hφ ptr hptr) ?_
  apply sepExists_elim; intro w0
  apply sepExists_elim; intro bsTail
  apply sepExists_elim; intro H
  apply pure_sepConj_elim_left; rintro ⟨hlen, hne, hrec⟩
  apply Entails.trans _ (sepExists_intro _ w0)
  apply Entails.trans _ (sepExists_intro _ bsTail)
  apply Entails.trans _ (sepExists_intro _ H)
  exact pure_intro_left ⟨hlen, hne, fun dst hdst =>
    Entails.trans (hrec dst hdst) (pure_intro_left ⟨hdst, hφ⟩)⟩

private theorem word0Split_head_tail (w0 : BitVec 64) {Q : BitVec 64 → SepProp}
    (hne : w0 ≠ nicheMinus3Word) (hQ : Relocatable 216 Q) :
    Word0Split (fun p => ptsToU64 p .full w0 ∗ Q (p + 8#64)) := by
  intro ptr hptr
  have hq : (ptr + 8#64).toNat + 216 ≤ 2 ^ 64 := add_ofNat_bound hptr
  refine Entails.trans (sepConj_mono Entails.rfl (hQ (ptr + 8#64) hq)) ?_
  rw [AtomSep.sepConj_comm, AtomSep.sepExists_sepConj_left]
  apply sepExists_elim; intro bsTail
  rw [AtomSep.sepExists_sepConj_left]
  apply sepExists_elim; intro H
  let φ := bsTail.length = 216 ∧
    ∀ q : BitVec 64, q.toNat + 216 ≤ 2 ^ 64 → (ptsTo q .full bsTail ∗ H) ⊢ Q q
  refine Entails.trans (by sep_perm :
    ((⌜φ⌝ ∗ ptsTo (ptr + 8#64) .full bsTail ∗ H) ∗ ptsToU64 ptr .full w0) ⊢
      ⌜φ⌝ ∗ (ptsToU64 ptr .full w0 ∗ ptsTo (ptr + 8#64) .full bsTail ∗ H)) ?_
  apply pure_sepConj_elim_left; rintro ⟨hlen, hrecQ⟩
  apply Entails.trans _ (sepExists_intro _ w0)
  apply Entails.trans _ (sepExists_intro _ bsTail)
  apply Entails.trans _ (sepExists_intro _ H)
  refine pure_intro_left ⟨hlen, hne, fun dst hdst => ?_⟩
  exact sepConj_mono Entails.rfl (hrecQ (dst + 8#64) (add_ofNat_bound hdst))

private theorem word0Split_tagged {nPay : Nat} {offTail : BitVec 64} {Pay : BitVec 64 → SepProp}
    (tag : BitVec 64) (tailLen : Nat) (hne : tag ≠ nicheMinus3Word)
    (hPay : Relocatable nPay Pay)
    (hsz : nPay + tailLen = 216 := by decide)
    (hoff : 8#64 + BitVec.ofNat 64 nPay = offTail := by decide) :
    Word0Split (fun p =>
      ∃ₛ tail : List (BitVec 8),
        ⌜p.toNat + 0xe0 ≤ 2 ^ 64 ∧ tail.length = tailLen⌝ ∗
        ptsToU64 p .full tag ∗
        Pay (p + 8#64) ∗
        ptsTo (p + offTail) .full tail) := by
  refine word0Split_sepExists fun tail => word0Split_bound_and_pure fun hlen => ?_
  have hQ : Relocatable 216 (fun q => Pay q ∗ ptsTo (q + BitVec.ofNat 64 nPay) .full tail) :=
    reloc_seq2 hPay (relocatable_ptsTo tail hlen) hsz rfl
  have hwt := word0Split_head_tail tag hne hQ
  simpa only [BitVec.add_assoc, hoff] using hwt

private theorem cap_word_ne_nicheMinus3 {cap : Nat} (hcap : cap < 2 ^ 63) :
    BitVec.ofNat 64 cap ≠ nicheMinus3Word := by
  intro heq
  have hnat := congrArg BitVec.toNat heq
  have hlt64 : cap < 2 ^ 64 := by omega
  simp only [nicheMinus3Word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at hnat
  omega

private theorem word0Split_ct1SampledPB (block : BitVec 64 → Nat → SepProp)
    (v : V1State.Chunked.Ct1Sampled) :
    Word0Split (fun p => ChunkedCt1SampledPBOwn block p .full v) := by
  cases huc : v.uc with
  | none =>
    have hcore : Word0Split (fun p =>
        ∃ₛ tail : List (BitVec 8),
          ⌜p.toNat + 0xe0 ≤ 2 ^ 64 ∧ tail.length = 120⌝ ∗
          ptsToU64 p .full vecNoneNicheWord ∗
          ptsTo (p + 8#64) .full tail ∗
          OptPolyEncoderPBOwn block (p + 0x80#64) .full v.sendingCt1 ∗
          OptPolyDecoderPBOwn block (p + 0xb8#64) .full v.receivingEk) := by
      refine word0Split_sepExists fun tail => word0Split_bound_and_pure fun hlen => ?_
      have h216 : Relocatable 216 (fun q =>
          ptsTo q .full tail ∗
          OptPolyEncoderPBOwn block (q + 120#64) .full v.sendingCt1 ∗
          OptPolyDecoderPBOwn block (q + 176#64) .full v.receivingEk) :=
        reloc_seq3 (relocatable_ptsTo tail hlen)
          (reloc_optPolyEncoderPB block v.sendingCt1)
          (reloc_optPolyDecoderPB block v.receivingEk)
      have h128 : (8#64 : BitVec 64) + 120#64 = 0x80#64 := by decide
      have h184 : (8#64 : BitVec 64) + 176#64 = 0xb8#64 := by decide
      simpa only [BitVec.add_assoc, h128, h184] using
        word0Split_head_tail vecNoneNicheWord (by decide) h216
    refine word0Split_congr (fun p hp => ⟨?_, ?_⟩) hcore
    · apply sepExists_elim; intro tail
      apply pure_sepConj_elim_left; rintro ⟨_, hlen⟩
      unfold ChunkedCt1SampledPBOwn OptUnchunkedCt1SentPBOwn
      simp only [huc]
      refine Entails.trans ?_ (pure_intro_left hp)
      have hopt : p.toNat + 0x80 ≤ 2 ^ 64 ∧ tail.length = 120 := ⟨by omega, hlen⟩
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full tail) ∗
        (OptPolyEncoderPBOwn block (p + 0x80#64) .full v.sendingCt1 ∗
          OptPolyDecoderPBOwn block (p + 0xb8#64) .full v.receivingEk)) ?_
      exact sepConj_mono
        (Entails.trans (pure_intro_left hopt)
          (sepExists_intro
            (fun t =>
              ⌜p.toNat + 0x80 ≤ 2 ^ 64 ∧ t.length = 120⌝ ∗
                ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full t)
            tail))
        Entails.rfl
    · unfold ChunkedCt1SampledPBOwn OptUnchunkedCt1SentPBOwn
      simp only [huc]
      apply pure_sepConj_elim_left; intro _
      rw [AtomSep.sepExists_sepConj_left]
      apply sepExists_elim; intro tail
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜p.toNat + 0x80 ≤ 2 ^ 64 ∧ tail.length = 120⌝ ∗
        (ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full tail ∗
          OptPolyEncoderPBOwn block (p + 0x80#64) .full v.sendingCt1 ∗
          OptPolyDecoderPBOwn block (p + 0xb8#64) .full v.receivingEk)) ?_
      apply pure_sepConj_elim_left; rintro ⟨_, hlen⟩
      apply Entails.trans _ (sepExists_intro _ tail)
      exact pure_intro_left ⟨hp, hlen⟩
  | some u =>
    let Rhdr (cap : Nat) (bufPtr : BitVec 64) : SepProp :=
      if cap = 0 then emp
      else ptsTo bufPtr .full u.hdr ∗
        (if Dfrac.full = .full then
           ptsToUninit (bufPtr + BitVec.ofNat 64 u.hdr.length) (cap - u.hdr.length) ∗
           block bufPtr cap
         else emp)
    let φhdr (cap : Nat) (bufPtr : BitVec 64) : Prop :=
      u.hdr.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64
    have hcore : Word0Split (fun p =>
        ∃ₛ (cap : Nat) (bufPtr : BitVec 64),
          ⌜p.toNat + 0xe0 ≤ 2 ^ 64 ∧ φhdr cap bufPtr⌝ ∗
          ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (p + 8#64) .full bufPtr ∗
          ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 u.hdr.length) ∗
          Rhdr cap bufPtr ∗
          SpqrByteVecOwn block (p + 0x18#64) .full u.es ∗
          SpqrByteVecOwn block (p + 0x30#64) .full u.ct1 ∗
          OptProtoAuthenticatorOwn block (p + 0x48#64) .full u.auth ∗
          ptsToU64 (p + 0x78#64) .full u.epoch ∗
          OptPolyEncoderPBOwn block (p + 0x80#64) .full v.sendingCt1 ∗
          OptPolyDecoderPBOwn block (p + 0xb8#64) .full v.receivingEk) := by
      refine word0Split_sepExists fun cap => word0Split_sepExists fun bufPtr =>
        word0Split_bound_and_pure fun ⟨_, hcap, _, _⟩ => ?_
      have h216 : Relocatable 216 (fun q =>
          ptsToU64 q .full bufPtr ∗
          ptsToU64 (q + 8#64) .full (BitVec.ofNat 64 u.hdr.length) ∗
          Rhdr cap bufPtr ∗
          SpqrByteVecOwn block (q + 16#64) .full u.es ∗
          SpqrByteVecOwn block (q + 40#64) .full u.ct1 ∗
          OptProtoAuthenticatorOwn block (q + 64#64) .full u.auth ∗
          ptsToU64 (q + 112#64) .full u.epoch ∗
          OptPolyEncoderPBOwn block (q + 120#64) .full v.sendingCt1 ∗
          OptPolyDecoderPBOwn block (q + 176#64) .full v.receivingEk) :=
        Relocatable.congr (fun _ _ => ⟨by sep_perm, by sep_perm⟩)
          (reloc_seq8 (sz := 216) (o1 := 8#64) (o2 := 16#64) (o3 := 40#64)
            (o4 := 64#64) (o5 := 112#64) (o6 := 120#64) (o7 := 176#64)
            (relocatable_ptsToU64 bufPtr)
            (Relocatable.frame_const (Rhdr cap bufPtr)
              (relocatable_ptsToU64 (BitVec.ofNat 64 u.hdr.length)))
            (relocatable_spqrByteVecOwn block u.es)
            (relocatable_spqrByteVecOwn block u.ct1)
            (reloc_optProtoAuth block u.auth)
            (relocatable_ptsToU64 u.epoch)
            (reloc_optPolyEncoderPB block v.sendingCt1)
            (reloc_optPolyDecoderPB block v.receivingEk))
      simpa only [BitVec.add_assoc,
        (by decide : (8#64 : BitVec 64) + 8#64 = 16#64),
        (by decide : (8#64 : BitVec 64) + 16#64 = 0x18#64),
        (by decide : (8#64 : BitVec 64) + 40#64 = 0x30#64),
        (by decide : (8#64 : BitVec 64) + 64#64 = 0x48#64),
        (by decide : (8#64 : BitVec 64) + 112#64 = 0x78#64),
        (by decide : (8#64 : BitVec 64) + 120#64 = 0x80#64),
        (by decide : (8#64 : BitVec 64) + 176#64 = 0xb8#64)] using
        word0Split_head_tail (BitVec.ofNat 64 cap) (cap_word_ne_nicheMinus3 hcap) h216
    refine word0Split_congr (fun p hp => ⟨?_, ?_⟩) hcore
    · apply sepExists_elim; intro cap
      apply sepExists_elim; intro bufPtr
      apply pure_sepConj_elim_left; rintro ⟨_, hφ⟩
      unfold ChunkedCt1SampledPBOwn OptUnchunkedCt1SentPBOwn UnchunkedCt1SentPBOwn
      simp only [huc]
      have hp128 : p.toNat + 0x80 ≤ 2 ^ 64 := by omega
      have hp24 : p.toNat + 24 ≤ 2 ^ 64 := by omega
      refine Entails.trans ?_ (pure_intro_left hp)
      refine Entails.trans (by sep_perm : _ ⊢
        ((ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
            ptsToU64 (p + 8#64) .full bufPtr ∗
            ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 u.hdr.length) ∗
            Rhdr cap bufPtr) ∗
          (SpqrByteVecOwn block (p + 0x18#64) .full u.es ∗
            SpqrByteVecOwn block (p + 0x30#64) .full u.ct1 ∗
            OptProtoAuthenticatorOwn block (p + 0x48#64) .full u.auth ∗
            ptsToU64 (p + 0x78#64) .full u.epoch)) ∗
        (OptPolyEncoderPBOwn block (p + 0x80#64) .full v.sendingCt1 ∗
          OptPolyDecoderPBOwn block (p + 0xb8#64) .full v.receivingEk)) ?_
      refine sepConj_mono ?_ Entails.rfl
      refine Entails.trans ?_ (pure_intro_left hp128)
      refine sepConj_mono ?_ Entails.rfl
      unfold SpqrByteVecOwn
      have hvec :
          p.toNat + 24 ≤ 2 ^ 64 ∧ u.hdr.length ≤ cap ∧ cap < 2 ^ 63 ∧
            bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64 :=
        ⟨hp24, hφ.1, hφ.2.1, hφ.2.2.1, hφ.2.2.2⟩
      apply Entails.trans _ (sepExists_intro _ cap)
      apply Entails.trans _ (sepExists_intro _ bufPtr)
      exact pure_intro_left hvec
    · unfold ChunkedCt1SampledPBOwn OptUnchunkedCt1SentPBOwn UnchunkedCt1SentPBOwn
      simp only [huc]
      apply pure_sepConj_elim_left; intro _
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜p.toNat + 0x80 ≤ 2 ^ 64⌝ ∗
        (SpqrByteVecOwn block p .full u.hdr ∗
          (SpqrByteVecOwn block (p + 0x18#64) .full u.es ∗
            SpqrByteVecOwn block (p + 0x30#64) .full u.ct1 ∗
            OptProtoAuthenticatorOwn block (p + 0x48#64) .full u.auth ∗
            ptsToU64 (p + 0x78#64) .full u.epoch ∗
            OptPolyEncoderPBOwn block (p + 0x80#64) .full v.sendingCt1 ∗
            OptPolyDecoderPBOwn block (p + 0xb8#64) .full v.receivingEk))) ?_
      apply pure_sepConj_elim_left; intro _
      change
        (∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
          ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ u.hdr.length ≤ cap ∧ cap < 2 ^ 63 ∧
            bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
          ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (p + 8#64) .full bufPtr ∗
          ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 u.hdr.length) ∗
          Rhdr cap bufPtr) ∗
        (SpqrByteVecOwn block (p + 0x18#64) .full u.es ∗
          SpqrByteVecOwn block (p + 0x30#64) .full u.ct1 ∗
          OptProtoAuthenticatorOwn block (p + 0x48#64) .full u.auth ∗
          ptsToU64 (p + 0x78#64) .full u.epoch ∗
          OptPolyEncoderPBOwn block (p + 0x80#64) .full v.sendingCt1 ∗
          OptPolyDecoderPBOwn block (p + 0xb8#64) .full v.receivingEk) ⊢ _
      rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro cap
      rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro bufPtr
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ u.hdr.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (p + 8#64) .full bufPtr ∗
          ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 u.hdr.length) ∗
          Rhdr cap bufPtr ∗
          SpqrByteVecOwn block (p + 0x18#64) .full u.es ∗
          SpqrByteVecOwn block (p + 0x30#64) .full u.ct1 ∗
          OptProtoAuthenticatorOwn block (p + 0x48#64) .full u.auth ∗
          ptsToU64 (p + 0x78#64) .full u.epoch ∗
          OptPolyEncoderPBOwn block (p + 0x80#64) .full v.sendingCt1 ∗
          OptPolyDecoderPBOwn block (p + 0xb8#64) .full v.receivingEk)) ?_
      apply pure_sepConj_elim_left; rintro ⟨_, h1, h2, h3, h4⟩
      have hpair : p.toNat + 0xe0 ≤ 2 ^ 64 ∧ φhdr cap bufPtr := ⟨hp, h1, h2, h3, h4⟩
      apply Entails.trans _ (sepExists_intro _ cap)
      apply Entails.trans _ (sepExists_intro _ bufPtr)
      exact pure_intro_left hpair

private theorem word0Split_v1StatePB (block : BitVec 64 → Nat → SepProp) (pb : V1State) :
    Word0Split (fun p => V1StatePBOwn block p .full pb) := by
  unfold V1StatePBOwn
  cases pb.innerState with
  | none =>
    exact word0Split_sepExists fun tail =>
      word0Split_bound_and_pure fun hlen =>
        word0Split_head_tail nicheMinus2Word (by decide) (relocatable_ptsTo tail hlen)
  | some inner =>
    cases inner with
    | keysUnsampled v =>
      exact word0Split_tagged 0x8000000000000000#64 160 (by decide)
        (reloc_chunkedKeysUnsampledPB block v)
    | keysSampled v =>
      exact word0Split_tagged 0x8000000000000001#64 56 (by decide)
        (reloc_chunkedKeysSampledPB block v)
    | headerSent v =>
      exact word0Split_tagged 0x8000000000000002#64 40 (by decide)
        (reloc_chunkedHeaderSentPB block v)
    | ct1Received v =>
      exact word0Split_tagged 0x8000000000000003#64 56 (by decide)
        (reloc_chunkedCt1ReceivedPB block v)
    | ekSentCt1Received v =>
      exact word0Split_tagged 0x8000000000000004#64 72 (by decide)
        (reloc_chunkedEkSentCt1ReceivedPB block v)
    | noHeaderReceived v =>
      exact word0Split_tagged 0x8000000000000005#64 120 (by decide)
        (reloc_chunkedNoHeaderReceivedPB block v)
    | headerReceived v =>
      exact word0Split_tagged 0x8000000000000006#64 96 (by decide)
        (reloc_chunkedHeaderReceivedPB block v)
    | ct1Sampled v =>
      exact word0Split_ct1SampledPB block v
    | ekReceivedCt1Sampled v =>
      exact word0Split_tagged 0x8000000000000008#64 32 (by decide)
        (reloc_chunkedEkReceivedCt1SampledPB block v)
    | ct1Acknowledged v =>
      exact word0Split_tagged 0x8000000000000009#64 48 (by decide)
        (reloc_chunkedCt1AcknowledgedPB block v)
    | ct2Sampled v =>
      exact word0Split_tagged 0x800000000000000a#64 104 (by decide)
        (reloc_chunkedCt2SampledPB block v)


/-- Direct `SepProp` entailment unpacking `OptPqRatchetInnerPBOwn` (`224` B) into word-0 `w0`
(`w0 = nicheMinus3Word ↔ opt = none`), `216`-byte tail, and residual `H`. -/
theorem optPqInner_unpack_word0 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (opt : Option PqRatchetState.Inner) (hbnd : ptr.toNat + 0xe0 ≤ 2 ^ 64) :
    OptPqRatchetInnerPBOwn block ptr .full opt ⊢
      ∃ₛ (w0 : BitVec 64) (bsTail : List (BitVec 8)) (H : SepProp),
        ⌜bsTail.length = 216 ∧ (w0 = nicheMinus3Word ↔ opt = none) ∧
          (∀ dst : BitVec 64, dst.toNat + 0xe0 ≤ 2 ^ 64 →
            (ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bsTail ∗ H) ⊢
            OptPqRatchetInnerPBOwn block dst .full opt)⌝ ∗
        ptsToU64 ptr .full w0 ∗ ptsTo (ptr + 8#64) .full bsTail ∗ H := by
  cases opt with
  | none =>
    unfold OptPqRatchetInnerPBOwn
    refine sepExists_elim fun tail => pure_sepConj_elim_left fun ⟨_, hlen⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ nicheMinus3Word)
    refine Entails.trans ?_ (sepExists_intro _ tail)
    refine Entails.trans ?_ (sepExists_intro _ emp)
    refine AtomSep.pure_sepConj_intro_left ⟨hlen, ⟨fun _ => rfl, fun _ => rfl⟩, fun dst hdst => ?_⟩ ?_
    · refine Entails.trans ?_ (sepExists_intro _ tail)
      exact AtomSep.pure_sepConj_intro_left ⟨hdst, hlen⟩ (by sep_cancel)
    · sep_cancel
  | some inner =>
    cases inner with
    | v1 pb =>
      unfold OptPqRatchetInnerPBOwn
      refine Entails.trans (word0Split_v1StatePB block pb ptr hbnd) ?_
      refine sepExists_elim fun w0 => sepExists_elim fun bsTail => sepExists_elim fun H => ?_
      refine pure_sepConj_elim_left fun ⟨hlen, hne, hrec⟩ => ?_
      refine Entails.trans ?_ (sepExists_intro _ w0)
      refine Entails.trans ?_ (sepExists_intro _ bsTail)
      refine Entails.trans ?_ (sepExists_intro _ H)
      exact AtomSep.pure_sepConj_intro_left ⟨hlen, ⟨fun h => absurd h hne, fun h => nomatch h⟩, hrec⟩ Entails.rfl


/-- Complete `RecvRelocFacts F block` instance for `spqr::recv`. -/
theorem recvRelocFacts_ok (F : ShaCompress) (block : BitVec 64 → Nat → SepProp) :
    RecvRelocFacts F block where
  reloc_err := reloc_spqrErrorOwn
  reloc_vn := reloc_optVersionNegotiationPB block
  reloc_opt_chain_pb := reloc_optChainPB block
  reloc_v1_pb := reloc_v1StatePB block
  reloc_opt_inner_pb := reloc_optPqRatchetInnerPB block
  reloc_pq_pb := reloc_pqRatchetStatePB block

end LibsignalBinary.Proofs.Spqr.TopApiReloc
