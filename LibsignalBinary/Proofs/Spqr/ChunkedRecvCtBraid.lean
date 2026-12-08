/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvCtRecvEk -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvCtLeaf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraidAck -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2 -- proof-setup: allow-public-import
import ProofLib.VDec
import GeneratedLean.VDec.SpqrRecvEkChunkDecomp
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.PolyBase
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.RawVecBase

/-!
# SPQR v1.6.0 Braided `send_ct` Receive Contracts (`ChunkedRecvCtBraid`)

Proves `AbiCallOk` for `Ct1Acknowledged::recv_ek_chunk` (`ct1_ack_recv_ek_chunk_of_send_ct2`) via
VDec lifted IR (`GeneratedLean.VDec.SpqrRecvEkChunkDecomp`) and re-exports
`EkReceivedCt1Sampled::recv_ct1_ack` from `ChunkedRecvCtBraidAck` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraid

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU64 ptsToUninit sepConj_assoc sepConj_emp sepConj_mono sepConj_mono_left
  sepExists_intro sepExists_elim pure_sepConj_elim_left pers_dup ptsTo_append
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VDec.IR (CalleeEnv IRReaches)
open VDec.Lift (
  calleeEnvOfList calleeAbiEnv_ofList calleeEntryOk_abi calleeEntryOk_abi_atom
  calleeEntryOk_abi_sret abiCallSpec abiCallSpecSret abiCallPost
  liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Epoch Chunk PolyDecoder MlKem spqrPolyApi spqrAuthApi)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1Sent Ct1SentEkReceived)
open GeneratedLean.VDec.SpqrRecvEkChunkDecomp (
  spqrRecvEkChunkMachCFG spqrRecvEkChunkHints spqrRecvEkChunkIR
  spqrRecvEkChunk_decompiled spqrRecvEkChunk_all64 spqrRecvEkChunk_relocs_eq
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn SpqrOptByteVecOwn AuthenticatorOwn
  SortedSetSliceOwn PolyDecoderOwn PolyEncoderOwn SpqrErrorOwn ChunkOwn
  spqrPolyDecoderAddChunkSym spqrPolyDecoderDecodedMsgSym
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  Relocatable add_ofNat_bound relocatable_ptsToU64 relocatable_spqrByteVecOwn
  relocatable_authenticatorOwn relocatable_polyDecoderOwn ptsToUninit_split2
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  UnchunkedCt1SentOwn UnchunkedCt1SentEkReceivedOwn UnchunkedCt2SentOwn ChunkedCt2SampledOwn
  dropGlueSpec
)
open LibsignalBinary.Proofs.Spqr.RawVecBase (ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx DecoderRecvWf LogFilterOff resultErrNicheWord
  ct1SentRecvEkAtom ct1SentEkRecvSendCt2Atom sendCt2EncoderAtom
  ekRecvCt1SampledRecvCt1AckAtom ct1AckRecvEkChunkAtom dropGlueSortedSet16Atom
  cap_ne_niche_words relocatable_unchunkedCt1SentOwn relocatable_chunkedCt2SampledOwn
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (
  SpqrRecvDeps polyDecoderAddChunkCallSpec polyDecoderDecodedMsgCallSpec freeBlockNoRefundSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (
  Ct1SentRecvEkResOwn SendCt2OutOwn Ct1AckRecvEkResOwn
  ct1SentRecvEkSpec ct1SentEkRecvSendCt2Spec sendCt2EncoderSpec
  ekRecvCt1SampledRecvCt1AckSpec ct1AckRecvEkChunkSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvCtRecvEk (ct1RecvEkStackNeed ct1_sent_recv_ek_ok)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvCtLeaf (
  sendCt2EncPhysNeed sendCt2EncSlotsNeed sendCt2EncStackNeed send_ct2_encoder_ok
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvSendCt2 (
  sendCt2PhysNeed sendCt2SlotsNeed sendCt2StackNeed ct1_sent_ek_recv_send_ct2_ok
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraidAck (
  pull_front pure_intro_left ByteVecTail spqrByteVecOwn_unpack byteVecTail_reclaim
  cap_ofNat64_eq_zero_iff ptsTo_48_split3 send_ct2_lengths
)
export LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraidAck (
  ekRecvAckPhysNeedOf ekRecvAckSlotsNeedOf ekRecvAckStackNeedOf
  ek_recv_ct1_sampled_recv_ct1_ack_of_send_ct2
)

/-! ## 1. Pure & Byte-Slicing Helpers -/

private theorem abiCallOk_frame_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (h : AbiCallOk onExit pc ctx
      { stackNeed := spec.stackNeed
        pre := fun rb => ctx ∗ spec.pre rb
        post := spec.post }) :
    AbiCallOk onExit pc ctx spec := by
  intro rb cap hsp hstack
  have hdup : (ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗ spec.pre rb) ⊢
      (ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗ (ctx ∗ spec.pre rb)) := by
    refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup ctx))) ?_
    sep_perm
  exact AtomSep.Reaches.mono_pre hdup (h rb cap hsp hstack)

private theorem addPState_z_iff (a b : BitVec 64) :
    (AtomSep.addPState a b).z = true ↔ a + b = 0#64 := by
  unfold AtomSep.addPState AtomSep.AddWithCarry; bv_solve

private theorem eq_vecNone_of_add_one {w : BitVec 64} (h : w + 1#64 = 0#64) :
    w = vecNoneNicheWord := by
  unfold vecNoneNicheWord; bv_solve

private theorem leBytes128_roundtrip (w : BitVec 128) :
    leBytes128 (word128OfBytesLE (leBytes128 w) 0) = leBytes128 w := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero,
      List.take_of_length_le (by simp)]

private theorem leBytes64_roundtrip (w : BitVec 64) :
    word64OfBytesLE (leBytes64 w) 0 = w := by
  exact AtomSep.Pure.word64OfBytesLE_leBytes64 w

private theorem ptsTo_split_at (p : BitVec 64) (bs : List (BitVec 8)) (k : Nat)
    (hk : k ≤ bs.length) (hb : bs.length ≤ 2 ^ 64 := by omega) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take k) ∗ ptsTo (p + BitVec.ofNat 64 k) .full (bs.drop k)) := by
  conv_lhs => rw [(List.take_append_drop k bs).symm]
  rw [ptsTo_append (by simp; omega), show (bs.take k).length = k by simp [hk]]

private theorem ptsTo_pair16_eq (p : BitVec 64) {bs : List (BitVec 8)} (off : Nat)
    (hlen : off + 32 ≤ bs.length) :
    ptsTo p .full ((bs.drop off).take 32) =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs off)) ∗
       ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs (off + 16)))) := by
  rw [ptsTo_split_at p ((bs.drop off).take 32) 16 (by simp; omega) (by simp),
      List.take_take, Nat.min_eq_left (by omega),
      List.drop_take, List.drop_drop,
      ← AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      ← AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]

private theorem ptsTo_128_to_8x16 (p : BitVec 64) {bs : List (BitVec 8)} (hlen : bs.length = 128) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE bs 32)) ∗
       ptsTo (p + 48#64) .full (leBytes128 (word128OfBytesLE bs 48)) ∗
       ptsTo (p + 64#64) .full (leBytes128 (word128OfBytesLE bs 64)) ∗
       ptsTo (p + 80#64) .full (leBytes128 (word128OfBytesLE bs 80)) ∗
       ptsTo (p + 96#64) .full (leBytes128 (word128OfBytesLE bs 96)) ∗
       ptsTo (p + 112#64) .full (leBytes128 (word128OfBytesLE bs 112))) := by
  rw [ptsTo_split_at p bs 32 (by omega) (by omega),
      ptsTo_split_at (p + 32#64) (bs.drop 32) 32 (by simp [hlen]) (by simp [hlen]),
      ptsTo_split_at (p + 32#64 + 32#64) ((bs.drop 32).drop 32) 32 (by simp [hlen]) (by simp [hlen]),
      List.drop_drop, List.drop_drop]
  simp only [show (32 : Nat) + 32 = 64 from rfl, show (64 : Nat) + 32 = 96 from rfl,
    BitVec.add_assoc, BitVec.reduceAdd]
  have h0 : bs.take 32 = (bs.drop 0).take 32 := by simp
  have h96 : bs.drop 96 = (bs.drop 96).take 32 := by
    rw [List.take_of_length_le (by simp [hlen])]
  rw [h0, h96, ptsTo_pair16_eq p 0 (by omega), ptsTo_pair16_eq (p + 32#64) 32 (by omega),
      ptsTo_pair16_eq (p + 64#64) 64 (by omega), ptsTo_pair16_eq (p + 96#64) 96 (by omega)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

private theorem ptsTo_120_to_7x16_8 (p : BitVec 64) {bs : List (BitVec 8)} (hlen : bs.length = 120) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE bs 32)) ∗
       ptsTo (p + 48#64) .full (leBytes128 (word128OfBytesLE bs 48)) ∗
       ptsTo (p + 64#64) .full (leBytes128 (word128OfBytesLE bs 64)) ∗
       ptsTo (p + 80#64) .full (leBytes128 (word128OfBytesLE bs 80)) ∗
       ptsTo (p + 96#64) .full (leBytes128 (word128OfBytesLE bs 96)) ∗
       ptsToU64 (p + 112#64) .full (word64OfBytesLE bs 112)) := by
  rw [ptsTo_split_at p bs 32 (by omega) (by omega),
      ptsTo_split_at (p + 32#64) (bs.drop 32) 32 (by simp [hlen]) (by simp [hlen]),
      ptsTo_split_at (p + 32#64 + 32#64) ((bs.drop 32).drop 32) 32 (by simp [hlen]) (by simp [hlen]),
      ptsTo_split_at (p + 32#64 + 32#64 + 32#64) (((bs.drop 32).drop 32).drop 32) 16 (by simp [hlen]) (by simp [hlen]),
      List.drop_drop, List.drop_drop, List.drop_drop]
  simp only [show (32 : Nat) + 32 = 64 from rfl, show (64 : Nat) + 32 = 96 from rfl,
    show (96 : Nat) + 16 = 112 from rfl, BitVec.add_assoc, BitVec.reduceAdd]
  have h0 : bs.take 32 = (bs.drop 0).take 32 := by simp
  have h96 : (bs.drop 96).take 16 = leBytes128 (word128OfBytesLE bs 96) :=
    (AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)).symm
  have h112 : bs.drop 112 = leBytes64 (word64OfBytesLE bs 112) := by
    have := (AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 112) (by omega)).symm
    rwa [List.take_of_length_le (by simp [hlen])] at this
  rw [h0, h96, h112, ptsTo_pair16_eq p 0 (by omega), ptsTo_pair16_eq (p + 32#64) 32 (by omega),
      ptsTo_pair16_eq (p + 64#64) 64 (by omega)]
  unfold ptsToU64; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

private theorem ptsTo_120_to_uc (p : BitVec 64) {bs : List (BitVec 8)} (hlen : bs.length = 120) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsToU64 (p + 16#64) .full (word64OfBytesLE bs 16) ∗
       ptsTo (p + 24#64) .full (leBytes128 (word128OfBytesLE bs 24)) ∗
       ptsTo (p + 40#64) .full (leBytes128 (word128OfBytesLE bs 40)) ∗
       ptsTo (p + 56#64) .full (leBytes128 (word128OfBytesLE bs 56)) ∗
       ptsTo (p + 72#64) .full (leBytes128 (word128OfBytesLE bs 72)) ∗
       ptsTo (p + 88#64) .full (leBytes128 (word128OfBytesLE bs 88)) ∗
       ptsTo (p + 104#64) .full (leBytes128 (word128OfBytesLE bs 104))) := by
  rw [ptsTo_split_at p bs 16 (by omega) (by omega),
      ptsTo_split_at (p + 16#64) (bs.drop 16) 8 (by simp [hlen]) (by simp [hlen]),
      ptsTo_split_at (p + 16#64 + 8#64) ((bs.drop 16).drop 8) 32 (by simp [hlen]) (by simp [hlen]),
      ptsTo_split_at (p + 16#64 + 8#64 + 32#64) (((bs.drop 16).drop 8).drop 32) 32 (by simp [hlen]) (by simp [hlen]),
      List.drop_drop, List.drop_drop, List.drop_drop]
  simp only [show (16 : Nat) + 8 = 24 from rfl, show (24 : Nat) + 32 = 56 from rfl,
    show (56 : Nat) + 32 = 88 from rfl, BitVec.add_assoc, BitVec.reduceAdd]
  have h0 : bs.take 16 = leBytes128 (word128OfBytesLE bs 0) := by
    simpa using (AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega)).symm
  have h16 : (bs.drop 16).take 8 = leBytes64 (word64OfBytesLE bs 16) :=
    (AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)).symm
  have h88 : bs.drop 88 = (bs.drop 88).take 32 := by
    rw [List.take_of_length_le (by simp [hlen])]
  rw [h0, h16, h88, ptsTo_pair16_eq (p + 24#64) 24 (by omega),
      ptsTo_pair16_eq (p + 56#64) 56 (by omega), ptsTo_pair16_eq (p + 88#64) 88 (by omega)]
  unfold ptsToU64; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

private theorem ptsTo_64_to_4x16 (p : BitVec 64) {bs : List (BitVec 8)} (hlen : bs.length = 64) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE bs 32)) ∗
       ptsTo (p + 48#64) .full (leBytes128 (word128OfBytesLE bs 48))) := by
  rw [ptsTo_split_at p bs 32 (by omega) (by omega)]
  have h0 : bs.take 32 = (bs.drop 0).take 32 := by simp
  have h32 : bs.drop 32 = (bs.drop 32).take 32 := by
    rw [List.take_of_length_le (by simp [hlen])]
  rw [h0, h32, ptsTo_pair16_eq p 0 (by omega), ptsTo_pair16_eq (p + 32#64) 32 (by omega)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

private theorem ptsTo_24_to_16_8 (p : BitVec 64) {bs : List (BitVec 8)} (hlen : bs.length = 24) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsToU64 (p + 16#64) .full (word64OfBytesLE bs 16)) := by
  rw [ptsTo_split_at p bs 16 (by omega) (by omega)]
  have h0 : bs.take 16 = leBytes128 (word128OfBytesLE bs 0) := by
    simpa using (AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega)).symm
  have h16 : bs.drop 16 = leBytes64 (word64OfBytesLE bs 16) := by
    have := (AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 16) (by omega)).symm
    rwa [List.take_of_length_le (by simp [hlen])] at this
  rw [h0, h16]; rfl

private theorem unchunkedCt1SentEkRecv_reloc_nonneg {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (src : BitVec 64)
    (u : Ct1SentEkReceived (spqrAuthApi F)) (_hsrc : src.toNat + 0x80 ≤ 2 ^ 64) :
    UnchunkedCt1SentEkReceivedOwn block src .full u ⊢
      ∃ₛ w0 : BitVec 64, ∃ₛ tail120 : List (BitVec 8), ∃ₛ H : SepProp,
        ⌜w0 ≠ vecNoneNicheWord ∧ tail120.length = 120 ∧
          (∀ dst, dst.toNat + 0x80 ≤ 2 ^ 64 →
            (ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full tail120 ∗ H) ⊢
              UnchunkedCt1SentEkReceivedOwn block dst .full u)⌝ ∗
        ptsToU64 src .full w0 ∗ ptsTo (src + 8#64) .full tail120 ∗ H := by
  have hrel_tail : Relocatable 104 (fun q =>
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
  have htail := hrel_tail (src + 24#64) (add_ofNat_bound (ptr := src) (n1 := 24) (n2 := 104) (by omega))
  dsimp only at htail; simp only [BitVec.add_assoc, BitVec.reduceAdd] at htail
  conv_lhs => unfold UnchunkedCt1SentEkReceivedOwn AuthenticatorOwn
  apply pure_sepConj_elim_left; intro _
  sep_rw [pull_front (⌜src.toNat + 48 ≤ 2 ^ 64⌝)]
  apply pure_sepConj_elim_left; intro _
  sep_rw [htail]
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro restBs
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro Hrest
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨hrest_len, hrest_rec⟩
  sep_rw [pull_front (SpqrByteVecOwn block src .full u.auth.rootKey)]
  conv_lhs => arg 1; unfold SpqrByteVecOwn
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro rkCap
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro rkBuf
  sep_rw [pull_front (⌜src.toNat + 24 ≤ 2 ^ 64 ∧ u.auth.rootKey.length ≤ rkCap ∧
    rkCap < 2 ^ 63 ∧ rkBuf ≠ 0#64 ∧ rkBuf.toNat + rkCap ≤ 2 ^ 64⌝)]
  apply pure_sepConj_elim_left; rintro ⟨_, hrk_le, hrk_cap, hrk_ne, hrk_buf⟩
  let rkHeap : SepProp :=
    if rkCap = 0 then emp
    else ptsTo rkBuf .full u.auth.rootKey ∗
      (if (Dfrac.full : Dfrac) = .full then
        ptsToUninit (rkBuf + BitVec.ofNat 64 u.auth.rootKey.length)
          (rkCap - u.auth.rootKey.length) ∗ block rkBuf rkCap
       else emp)
  let rk16 := leBytes64 rkBuf ++ leBytes64 (BitVec.ofNat 64 u.auth.rootKey.length)
  let tail120 := rk16 ++ restBs
  have hmerge : ∀ q : BitVec 64,
      (ptsToU64 (q + 8#64) .full rkBuf ∗
       ptsToU64 (q + 16#64) .full (BitVec.ofNat 64 u.auth.rootKey.length) ∗
       ptsTo (q + 24#64) .full restBs) = ptsTo (q + 8#64) .full tail120 := by
    intro q
    have hp := ptsToU64_pair_eq (q + 8#64) rkBuf (BitVec.ofNat 64 u.auth.rootKey.length)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hp
    rw [← sepConj_assoc, hp]
    simpa only [tail120, rk16, List.length_append, AtomSep.length_leBytes64, Nat.reduceAdd,
      BitVec.add_assoc, BitVec.reduceAdd] using
      (ptsTo_append (addr := q + 8#64) (dq := .full) (bs1 := rk16) (bs2 := restBs)
        (by simp [rk16, hrest_len])).symm
  have hrec : ∀ dst : BitVec 64, dst.toNat + 0x80 ≤ 2 ^ 64 →
      (ptsToU64 dst .full (BitVec.ofNat 64 rkCap) ∗
        ptsTo (dst + 8#64) .full tail120 ∗ (rkHeap ∗ Hrest)) ⊢
        UnchunkedCt1SentEkReceivedOwn block dst .full u := by
    intro dst hdst
    rw [← hmerge dst]
    have hr := hrest_rec (dst + 24#64) (add_ofNat_bound (ptr := dst) (n1 := 24) (n2 := 104) (by omega))
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hr
    sep_rw [hr]
    have hrk : (ptsToU64 dst .full (BitVec.ofNat 64 rkCap) ∗
        ptsToU64 (dst + 8#64) .full rkBuf ∗
        ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 u.auth.rootKey.length) ∗ rkHeap) ⊢
        SpqrByteVecOwn block dst .full u.auth.rootKey := by
      unfold SpqrByteVecOwn; dsimp only [rkHeap]
      apply Entails.trans _ (sepExists_intro _ rkCap); apply Entails.trans _ (sepExists_intro _ rkBuf)
      refine Entails.trans ?_ (pure_intro_left ⟨by omega, hrk_le, hrk_cap, hrk_ne, hrk_buf⟩)
      sep_perm
    sep_rw [hrk]; unfold UnchunkedCt1SentEkReceivedOwn AuthenticatorOwn
    refine Entails.trans ?_ (pure_intro_left hdst)
    refine Entails.trans ?_ (sepConj_mono (pure_intro_left (by omega)) Entails.rfl)
    sep_perm
  refine Entails.trans (by sep_perm : _ ⊢
      ptsToU64 src .full (BitVec.ofNat 64 rkCap) ∗
        (ptsToU64 (src + 8#64) .full rkBuf ∗
          ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 u.auth.rootKey.length) ∗
          ptsTo (src + 24#64) .full restBs) ∗ (rkHeap ∗ Hrest)) ?_
  rw [hmerge src]
  apply Entails.trans _ (sepExists_intro _ (BitVec.ofNat 64 rkCap))
  apply Entails.trans _ (sepExists_intro _ tail120)
  apply Entails.trans _ (sepExists_intro _ (rkHeap ∗ Hrest))
  exact pure_intro_left ⟨(cap_ne_niche_words hrk_cap).1, by simp [tail120, rk16, hrest_len], hrec⟩

private theorem polyDecoder_drop_ready (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (dec : PolyDecoder) :
    PolyDecoderOwn block p .full dec ⊢
      |==> ∃ₛ sets : List CryptoVerification.LibsignalSpqrV1.SortedSetPt,
        ⌜sets.length = 16⌝ ∗ SortedSetSliceOwn block p .full sets ∗ ptsToUninit (p + 0x180#64) 16 := by
  unfold PolyDecoderOwn
  apply sepExists_elim; intro _pad
  apply pure_sepConj_elim_left; rintro ⟨_hbnd, hlen16, _, _hpad⟩
  apply Entails.trans _ (AtomSep.bupd_mono (sepExists_intro _ dec.pts))
  refine Entails.trans ?_ (AtomSep.bupd_mono (pure_intro_left hlen16))
  rw [ptsToUninit_split2 (p + 0x180#64) 8 8 (by decide),
      ptsToUninit_split2 ((p + 0x180#64) + 8#64) 1 7 (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame

private theorem recv_ek_ct1_eq {F : ShaCompress} {K : MlKem}
    {u : Ct1Sent (spqrAuthApi F)} {ep : Epoch} {ek : List (BitVec 8)}
    {uc' : Ct1SentEkReceived (spqrAuthApi F)}
    (h : u.recv_ek K ep ek = .ok uc') : uc'.ct1 = u.ct1 := by
  unfold Ct1Sent.recv_ek CryptoVerification.LibsignalSpqrV1.ek_matches_header at h
  split at h
  · simp at h
  · split at h <;> simp at h
    subst h; rfl

private theorem ct1_ack_recv_ek_pure {F : ShaCompress} {K : MlKem}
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

/-! ## 2. Resource Budgets & `Ct1Acknowledged::recv_ek_chunk` -/

/-- Parameterized physical heap budget for `Ct1Acknowledged::recv_ek_chunk`. -/
@[expose] def ct1AckPhysNeedOf {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) (sendCt2PN : Nat → Nat)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged
      spqrPolyApi (spqrAuthApi F)) : Nat :=
  deps.addChunkPhysNeed + deps.decodedMsgPhysNeed self.receiving_ek.ptsNeeded +
    sendCt2PN self.uc.ct1.length + sendCt2EncPhysNeed deps

/-- Parameterized slot heap budget for `Ct1Acknowledged::recv_ek_chunk`. -/
@[expose] def ct1AckSlotsNeedOf {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) (sendCt2SlN : Nat)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged
      spqrPolyApi (spqrAuthApi F)) : Nat :=
  deps.addChunkSlotsNeed + deps.decodedMsgSlotsNeed self.receiving_ek.ptsNeeded +
    sendCt2SlN + sendCt2EncSlotsNeed deps

/-- Parameterized stack budget for `Ct1Acknowledged::recv_ek_chunk`. -/
@[expose] def ct1AckStackNeedOf {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m) (sendCt2SN : Nat) : Nat :=
  0x6e0 + Nat.max deps.addChunkSN
    (Nat.max deps.decodedMsgSN
      (Nat.max (ct1RecvEkStackNeed deps)
        (Nat.max sendCt2SN
          (Nat.max (sendCt2EncStackNeed deps)
            (Nat.max deps.deallocSN deps.dropSortedSet16SN)))))

set_option maxRecDepth 2000 in
set_option maxHeartbeats 600000 in
/-- `AbiCallOk` for `Ct1Acknowledged::recv_ek_chunk`, parameterized by `send_ct2`. -/
theorem ct1_ack_recv_ek_chunk_of_send_ct2
    {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl) (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (sendCt2PN : Nat → Nat) (sendCt2SlN sendCt2SN : Nat)
    (hsend_ct2 : ∀ outPtr selfPtr self res dqLog logVal pa sa,
      AbiCallOk onExit (pl.atomAddr ct1SentEkRecvSendCt2Atom.id) ctx
        (ct1SentEkRecvSendCt2Spec F K m.Heap m.Block outPtr selfPtr self res
          (LogFilterOff pl dqLog logVal) pa sa (sendCt2PN self.ct1.length) sendCt2SlN sendCt2SN))
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged
      spqrPolyApi (spqrAuthApi F))
    (ep : Epoch) (chunk : Chunk) (dqLog : Dfrac) (logVal : BitVec 64) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr ct1AckRecvEkChunkAtom.id) ctx
      (ct1AckRecvEkChunkSpec F K m.Heap m.Block outPtr selfPtr chunkPtr dqChunk self ep chunk
        (LogFilterOff pl dqLog logVal) pa sa
        (ct1AckPhysNeedOf deps sendCt2PN self)
        (ct1AckSlotsNeedOf deps sendCt2SlN self)
        (ct1AckStackNeedOf deps sendCt2SN)) := by
  have hcode : ctx ⊢ CodeAtomLoaded ct1AckRecvEkChunkAtom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  let mcs := max deps.addChunkSN (max deps.decodedMsgSN (max (ct1RecvEkStackNeed deps)
    (max sendCt2SN (max (sendCt2EncStackNeed deps) (max deps.deallocSN deps.dropSortedSet16SN)))))
  let callees : CalleeEnv := calleeEnvOfList pl spqrRecvEkChunkMachCFG.symSigs [
    -- 0: __rust_dealloc
    fun sp => ∃ ptr sz pa0 sa0,
      sp = abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr sz pa0 sa0 deps.deallocSN),
    -- 1: PolyDecoder::decoded_message (sret)
    fun sp => ∃ p outP dq d opt pa0 sa0,
      sp = abiCallSpecSret 1 0 (polyDecoderDecodedMsgCallSpec m.Heap m.Block p outP dq d opt pa0 sa0
        (deps.decodedMsgPhysNeed d.ptsNeeded) (deps.decodedMsgSlotsNeed d.ptsNeeded) deps.decodedMsgSN),
    -- 2: PolyDecoder::add_chunk
    fun sp => ∃ p cp dqC d d' ch pa0 sa0,
      sp = abiCallSpec 2 0 (polyDecoderAddChunkCallSpec m.Heap m.Block p cp dqC d d' ch pa0 sa0
        deps.addChunkPhysNeed deps.addChunkSlotsNeed deps.addChunkSN),
    -- 3: memcpy
    fun sp => ∃ bs, sp = abiCallSpec 3 1 (memcpyUninitSpec .full bs),
    -- 4: drop_glue::<[SortedSet<Pt>; 16]>
    fun sp => ∃ p sets pa0 sa0, sets.length = 16 ∧
      sp = abiCallSpec 1 0 (dropGlueSpec m.Heap p 0x180 (SortedSetSliceOwn m.Block p .full sets) pa0 sa0 deps.dropSortedSet16SN),
    -- 5: Ct1Sent::recv_ek
    fun sp => ∃ outP sP ekP u ep0 ek pa0 sa0,
      sp = abiCallSpec 4 0 (ct1SentRecvEkSpec F K m.Heap m.Block outP sP ekP u ep0 ek pa0 sa0 (ct1RecvEkStackNeed deps)),
    -- 6: Ct1SentEkReceived::send_ct2
    fun sp => ∃ outP sP u res pa0 sa0,
      sp = abiCallSpec 2 0 (ct1SentEkRecvSendCt2Spec F K m.Heap m.Block outP sP u res
        (LogFilterOff pl dqLog logVal) pa0 sa0 (sendCt2PN u.ct1.length) sendCt2SlN sendCt2SN),
    -- 7: send_ct2_encoder
    fun sp => ∃ outP ctP macP ct2 mac enc pa0 sa0, ct2.length = 128 ∧ mac.length = 32 ∧
      sp = abiCallSpec 5 1 (sendCt2EncoderSpec m.Heap m.Block outP ctP macP .full .full ct2 mac enc pa0 sa0
        (sendCt2EncPhysNeed deps) (sendCt2EncSlotsNeed deps) (sendCt2EncStackNeed deps))
  ]
  have hnoVen : ∀ r ∈ ct1AckRecvEkChunkAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      pl.veneerAt ct1AckRecvEkChunkAtom.id r.offset = none := by
    intro r hr hk
    have hall : (ct1AckRecvEkChunkAtom.relocs.all fun x =>
        !(x.kind == .call26 || x.kind == .jump26) ||
        decide (x.offset ∈ [0x5c, 0x68, 0x74, 0x94, 0xfc, 0x140, 0x154, 0x168, 0x180, 0x198,
          0x1ec, 0x200, 0x248])) = true := by
      dsimp only [ct1AckRecvEkChunkAtom]; rw [spqrRecvEkChunk_relocs_eq]; decide
    have hr' := List.all_eq_true.mp hall r hr
    have hck : (r.kind == .call26 || r.kind == .jump26) = true := by rcases hk with h | h <;> simp [h]
    simp only [hck, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hr'
    exact hpl.ven_ct1_ack r.offset hr'
  have hcallees : VDec.Lift.CalleeAbiEnv onExit ct1AckRecvEkChunkAtom pl ctx mcs
      spqrRecvEkChunkMachCFG.symSigs callees spqrRecvEkChunkMachCFG.sretSyms := by
    apply calleeAbiEnv_ofList; intro i sym hget
    match i with
    | 0 =>
      cases hget
      exact calleeEntryOk_abi (symId := 0) (symName := rustDeallocSym) (argCount := 3) (retCount := 0) rfl
        (fun r hr hk _ => hnoVen r hr hk)
        fun _ ⟨ptr, sz, pa0, sa0, hs⟩ =>
          ⟨_, hs, {}, by dsimp only [freeBlockNoRefundSpec, mcs]; omega,
            deps.dealloc_no_refund_ok ptr sz pa0 sa0⟩
    | 1 =>
      cases hget
      exact calleeEntryOk_abi_sret (symId := 1) (symName := spqrPolyDecoderDecodedMsgSym) (argCount := 1) (retCount := 0) rfl
        (fun r hr hk _ => hnoVen r hr hk)
        fun _ ⟨p, outP, dq, d, opt, pa0, sa0, hs⟩ =>
          ⟨_, hs, {}, by dsimp only [polyDecoderDecodedMsgCallSpec, mcs]; omega,
            deps.poly_decoded_msg_ok p outP dq d opt pa0 sa0⟩
    | 2 =>
      cases hget
      exact calleeEntryOk_abi (symId := 2) (symName := spqrPolyDecoderAddChunkSym) (argCount := 2) (retCount := 0) rfl
        (fun r hr hk _ => hnoVen r hr hk)
        fun _ ⟨p, cp, dqC, d, d', ch, pa0, sa0, hs⟩ =>
          ⟨_, hs, {}, by dsimp only [polyDecoderAddChunkCallSpec, mcs]; omega,
            deps.poly_add_chunk_ok p cp dqC d d' ch pa0 sa0⟩
    | 3 =>
      cases hget
      exact calleeEntryOk_abi (symId := 3) (symName := "memcpy") (argCount := 3) (retCount := 1) rfl
        (fun r hr hk _ => hnoVen r hr hk)
        fun _ ⟨bs, hs⟩ =>
          ⟨_, hs, {}, by dsimp only [memcpyUninitSpec, mcs]; omega, deps.memcpy_ok .full bs⟩
    | 4 =>
      cases hget
      exact calleeEntryOk_abi_atom (symId := 4) (calleeId := dropGlueSortedSet16Atom.id) (argCount := 1) (retCount := 0) rfl
        (fun r hr hk _ => hnoVen r hr hk)
        fun _ ⟨p, sets, pa0, sa0, h16, hs⟩ =>
          ⟨_, hs, {}, by dsimp only [dropGlueSpec, mcs]; omega,
            deps.drop_sorted_set16_ok p sets pa0 sa0 h16⟩
    | 5 =>
      cases hget
      exact calleeEntryOk_abi_atom (symId := 5) (calleeId := ct1SentRecvEkAtom.id) (argCount := 4) (retCount := 0) rfl
        (fun r hr hk _ => hnoVen r hr hk)
        fun _ ⟨outP, sP, ekP, u, ep0, ek, pa0, sa0, hs⟩ =>
          ⟨_, hs, {}, by dsimp only [ct1SentRecvEkSpec, mcs]; omega,
            ct1_sent_recv_ek_ok hpl hctx deps outP sP ekP u ep0 ek pa0 sa0⟩
    | 6 =>
      cases hget
      exact calleeEntryOk_abi_atom (symId := 6) (calleeId := ct1SentEkRecvSendCt2Atom.id) (argCount := 2) (retCount := 0) rfl
        (fun r hr hk _ => hnoVen r hr hk)
        fun _ ⟨outP, sP, u, res, pa0, sa0, hs⟩ =>
          ⟨_, hs, {}, by dsimp only [ct1SentEkRecvSendCt2Spec, mcs]; omega,
            hsend_ct2 outP sP u res dqLog logVal pa0 sa0⟩
    | 7 =>
      cases hget
      exact calleeEntryOk_abi_atom (symId := 7) (calleeId := sendCt2EncoderAtom.id) (argCount := 5) (retCount := 1) rfl
        (fun r hr hk _ => hnoVen r hr hk)
        fun _ ⟨outP, ctP, macP, ct2, mac, enc, pa0, sa0, hct2, hmac, hs⟩ =>
          ⟨_, hs, {}, by dsimp only [sendCt2EncoderSpec, mcs]; omega,
            send_ct2_encoder_ok hpl hctx deps outP ctP macP .full .full ct2 mac enc pa0 sa0 hct2 hmac⟩
    | _ + 8 => cases hget
  apply abiCallOk_frame_ctx
  refine liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16 ct1AckRecvEkChunkAtom
    spqrRecvEkChunkMachCFG spqrRecvEkChunkHints spqrRecvEkChunkIR callees _ 4 0 mcs
    hcode spqrRecvEkChunk_decompiled spqrRecvEkChunk_all64 rfl rfl rfl rfl {} hcallees ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _
      (by dsimp only [mcs, ct1RecvEkStackNeed]; omega))
  intro ab args hab
  rcases hab with ⟨hab_bnds, hab_mod⟩
  rcases hab_bnds 0 1696 rfl with ⟨hab_ne, hab_bnd⟩
  have hab_al16 : (ab 0).toNat % 16 = 0 := hab_mod 0 0 rfl
  dsimp only [USER_VA_LIMIT] at hab_bnd
  have hpack_none : ∀ {vs : List VDec.IR.Val} {P tp : List VDec.IR.Val → SepProp}
      {spec : AbiSpec}, VDec.Lift.packArgsAux {} 0 4 vs = none →
      IRReaches spqrRecvEkChunkIR callees ab P spqrRecvEkChunkIR.entry vs
        ((abiCallSpec 4 0 spec).pre vs ∗ VDec.IR.allocasUninit ab spqrRecvEkChunkIR.allocas 0) (tailPost := tp) := by
    intro vs P tp spec hv
    simp only [abiCallSpec, VDec.Lift.abiCallPre, hv, Option.elim]
    exact IRReaches.pure_left False.elim
  rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩
  · exact hpack_none rfl
  · cases a0 <;> exact hpack_none rfl
  · cases a0 <;> cases a1 <;> exact hpack_none rfl
  · cases a0 <;> cases a1 <;> cases a2 <;> exact hpack_none rfl
  swap
  · cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> exact hpack_none rfl
  cases a0 with | i64 x0 => _ | _ => exact hpack_none rfl
  cases a1 with | i64 x1 => _ | _ => exact hpack_none rfl
  cases a2 with | i64 x2 => _ | _ => exact hpack_none rfl
  cases a3 with | i64 x3 => _ | _ => exact hpack_none rfl
  dsimp only [abiCallSpec, VDec.Lift.abiCallPre, VDec.Lift.packArgsAux, Option.elim,
    ct1AckRecvEkChunkSpec, ct1AckPhysNeedOf, ct1AckSlotsNeedOf, ct1AckStackNeedOf,
    spqrRecvEkChunkIR, VDec.IR.allocasUninit]
  simp only [sepConj_emp]
  ir_pure_left ⟨hx0, hx1, hx2, hx3, hnop, hdec_wf, hout_al, hout_bnd, hself_al, hself_bnd, hchk_bnd, hpn, hsln⟩
  change x0 = outPtr at hx0; change x1 = selfPtr at hx1; change x2 = ep at hx2; change x3 = chunkPtr at hx3
  subst x0 x1 x2 x3
  let tailPost : List VDec.IR.Val → SepProp := abiCallPost
    { stackNeed := ct1AckStackNeedOf deps sendCt2SN
      pre := fun rb => ctx ∗ (ct1AckRecvEkChunkSpec F K m.Heap m.Block outPtr selfPtr chunkPtr dqChunk
        self ep chunk (LogFilterOff pl dqLog logVal) pa sa
        (ct1AckPhysNeedOf deps sendCt2PN self) (ct1AckSlotsNeedOf deps sendCt2SlN self)
        (ct1AckStackNeedOf deps sendCt2SN)).pre rb
      post := (ct1AckRecvEkChunkSpec F K m.Heap m.Block outPtr selfPtr chunkPtr dqChunk
        self ep chunk (LogFilterOff pl dqLog logVal) pa sa
        (ct1AckPhysNeedOf deps sendCt2PN self) (ct1AckSlotsNeedOf deps sendCt2SlN self)
        (ct1AckStackNeedOf deps sendCt2SN)).post }
    [.i64 outPtr, .i64 selfPtr, .i64 ep, .i64 chunkPtr] 0
  change IRReaches spqrRecvEkChunkIR callees ab (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 1696 ∗ emp) 0 _ _ tailPost
  obtain ⟨receivingEk, optMsg, hadd_ok, hdec_ok, hopt_case⟩ := ct1_ack_recv_ek_pure hnop
  -- Unpack `self.uc` (128B) and `self.receiving_ek` (400B) via `Relocatable`
  ir_sep_apply (relocatable_unchunkedCt1SentOwn m.Block self.uc selfPtr (by omega))
  ir_exists ucBs; ir_exists Huc; ir_pure_left ⟨huc_len, huc_rec⟩
  ir_sep_apply (relocatable_polyDecoderOwn m.Block self.receiving_ek (selfPtr + 0x80#64)
    (add_ofNat_bound (ptr := selfPtr) (n1 := 0x80) (n2 := 0x190) (by omega)))
  ir_exists decBs; ir_exists Hdec; ir_pure_left ⟨hdec_len, hdec_rec⟩
  -- B0: split `ab 0` (1696B), copy `ucBs` (128B), `memcpy` `decBs` (400B), `add_chunk`, `decoded_message`
  ir_alloca_split (ab 0) [8, 24, 32, 32, 32, 8, 400, 24, 1136]
  ir_sep_rw [ptsTo_128_to_8x16 selfPtr huc_len]
  ir_enter; ir_steps
  ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full decBs)) with rvMc0
  · ir_sep_apply (hdec_rec (ab 0 + 136#64) (add_ofNat_bound (ptr := ab 0) (n1 := 136) (n2 := 400) (by omega)))
    ir_steps
    ir_call (abiCallSpec 2 0 (polyDecoderAddChunkCallSpec m.Heap m.Block (ab 0 + 136#64) chunkPtr dqChunk
      self.receiving_ek receivingEk chunk pa sa deps.addChunkPhysNeed deps.addChunkSlotsNeed deps.addChunkSN))
    · ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1, hdec'_poly_wf, hpts_eq⟩
      have hdec'_wf : DecoderRecvWf receivingEk := ⟨hdec'_poly_wf, by rw [hpts_eq]; exact hdec_wf.2⟩
      ir_steps
      ir_call (abiCallSpecSret 1 0 (polyDecoderDecodedMsgCallSpec m.Heap m.Block (ab 0 + 136#64)
        (ab 0 + 536#64) .full receivingEk optMsg pa1 sa1
        (deps.decodedMsgPhysNeed receivingEk.ptsNeeded) (deps.decodedMsgSlotsNeed receivingEk.ptsNeeded)
        deps.decodedMsgSN))
      · ir_exists pa2; ir_exists sa2; ir_pure_left ⟨hpa2, hsa2⟩
        rw [hpts_eq] at hpa2 hsa2
        simp only [leBytes128_roundtrip, BitVec.add_assoc]
        ir_sep_rw [(ptsTo_128_to_8x16 selfPtr huc_len).symm]
        ir_sep_rw [(ptsTo_128_to_8x16 (ab 0) huc_len).symm]
        -- Shared B9: `drop_sorted_set16(ab 0 + 136)` and `.ret []`
        have hB9 : ∀ (paD saD : Nat) (ResP : SepProp),
            pa - ct1AckPhysNeedOf deps sendCt2PN self ≤ paD →
            sa - ct1AckSlotsNeedOf deps sendCt2SlN self ≤ saD →
            (ResP ⊢ Ct1AckRecvEkResOwn m.Block outPtr .full (self.recv_ek_chunk K ep chunk)) →
            IRReaches spqrRecvEkChunkIR callees ab (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 1696 ∗ emp) 9 []
              (ptsToUninit (ab 0) 136 ∗ PolyDecoderOwn m.Block (ab 0 + 136#64) .full receivingEk ∗
               ptsToUninit (ab 0 + 536#64) 1160 ∗ ptsToUninit selfPtr 0x210 ∗
               ChunkOwn chunkPtr dqChunk chunk ∗ ResP ∗ m.Heap paD saD ∗
               LogFilterOff pl dqLog logVal ∗ ctx) tailPost := by
          intro paD saD ResP hpaD hsaD hRes
          ir_sep_apply (polyDecoder_drop_ready m.Block (ab 0 + 136#64) receivingEk)
          ir_exists sets16; ir_pure_left hsets16
          ir_enter
          ir_call (abiCallSpec 1 0 (dropGlueSpec m.Heap (ab 0 + 136#64) 0x180
            (SortedSetSliceOwn m.Block (ab 0 + 136#64) .full sets16) paD saD deps.dropSortedSet16SN))
          · ir_exists paF; ir_pure_left hpaF
            ir_alloca_reclaim (ab 0) [136, 384, 16, 1160]
            ir_steps
            ir_sep_apply hRes
            change _ ⊢
              (∃ₛ physAfter, ∃ₛ slotsAfter,
                ⌜pa - ct1AckPhysNeedOf deps sendCt2PN self ≤ physAfter ∧
                  sa - ct1AckSlotsNeedOf deps sendCt2SlN self ≤ slotsAfter⌝ ∗
                Ct1AckRecvEkResOwn m.Block outPtr .full (self.recv_ek_chunk K ep chunk) ∗
                ptsToUninit selfPtr 0x210 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
                m.Heap physAfter slotsAfter ∗ LogFilterOff pl dqLog logVal) ∗
              ptsToUninit (ab 0) 1696 ∗ emp
            refine Entails.trans (by sep_cancel : _ ⊢
              (Ct1AckRecvEkResOwn m.Block outPtr .full (self.recv_ek_chunk K ep chunk) ∗
                ptsToUninit selfPtr 0x210 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
                m.Heap paF saD ∗ LogFilterOff pl dqLog logVal) ∗ ptsToUninit (ab 0) 1696 ∗ emp) ?_
            refine AtomSep.sepConj_mono_left _ ?_
            refine Entails.trans ?_ (sepExists_intro _ paF)
            refine Entails.trans ?_ (sepExists_intro _ saD)
            exact pure_intro_left ⟨by omega, by omega⟩
          · exact ⟨ab 0 + 136#64, sets16, paD, saD, hsets16, rfl⟩
          · exact ⟨rfl, add_ofNat_bound (ptr := ab 0) (n1 := 136) (n2 := 384) (by omega)⟩
        cases optMsg with
        | none =>
          -- B0 -> B7 (`optMsg = none`): pack `stillReceiving { uc := self.uc, receiving_ek := receivingEk }`
          dsimp only [SpqrOptByteVecOwn]
          ir_exists noneTail16; ir_pure_left ⟨_, hnone16⟩
          ir_steps; ir_branch hopt_none
          · -- B7
            ir_sep_apply (relocatable_polyDecoderOwn m.Block receivingEk (ab 0 + 136#64)
              (add_ofNat_bound (ptr := ab 0) (n1 := 136) (n2 := 400) (by omega)))
            ir_exists dec'Bs; ir_exists Hdec'; ir_pure_left ⟨hdec'_len, hdec'_rec⟩
            ir_alloca_split (ab 0 + 560#64) [152, 456, 120, 400, 8]
            ir_enter
            ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full dec'Bs)) with rvMc1
            · -- Copy `ucBs.drop 8` (120B) from `selfPtr + 8` to `ab 0 + 1168`, load `ucBs[0..8]` from `ab 0`
              have huc0 : ptsTo (ab 0) .full ucBs =
                  (ptsToU64 (ab 0) .full (word64OfBytesLE ucBs 0) ∗ ptsTo (ab 0 + 8#64) .full (ucBs.drop 8)) := by
                rw [ptsTo_split_at (ab 0) ucBs 8 (by omega) (by omega)]
                unfold ptsToU64
                rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero]
              ir_sep_rw [huc0]
              ir_sep_rw [ptsTo_split_at selfPtr ucBs 8 (by omega) (by omega)]
              ir_sep_rw [ptsTo_120_to_7x16_8 (selfPtr + 8#64) (bs := ucBs.drop 8) (by simp [huc_len])]
              ir_alloca_split (ab 0 + 1168#64) [16, 16, 16, 16, 16, 16, 16, 8]
              ir_steps
              simp only [leBytes128_roundtrip, BitVec.add_assoc, BitVec.reduceAdd]
              ir_sep_rw [(ptsTo_120_to_7x16_8 (ab 0 + 1168#64) (bs := ucBs.drop 8) (by simp [huc_len])).symm]
              ir_sep_rw [(ptsTo_120_to_7x16_8 (selfPtr + 8#64) (bs := ucBs.drop 8) (by simp [huc_len])).symm]
              ir_sep_rw [(ptsTo_split_at selfPtr ucBs 8 (by omega) (by omega)).symm]
              ir_sep_rw [ptsTo_split_at (ab 0 + 1288#64) dec'Bs 336 (by omega) (by omega)]
              have hmerge456 :
                  (ptsTo (ab 0 + 1168#64) .full (ucBs.drop 8) ∗
                   ptsTo (ab 0 + 1288#64) .full (dec'Bs.take 336)) =
                  ptsTo (ab 0 + 1168#64) .full (ucBs.drop 8 ++ dec'Bs.take 336) := by
                simpa only [List.length_drop, huc_len, Nat.reduceSub, BitVec.add_assoc, BitVec.reduceAdd] using
                  (ptsTo_append (addr := ab 0 + 1168#64) (dq := .full)
                    (bs1 := ucBs.drop 8) (bs2 := dec'Bs.take 336) (by simp [huc_len, hdec'_len])).symm
              ir_sep_rw [hmerge456]
              ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full (ucBs.drop 8 ++ dec'Bs.take 336))) with rvMc2
              · ir_alloca_split outPtr [8, 456, 32, 32, 8]
                ir_steps
                ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full (ucBs.drop 8 ++ dec'Bs.take 336))) with rvMc3
                · ir_sep_rw [ptsTo_split_at (ab 0 + 136#64) dec'Bs 336 (by omega) (by omega)]
                  ir_sep_rw [ptsTo_64_to_4x16 (ab 0 + 472#64) (bs := dec'Bs.drop 336) (by simp [hdec'_len])]
                  repeat ir_step_mem
                  simp only [leBytes128_roundtrip, BitVec.add_assoc]
                  ir_sep_rw [(ptsTo_64_to_4x16 (outPtr + 464#64) (bs := dec'Bs.drop 336) (by simp [hdec'_len])).symm]
                  ir_sep_rw [(ptsTo_64_to_4x16 (ab 0 + 472#64) (bs := dec'Bs.drop 336) (by simp [hdec'_len])).symm]
                  ir_sep_rw [(ptsTo_split_at (ab 0 + 136#64) dec'Bs 336 (by omega) (by omega)).symm]
                  -- Reassemble `self.uc` at `outPtr` and `receivingEk` at `outPtr + 128`
                  have hout_sp : ptsTo (outPtr + 8#64) .full (ucBs.drop 8 ++ dec'Bs.take 336) =
                      (ptsTo (outPtr + 8#64) .full (ucBs.drop 8) ∗ ptsTo (outPtr + 128#64) .full (dec'Bs.take 336)) := by
                    simpa only [List.length_drop, huc_len, Nat.reduceSub, BitVec.add_assoc, BitVec.reduceAdd] using
                      ptsTo_append (addr := outPtr + 8#64) (dq := .full)
                        (bs1 := ucBs.drop 8) (bs2 := dec'Bs.take 336) (by simp [huc_len, hdec'_len])
                  ir_sep_rw [hout_sp]
                  have hout_uc : (ptsToU64 outPtr .full (word64OfBytesLE ucBs 0) ∗
                      ptsTo (outPtr + 8#64) .full (ucBs.drop 8) ∗ Huc) ⊢
                      UnchunkedCt1SentOwn m.Block outPtr .full self.uc := by
                    unfold ptsToU64
                    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero, ← sepConj_assoc,
                        ← ptsTo_split_at outPtr ucBs 8 (by omega) (by omega)]
                    exact huc_rec outPtr (by omega)
                  have hout_dec : (ptsTo (outPtr + 128#64) .full (dec'Bs.take 336) ∗
                      ptsTo (outPtr + 464#64) .full (dec'Bs.drop 336) ∗ Hdec') ⊢
                      PolyDecoderOwn m.Block (outPtr + 128#64) .full receivingEk := by
                    rw [← sepConj_assoc]
                    have hm : (ptsTo (outPtr + 128#64) .full (dec'Bs.take 336) ∗
                        ptsTo (outPtr + 464#64) .full (dec'Bs.drop 336)) =
                        ptsTo (outPtr + 128#64) .full dec'Bs := by
                      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
                        (ptsTo_split_at (outPtr + 128#64) dec'Bs 336 (by omega) (by omega)).symm
                    rw [hm]; exact hdec'_rec (outPtr + 128#64) (add_ofNat_bound (ptr := outPtr) (n1 := 128) (n2 := 400) (by omega))
                  ir_sep_apply hout_uc; ir_sep_apply hout_dec
                  -- Materialize 8B uninit tail at `outPtr + 528` and reclaim `selfPtr` & `ab 0`
                  refine VDec.IR.wpOps.conseq (by sep_cancel; exact Entails.rfl)
                    (VDec.IR.wpOps.materialize_uninit (outPtr + 528#64) 8 fun tail8 htail8 => ?_)
                  have hself_rec : (ptsTo selfPtr .full ucBs ∗ ptsTo (selfPtr + 128#64) .full decBs) ⊢
                      |==> ptsToUninit selfPtr 0x210 := by
                    rw [ptsToUninit_split2 selfPtr 128 400 (by decide)]; sep_frame
                  ir_sep_apply hself_rec
                  ir_alloca_reclaim (ab 0) [8, 120, 8, 400, 8, 16, 152, 456, 456, 64, 8]
                  ir_steps
                  change _ ⊢
                    (∃ₛ physAfter, ∃ₛ slotsAfter,
                      ⌜pa - ct1AckPhysNeedOf deps sendCt2PN self ≤ physAfter ∧
                        sa - ct1AckSlotsNeedOf deps sendCt2SlN self ≤ slotsAfter⌝ ∗
                      Ct1AckRecvEkResOwn m.Block outPtr .full (self.recv_ek_chunk K ep chunk) ∗
                      ptsToUninit selfPtr 0x210 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
                      m.Heap physAfter slotsAfter ∗ LogFilterOff pl dqLog logVal) ∗
                    ptsToUninit (ab 0) 1696 ∗ emp
                  rw [hopt_case]; dsimp only [Ct1AckRecvEkResOwn]
                  have hpack : (UnchunkedCt1SentOwn m.Block outPtr .full self.uc ∗
                      PolyDecoderOwn m.Block (outPtr + 128#64) .full receivingEk ∗
                      ptsTo (outPtr + 528#64) .full tail8) ⊢
                      (∃ₛ tail : List (BitVec 8),
                        ⌜outPtr.toNat + 0x218 ≤ 2 ^ 64 ∧ tail.length = 8 ∧ DecoderRecvWf receivingEk⌝ ∗
                        UnchunkedCt1SentOwn m.Block outPtr .full self.uc ∗
                        PolyDecoderOwn m.Block (outPtr + 0x80#64) .full receivingEk ∗
                        ptsTo (outPtr + 0x210#64) .full tail) := by
                    refine Entails.trans ?_ (sepExists_intro _ tail8)
                    exact pure_intro_left ⟨hout_bnd, htail8, hdec'_wf⟩
                  sep_rw [hpack]
                  refine Entails.trans (by sep_cancel : _ ⊢
                    ((∃ₛ tail : List (BitVec 8),
                        ⌜outPtr.toNat + 0x218 ≤ 2 ^ 64 ∧ tail.length = 8 ∧ DecoderRecvWf receivingEk⌝ ∗
                        UnchunkedCt1SentOwn m.Block outPtr .full self.uc ∗
                        PolyDecoderOwn m.Block (outPtr + 0x80#64) .full receivingEk ∗
                        ptsTo (outPtr + 0x210#64) .full tail) ∗
                      ptsToUninit selfPtr 0x210 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
                      m.Heap pa2 sa2 ∗ LogFilterOff pl dqLog logVal) ∗ ptsToUninit (ab 0) 1696 ∗ emp) ?_
                  refine AtomSep.sepConj_mono_left _ ?_
                  refine Entails.trans ?_ (sepExists_intro _ pa2)
                  refine Entails.trans ?_ (sepExists_intro _ sa2)
                  exact pure_intro_left ⟨by dsimp only [ct1AckPhysNeedOf]; omega,
                    by dsimp only [ct1AckSlotsNeedOf]; omega⟩
                · exact ⟨ucBs.drop 8 ++ dec'Bs.take 336, rfl⟩
                · exact ⟨by simp [huc_len, hdec'_len],
                    add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 456) (by omega),
                    add_ofNat_bound (ptr := ab 0) (n1 := 712) (n2 := 456) (by omega)⟩
              · exact ⟨ucBs.drop 8 ++ dec'Bs.take 336, rfl⟩
              · exact ⟨by simp [huc_len, hdec'_len],
                  add_ofNat_bound (ptr := ab 0) (n1 := 712) (n2 := 456) (by omega),
                  add_ofNat_bound (ptr := ab 0) (n1 := 1168) (n2 := 456) (by omega)⟩
            · exact ⟨dec'Bs, rfl⟩
            · exact ⟨by simp [hdec'_len],
                add_ofNat_bound (ptr := ab 0) (n1 := 1288) (n2 := 400) (by omega),
                add_ofNat_bound (ptr := ab 0) (n1 := 136) (n2 := 400) (by omega)⟩
          · exfalso; exact absurd hopt_none (by decide)
        | some decoded =>
          -- B0 -> B1 (`optMsg = some decoded`): call `Ct1Sent::recv_ek`, then B8 (err) or B2..B6 (ok)
          dsimp only [SpqrOptByteVecOwn] at hopt_case ⊢
          obtain ⟨hrek_nop, hrek_case⟩ := hopt_case
          have hself_rec : (ptsTo selfPtr .full ucBs ∗ ptsTo (selfPtr + 128#64) .full decBs) ⊢
              |==> ptsToUninit selfPtr 0x210 := by
            rw [ptsToUninit_split2 selfPtr 128 400 (by decide)]; sep_frame
          ir_sep_apply hself_rec
          ir_sep_apply (huc_rec (ab 0) (by omega))
          unfold SpqrByteVecOwn
          ir_exists decCap; ir_exists decBuf
          ir_pure_left ⟨hdec_hb, hdec_le, hdec_cap, hdec_ne, hdec_buf⟩
          let decHeap : SepProp :=
            if decCap = 0 then emp
            else ptsTo decBuf .full decoded ∗
              (if (Dfrac.full : Dfrac) = .full then
                ptsToUninit (decBuf + BitVec.ofNat 64 decoded.length) (decCap - decoded.length) ∗
                  m.Block decBuf decCap
               else emp)
          ir_steps; ir_branch hopt_none
          · exfalso
            exact (cap_ne_niche_words hdec_cap).1 (eq_vecNone_of_add_one ((addPState_z_iff _ _).mp hopt_none))
          · -- Repack `SpqrByteVecOwn` at `ab 0 + 536`, enter B1, call `Ct1Sent::recv_ek`
            have hdec_pack : (ptsToU64 (ab 0 + 536#64) .full (BitVec.ofNat 64 decCap) ∗
                ptsToU64 (ab 0 + 536#64 + 8#64) .full decBuf ∗
                ptsToU64 (ab 0 + 536#64 + 16#64) .full (BitVec.ofNat 64 decoded.length) ∗
                decHeap) ⊢
                SpqrByteVecOwn m.Block (ab 0 + 536#64) .full decoded := by
              unfold SpqrByteVecOwn; dsimp only [decHeap]
              apply Entails.trans _ (sepExists_intro _ decCap); apply Entails.trans _ (sepExists_intro _ decBuf)
              refine Entails.trans ?_ (pure_intro_left ⟨hdec_hb, hdec_le, hdec_cap, hdec_ne, hdec_buf⟩)
              sep_perm
            ir_sep_apply hdec_pack
            ir_alloca_split (ab 0 + 560#64) [16, 8, 128, 456, 128, 400]
            ir_enter
            ir_call (abiCallSpec 4 0 (ct1SentRecvEkSpec F K m.Heap m.Block (ab 0 + 1168#64) (ab 0) (ab 0 + 536#64)
              self.uc ep decoded pa2 sa2 (ct1RecvEkStackNeed deps)))
            · ir_exists pa3; ir_pure_left hpa3
              rcases hrek_eq : self.uc.recv_ek K ep decoded with ⟨err | p⟩ | uc'
              · -- B1 -> B8 (`.error (.err err)`) -> B9
                simp only [hrek_eq] at hrek_case ⊢
                dsimp only [Ct1SentRecvEkResOwn]
                ir_exists errPad96; ir_pure_left ⟨_, herrPad96⟩
                simp only [BitVec.add_assoc, BitVec.reduceAdd]
                unfold SpqrErrorOwn
                ir_exists errBs; ir_pure_left ⟨_, herr_match⟩
                have herr_len : errBs.length = 24 := herr_match.1
                let errExtra : SepProp :=
                  (fun (e : CryptoVerification.LibsignalSpqrV1.Error) =>
                    match e with
                    | .invalidParams msg =>
                      ∃ₛ sPtr : BitVec 64,
                        let msgBytes := msg.toUTF8.data.toList.map fun b => BitVec.ofNat 8 b.toNat
                        ⌜errBs.extract 8 16 = leBytes64 sPtr ∧
                          errBs.extract 16 24 = leBytes64 (BitVec.ofNat 64 msgBytes.length) ∧
                          sPtr.toNat + msgBytes.length ≤ 2 ^ 64⌝ ∗
                        ptsTo sPtr .discarded msgBytes
                    | _ => emp) err
                ir_sep_rw [ptsTo_24_to_16_8 (ab 0 + 1176#64) herr_len]
                ir_steps; ir_branch herr_eq
                · -- B8 -> B9
                  ir_alloca_split outPtr [8, 16, 8, 504]
                  ir_enter; ir_steps
                  simp only [leBytes128_roundtrip, BitVec.add_assoc]
                  ir_alloca_reclaim (ab 0) [128, 8]
                  ir_alloca_reclaim (ab 0 + 536#64) [24, 16, 8, 128, 456, 8, 16, 8, 96, 400]
                  refine VDec.IR.IRReaches.materialize_uninit_pre (outPtr + 32#64) 504
                    (by sep_cancel; exact Entails.rfl) fun tail504 htail504 => ?_
                  refine VDec.IR.IRReaches.conseq (by dsimp only [errExtra, resultErrNicheWord]; cases err <;> (dsimp only; sep_perm))
                    (hB9 pa3 sa2 (ptsToU64 outPtr .full resultErrNicheWord ∗
                      ptsTo (outPtr + 8#64) .full (leBytes128 (word128OfBytesLE errBs 0)) ∗
                      ptsToU64 (outPtr + 24#64) .full (word64OfBytesLE errBs 16) ∗
                      errExtra ∗ ptsTo (outPtr + 32#64) .full tail504)
                      (by dsimp only [ct1AckPhysNeedOf]; omega)
                      (by dsimp only [ct1AckSlotsNeedOf]; omega) ?_)
                  rw [hrek_case]; dsimp only [Ct1AckRecvEkResOwn]
                  apply Entails.trans _ (sepExists_intro _ tail504)
                  refine Entails.trans ?_ (pure_intro_left ⟨hout_bnd, htail504⟩)
                  have he24 : (ptsTo (outPtr + 8#64) .full (leBytes128 (word128OfBytesLE errBs 0)) ∗
                      ptsToU64 (outPtr + 24#64) .full (word64OfBytesLE errBs 16)) =
                      ptsTo (outPtr + 8#64) .full errBs := by
                    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
                      (ptsTo_24_to_16_8 (outPtr + 8#64) herr_len).symm
                  have hsp_err : (ptsTo (outPtr + 8#64) .full errBs ∗ errExtra) ⊢
                      SpqrErrorOwn (outPtr + 8#64) .full err := by
                    unfold SpqrErrorOwn; dsimp only [errExtra]
                    refine Entails.trans ?_ (sepExists_intro _ errBs)
                    exact pure_intro_left (And.intro (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 24) (by omega)) herr_match)
                  sep_rw [Entails.of_eq he24, hsp_err]; sep_perm
                · exfalso; exact absurd herr_eq (by decide)
              · simp only [hrek_eq] at hrek_case
              · -- B1 -> B2 (`.ok uc'`) -> B3 -> B4 -> B5 -> B6 -> B9
                simp only [hrek_eq] at hrek_case ⊢
                dsimp only [Ct1SentRecvEkResOwn]
                obtain ⟨uc2, ct2, mac, enc, hsend_res, henc_res, hdone_eq⟩ := hrek_case
                obtain ⟨_, hct2_len, hmac_len⟩ := send_ct2_lengths hsend_res
                have hct1_eq : uc'.ct1 = self.uc.ct1 := recv_ek_ct1_eq hrek_eq
                ir_sep_apply (unchunkedCt1SentEkRecv_reloc_nonneg m.Block (ab 0 + 1168#64) uc'
                  (add_ofNat_bound (ptr := ab 0) (n1 := 1168) (n2 := 128) (by omega)))
                ir_exists w0; ir_exists tail120; ir_exists Huc'
                ir_pure_left ⟨hw0_ne, ht120_len, huc'_rec⟩
                ir_sep_rw [ptsTo_120_to_uc (ab 0 + 1176#64) ht120_len]
                ir_steps; ir_branch herr_eq
                · exfalso; exact hw0_ne (eq_vecNone_of_add_one ((addPState_z_iff _ _).mp herr_eq))
                · -- B2: copy `uc'` to `ab 0 + 584`, call `send_ct2` -> `ab 0 + 1168`, copy `uc2` -> `ab 0 + 1112`, call `send_ct2_encoder` -> `ab 0 + 712`
                  ir_alloca_split (ab 0 + 584#64) [8, 16, 8, 32, 32, 32]
                  ir_enter; ir_steps
                  simp only [leBytes128_roundtrip, BitVec.add_assoc, BitVec.reduceAdd]
                  -- Reassemble `uc'` at `ab 0 + 584` and reclaim `ab 0 + 1168` (`0x68 + 24`)
                  have huc'_584 : (ptsToU64 (ab 0 + 584#64) .full w0 ∗
                      ptsTo (ab 0 + 592#64) .full (leBytes128 (word128OfBytesLE tail120 0)) ∗
                      ptsToU64 (ab 0 + 608#64) .full (word64OfBytesLE tail120 16) ∗
                      ptsTo (ab 0 + 616#64) .full (leBytes128 (word128OfBytesLE tail120 24)) ∗
                      ptsTo (ab 0 + 632#64) .full (leBytes128 (word128OfBytesLE tail120 40)) ∗
                      ptsTo (ab 0 + 648#64) .full (leBytes128 (word128OfBytesLE tail120 56)) ∗
                      ptsTo (ab 0 + 664#64) .full (leBytes128 (word128OfBytesLE tail120 72)) ∗
                      ptsTo (ab 0 + 680#64) .full (leBytes128 (word128OfBytesLE tail120 88)) ∗
                      ptsTo (ab 0 + 696#64) .full (leBytes128 (word128OfBytesLE tail120 104)) ∗
                      Huc') ⊢ UnchunkedCt1SentEkReceivedOwn m.Block (ab 0 + 584#64) .full uc' := by
                    have hs := ptsTo_120_to_uc (ab 0 + 592#64) ht120_len
                    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs
                    refine Entails.trans ?_ (huc'_rec (ab 0 + 584#64) (add_ofNat_bound (ptr := ab 0) (n1 := 584) (n2 := 128) (by omega)))
                    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.reduceAdd]; rw [hs]; sep_perm
                  ir_sep_apply huc'_584
                  ir_alloca_reclaim (ab 0 + 1168#64) [8, 16, 8, 16, 16, 16, 16, 16, 16]
                  ir_alloca_split (ab 0 + 1168#64) [104, 24]
                  ir_call (abiCallSpec 2 0 (ct1SentEkRecvSendCt2Spec F K m.Heap m.Block (ab 0 + 1168#64) (ab 0 + 584#64)
                    uc' (uc2, ct2, mac) (LogFilterOff pl dqLog logVal) pa3 sa2
                    (sendCt2PN uc'.ct1.length) sendCt2SlN sendCt2SN))
                  · ir_exists pa4; ir_exists sa4; ir_pure_left ⟨hpa4, hsa4⟩
                    rw [hct1_eq] at hpa4
                    dsimp only [SendCt2OutOwn]; unfold UnchunkedCt2SentOwn
                    ir_pure_left _; ir_pure_left h1168_38
                    simp only [BitVec.add_assoc, BitVec.reduceAdd]
                    ir_sep_apply (relocatable_authenticatorOwn m.Block uc2.auth (ab 0 + 1168#64) (by omega))
                    ir_exists authBs; ir_exists Hauth; ir_pure_left ⟨hauth_len, hauth_rec⟩
                    ir_sep_rw [ptsTo_48_split3 (ab 0 + 1168#64) (by omega) hauth_len]
                    ir_sep_apply (spqrByteVecOwn_unpack m.Block (ab 0 + 1224#64) ct2)
                    ir_exists ct2Cap; ir_exists ct2Buf
                    ir_pure_left ⟨_, hct2_le, hct2_cap, hct2_ne, hct2_buf⟩
                    ir_sep_apply (spqrByteVecOwn_unpack m.Block (ab 0 + 1248#64) mac)
                    ir_exists macCap; ir_exists macBuf
                    ir_pure_left ⟨_, hmac_le, hmac_cap, hmac_ne, hmac_buf⟩
                    ir_alloca_split (ab 0 + 712#64) [400, 32, 16, 8]
                    ir_steps
                    simp only [leBytes128_roundtrip, BitVec.add_assoc, BitVec.reduceAdd]
                    have huc2_1112 : (ptsTo (ab 0 + 1112#64) .full (leBytes128 (word128OfBytesLE authBs 0)) ∗
                        ptsTo (ab 0 + 1128#64) .full (leBytes128 (word128OfBytesLE authBs 16)) ∗
                        ptsTo (ab 0 + 1144#64) .full (leBytes128 (word128OfBytesLE authBs 32)) ∗
                        Hauth ∗ ptsToU64 (ab 0 + 1160#64) .full uc2.epoch) ⊢
                        UnchunkedCt2SentOwn m.Block (ab 0 + 1112#64) .full uc2 := by
                      have hs := ptsTo_48_split3 (ab 0 + 1112#64)
                        (add_ofNat_bound (ptr := ab 0) (n1 := 1112) (n2 := 48) (by omega)) hauth_len
                      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs
                      unfold UnchunkedCt2SentOwn
                      refine Entails.trans ?_ (pure_intro_left (add_ofNat_bound (ptr := ab 0) (n1 := 1112) (n2 := 0x38) (by omega)))
                      have ha : (ptsTo (ab 0 + 1112#64) .full (leBytes128 (word128OfBytesLE authBs 0)) ∗
                          ptsTo (ab 0 + 1128#64) .full (leBytes128 (word128OfBytesLE authBs 16)) ∗
                          ptsTo (ab 0 + 1144#64) .full (leBytes128 (word128OfBytesLE authBs 32)) ∗ Hauth) ⊢
                          AuthenticatorOwn m.Block (ab 0 + 1112#64) .full uc2.auth := by
                        refine Entails.trans ?_ (hauth_rec (ab 0 + 1112#64) (add_ofNat_bound (ptr := ab 0) (n1 := 1112) (n2 := 48) (by omega)))
                        rw [hs]; sep_perm
                      sep_rw [ha]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
                    ir_sep_apply huc2_1112
                    have hct2_nz : ct2Cap ≠ 0 := by omega
                    have hmac_nz : macCap ≠ 0 := by omega
                    ir_call (abiCallSpec 5 1 (sendCt2EncoderSpec m.Heap m.Block (ab 0 + 712#64) ct2Buf macBuf .full .full
                      ct2 mac enc pa4 sa4 (sendCt2EncPhysNeed deps) (sendCt2EncSlotsNeed deps)
                      (sendCt2EncStackNeed deps))) with rvEnc
                    · ir_exists pa5; ir_exists sa5; ir_pure_left ⟨hpa5, hsa5⟩
                      -- B2 -> B3 (free `macBuf`) -> B4 -> B5 (free `ct2Buf`) -> B6 (`memcpy` `ChunkedCt2SampledOwn`) -> B9
                      ir_steps; ir_branch hmac_z
                      · exfalso; exact hmac_nz ((cap_ofNat64_eq_zero_iff hmac_cap).mp (by simpa using hmac_z))
                      · ir_sep_apply (byteVecTail_reclaim m hmac_nz hmac_le hmac_cap)
                        ir_enter
                        ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block macBuf macCap pa5 sa5 deps.deallocSN))
                        · ir_steps; ir_enter; ir_branch hct2_z
                          · exfalso; exact hct2_nz ((cap_ofNat64_eq_zero_iff hct2_cap).mp (by simpa using hct2_z))
                          · ir_sep_apply (byteVecTail_reclaim m hct2_nz hct2_le hct2_cap)
                            ir_enter
                            ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ct2Buf ct2Cap pa5 sa5 deps.deallocSN))
                            · -- B6: pack `ChunkedCt2SampledOwn` at `ab 0 + 712`, `memcpy` 456B to `outPtr + 8`, jump B9
                              ir_steps
                              have hct2s_pack : (PolyEncoderOwn m.Block (ab 0 + 712#64) .full enc ∗
                                  UnchunkedCt2SentOwn m.Block (ab 0 + 1112#64) .full uc2) ⊢
                                  ChunkedCt2SampledOwn m.Block (ab 0 + 712#64) .full { uc := uc2, sending_ct2 := enc } := by
                                unfold ChunkedCt2SampledOwn
                                simp only [BitVec.add_assoc, BitVec.reduceAdd]
                                exact pure_intro_left (add_ofNat_bound (ptr := ab 0) (n1 := 712) (n2 := 0x1c8) (by omega))
                              ir_sep_apply hct2s_pack
                              ir_sep_apply (relocatable_chunkedCt2SampledOwn m.Block { uc := uc2, sending_ct2 := enc }
                                (ab 0 + 712#64) (add_ofNat_bound (ptr := ab 0) (n1 := 712) (n2 := 0x1c8) (by omega)))
                              ir_exists ct2sBs; ir_exists Hct2s; ir_pure_left ⟨hct2s_len, hct2s_rec⟩
                              ir_alloca_split outPtr [8, 456, 72]
                              ir_enter; ir_steps
                              ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full ct2sBs)) with rvMcDone
                              · ir_steps
                                ir_alloca_reclaim (ab 0) [128, 8]
                                ir_alloca_reclaim (ab 0 + 536#64) [24, 16, 8, 128, 456, 16, 16, 16, 8, 8, 8, 8, 8, 8, 8, 24, 400]
                                refine VDec.IR.IRReaches.materialize_uninit_pre (outPtr + 464#64) 72
                                  (by sep_cancel; exact Entails.rfl)
                                  fun tail72 htail72 => ?_
                                refine VDec.IR.IRReaches.conseq (by sep_perm)
                                  (hB9 pa5 sa5 (ptsToU64 outPtr .full vecNoneNicheWord ∗
                                    ptsTo (outPtr + 8#64) .full ct2sBs ∗ Hct2s ∗
                                    ptsTo (outPtr + 464#64) .full tail72)
                                    (by clear * - hpn hpa1 hpa2 hpa3 hpa4 hpa5; dsimp only [ct1AckPhysNeedOf]; omega)
                                    (by clear * - hsln hsa1 hsa2 hsa4 hsa5; dsimp only [ct1AckSlotsNeedOf]; omega) ?_)
                                rw [hdone_eq]; dsimp only [Ct1AckRecvEkResOwn]
                                sep_rw [hct2s_rec (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 0x1c8) (by omega))]
                                apply Entails.trans _ (sepExists_intro _ tail72)
                                refine Entails.trans ?_ (pure_intro_left ⟨hout_bnd, htail72⟩)
                                sep_perm
                              · exact ⟨ct2sBs, rfl⟩
                              · exact ⟨by simp [hct2s_len],
                                  add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 456) (by omega),
                                  add_ofNat_bound (ptr := ab 0) (n1 := 712) (n2 := 456) (by omega)⟩
                            · exact ⟨ct2Buf, ct2Cap, pa5, sa5, rfl⟩
                        · exact ⟨macBuf, macCap, pa5, sa5, rfl⟩
                    · exact ⟨ab 0 + 712#64, ct2Buf, macBuf, ct2, mac, enc, pa4, sa4, hct2_len, hmac_len, rfl⟩
                    · exact ⟨rfl, rfl, rfl, rfl, rfl, henc_res,
                        by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
                        add_ofNat_bound (ptr := ab 0) (n1 := 712) (n2 := 0x190) (by omega),
                        by omega, by omega, by omega, by omega⟩
                  · exact ⟨ab 0 + 1168#64, ab 0 + 584#64, uc', (uc2, ct2, mac), pa3, sa2, rfl⟩
                  · exact ⟨rfl, rfl, hsend_res,
                      by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
                      add_ofNat_bound (ptr := ab 0) (n1 := 1168) (n2 := 0x68) (by omega),
                      by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
                      add_ofNat_bound (ptr := ab 0) (n1 := 584) (n2 := 0x80) (by omega),
                      by rw [hct1_eq]; omega, by omega⟩
            · exact ⟨ab 0 + 1168#64, ab 0, ab 0 + 536#64, self.uc, ep, decoded, pa2, sa2, rfl⟩
            · exact ⟨rfl, rfl, rfl, rfl, hrek_nop,
                by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
                add_ofNat_bound (ptr := ab 0) (n1 := 1168) (n2 := 0x80) (by omega),
                by omega, by omega,
                by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
                add_ofNat_bound (ptr := ab 0) (n1 := 536) (n2 := 24) (by omega)⟩
      · exact ⟨ab 0 + 136#64, ab 0 + 536#64, .full, receivingEk, optMsg, pa1, sa1, rfl⟩
      · exact ⟨rfl, rfl, hdec_ok, hdec'_wf,
          by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
          add_ofNat_bound (ptr := ab 0) (n1 := 136) (n2 := 0x190) (by omega),
          by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
          add_ofNat_bound (ptr := ab 0) (n1 := 536) (n2 := 24) (by omega),
          by rw [hpts_eq]; omega, by rw [hpts_eq]; omega⟩
    · exact ⟨ab 0 + 136#64, chunkPtr, dqChunk, self.receiving_ek, receivingEk, chunk, pa, sa, rfl⟩
    · exact ⟨rfl, rfl, hadd_ok, hdec_wf.1,
        by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
        add_ofNat_bound (ptr := ab 0) (n1 := 136) (n2 := 0x190) (by omega),
        hchk_bnd, by omega, by omega⟩
  · exact ⟨decBs, rfl⟩
  · exact ⟨by simp [hdec_len],
      add_ofNat_bound (ptr := ab 0) (n1 := 136) (n2 := 400) (by omega),
      add_ofNat_bound (ptr := selfPtr) (n1 := 128) (n2 := 400) (by omega)⟩

section ConcreteContracts
variable {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} {m : MallocngIface onExit pl}

@[expose] def ekRecvAckPhysNeed (deps : SpqrRecvDeps F K onExit pl ctx m) : Nat → Nat :=
  ekRecvAckPhysNeedOf deps (sendCt2PhysNeed deps)
@[expose] def ekRecvAckSlotsNeed (deps : SpqrRecvDeps F K onExit pl ctx m) : Nat :=
  ekRecvAckSlotsNeedOf deps (sendCt2SlotsNeed deps)
@[expose] def ekRecvAckStackNeed (deps : SpqrRecvDeps F K onExit pl ctx m) : Nat :=
  ekRecvAckStackNeedOf deps (sendCt2StackNeed deps)
@[expose] def ct1AckPhysNeed (deps : SpqrRecvDeps F K onExit pl ctx m) :
    CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged
      spqrPolyApi (spqrAuthApi F) → Nat :=
  ct1AckPhysNeedOf deps (sendCt2PhysNeed deps)
@[expose] def ct1AckSlotsNeed (deps : SpqrRecvDeps F K onExit pl ctx m) :
    CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged
      spqrPolyApi (spqrAuthApi F) → Nat :=
  ct1AckSlotsNeedOf deps (sendCt2SlotsNeed deps)
@[expose] def ct1AckStackNeed (deps : SpqrRecvDeps F K onExit pl ctx m) : Nat :=
  ct1AckStackNeedOf deps (sendCt2StackNeed deps)

theorem ek_recv_ct1_sampled_recv_ct1_ack_ok [SepPersistent ctx]
    (hpl : SpqrRecvPlacement pl) (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m) (outPtr selfPtr : BitVec 64)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled
      spqrPolyApi (spqrAuthApi F)) (ep : Epoch)
    (res : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F))
    (dqLog : Dfrac) (logVal : BitVec 64) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr ekRecvCt1SampledRecvCt1AckAtom.id) ctx
      (ekRecvCt1SampledRecvCt1AckSpec F K m.Heap m.Block outPtr selfPtr self ep res
        (LogFilterOff pl dqLog logVal) pa sa (ekRecvAckPhysNeed deps self.uc.ct1.length)
        (ekRecvAckSlotsNeed deps) (ekRecvAckStackNeed deps)) :=
  ek_recv_ct1_sampled_recv_ct1_ack_of_send_ct2 hpl hctx deps
    (sendCt2PhysNeed deps) (sendCt2SlotsNeed deps) (sendCt2StackNeed deps)
    (ct1_sent_ek_recv_send_ct2_ok hpl hctx deps) outPtr selfPtr self ep res dqLog logVal pa sa

theorem ct1_ack_recv_ek_chunk_ok [SepPersistent ctx]
    (hpl : SpqrRecvPlacement pl) (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m) (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged
      spqrPolyApi (spqrAuthApi F)) (ep : Epoch) (chunk : Chunk)
    (dqLog : Dfrac) (logVal : BitVec 64) (pa sa : Nat) :
    AbiCallOk onExit (pl.atomAddr ct1AckRecvEkChunkAtom.id) ctx
      (ct1AckRecvEkChunkSpec F K m.Heap m.Block outPtr selfPtr chunkPtr dqChunk self ep chunk
        (LogFilterOff pl dqLog logVal) pa sa (ct1AckPhysNeed deps self)
        (ct1AckSlotsNeed deps self) (ct1AckStackNeed deps)) :=
  ct1_ack_recv_ek_chunk_of_send_ct2 hpl hctx deps
    (sendCt2PhysNeed deps) (sendCt2SlotsNeed deps) (sendCt2StackNeed deps)
    (ct1_sent_ek_recv_send_ct2_ok hpl hctx deps)
    outPtr selfPtr chunkPtr dqChunk self ep chunk dqLog logVal pa sa

end ConcreteContracts

end LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraid
