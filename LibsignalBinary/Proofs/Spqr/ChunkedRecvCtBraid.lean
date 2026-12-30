/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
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
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5RecvEkChunkDecomp
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.PolyBase
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.RawVecBase
import LibsignalBinary.Proofs.Common.FastSep

/-!
# SPQR v1.6.0 Braided `send_ct` Receive Contracts (`ChunkedRecvCtBraid`)

Proves `AbiCallOk` for `Ct1Acknowledged::recv_ek_chunk` (`ct1_ack_recv_ek_chunk_of_send_ct2`) via
ProofLib V5 decompiled IR (`GeneratedLean.VDec.SpqrV5RecvEkChunkDecomp`) and re-exports
`EkReceivedCt1Sampled::recv_ct1_ack` from `ChunkedRecvCtBraidAck` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraid
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk MachineRegs SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU64 ptsToUninit sepConj_assoc sepConj_emp sepConj_mono sepConj_mono_left
  sepExists_intro sepExists_elim pure_sepConj_elim_left pers_dup ptsTo_append
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_relocs)
open ProofLib.Arm64.V4 (
  Arm64Loc Arm64EnvCtx Arm64AtomCalleeDesc FrameChunksAbLayout
  callConvToCallSig? aapcs64CallConv aapcs64Sret
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked aapcs64GprVals
  arm64ExtSound_empty arm64ExtSound_withCallFam_abiCallOk_gpr arm64ExtSound_withCallFam_sret
  arm64ProgLinked_empty abiCallOk_of_wpProgCall_gpr
  mkV4SretSpec wpProgOps_call_ext_gpr0 wpProgOps_call_ext_gpr1 wpProgOps_call_ext_sret
  wpProgOps_call_ext_gpr0_bupd
)
open ProofLib.V4 (SymId CallConvId AllocaId Val V4CallSpec wpBlockTerm wpOps)
open ProofLib.Core.V5 (MidProg MidFn wpProgCall)
open GeneratedLean.VDec.SpqrV5RecvEkChunkDecomp (
  spqrRecvEkChunk_cc spqrRecvEkChunk_ccEntries spqrRecvEkChunk_ccTable
  spqrRecvEkChunk_hints spqrRecvEkChunk_l1 spqrRecvEkChunk_l2
  spqrRecvEkChunk_atom_ok spqrRecvEkChunk_no_tpidr spqrRecvEkChunk_atom_no_tpidr_ok
  spqrRecvEkChunk_lowerSoundWith
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Epoch Chunk PolyDecoder MlKem spqrPolyApi spqrAuthApi)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1Sent Ct1SentEkReceived)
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

private theorem decode128_drop8_eq (bs : List (BitVec 8)) (off : Nat) (h8 : 8 ≤ off) (h : off + 16 ≤ bs.length) :
    leBytes128 (ProofLib.V4.Val.decodeLE .w128 (List.take ProofLib.V4.MemW.w128.bytes (List.drop off bs))).as128 =
      leBytes128 (word128OfBytesLE (bs.drop 8) (off - 8)) := by
  dsimp only [ProofLib.V4.Val.decodeLE, ProofLib.V4.Val.as128, ProofLib.V4.MemW.bytes]
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp; omega), List.drop_zero,
      List.take_of_length_le (by simp),
      AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs.drop 8) (off := off - 8) (by simp; omega),
      List.drop_drop, show 8 + (off - 8) = off by omega]

private theorem decode64_drop8_eq (bs : List (BitVec 8)) (off : Nat) (h8 : 8 ≤ off) (h : off + 8 ≤ bs.length) :
    leBytes64 (ProofLib.V4.Val.decodeLE .w64 (List.take ProofLib.V4.MemW.w64.bytes (List.drop off bs))).as64 =
      leBytes64 (word64OfBytesLE (bs.drop 8) (off - 8)) := by
  dsimp only [ProofLib.V4.Val.decodeLE, ProofLib.V4.Val.as64, ProofLib.V4.MemW.bytes]
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp; omega), List.drop_zero,
      List.take_of_length_le (by simp),
      AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs.drop 8) (off := off - 8) (by simp; omega),
      List.drop_drop, show 8 + (off - 8) = off by omega]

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

private def gprPre1 (sp : AbiSpec) (xs : List (BitVec 64)) : SepProp :=
  match xs with | [a0] => sp.pre { ({} : MachineRegs) with x0 := a0 } | _ => ⌜False⌝
private def gprPre2 (sp : AbiSpec) (xs : List (BitVec 64)) : SepProp :=
  match xs with | [a0, a1] => sp.pre { ({} : MachineRegs) with x0 := a0, x1 := a1 } | _ => ⌜False⌝
private def gprPre3 (sp : AbiSpec) (xs : List (BitVec 64)) : SepProp :=
  match xs with | [a0, a1, a2] => sp.pre { ({} : MachineRegs) with x0 := a0, x1 := a1, x2 := a2 } | _ => ⌜False⌝
private def gprPre4 (sp : AbiSpec) (xs : List (BitVec 64)) : SepProp :=
  match xs with | [a0, a1, a2, a3] => sp.pre { ({} : MachineRegs) with x0 := a0, x1 := a1, x2 := a2, x3 := a3 } | _ => ⌜False⌝
private def gprPre5 (sp : AbiSpec) (xs : List (BitVec 64)) : SepProp :=
  match xs with | [a0, a1, a2, a3, a4] => sp.pre { ({} : MachineRegs) with x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4 } | _ => ⌜False⌝

private def gprPost10 (sp : AbiSpec) (xs _ : List (BitVec 64)) : SepProp :=
  match xs with | [a0] => sp.post { ({} : MachineRegs) with x0 := a0 } {} | _ => ⌜False⌝
private def gprPost20 (sp : AbiSpec) (xs _ : List (BitVec 64)) : SepProp :=
  match xs with | [a0, a1] => sp.post { ({} : MachineRegs) with x0 := a0, x1 := a1 } {} | _ => ⌜False⌝
private def gprPost30 (sp : AbiSpec) (xs _ : List (BitVec 64)) : SepProp :=
  match xs with | [a0, a1, a2] => sp.post { ({} : MachineRegs) with x0 := a0, x1 := a1, x2 := a2 } {} | _ => ⌜False⌝
private def gprPost40 (sp : AbiSpec) (xs _ : List (BitVec 64)) : SepProp :=
  match xs with | [a0, a1, a2, a3] => sp.post { ({} : MachineRegs) with x0 := a0, x1 := a1, x2 := a2, x3 := a3 } {} | _ => ⌜False⌝
private def gprPost31 (sp : AbiSpec) (xs rs : List (BitVec 64)) : SepProp :=
  match xs, rs with
  | [a0, a1, a2], [r0] => sp.post { ({} : MachineRegs) with x0 := a0, x1 := a1, x2 := a2 } { ({} : MachineRegs) with x0 := r0 }
  | _, _ => ⌜False⌝
private def gprPost51 (sp : AbiSpec) (xs rs : List (BitVec 64)) : SepProp :=
  match xs, rs with
  | [a0, a1, a2, a3, a4], [r0] =>
    sp.post { ({} : MachineRegs) with x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4 } { ({} : MachineRegs) with x0 := r0 }
  | _, _ => ⌜False⌝

private def sretPre1 (sp : AbiSpec) (sr : BitVec 64) (xs : List (BitVec 64)) : SepProp :=
  match xs with | [a0] => sp.pre { ({} : MachineRegs) with x0 := a0, x8 := sr } | _ => ⌜False⌝

private def sretPost1 (sp : AbiSpec) (sr : BitVec 64) (xs : List (BitVec 64)) : SepProp :=
  match xs with | [a0] => sp.post { ({} : MachineRegs) with x0 := a0, x8 := sr } {} | _ => ⌜False⌝

private theorem ct1Ack_ab0_align16 {ab : AllocaId → BitVec 64}
    (hAb : FrameChunksAbLayout 1760 spqrRecvEkChunk_hints.chunks ab) :
    (ab 0).toNat % 16 = 0 := by
  rcases hAb with ⟨sp0, hsp16, rfl⟩
  have hOff : (ProofLib.Arm64.V4.frameChunkAllocaOffAux (-(1760 : Nat)) 0 spqrRecvEkChunk_hints.chunks).getD (-(1760 : Nat)) = -1760 := by
    decide +kernel
  have hBv : ProofLib.V4.L1.intToBv64 (-1760) = -1760#64 := by decide +kernel
  have h0 : ProofLib.Arm64.V4.frameChunksAb sp0 1760 spqrRecvEkChunk_hints.chunks 0 = sp0 - 1760#64 := by
    dsimp only [ProofLib.Arm64.V4.frameChunksAb]
    rw [hOff, hBv]; bv_solve
  rw [h0]
  have hlt : sp0.toNat < 2 ^ 64 := sp0.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

private theorem entails_bupd_wpOps_call {P_prog : MidProg} {ext : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp} {P P' R : SepProp}
    (h1 : P ⊢ |==> P')
    (h2 : (P' ∗ R) ⊢ wpOps (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k) :
    (P ∗ R) ⊢ wpOps (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k :=
  Entails.trans (sepConj_mono h1 Entails.rfl)
    (Entails.trans (AtomSep.bupd_frame_r _ _)
      (Entails.trans (AtomSep.bupd_mono h2)
        (ProofLib.Core.V5.instElimBupdWpOpsProgCall ProofLib.Arm64.V4.arm64V4Arch P_prog ext cfg ab (fun o _ => onExit o) sym cc argVars rest env k).elim_bupd))

private theorem entails_materialize_wpOps_call {P_prog : MidProg} {ext : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp} {R : SepProp} (addr : BitVec 64) (len : Nat)
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      (ptsTo addr .full bs ∗ R) ⊢ wpOps (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
        .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k) :
    (ptsToUninit addr len ∗ R) ⊢ wpOps (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased P_prog ext cfg (fun o _ => onExit o))
      .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k :=
  (ProofLib.Core.V5.instElimUninitWpOpsProgCall ProofLib.Arm64.V4.arm64V4Arch P_prog ext cfg ab (fun o _ => onExit o)
    sym cc argVars rest env k).elim_uninit addr len R h

private theorem entails_ptsToUninit_va_bound {addr : BitVec 64} {len : Nat} {R Q : SepProp}
    (hpos : 0 < len) (hk : addr.toNat + len ≤ 2 ^ 64 → (ptsToUninit addr len ∗ R) ⊢ Q) :
    (ptsToUninit addr len ∗ R) ⊢ Q := by
  ipm enter as [hU, hR]
  refine AtomSep.IPM.EnvsEntails.elim_spatial_assert_pure
    (P := ptsToUninit addr len) (Δs' := .leaf "hR" R) (by simp [AtomSep.IPM.Env.interp])
    (AtomSep.ptsToUninit_va_bound hpos) fun hVa => ?_
  ipm exit
  exact Entails.trans (by sep_cancel) (hk (by dsimp only [USER_VA_LIMIT] at hVa; omega))

private theorem entails_unpack_reloc {sz : Nat} {P : BitVec 64 → SepProp} {rest Q : SepProp}
    (hRel : Relocatable sz P) (ptr : BitVec 64) (hbnd : ptr.toNat + sz ≤ 2 ^ 64)
    (hk : ∀ (bs : List (BitVec 8)) (H : SepProp), bs.length = sz →
      (∀ dst, dst.toNat + sz ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ P dst) →
      (ptsTo ptr .full bs ∗ H ∗ rest) ⊢ Q) :
    (P ptr ∗ rest) ⊢ Q := by
  refine Entails.trans (sepConj_mono (hRel ptr hbnd) Entails.rfl) ?_
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro bs
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro H
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨hlen, hrec⟩
  refine Entails.trans (by sep_perm) (hk bs H hlen hrec)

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
  have hrelocs_ok : ct1AckRecvEkChunkAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        ([0x5c, 0x68, 0x74, 0x94, 0xfc, 0x140, 0x154, 0x168, 0x180, 0x198,
          0x1ec, 0x200, 0x248] : List Nat).contains r.offset
      else true) = true := by decide +kernel
  have hven : ctx ⊢ AtomVeneersLoaded ct1AckRecvEkChunkAtom pl := by
    refine Entails.trans (by sep_cancel : ctx ⊢ emp) (atomVeneersLoaded_of_relocs ?_)
    intro r hr hk
    have hr' := List.all_eq_true.mp hrelocs_ok r hr
    have hck : (r.kind == .call26 || r.kind == .jump26) = true := by
      rcases hk with h | h <;> simp [h]
    simp only [hck, ↓reduceIte, List.contains_eq_mem, decide_eq_true_eq] at hr'
    exact hpl.ven_ct1_ack r.offset hr'
  let mcs := Nat.max deps.addChunkSN (Nat.max deps.decodedMsgSN (Nat.max (ct1RecvEkStackNeed deps)
    (Nat.max sendCt2SN (Nat.max (sendCt2EncStackNeed deps) (Nat.max deps.deallocSN deps.dropSortedSet16SN)))))
  let symAddr : SymId → BitVec 64 := fun
    | 0 => pl.symAddr "memcpy"
    | 1 => pl.symAddr spqrPolyDecoderAddChunkSym
    | 2 => pl.symAddr spqrPolyDecoderDecodedMsgSym
    | 3 => pl.atomAddr ct1SentRecvEkAtom.id
    | 4 => pl.atomAddr ct1SentEkRecvSendCt2Atom.id
    | 5 => pl.atomAddr sendCt2EncoderAtom.id
    | 6 => pl.symAddr rustDeallocSym
    | 7 => pl.atomAddr dropGlueSortedSet16Atom.id
    | _ => pl.atomAddr ct1AckRecvEkChunkAtom.id
  let stackOf : SymId → Nat := fun
    | 0 => 0
    | 1 => deps.addChunkSN
    | 2 => deps.decodedMsgSN
    | 3 => ct1RecvEkStackNeed deps
    | 4 => sendCt2SN
    | 5 => sendCt2EncStackNeed deps
    | 6 => deps.deallocSN
    | 7 => deps.dropSortedSet16SN
    | _ => ct1AckStackNeedOf deps sendCt2SN
  -- Parameterized specs for the 8 callees
  let mcAbi (bs : List (BitVec 8)) : AbiSpec := memcpyUninitSpec .full bs
  let addAbi (x : BitVec 64 × BitVec 64 × Dfrac × PolyDecoder × PolyDecoder × Chunk × Nat × Nat) : AbiSpec :=
    polyDecoderAddChunkCallSpec m.Heap m.Block x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
      x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 deps.addChunkPhysNeed deps.addChunkSlotsNeed deps.addChunkSN
  let decAbi (x : BitVec 64 × BitVec 64 × Dfrac × PolyDecoder × Option (List (BitVec 8)) × Nat × Nat) : AbiSpec :=
    polyDecoderDecodedMsgCallSpec m.Heap m.Block x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
      x.2.2.2.2.2.1 x.2.2.2.2.2.2 (deps.decodedMsgPhysNeed x.2.2.2.1.ptsNeeded)
      (deps.decodedMsgSlotsNeed x.2.2.2.1.ptsNeeded) deps.decodedMsgSN
  let rekAbi (x : BitVec 64 × BitVec 64 × BitVec 64 × Ct1Sent (spqrAuthApi F) × Epoch × List (BitVec 8) × Nat × Nat) : AbiSpec :=
    ct1SentRecvEkSpec F K m.Heap m.Block x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
      x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2 (ct1RecvEkStackNeed deps)
  let sct2Abi (x : BitVec 64 × BitVec 64 × Ct1SentEkReceived (spqrAuthApi F) ×
      (CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct2Sent (spqrAuthApi F) × List (BitVec 8) × List (BitVec 8)) ×
      Nat × Nat) : AbiSpec :=
    ct1SentEkRecvSendCt2Spec F K m.Heap m.Block x.1 x.2.1 x.2.2.1 x.2.2.2.1
      (LogFilterOff pl dqLog logVal) x.2.2.2.2.1 x.2.2.2.2.2 (sendCt2PN x.2.2.1.ct1.length) sendCt2SlN sendCt2SN
  let encAbi (x : { t : BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 8) × List (BitVec 8) ×
      CryptoVerification.LibsignalSpqrV1.PolyEncoder × Nat × Nat // t.2.2.2.1.length = 128 ∧ t.2.2.2.2.1.length = 32 }) : AbiSpec :=
    sendCt2EncoderSpec m.Heap m.Block x.1.1 x.1.2.1 x.1.2.2.1 .full .full x.1.2.2.2.1 x.1.2.2.2.2.1
      x.1.2.2.2.2.2.1 x.1.2.2.2.2.2.2.1 x.1.2.2.2.2.2.2.2
      (sendCt2EncPhysNeed deps) (sendCt2EncSlotsNeed deps) (sendCt2EncStackNeed deps)
  let deallocAbi (x : BitVec 64 × Nat × Nat × Nat) : AbiSpec :=
    freeBlockNoRefundSpec m.Heap m.Block x.1 x.2.1 x.2.2.1 x.2.2.2 deps.deallocSN
  let dropAbi (x : { t : BitVec 64 × List CryptoVerification.LibsignalSpqrV1.SortedSetPt × Nat × Nat // t.2.1.length = 16 }) : AbiSpec :=
    dropGlueSpec m.Heap x.1.1 0x180 (SortedSetSliceOwn m.Block x.1.1 .full x.1.2.1) x.1.2.2.1 x.1.2.2.2 deps.dropSortedSet16SN
  let ext0 := Arm64EnvCtx.empty symAddr spqrRecvEkChunk_ccTable
  let ext1 := ext0.withCallFam 0 1 (fun bs => mkV4GprSpec 1 3 1 (gprPre3 (mcAbi bs)) (gprPost31 (mcAbi bs)))
  let ext2 := ext1.withCallFam 1 2 (fun x => mkV4GprSpec 2 2 0 (gprPre2 (addAbi x)) (gprPost20 (addAbi x)))
  let ext3 := ext2.withCallFam 2 3 (fun x => mkV4SretSpec 3 1 (sretPre1 (decAbi x)) (sretPost1 (decAbi x)))
  let ext4 := ext3.withCallFam 3 4 (fun x => mkV4GprSpec 4 4 0 (gprPre4 (rekAbi x)) (gprPost40 (rekAbi x)))
  let ext5 := ext4.withCallFam 4 2 (fun x => mkV4GprSpec 2 2 0 (gprPre2 (sct2Abi x)) (gprPost20 (sct2Abi x)))
  let ext6 := ext5.withCallFam 5 5 (fun x => mkV4GprSpec 5 5 1 (gprPre5 (encAbi x)) (gprPost51 (encAbi x)))
  let ext7 := ext6.withCallFam 6 6 (fun x => mkV4GprSpec 6 3 0 (gprPre3 (deallocAbi x)) (gprPost30 (deallocAbi x)))
  let ext := ext7.withCallFam 7 7 (fun x => mkV4GprSpec 7 1 0 (gprPre1 (dropAbi x)) (gprPost10 (dropAbi x)))
  have hcc0 : spqrRecvEkChunk_ccTable.lookup 0 = some (aapcs64CallConv 4 0 0 0 false) := by decide +kernel
  have hcc0' : spqrRecvEkChunk_ccTable.lookup 0 = some spqrRecvEkChunk_cc := by decide +kernel
  have hcc1 : spqrRecvEkChunk_ccTable.lookup 1 = some (aapcs64CallConv 3 1 0 0 false) := by decide +kernel
  have hcc2 : spqrRecvEkChunk_ccTable.lookup 2 = some (aapcs64CallConv 2 0 0 0 false) := by decide +kernel
  have hcc3 : spqrRecvEkChunk_ccTable.lookup 3 = some (aapcs64Sret 1) := by decide +kernel
  have hcc4 : spqrRecvEkChunk_ccTable.lookup 4 = some (aapcs64CallConv 4 0 0 0 false) := by decide +kernel
  have hcc5 : spqrRecvEkChunk_ccTable.lookup 5 = some (aapcs64CallConv 5 1 0 0 false) := by decide +kernel
  have hcc6 : spqrRecvEkChunk_ccTable.lookup 6 = some (aapcs64CallConv 3 0 0 0 false) := by decide +kernel
  have hcc7 : spqrRecvEkChunk_ccTable.lookup 7 = some (aapcs64CallConv 1 0 0 0 false) := by decide +kernel
  have hExt0 : Arm64ExtSound onExit ctx ext0 stackOf .sysv := arm64ExtSound_empty symAddr spqrRecvEkChunk_ccTable stackOf
  have hExt1 : Arm64ExtSound onExit ctx ext1 stackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr hExt0 hcc1 (fun _ => le_refl _)
      (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl) (fun bs => deps.memcpy_ok .full bs)
  have hExt2 : Arm64ExtSound onExit ctx ext2 stackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr hExt1 hcc2 (fun _ => le_refl _)
      (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun x => deps.poly_add_chunk_ok x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2)
  have hExt3 : Arm64ExtSound onExit ctx ext3 stackOf .sysv :=
    arm64ExtSound_withCallFam_sret hExt2 hcc3 (fun _ => le_refl _)
      (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun x => deps.poly_decoded_msg_ok x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
  have hExt4 : Arm64ExtSound onExit ctx ext4 stackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr hExt3 hcc4 (fun _ => le_refl _)
      (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun x => ct1_sent_recv_ek_ok hpl hctx deps x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2)
  have hExt5 : Arm64ExtSound onExit ctx ext5 stackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr hExt4 hcc2 (fun _ => le_refl _)
      (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun x => hsend_ct2 x.1 x.2.1 x.2.2.1 x.2.2.2.1 dqLog logVal x.2.2.2.2.1 x.2.2.2.2.2)
  have hExt6 : Arm64ExtSound onExit ctx ext6 stackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr hExt5 hcc5 (fun _ => le_refl _)
      (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun x => send_ct2_encoder_ok hpl hctx deps x.1.1 x.1.2.1 x.1.2.2.1 .full .full
        x.1.2.2.2.1 x.1.2.2.2.2.1 x.1.2.2.2.2.2.1 x.1.2.2.2.2.2.2.1 x.1.2.2.2.2.2.2.2 x.2.1 x.2.2)
  have hExt7 : Arm64ExtSound onExit ctx ext7 stackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr hExt6 hcc6 (fun _ => le_refl _)
      (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun x => deps.dealloc_no_refund_ok x.1 x.2.1 x.2.2.1 x.2.2.2)
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr hExt7 hcc7 (fun _ => le_refl _)
      (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun x => deps.drop_sorted_set16_ok x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2)
  let P : MidProg := MidProg.add MidProg.empty 8
    { fn := spqrRecvEkChunk_l2
      cc := 0
      abPred := FrameChunksAbLayout 1760 spqrRecvEkChunk_hints.chunks }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv := by
    refine (arm64ProgLinked_empty hExt).add hcc0' ?_
    intro envCtx hSym _hInd hCC hEnvCalls
    have hStackLe : ∀ d ∈ spqrRecvEkChunk_hints.callees, stackOf d.sym ≤ mcs := by
      intro d hd
      simp only [spqrRecvEkChunk_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [stackOf, mcs]; grind)
    refine spqrRecvEkChunk_lowerSoundWith onExit pl ctx envCtx mcs (fun d => stackOf d.sym)
      hcode hven hStackLe ?_
    refine ProofLib.Arm64.V5.Arm64ExtCallee.lowerCallsBridge hEnvCalls ?_
    intro d hd
    simp only [spqrRecvEkChunk_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, rfl, by simp only [LinkPlacement.resolveTarget_sym_zero, LinkPlacement.resolveTarget_atom_zero]; rfl⟩
  let topAbi := ct1AckRecvEkChunkSpec F K m.Heap m.Block outPtr selfPtr chunkPtr dqChunk
    self ep chunk (LogFilterOff pl dqLog logVal) pa sa
    (ct1AckPhysNeedOf deps sendCt2PN self) (ct1AckSlotsNeedOf deps sendCt2SlN self)
    (ct1AckStackNeedOf deps sendCt2SN)
  refine abiCallOk_of_wpProgCall_gpr (sym := 8) (ccId := 0) (nArgs := 4) (nRets := 0) (tp := 0#64)
    hLinked hcc0 (le_refl _)
    (gprPre4 topAbi) (gprPost40 topAbi)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hLen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  swap
  · simp at hLen
  dsimp only [gprPre4, topAbi, ct1AckRecvEkChunkSpec, ct1AckPhysNeedOf, ct1AckSlotsNeedOf, ct1AckStackNeedOf]
  rw [AtomSep.sepConj_comm ctx, AtomSep.sepConj_assoc]
  apply pure_sepConj_elim_left
  rintro ⟨hx0, hx1, hx2, hx3, hnop, hdec_wf, hout_al, hout_bnd, hself_al, hself_bnd, hchk_bnd, hpn, hsln⟩
  change x0 = outPtr at hx0; change x1 = selfPtr at hx1; change x2 = ep at hx2; change x3 = chunkPtr at hx3
  subst x0 x1 x2 x3
  obtain ⟨receivingEk, optMsg, hadd_ok, hdec_ok, hopt_case⟩ := ct1_ack_recv_ek_pure hnop
  -- Drop `ctx` (no longer needed inside `wpProgCall`)
  refine Entails.trans (by sep_cancel : _ ⊢
    ptsToUninit outPtr 0x218 ∗ UnchunkedCt1SentOwn m.Block selfPtr .full self.uc ∗
    PolyDecoderOwn m.Block (selfPtr + 0x80#64) .full self.receiving_ek ∗
    ChunkOwn chunkPtr dqChunk chunk ∗ m.Heap pa sa ∗ LogFilterOff pl dqLog logVal) ?_
  prog_inline
  intro ab hAb
  have hab_al16 : (ab 0).toNat % 16 = 0 := ct1Ack_ab0_align16 hAb
  prog_alloca_split (ab 0) into [1696]
  refine Entails.trans (by sep_perm) (entails_ptsToUninit_va_bound (addr := ab 0) (len := 1696) (by decide) fun hab_bnd => ?_)
  -- Helper lemmas for `ext.calls`
  have hExt_drop : ∀ x, ext.calls 7 7 (mkV4GprSpec 7 1 0 (gprPre1 (dropAbi x)) (gprPost10 (dropAbi x))) :=
    fun x => Arm64EnvCtx.withCallFam_self _ _ _ _ x
  have hExt_dealloc : ∀ x, ext.calls 6 6 (mkV4GprSpec 6 3 0 (gprPre3 (deallocAbi x)) (gprPost30 (deallocAbi x))) :=
    fun x => Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ _ _ _ x)
  have hExt_enc : ∀ x, ext.calls 5 5 (mkV4GprSpec 5 5 1 (gprPre5 (encAbi x)) (gprPost51 (encAbi x))) :=
    fun x => Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ _ _ _ x))
  have hExt_sct2 : ∀ x, ext.calls 4 2 (mkV4GprSpec 2 2 0 (gprPre2 (sct2Abi x)) (gprPost20 (sct2Abi x))) :=
    fun x => Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
      (Arm64EnvCtx.withCallFam_self _ _ _ _ x)))
  have hExt_rek : ∀ x, ext.calls 3 4 (mkV4GprSpec 4 4 0 (gprPre4 (rekAbi x)) (gprPost40 (rekAbi x))) :=
    fun x => Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
      (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ _ _ _ x))))
  have hExt_dec : ∀ x, ext.calls 2 3 (mkV4SretSpec 3 1 (sretPre1 (decAbi x)) (sretPost1 (decAbi x))) :=
    fun x => Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
      (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ _ _ _ x)))))
  have hExt_add : ∀ x, ext.calls 1 2 (mkV4GprSpec 2 2 0 (gprPre2 (addAbi x)) (gprPost20 (addAbi x))) :=
    fun x => Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
      (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
        (Arm64EnvCtx.withCallFam_self _ _ _ _ x))))))
  have hExt_mc : ∀ bs, ext.calls 0 1 (mkV4GprSpec 1 3 1 (gprPre3 (mcAbi bs)) (gprPost31 (mcAbi bs))) :=
    fun bs => Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
      (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
        (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ _ _ _ bs)))))))
  -- Unpack `self.uc` (128B) and `self.receiving_ek` (400B) via `Relocatable`
  refine Entails.trans (by sep_perm) (entails_unpack_reloc
    (relocatable_unchunkedCt1SentOwn m.Block self.uc) selfPtr (by omega) fun ucBs Huc huc_len huc_rec => ?_)
  refine Entails.trans (by sep_perm) (entails_unpack_reloc
    (relocatable_polyDecoderOwn m.Block self.receiving_ek) (selfPtr + 0x80#64)
    (add_ofNat_bound (ptr := selfPtr) (n1 := 0x80) (n2 := 0x190) (by omega)) fun decBs Hdec hdec_len hdec_rec => ?_)
  -- B0: split `ab 0` (1696B), copy `ucBs` (128B), `memcpy` `decBs` (400B), `add_chunk`, `decoded_message`
  prog_alloca_split (ab 0) into [8, 8, 16, 16, 16, 16, 16, 16, 16, 8, 400, 24, 1136]
  rw [ptsTo_128_to_8x16 selfPtr huc_len]
  prog_enter
  prog_steps_block
  -- Call 0: `memcpy(ab 0 + 136, selfPtr + 128, 400)`
  apply wpProgOps_call_ext_gpr1 (xs := [ab 0 + 136#64, selfPtr + 128#64, 400#64])
    rfl (hExt_mc decBs) rfl rfl
  · dsimp only [gprPre3, mcAbi, memcpyUninitSpec]
    rw [hdec_len]
    sep_cancel
    · exact ⟨rfl,
        add_ofNat_bound (ptr := ab 0) (n1 := 136) (n2 := 400) (by omega),
        add_ofNat_bound (ptr := selfPtr) (n1 := 128) (n2 := 400) (by omega)⟩
    · exact Entails.rfl
  · intro rvMc0
    dsimp only [gprPost31, mcAbi, memcpyUninitSpec]
    refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono
      (hdec_rec (ab 0 + 136#64) (add_ofNat_bound (ptr := ab 0) (n1 := 136) (n2 := 400) (by omega))) Entails.rfl) ?_)
    prog_steps_block
    -- Call 1: `PolyDecoder::add_chunk(ab 0 + 136, chunkPtr)`
    apply wpProgOps_call_ext_gpr0 (xs := [ab 0 + 136#64, chunkPtr]) rfl
      (hExt_add (ab 0 + 136#64, chunkPtr, dqChunk, self.receiving_ek, receivingEk, chunk, pa, sa))
      rfl rfl
    · dsimp only [gprPre2, addAbi, polyDecoderAddChunkCallSpec]
      sep_cancel
      · exact ⟨rfl, rfl, hadd_ok, hdec_wf.1,
          by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
          add_ofNat_bound (ptr := ab 0) (n1 := 136) (n2 := 0x190) (by omega),
          hchk_bnd, by omega, by omega⟩
      · exact Entails.rfl
    · dsimp only [gprPost20, addAbi, polyDecoderAddChunkCallSpec]
      rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro pa1
      rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro sa1
      rw [sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨hpa1, hsa1, hdec'_poly_wf, hpts_eq⟩
      have hdec'_wf : DecoderRecvWf receivingEk := ⟨hdec'_poly_wf, by rw [hpts_eq]; exact hdec_wf.2⟩
      prog_steps_block
      -- Call 2: `PolyDecoder::decoded_message(ab 0 + 136, sret = ab 0 + 536)`
      apply wpProgOps_call_ext_sret (sretPtr := ab 0 + 536#64) (xs := [ab 0 + 136#64]) rfl
        (hExt_dec (ab 0 + 136#64, ab 0 + 536#64, .full, receivingEk, optMsg, pa1, sa1))
        rfl rfl
      · dsimp only [sretPre1, decAbi, polyDecoderDecodedMsgCallSpec]
        sep_cancel
        · exact ⟨rfl, rfl, hdec_ok, hdec'_wf,
            by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
            add_ofNat_bound (ptr := ab 0) (n1 := 136) (n2 := 0x190) (by omega),
            by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
            add_ofNat_bound (ptr := ab 0) (n1 := 536) (n2 := 24) (by omega),
            by rw [hpts_eq]; omega, by rw [hpts_eq]; omega⟩
        · exact Entails.rfl
      · dsimp only [sretPost1, decAbi, polyDecoderDecodedMsgCallSpec]
        rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro pa2
        rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro sa2
        rw [sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨hpa2, hsa2⟩
        rw [hpts_eq] at hpa2 hsa2
        conv_lhs => dsimp only [Val.encodeLE, Val.as128]
        have huc_self_back :
            (ptsTo selfPtr .full (leBytes128 (word128OfBytesLE ucBs 0)) ∗
             ptsTo (selfPtr + 16#64) .full (leBytes128 (word128OfBytesLE ucBs 16)) ∗
             ptsTo (selfPtr + 32#64) .full (leBytes128 (word128OfBytesLE ucBs 32)) ∗
             ptsTo (selfPtr + 48#64) .full (leBytes128 (word128OfBytesLE ucBs 48)) ∗
             ptsTo (selfPtr + 64#64) .full (leBytes128 (word128OfBytesLE ucBs 64)) ∗
             ptsTo (selfPtr + 80#64) .full (leBytes128 (word128OfBytesLE ucBs 80)) ∗
             ptsTo (selfPtr + 96#64) .full (leBytes128 (word128OfBytesLE ucBs 96)) ∗
             ptsTo (selfPtr + 112#64) .full (leBytes128 (word128OfBytesLE ucBs 112))) =
            ptsTo selfPtr .full ucBs := (ptsTo_128_to_8x16 selfPtr huc_len).symm
        have huc_ab_back :
            (ptsTo (ab 0) .full (leBytes128 (word128OfBytesLE ucBs 0)) ∗
             ptsTo (ab 0 + 16#64) .full (leBytes128 (word128OfBytesLE ucBs 16)) ∗
             ptsTo (ab 0 + 32#64) .full (leBytes128 (word128OfBytesLE ucBs 32)) ∗
             ptsTo (ab 0 + 48#64) .full (leBytes128 (word128OfBytesLE ucBs 48)) ∗
             ptsTo (ab 0 + 64#64) .full (leBytes128 (word128OfBytesLE ucBs 64)) ∗
             ptsTo (ab 0 + 80#64) .full (leBytes128 (word128OfBytesLE ucBs 80)) ∗
             ptsTo (ab 0 + 96#64) .full (leBytes128 (word128OfBytesLE ucBs 96)) ∗
             ptsTo (ab 0 + 112#64) .full (leBytes128 (word128OfBytesLE ucBs 112))) =
            ptsTo (ab 0) .full ucBs := (ptsTo_128_to_8x16 (ab 0) huc_len).symm
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo selfPtr .full (leBytes128 (word128OfBytesLE ucBs 0)) ∗
           ptsTo (selfPtr + 16#64) .full (leBytes128 (word128OfBytesLE ucBs 16)) ∗
           ptsTo (selfPtr + 32#64) .full (leBytes128 (word128OfBytesLE ucBs 32)) ∗
           ptsTo (selfPtr + 48#64) .full (leBytes128 (word128OfBytesLE ucBs 48)) ∗
           ptsTo (selfPtr + 64#64) .full (leBytes128 (word128OfBytesLE ucBs 64)) ∗
           ptsTo (selfPtr + 80#64) .full (leBytes128 (word128OfBytesLE ucBs 80)) ∗
           ptsTo (selfPtr + 96#64) .full (leBytes128 (word128OfBytesLE ucBs 96)) ∗
           ptsTo (selfPtr + 112#64) .full (leBytes128 (word128OfBytesLE ucBs 112))) ∗
          (ptsTo (ab 0) .full (leBytes128 (word128OfBytesLE ucBs 0)) ∗
           ptsTo (ab 0 + 16#64) .full (leBytes128 (word128OfBytesLE ucBs 16)) ∗
           ptsTo (ab 0 + 32#64) .full (leBytes128 (word128OfBytesLE ucBs 32)) ∗
           ptsTo (ab 0 + 48#64) .full (leBytes128 (word128OfBytesLE ucBs 48)) ∗
           ptsTo (ab 0 + 64#64) .full (leBytes128 (word128OfBytesLE ucBs 64)) ∗
           ptsTo (ab 0 + 80#64) .full (leBytes128 (word128OfBytesLE ucBs 80)) ∗
           ptsTo (ab 0 + 96#64) .full (leBytes128 (word128OfBytesLE ucBs 96)) ∗
           ptsTo (ab 0 + 112#64) .full (leBytes128 (word128OfBytesLE ucBs 112))) ∗
          (SpqrOptByteVecOwn m.Block (ab 0 + 536#64) .full optMsg ∗
           PolyDecoderOwn m.Block (ab 0 + 136#64) .full receivingEk ∗
           m.Heap pa2 sa2 ∗ ChunkOwn chunkPtr dqChunk chunk ∗
           ptsTo (selfPtr + 128#64) .full decBs ∗ Huc ∗
           ptsToUninit (ab 0 + 128#64) 8 ∗ ptsToUninit (ab 0 + 560#64) 1136 ∗
           ptsToUninit outPtr 536 ∗ LogFilterOff pl dqLog logVal)) ?_
        rw [huc_self_back, huc_ab_back]
        -- Shared B9 helper (at `Op.call 7 7 [0]`, after `prog_enter; prog_steps_block` on B9)
        let postFn : List Val → SepProp := fun rets =>
          |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep spqrRecvEkChunk_l2.allocas ab ∗
            ProofLib.Arm64.V4.Bridges.matchGprList 0 rets (gprPost40 topAbi [outPtr, selfPtr, ep, chunkPtr]))
        have hB9 : ∀ (paD saD : Nat) (ResP : SepProp),
            pa - ct1AckPhysNeedOf deps sendCt2PN self ≤ paD →
            sa - ct1AckSlotsNeedOf deps sendCt2SlN self ≤ saD →
            (ResP ⊢ Ct1AckRecvEkResOwn m.Block outPtr .full (self.recv_ek_chunk K ep chunk)) →
            (ptsToUninit (ab 0) 136 ∗ PolyDecoderOwn m.Block (ab 0 + 136#64) .full receivingEk ∗
             ptsToUninit (ab 0 + 536#64) 1160 ∗ ptsToUninit selfPtr 0x210 ∗
             ChunkOwn chunkPtr dqChunk chunk ∗ ResP ∗ m.Heap paD saD ∗
             LogFilterOff pl dqLog logVal) ⊢
            wpOps (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased P ext {} (fun o _ => onExit o))
              .erased ext {} ab (fun o _ => onExit o) [ProofLib.V4.Op.call 7 7 [0]]
              [Val.int .w64 (ab 0 + 136#64)]
              (fun env' => ProofLib.V4.wpTerm
                (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased P ext {} (fun o _ => onExit o))
                .erased ext 9
                (wpBlockTerm (ProofLib.Core.V5.progArch ProofLib.Arm64.V4.arm64V4Arch .erased P ext {} (fun o _ => onExit o))
                  .erased ext {} spqrRecvEkChunk_l2 ab postFn postFn (fun o _ => onExit o))
                postFn postFn (ProofLib.V4.Term.ret []) env') := by
          intro paD saD ResP hpaD hsaD hRes
          refine Entails.trans (by sep_perm) (entails_bupd_wpOps_call
            (polyDecoder_drop_ready m.Block (ab 0 + 136#64) receivingEk) ?_)
          rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro sets16
          rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hsets16
          apply wpProgOps_call_ext_gpr0 (xs := [ab 0 + 136#64]) rfl
            (hExt_drop ⟨(ab 0 + 136#64, sets16, paD, saD), hsets16⟩) rfl rfl
          · dsimp only [gprPre1, dropAbi, dropGlueSpec]
            sep_cancel
            · exact ⟨rfl, add_ofNat_bound (ptr := ab 0) (n1 := 136) (n2 := 0x180) (by omega)⟩
            · exact Entails.rfl
          · dsimp only [gprPost10, dropAbi, dropGlueSpec]
            rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro paF
            rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hpaF
            prog_steps_block
            dsimp only [postFn, ProofLib.Arm64.V4.Bridges.matchGprList, gprPost40, topAbi,
              ct1AckRecvEkChunkSpec, ct1AckPhysNeedOf, ct1AckSlotsNeedOf, ct1AckStackNeedOf]
            have hab_rec : (ptsToUninit (ab 0) 136 ∗ ptsToUninit (ab 0 + 136#64) 384 ∗
                ptsToUninit (ab 0 + 136#64 + 0x180#64) 16 ∗ ptsToUninit (ab 0 + 536#64) 1160) ⊢
                ptsToUninit (ab 0) 1696 := by
              rw [ptsToUninit_split2 (ab 0) 136 1560 (by decide),
                  ptsToUninit_split2 (ab 0 + 136#64) 384 1176 (by decide),
                  ptsToUninit_split2 (ab 0 + 136#64 + 384#64) 16 1160 (by decide)]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
            refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hab_rec (sepConj_mono hRes Entails.rfl)) ?_)
            refine Entails.trans ?_ (AtomSep.bupd_intro _)
            have hAlloc : spqrRecvEkChunk_l2.allocas = [{ size := 1696, align := 16 }] := by decide +kernel
            have hmid : (ptsToUninit (ab 0) 1696) ⊢
                ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep spqrRecvEkChunk_l2.allocas ab := by
              rw [hAlloc]
              change ptsToUninit (ab 0) 1696 ⊢ ⌜(ab 0).toNat + 1696 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 1696 ∗ emp
              rw [sepConj_emp]; exact pure_intro_left hab_bnd
            refine Entails.trans (sepConj_mono hmid Entails.rfl) (sepConj_mono Entails.rfl ?_)
            refine Entails.trans ?_ (sepExists_intro _ paF)
            refine Entails.trans ?_ (sepExists_intro _ saD)
            refine Entails.trans ?_ (pure_intro_left ⟨by dsimp only [ct1AckPhysNeedOf] at hpaD; omega,
              by dsimp only [ct1AckSlotsNeedOf] at hsaD; omega⟩)
            sep_perm
        cases optMsg with
        | none =>
          -- B0 -> B7 (`optMsg = none`): copy `uc` + `receivingEk` into `outPtr`, return directly
          dsimp only [SpqrOptByteVecOwn] at hopt_case ⊢
          refine Entails.trans (by sep_perm : _ ⊢
            (∃ₛ pad16, ⌜(ab 0 + 536#64).toNat + 24 ≤ 2 ^ 64 ∧ pad16.length = 16⌝ ∗
              ptsToU64 (ab 0 + 536#64) .full vecNoneNicheWord ∗
              ptsTo (ab 0 + 536#64 + 8#64) .full pad16) ∗ _) ?_
          rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro pad16
          rw [sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨_, hpad16⟩
          prog_steps_block
          prog_branch
          -- Now at B7
          refine Entails.trans (by sep_perm) (entails_unpack_reloc
            (relocatable_polyDecoderOwn m.Block receivingEk) (ab 0 + 136#64)
            (add_ofNat_bound (ptr := ab 0) (n1 := 136) (n2 := 400) (by omega)) fun dec'Bs Hdec' hdec'_len hdec'_rec => ?_)
          prog_alloca_split (ab 0 + 560#64) into [152, 456, 16, 16, 16, 16, 16, 16, 16, 8, 400, 8]
          have huc_split : ptsTo (ab 0) .full ucBs =
              (ptsToU64 (ab 0) .full (word64OfBytesLE ucBs 0) ∗
               ptsTo (ab 0 + 8#64) .full (ucBs.drop 8)) := by
            rw [ptsTo_split_at (ab 0) ucBs 8 (by omega) (by omega)]
            have h0 : ucBs.take 8 = leBytes64 (word64OfBytesLE ucBs 0) := by
              simpa using (AtomSep.Pure.leBytes64_word64OfBytesLE (xs := ucBs) (off := 0) (by omega)).symm
            rw [h0]; rfl
          conv_lhs =>
            rw [huc_split]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
          prog_enter
          prog_steps_block
          -- B7 Call 0: `memcpy(ab 0 + 1288, ab 0 + 136, 400)` (`dec'Bs`)
          apply wpProgOps_call_ext_gpr1 (xs := [ab 0 + 1288#64, ab 0 + 136#64, 400#64])
            rfl (hExt_mc dec'Bs) rfl rfl
          · dsimp only [gprPre3, mcAbi, memcpyUninitSpec]
            rw [hdec'_len]
            sep_cancel
            · exact ⟨rfl,
                add_ofNat_bound (ptr := ab 0) (n1 := 1288) (n2 := 400) (by omega),
                add_ofNat_bound (ptr := ab 0) (n1 := 136) (n2 := 400) (by omega)⟩
            · exact Entails.rfl
          · intro rvMc1
            dsimp only [gprPost31, mcAbi, memcpyUninitSpec]
            prog_steps_block
            conv_lhs =>
              dsimp only [Val.encodeLE]
              rw [decode128_drop8_eq ucBs 8 (by decide) (by omega),
                  decode128_drop8_eq ucBs 24 (by decide) (by omega),
                  decode128_drop8_eq ucBs 40 (by decide) (by omega),
                  decode128_drop8_eq ucBs 56 (by decide) (by omega),
                  decode128_drop8_eq ucBs 72 (by decide) (by omega),
                  decode128_drop8_eq ucBs 88 (by decide) (by omega),
                  decode128_drop8_eq ucBs 104 (by decide) (by omega),
                  decode64_drop8_eq ucBs 120 (by decide) (by omega)]
              simp only [Nat.reduceSub, BitVec.add_assoc, BitVec.reduceAdd]
            -- Merge `ab 0 + 1168..1288` (`ucBs.drop 8`) + `ab 0 + 1288..1624` (`dec'Bs.take 336`) = 456B
            have huc120_1168 :
                (ptsTo (ab 0 + 1168#64) .full (leBytes128 (word128OfBytesLE (ucBs.drop 8) 0)) ∗
                 ptsTo (ab 0 + 1184#64) .full (leBytes128 (word128OfBytesLE (ucBs.drop 8) 16)) ∗
                 ptsTo (ab 0 + 1200#64) .full (leBytes128 (word128OfBytesLE (ucBs.drop 8) 32)) ∗
                 ptsTo (ab 0 + 1216#64) .full (leBytes128 (word128OfBytesLE (ucBs.drop 8) 48)) ∗
                 ptsTo (ab 0 + 1232#64) .full (leBytes128 (word128OfBytesLE (ucBs.drop 8) 64)) ∗
                 ptsTo (ab 0 + 1248#64) .full (leBytes128 (word128OfBytesLE (ucBs.drop 8) 80)) ∗
                 ptsTo (ab 0 + 1264#64) .full (leBytes128 (word128OfBytesLE (ucBs.drop 8) 96)) ∗
                 ptsToU64 (ab 0 + 1280#64) .full (word64OfBytesLE (ucBs.drop 8) 112)) =
                ptsTo (ab 0 + 1168#64) .full (ucBs.drop 8) := by
              simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
                (ptsTo_120_to_7x16_8 (ab 0 + 1168#64) (by simp [huc_len])).symm
            have hdec'_split : ptsTo (ab 0 + 1288#64) .full dec'Bs =
                (ptsTo (ab 0 + 1288#64) .full (dec'Bs.take 336) ∗
                 ptsTo (ab 0 + 1624#64) .full (dec'Bs.drop 336)) := by
              simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
                ptsTo_split_at (ab 0 + 1288#64) dec'Bs 336 (by omega) (by omega)
            have h456_merge :
                (ptsTo (ab 0 + 1168#64) .full (ucBs.drop 8) ∗
                 ptsTo (ab 0 + 1288#64) .full (dec'Bs.take 336)) =
                ptsTo (ab 0 + 1168#64) .full (ucBs.drop 8 ++ dec'Bs.take 336) := by
              simpa only [List.length_drop, huc_len, Nat.reduceSub, BitVec.add_assoc, BitVec.reduceAdd] using
                (ptsTo_append (addr := ab 0 + 1168#64) (dq := .full)
                  (bs1 := ucBs.drop 8) (bs2 := dec'Bs.take 336) (by simp [huc_len, hdec'_len])).symm
            conv_lhs => rw [hdec'_split]
            refine Entails.trans (by sep_perm : _ ⊢
              ((ptsTo (ab 0 + 1168#64) .full (leBytes128 (word128OfBytesLE (ucBs.drop 8) 0)) ∗
                ptsTo (ab 0 + 1184#64) .full (leBytes128 (word128OfBytesLE (ucBs.drop 8) 16)) ∗
                ptsTo (ab 0 + 1200#64) .full (leBytes128 (word128OfBytesLE (ucBs.drop 8) 32)) ∗
                ptsTo (ab 0 + 1216#64) .full (leBytes128 (word128OfBytesLE (ucBs.drop 8) 48)) ∗
                ptsTo (ab 0 + 1232#64) .full (leBytes128 (word128OfBytesLE (ucBs.drop 8) 64)) ∗
                ptsTo (ab 0 + 1248#64) .full (leBytes128 (word128OfBytesLE (ucBs.drop 8) 80)) ∗
                ptsTo (ab 0 + 1264#64) .full (leBytes128 (word128OfBytesLE (ucBs.drop 8) 96)) ∗
                ptsToU64 (ab 0 + 1280#64) .full (word64OfBytesLE (ucBs.drop 8) 112)) ∗
               ptsTo (ab 0 + 1288#64) .full (dec'Bs.take 336)) ∗ _) ?_
            rw [huc120_1168, h456_merge]
            -- B7 Call 1: `memcpy(ab 0 + 712, ab 0 + 1168, 456)`
            apply wpProgOps_call_ext_gpr1 (xs := [ab 0 + 712#64, ab 0 + 1168#64, 456#64])
              rfl (hExt_mc (ucBs.drop 8 ++ dec'Bs.take 336)) rfl rfl
            · dsimp only [gprPre3, mcAbi, memcpyUninitSpec]
              have h456 : (ucBs.drop 8 ++ dec'Bs.take 336).length = 456 := by simp [huc_len, hdec'_len]
              rw [h456]
              sep_cancel
              · exact ⟨rfl,
                  add_ofNat_bound (ptr := ab 0) (n1 := 712) (n2 := 456) (by omega),
                  add_ofNat_bound (ptr := ab 0) (n1 := 1168) (n2 := 456) (by omega)⟩
              · exact Entails.rfl
            · intro rvMc2
              dsimp only [gprPost31, mcAbi, memcpyUninitSpec]
              prog_alloca_split outPtr into [8, 456, 16, 16, 16, 16, 8]
              prog_steps_block
              -- Materialize 8B uninit tail at `outPtr + 528` before 3rd `memcpy`
              refine Entails.trans (by sep_perm) (entails_materialize_wpOps_call (outPtr + 528#64) 8 fun tail8 htail8 => ?_)
              -- B7 Call 2: `memcpy(outPtr + 8, ab 0 + 712, 456)`
              apply wpProgOps_call_ext_gpr1 (xs := [outPtr + 8#64, ab 0 + 712#64, 456#64])
                rfl (hExt_mc (ucBs.drop 8 ++ dec'Bs.take 336)) rfl rfl
              · dsimp only [gprPre3, mcAbi, memcpyUninitSpec]
                have h456 : (ucBs.drop 8 ++ dec'Bs.take 336).length = 456 := by simp [huc_len, hdec'_len]
                rw [h456]
                sep_cancel
                · exact ⟨rfl,
                    add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 456) (by omega),
                    add_ofNat_bound (ptr := ab 0) (n1 := 712) (n2 := 456) (by omega)⟩
                · exact Entails.rfl
              · intro rvMc3
                dsimp only [gprPost31, mcAbi, memcpyUninitSpec]
                have hdec136_split : ptsTo (ab 0 + 136#64) .full dec'Bs =
                    (ptsTo (ab 0 + 136#64) .full (dec'Bs.take 336) ∗
                     ptsTo (ab 0 + 472#64) .full (dec'Bs.drop 336)) := by
                  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
                    ptsTo_split_at (ab 0 + 136#64) dec'Bs 336 (by omega) (by omega)
                conv_lhs =>
                  rw [hdec136_split, ptsTo_64_to_4x16 (ab 0 + 472#64) (by simp [hdec'_len])]
                  simp only [BitVec.add_assoc, BitVec.reduceAdd]
                prog_steps_block
                conv_lhs => dsimp only [Val.encodeLE, Val.as128, Val.as64]
                dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, gprPost40, topAbi,
                  ct1AckRecvEkChunkSpec, ct1AckPhysNeedOf, ct1AckSlotsNeedOf, ct1AckStackNeedOf]
                rw [hopt_case]; dsimp only [Ct1AckRecvEkResOwn]
                -- Reassemble `ucBs` at `outPtr` and `dec'Bs` at `outPtr + 128`
                have hout_456 : ptsTo (outPtr + 8#64) .full (ucBs.drop 8 ++ dec'Bs.take 336) =
                    (ptsTo (outPtr + 8#64) .full (ucBs.drop 8) ∗
                     ptsTo (outPtr + 128#64) .full (dec'Bs.take 336)) := by
                  simpa only [List.length_drop, huc_len, Nat.reduceSub, BitVec.add_assoc, BitVec.reduceAdd] using
                    ptsTo_append (addr := outPtr + 8#64) (dq := .full)
                      (bs1 := ucBs.drop 8) (bs2 := dec'Bs.take 336) (by simp [huc_len, hdec'_len])
                have hout_uc : (ptsToU64 outPtr .full (word64OfBytesLE ucBs 0) ∗
                    ptsTo (outPtr + 8#64) .full (ucBs.drop 8) ∗ Huc) ⊢
                    UnchunkedCt1SentOwn m.Block outPtr .full self.uc := by
                  rw [← sepConj_assoc]
                  have hm : (ptsToU64 outPtr .full (word64OfBytesLE ucBs 0) ∗
                      ptsTo (outPtr + 8#64) .full (ucBs.drop 8)) = ptsTo outPtr .full ucBs := by
                    rw [ptsTo_split_at outPtr ucBs 8 (by omega) (by omega)]
                    have h0 : ucBs.take 8 = leBytes64 (word64OfBytesLE ucBs 0) := by
                      simpa using (AtomSep.Pure.leBytes64_word64OfBytesLE (xs := ucBs) (off := 0) (by omega)).symm
                    rw [h0]; rfl
                  rw [hm]; exact huc_rec outPtr (by omega)
                have hout_64 :
                    (ptsTo (outPtr + 464#64) .full (leBytes128 (word128OfBytesLE (dec'Bs.drop 336) 0)) ∗
                     ptsTo (outPtr + 480#64) .full (leBytes128 (word128OfBytesLE (dec'Bs.drop 336) 16)) ∗
                     ptsTo (outPtr + 496#64) .full (leBytes128 (word128OfBytesLE (dec'Bs.drop 336) 32)) ∗
                     ptsTo (outPtr + 512#64) .full (leBytes128 (word128OfBytesLE (dec'Bs.drop 336) 48))) =
                    ptsTo (outPtr + 464#64) .full (dec'Bs.drop 336) := by
                  simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
                    (ptsTo_64_to_4x16 (outPtr + 464#64) (by simp [hdec'_len])).symm
                have hout_dec : (ptsTo (outPtr + 128#64) .full (dec'Bs.take 336) ∗
                    ptsTo (outPtr + 464#64) .full (dec'Bs.drop 336) ∗ Hdec') ⊢
                    PolyDecoderOwn m.Block (outPtr + 128#64) .full receivingEk := by
                  rw [← sepConj_assoc]
                  have hm : (ptsTo (outPtr + 128#64) .full (dec'Bs.take 336) ∗
                      ptsTo (outPtr + 464#64) .full (dec'Bs.drop 336)) =
                      ptsTo (outPtr + 128#64) .full dec'Bs := by
                    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
                      (ptsTo_split_at (outPtr + 128#64) dec'Bs 336 (by omega) (by omega)).symm
                  rw [hm]; exact hdec'_rec (outPtr + 128#64)
                    (add_ofNat_bound (ptr := outPtr) (n1 := 128) (n2 := 400) (by omega))
                conv_lhs => rw [hout_456]
                have hself_rec : (ptsTo selfPtr .full ucBs ∗ ptsTo (selfPtr + 128#64) .full decBs) ⊢
                    |==> ptsToUninit selfPtr 0x210 := by
                  rw [ptsToUninit_split2 selfPtr 128 400 (by decide)]; sep_frame
                have hab_rec :
                    (ptsToU64 (ab 0) .full (word64OfBytesLE ucBs 0) ∗
                     ptsTo (ab 0 + 8#64) .full (ucBs.drop 8) ∗
                     ptsToUninit (ab 0 + 128#64) 8 ∗
                     ptsTo (ab 0 + 136#64) .full (dec'Bs.take 336) ∗
                     ptsTo (ab 0 + 472#64) .full (leBytes128 (word128OfBytesLE (dec'Bs.drop 336) 0)) ∗
                     ptsTo (ab 0 + 488#64) .full (leBytes128 (word128OfBytesLE (dec'Bs.drop 336) 16)) ∗
                     ptsTo (ab 0 + 504#64) .full (leBytes128 (word128OfBytesLE (dec'Bs.drop 336) 32)) ∗
                     ptsTo (ab 0 + 520#64) .full (leBytes128 (word128OfBytesLE (dec'Bs.drop 336) 48)) ∗
                     ptsToU64 (ab 0 + 536#64) .full vecNoneNicheWord ∗
                     ptsTo (ab 0 + 544#64) .full pad16 ∗
                     ptsToUninit (ab 0 + 560#64) 152 ∗
                     ptsTo (ab 0 + 712#64) .full (ucBs.drop 8 ++ dec'Bs.take 336) ∗
                     ptsTo (ab 0 + 1168#64) .full (ucBs.drop 8 ++ dec'Bs.take 336) ∗
                     ptsTo (ab 0 + 1624#64) .full (dec'Bs.drop 336) ∗
                     ptsToUninit (ab 0 + 1688#64) 8) ⊢
                    |==> ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep spqrRecvEkChunk_l2.allocas ab := by
                  have h456 : (ucBs.drop 8 ++ dec'Bs.take 336).length = 456 := by simp [huc_len, hdec'_len]
                  have h120 : (ucBs.drop 8).length = 120 := by simp [huc_len]
                  have h336 : (dec'Bs.take 336).length = 336 := by simp [hdec'_len]
                  have h64 : (dec'Bs.drop 336).length = 64 := by simp [hdec'_len]
                  prog_reclaim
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
                have hout_pack :
                    ((ptsToU64 outPtr .full (word64OfBytesLE ucBs 0) ∗ ptsTo (outPtr + 8#64) .full (ucBs.drop 8) ∗ Huc) ∗
                     (ptsTo (outPtr + 128#64) .full (dec'Bs.take 336) ∗
                      (ptsTo (outPtr + 464#64) .full (leBytes128 (word128OfBytesLE (dec'Bs.drop 336) 0)) ∗
                       ptsTo (outPtr + 480#64) .full (leBytes128 (word128OfBytesLE (dec'Bs.drop 336) 16)) ∗
                       ptsTo (outPtr + 496#64) .full (leBytes128 (word128OfBytesLE (dec'Bs.drop 336) 32)) ∗
                       ptsTo (outPtr + 512#64) .full (leBytes128 (word128OfBytesLE (dec'Bs.drop 336) 48))) ∗ Hdec') ∗
                     ptsTo (outPtr + 528#64) .full tail8) ⊢
                    (∃ₛ tail : List (BitVec 8),
                      ⌜outPtr.toNat + 0x218 ≤ 2 ^ 64 ∧ tail.length = 8 ∧ DecoderRecvWf receivingEk⌝ ∗
                      UnchunkedCt1SentOwn m.Block outPtr .full self.uc ∗
                      PolyDecoderOwn m.Block (outPtr + 0x80#64) .full receivingEk ∗
                      ptsTo (outPtr + 0x210#64) .full tail) := by
                  rw [hout_64]
                  exact Entails.trans (sepConj_mono hout_uc (sepConj_mono hout_dec Entails.rfl)) hpack
                refine Entails.trans (by sep_perm)
                  (Entails.trans (ProofLib.Arm64.V5.bupd_sep_pair hab_rec
                    (Entails.trans (sepConj_mono hself_rec (sepConj_mono hout_pack Entails.rfl))
                      (AtomSep.bupd_frame_r _ _))) (AtomSep.bupd_mono ?_))
                refine sepConj_mono Entails.rfl ?_
                refine Entails.trans ?_ (sepExists_intro _ pa2)
                refine Entails.trans ?_ (sepExists_intro _ sa2)
                refine Entails.trans ?_ (pure_intro_left ⟨by omega, by omega⟩)
                sep_perm
        | some decoded =>
          -- B0 -> B1 (`optMsg = some decoded`): call `Ct1Sent::recv_ek`, then B8 (err) or B2..B6 (ok)
          dsimp only [SpqrOptByteVecOwn] at hopt_case ⊢
          obtain ⟨hrek_nop, hrek_case⟩ := hopt_case
          refine Entails.trans (by sep_perm : _ ⊢ SpqrByteVecOwn m.Block (ab 0 + 536#64) .full decoded ∗ _) ?_
          unfold SpqrByteVecOwn
          conv_lhs => simp only [AtomSep.sepExists_sepConj_left]
          apply sepExists_elim; intro decCap
          apply sepExists_elim; intro decBuf
          conv_lhs => simp only [sepConj_assoc]
          apply pure_sepConj_elim_left; rintro ⟨hdec_hb, hdec_le, hdec_cap, hdec_ne, hdec_buf⟩
          prog_steps_block
          have hdec_br : ¬((BitVec.ofNat 64 decCap + 1#64 == 0#64) = true) := by
            rw [beq_iff_eq]; intro h0
            exact (cap_ne_niche_words hdec_cap).1 (eq_vecNone_of_add_one h0)
          rw [ite_eq_right hdec_br]
          -- Repack `SpqrByteVecOwn` at `ab 0 + 536` and `UnchunkedCt1SentOwn` at `ab 0`, enter B1
          have hdec_pack : (ptsToU64 (ab 0 + 536#64) .full (BitVec.ofNat 64 decCap) ∗
                ptsToU64 (ab 0 + 536#64 + 8#64) .full decBuf ∗
                ptsToU64 (ab 0 + 536#64 + 16#64) .full (BitVec.ofNat 64 decoded.length) ∗
                (if decCap = 0 then emp else ptsTo decBuf .full decoded ∗
                  (if True then
                    ptsToUninit (decBuf + BitVec.ofNat 64 decoded.length) (decCap - decoded.length) ∗
                    m.Block decBuf decCap else emp))) ⊢
                SpqrByteVecOwn m.Block (ab 0 + 536#64) .full decoded := by
              unfold SpqrByteVecOwn
              apply Entails.trans _ (sepExists_intro _ decCap)
              apply Entails.trans _ (sepExists_intro _ decBuf)
              refine Entails.trans ?_ (pure_intro_left ⟨hdec_hb, hdec_le, hdec_cap, hdec_ne, hdec_buf⟩)
              simp only [↓reduceIte]; sep_perm
          · refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hdec_pack
              (sepConj_mono (huc_rec (ab 0) (by omega)) Entails.rfl)) ?_)
            prog_alloca_split (ab 0 + 560#64) into [16, 8, 128, 456, 128, 400]
            conv_lhs => simp only [BitVec.add_assoc, BitVec.reduceAdd]
            prog_enter
            prog_steps_block
            have hself_rec : (ptsTo selfPtr .full ucBs ∗ ptsTo (selfPtr + 128#64) .full decBs) ⊢
                |==> ptsToUninit selfPtr 0x210 := by
              rw [ptsToUninit_split2 selfPtr 128 400 (by decide)]; sep_frame
            refine Entails.trans (by sep_perm) (entails_bupd_wpOps_call hself_rec ?_)
            -- B1 Call: `Ct1Sent::recv_ek(ab 0 + 1168, ab 0, ep, ab 0 + 536)`
            apply wpProgOps_call_ext_gpr0 (xs := [ab 0 + 1168#64, ab 0, ep, ab 0 + 536#64]) rfl
              (hExt_rek (ab 0 + 1168#64, ab 0, ab 0 + 536#64, self.uc, ep, decoded, pa2, sa2))
              rfl rfl
            · dsimp only [gprPre4, rekAbi, ct1SentRecvEkSpec]
              sep_cancel
              · exact ⟨rfl, rfl, rfl, rfl, hrek_nop,
                  by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
                  add_ofNat_bound (ptr := ab 0) (n1 := 1168) (n2 := 0x80) (by omega),
                  by omega, by omega,
                  by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
                  add_ofNat_bound (ptr := ab 0) (n1 := 536) (n2 := 24) (by omega)⟩
              · exact Entails.rfl
            · dsimp only [gprPost40, rekAbi, ct1SentRecvEkSpec]
              rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro pa3
              rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hpa3
              rcases hrek_eq : self.uc.recv_ek K ep decoded with ⟨err | p⟩ | uc'
              · -- B1 -> B8 (`.error (.err err)`) -> B9
                simp only [hrek_eq] at hrek_case ⊢
                dsimp only [Ct1SentRecvEkResOwn]
                conv_lhs => simp only [AtomSep.sepExists_sepConj_left]
                apply sepExists_elim; intro errPad96
                conv_lhs => simp only [sepConj_assoc]
                apply pure_sepConj_elim_left; rintro ⟨_, herrPad96⟩
                conv_lhs => simp only [BitVec.add_assoc, BitVec.reduceAdd]
                refine Entails.trans (by sep_perm : _ ⊢ SpqrErrorOwn (ab 0 + 1176#64) .full err ∗ _) ?_
                unfold SpqrErrorOwn
                conv_lhs => simp only [AtomSep.sepExists_sepConj_left]
                apply sepExists_elim; intro errBs
                conv_lhs => simp only [sepConj_assoc]
                apply pure_sepConj_elim_left; rintro ⟨_, herr_match⟩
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
                conv_lhs =>
                  rw [ptsTo_24_to_16_8 (ab 0 + 1176#64) herr_len]
                  simp only [BitVec.add_assoc, BitVec.reduceAdd]
                prog_steps_block
                rw [ite_eq_left (by decide)]
                -- Now at B8
                prog_alloca_split outPtr into [8, 16, 8, 504]
                conv_lhs => simp only [BitVec.add_assoc, BitVec.reduceAdd]
                prog_enter
                prog_steps_block
                -- Now at B9
                prog_enter
                prog_steps_block
                conv_lhs => dsimp only [Val.encodeLE, Val.as128, Val.as64]
                refine Entails.trans (by sep_perm) (entails_materialize_wpOps_call (outPtr + 32#64) 504 fun tail504 htail504 => ?_)
                have hab0_136 : (ptsToUninit (ab 0) 128 ∗ ptsToUninit (ab 0 + 128#64) 8) ⊢ ptsToUninit (ab 0) 136 := by
                  rw [ptsToUninit_split2 (ab 0) 128 8 (by decide)]; exact Entails.rfl
                have hab536_1160 :
                    (ptsToUninit (ab 0 + 536#64) 24 ∗
                     ptsTo (ab 0 + 560#64) .full (leBytes128 (word128OfBytesLE errBs 0)) ∗
                     ptsToU64 (ab 0 + 576#64) .full (word64OfBytesLE errBs 16) ∗
                     ptsToUninit (ab 0 + 584#64) 128 ∗ ptsToUninit (ab 0 + 712#64) 456 ∗
                     ptsToU64 (ab 0 + 1168#64) .full vecNoneNicheWord ∗
                     ptsTo (ab 0 + 1176#64) .full (leBytes128 (word128OfBytesLE errBs 0)) ∗
                     ptsToU64 (ab 0 + 1192#64) .full (word64OfBytesLE errBs 16) ∗
                     ptsTo (ab 0 + 1200#64) .full errPad96 ∗ ptsToUninit (ab 0 + 1296#64) 400) ⊢
                    |==> ptsToUninit (ab 0 + 536#64) 1160 := by
                  rw [ptsToUninit_split2 (ab 0 + 536#64) 24 1136 (by decide),
                      ptsToUninit_split2 (ab 0 + 536#64 + 24#64) 16 1120 (by decide),
                      ptsToUninit_split2 (ab 0 + 536#64 + 24#64 + 16#64) 8 1112 (by decide),
                      ptsToUninit_split2 (ab 0 + 536#64 + 24#64 + 16#64 + 8#64) 128 984 (by decide),
                      ptsToUninit_split2 (ab 0 + 536#64 + 24#64 + 16#64 + 8#64 + 128#64) 456 528 (by decide),
                      ptsToUninit_split2 (ab 0 + 536#64 + 24#64 + 16#64 + 8#64 + 128#64 + 456#64) 8 520 (by decide),
                      ptsToUninit_split2 (ab 0 + 536#64 + 24#64 + 16#64 + 8#64 + 128#64 + 456#64 + 8#64) 16 504 (by decide),
                      ptsToUninit_split2 (ab 0 + 536#64 + 24#64 + 16#64 + 8#64 + 128#64 + 456#64 + 8#64 + 16#64) 8 496 (by decide),
                      ptsToUninit_split2 (ab 0 + 536#64 + 24#64 + 16#64 + 8#64 + 128#64 + 456#64 + 8#64 + 16#64 + 8#64) 96 400 (by decide)]
                  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame
                refine Entails.trans (by sep_perm) (entails_bupd_wpOps_call hab536_1160 ?_)
                refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hab0_136 Entails.rfl) ?_)
                refine Entails.trans (by dsimp only [errExtra, resultErrNicheWord]; cases err <;> (dsimp only; sep_perm))
                  (hB9 pa3 sa2 (ptsToU64 outPtr .full resultErrNicheWord ∗
                    ptsTo (outPtr + 8#64) .full (leBytes128 (word128OfBytesLE errBs 0)) ∗
                    ptsToU64 (outPtr + 24#64) .full (word64OfBytesLE errBs 16) ∗
                    errExtra ∗ ptsTo (outPtr + 32#64) .full tail504)
                    (by unfold ct1AckPhysNeedOf; omega)
                    (by unfold ct1AckSlotsNeedOf; omega) ?_)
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
              · simp only [hrek_eq] at hrek_case
              · -- B1 -> B2 (`.ok uc'`) -> B3 -> B4 -> B5 -> B6 -> B9
                simp only [hrek_eq] at hrek_case ⊢
                dsimp only [Ct1SentRecvEkResOwn]
                obtain ⟨uc2, ct2, mac, enc, hsend_res, henc_res, hdone_eq⟩ := hrek_case
                obtain ⟨_, hct2_len, hmac_len⟩ := send_ct2_lengths hsend_res
                have hct1_eq : uc'.ct1 = self.uc.ct1 := recv_ek_ct1_eq hrek_eq
                refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono
                  (unchunkedCt1SentEkRecv_reloc_nonneg m.Block (ab 0 + 1168#64) uc'
                    (add_ofNat_bound (ptr := ab 0) (n1 := 1168) (n2 := 128) (by omega))) Entails.rfl) ?_)
                rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro w0
                rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro tail120
                rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro Huc'
                rw [sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨hw0_ne, ht120_len, huc'_rec⟩
                conv_lhs =>
                  rw [ptsTo_120_to_uc (ab 0 + 1168#64 + 8#64) ht120_len]
                  simp only [BitVec.add_assoc, BitVec.reduceAdd]
                prog_steps_block
                have hw0_br : ¬((w0 + 1#64 == 0#64) = true) := by
                  rw [beq_iff_eq]; intro h0
                  exact hw0_ne (eq_vecNone_of_add_one h0)
                rw [ite_eq_right hw0_br]
                · -- B2: copy `uc'` to `ab 0 + 584`, call `send_ct2` -> `ab 0 + 1168`, copy `uc2` -> `ab 0 + 1112`, call `send_ct2_encoder` -> `ab 0 + 712`
                  prog_alloca_split (ab 0 + 584#64) into [8, 16, 8, 16, 16, 16, 16, 16, 16]
                  conv_lhs => simp only [BitVec.add_assoc, BitVec.reduceAdd]
                  prog_enter
                  prog_steps_block
                  conv_lhs => dsimp only [Val.encodeLE, Val.as128, Val.as64]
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
                    refine Entails.trans ?_ (huc'_rec (ab 0 + 584#64)
                      (add_ofNat_bound (ptr := ab 0) (n1 := 584) (n2 := 128) (by omega)))
                    simp only [BitVec.add_assoc, BitVec.reduceAdd]; rw [hs]; sep_perm
                  have hab1168_rec :
                      (ptsToU64 (ab 0 + 1168#64) .full w0 ∗
                       ptsTo (ab 0 + 1176#64) .full (leBytes128 (word128OfBytesLE tail120 0)) ∗
                       ptsToU64 (ab 0 + 1192#64) .full (word64OfBytesLE tail120 16) ∗
                       ptsTo (ab 0 + 1200#64) .full (leBytes128 (word128OfBytesLE tail120 24)) ∗
                       ptsTo (ab 0 + 1216#64) .full (leBytes128 (word128OfBytesLE tail120 40)) ∗
                       ptsTo (ab 0 + 1232#64) .full (leBytes128 (word128OfBytesLE tail120 56)) ∗
                       ptsTo (ab 0 + 1248#64) .full (leBytes128 (word128OfBytesLE tail120 72)) ∗
                       ptsTo (ab 0 + 1264#64) .full (leBytes128 (word128OfBytesLE tail120 88)) ∗
                       ptsTo (ab 0 + 1280#64) .full (leBytes128 (word128OfBytesLE tail120 104))) ⊢
                      |==> (ptsToUninit (ab 0 + 1168#64) 104 ∗ ptsToUninit (ab 0 + 1272#64) 24) := by
                    have h128 : ptsToUninit (ab 0 + 1168#64) 128 =
                        (ptsToUninit (ab 0 + 1168#64) 104 ∗ ptsToUninit (ab 0 + 1272#64) 24) := by
                      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
                        ptsToUninit_split2 (ab 0 + 1168#64) 104 24 (by decide)
                    rw [← h128,
                        ptsToUninit_split2 (ab 0 + 1168#64) 8 120 (by decide),
                        ptsToUninit_split2 (ab 0 + 1168#64 + 8#64) 16 104 (by decide),
                        ptsToUninit_split2 (ab 0 + 1168#64 + 8#64 + 16#64) 8 96 (by decide),
                        ptsToUninit_split2 (ab 0 + 1168#64 + 8#64 + 16#64 + 8#64) 16 80 (by decide),
                        ptsToUninit_split2 (ab 0 + 1168#64 + 8#64 + 16#64 + 8#64 + 16#64) 16 64 (by decide),
                        ptsToUninit_split2 (ab 0 + 1168#64 + 8#64 + 16#64 + 8#64 + 16#64 + 16#64) 16 48 (by decide),
                        ptsToUninit_split2 (ab 0 + 1168#64 + 8#64 + 16#64 + 8#64 + 16#64 + 16#64 + 16#64) 16 32 (by decide),
                        ptsToUninit_split2 (ab 0 + 1168#64 + 8#64 + 16#64 + 8#64 + 16#64 + 16#64 + 16#64 + 16#64) 16 16 (by decide)]
                    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame
                  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono huc'_584 Entails.rfl) ?_)
                  refine Entails.trans (by sep_perm) (entails_bupd_wpOps_call hab1168_rec ?_)
                  -- B2 Call 0: `Ct1SentEkReceived::send_ct2(ab 0 + 1168, ab 0 + 584)`
                  apply wpProgOps_call_ext_gpr0 (xs := [ab 0 + 1168#64, ab 0 + 584#64]) rfl
                    (hExt_sct2 (ab 0 + 1168#64, ab 0 + 584#64, uc', (uc2, ct2, mac), pa3, sa2))
                    rfl rfl
                  · dsimp only [gprPre2, sct2Abi, ct1SentEkRecvSendCt2Spec]
                    sep_cancel
                    · exact ⟨rfl, rfl, hsend_res,
                        by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
                        add_ofNat_bound (ptr := ab 0) (n1 := 1168) (n2 := 0x68) (by omega),
                        by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
                        add_ofNat_bound (ptr := ab 0) (n1 := 584) (n2 := 0x80) (by omega),
                        by rw [hct1_eq]; omega, by omega⟩
                    · exact Entails.rfl
                  · dsimp only [gprPost20, sct2Abi, ct1SentEkRecvSendCt2Spec]
                    rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro pa4
                    rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro sa4
                    rw [sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨hpa4, hsa4⟩
                    rw [hct1_eq] at hpa4
                    dsimp only [SendCt2OutOwn]; unfold UnchunkedCt2SentOwn
                    conv_lhs => simp only [sepConj_assoc]
                    apply pure_sepConj_elim_left; intro _
                    apply pure_sepConj_elim_left; intro h1168_38
                    conv_lhs => simp only [BitVec.add_assoc, BitVec.reduceAdd]
                    refine Entails.trans (by sep_perm) (entails_unpack_reloc
                      (relocatable_authenticatorOwn m.Block uc2.auth) (ab 0 + 1168#64) (by omega)
                      fun authBs Hauth hauth_len hauth_rec => ?_)
                    conv_lhs =>
                      rw [ptsTo_48_split3 (ab 0 + 1168#64) (by omega) hauth_len]
                      simp only [BitVec.add_assoc, BitVec.reduceAdd]
                    refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono
                      (spqrByteVecOwn_unpack m.Block (ab 0 + 1224#64) ct2) Entails.rfl) ?_)
                    rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro ct2Cap
                    rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro ct2Buf
                    rw [sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨_, hct2_le, hct2_cap, hct2_ne, hct2_buf⟩
                    refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono
                      (spqrByteVecOwn_unpack m.Block (ab 0 + 1248#64) mac) Entails.rfl) ?_)
                    rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro macCap
                    rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro macBuf
                    rw [sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨_, hmac_le, hmac_cap, hmac_ne, hmac_buf⟩
                    prog_alloca_split (ab 0 + 712#64) into [400, 16, 16, 16, 8]
                    conv_lhs => simp only [BitVec.add_assoc, BitVec.reduceAdd]
                    prog_steps_block
                    conv_lhs => dsimp only [Val.encodeLE, Val.as128, Val.as64]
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
                        refine Entails.trans ?_ (hauth_rec (ab 0 + 1112#64)
                          (add_ofNat_bound (ptr := ab 0) (n1 := 1112) (n2 := 48) (by omega)))
                        rw [hs]; sep_perm
                      sep_rw [ha]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
                    refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono huc2_1112 Entails.rfl) ?_)
                    have hct2_nz : ct2Cap ≠ 0 := by omega
                    have hmac_nz : macCap ≠ 0 := by omega
                    -- B2 Call 1: `send_ct2_encoder(ab 0 + 712, ct2Buf, 128, macBuf, 32)`
                    apply wpProgOps_call_ext_gpr1 (xs := [ab 0 + 712#64, ct2Buf, BitVec.ofNat 64 ct2.length, macBuf, BitVec.ofNat 64 mac.length])
                      rfl (hExt_enc ⟨(ab 0 + 712#64, ct2Buf, macBuf, ct2, mac, enc, pa4, sa4), ⟨hct2_len, hmac_len⟩⟩)
                      rfl rfl
                    · dsimp only [gprPre5, encAbi, sendCt2EncoderSpec]
                      sep_cancel
                      · exact ⟨rfl, rfl, rfl, rfl, rfl, henc_res,
                          by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
                          add_ofNat_bound (ptr := ab 0) (n1 := 712) (n2 := 0x190) (by omega),
                          by omega, by omega, by omega, by omega⟩
                      · exact Entails.rfl
                    · intro rvEnc
                      dsimp only [gprPost51, encAbi, sendCt2EncoderSpec]
                      rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro pa5
                      rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro sa5
                      rw [sepConj_assoc]; apply pure_sepConj_elim_left; rintro ⟨hpa5, hsa5⟩
                      prog_steps_block
                      rw [ite_eq_right (by rw [cap_ofNat64_eq_zero_iff hmac_cap]; exact hmac_nz)]
                      · -- B3: free `macBuf`
                        prog_enter
                        prog_steps_block
                        refine Entails.trans (by sep_perm) (entails_bupd_wpOps_call
                          (byteVecTail_reclaim m (bufPtr := macBuf) hmac_nz hmac_le hmac_cap) ?_)
                        apply wpProgOps_call_ext_gpr0 (xs := [macBuf, BitVec.ofNat 64 macCap, 1#64]) rfl
                          (hExt_dealloc (macBuf, macCap, pa5, sa5)) rfl rfl
                        · dsimp only [gprPre3, deallocAbi, freeBlockNoRefundSpec]
                          sep_cancel
                          exact Entails.rfl
                        · dsimp only [gprPost30, deallocAbi, freeBlockNoRefundSpec]
                          prog_steps_block
                          -- B4: check `ct2Cap == 0`
                          rw [ite_eq_right (by rw [cap_ofNat64_eq_zero_iff hct2_cap]; exact hct2_nz)]
                          · -- B5: free `ct2Buf`
                            prog_enter
                            prog_steps_block
                            refine Entails.trans (by sep_perm) (entails_bupd_wpOps_call
                              (byteVecTail_reclaim m (bufPtr := ct2Buf) hct2_nz hct2_le hct2_cap) ?_)
                            apply wpProgOps_call_ext_gpr0 (xs := [ct2Buf, BitVec.ofNat 64 ct2Cap, 1#64]) rfl
                              (hExt_dealloc (ct2Buf, ct2Cap, pa5, sa5)) rfl rfl
                            · dsimp only [gprPre3, deallocAbi, freeBlockNoRefundSpec]
                              sep_cancel
                              exact Entails.rfl
                            · dsimp only [gprPost30, deallocAbi, freeBlockNoRefundSpec]
                              prog_steps_block
                              -- B6: pack `ChunkedCt2SampledOwn` at `ab 0 + 712`, `memcpy` 456B to `outPtr + 8`, jump B9
                              have hct2s_pack : (PolyEncoderOwn m.Block (ab 0 + 712#64) .full enc ∗
                                  UnchunkedCt2SentOwn m.Block (ab 0 + 1112#64) .full uc2) ⊢
                                  ChunkedCt2SampledOwn m.Block (ab 0 + 712#64) .full { uc := uc2, sending_ct2 := enc } := by
                                unfold ChunkedCt2SampledOwn
                                simp only [BitVec.add_assoc, BitVec.reduceAdd]
                                exact pure_intro_left (add_ofNat_bound (ptr := ab 0) (n1 := 712) (n2 := 0x1c8) (by omega))
                              refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hct2s_pack Entails.rfl) ?_)
                              refine Entails.trans (by sep_perm) (entails_unpack_reloc
                                (relocatable_chunkedCt2SampledOwn m.Block { uc := uc2, sending_ct2 := enc })
                                (ab 0 + 712#64) (add_ofNat_bound (ptr := ab 0) (n1 := 712) (n2 := 0x1c8) (by omega))
                                fun ct2sBs Hct2s hct2s_len hct2s_rec => ?_)
                              conv_lhs =>
                                rw [show (536 - 8 : Nat) = 456 + 72 from rfl,
                                  ptsToUninit_split2 (outPtr + 8#64) 456 72 (by decide)]
                                simp only [BitVec.add_assoc, BitVec.reduceAdd]
                              refine Entails.trans (by sep_perm) (entails_materialize_wpOps_call (outPtr + 464#64) 72 fun tail72 htail72 => ?_)
                              apply wpProgOps_call_ext_gpr1 (xs := [outPtr + 8#64, ab 0 + 712#64, 456#64]) rfl
                                (hExt_mc ct2sBs) rfl rfl
                              · dsimp only [gprPre3, mcAbi, memcpyUninitSpec]
                                rw [hct2s_len]
                                sep_cancel
                                · exact ⟨rfl,
                                    add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 456) (by omega),
                                    add_ofNat_bound (ptr := ab 0) (n1 := 712) (n2 := 456) (by omega)⟩
                                · exact Entails.rfl
                              · intro rvMcDone
                                dsimp only [gprPost31, mcAbi, memcpyUninitSpec]
                                prog_steps_block
                                -- Now at B9 (`Op.call 7`)
                                conv_lhs => dsimp only [Val.encodeLE, Val.as64]
                                have hab0_136 : (ptsToUninit (ab 0) 128 ∗ ptsToUninit (ab 0 + 128#64) 8) ⊢ ptsToUninit (ab 0) 136 := by
                                  rw [ptsToUninit_split2 (ab 0) 128 8 (by decide)]; exact Entails.rfl
                                have hab536_1160 :
                                    (ptsToUninit (ab 0 + 536#64) 24 ∗
                                     ptsTo (ab 0 + 560#64) .full (leBytes128 (word128OfBytesLE tail120 0)) ∗
                                     ptsToU64 (ab 0 + 576#64) .full (word64OfBytesLE tail120 16) ∗
                                     ptsToUninit (ab 0 + 584#64) 128 ∗
                                     ptsTo (ab 0 + 712#64) .full ct2sBs ∗
                                     ptsTo (ab 0 + 1168#64) .full (leBytes128 (word128OfBytesLE authBs 0)) ∗
                                     ptsTo (ab 0 + 1184#64) .full (leBytes128 (word128OfBytesLE authBs 16)) ∗
                                     ptsTo (ab 0 + 1200#64) .full (leBytes128 (word128OfBytesLE authBs 32)) ∗
                                     ptsToU64 (ab 0 + 1216#64) .full uc2.epoch ∗
                                     ptsToU64 (ab 0 + 1224#64) .full (BitVec.ofNat 64 ct2Cap) ∗
                                     ptsToU64 (ab 0 + 1232#64) .full ct2Buf ∗
                                     ptsToU64 (ab 0 + 1240#64) .full (BitVec.ofNat 64 ct2.length) ∗
                                     ptsToU64 (ab 0 + 1248#64) .full (BitVec.ofNat 64 macCap) ∗
                                     ptsToU64 (ab 0 + 1256#64) .full macBuf ∗
                                     ptsToU64 (ab 0 + 1264#64) .full (BitVec.ofNat 64 mac.length) ∗
                                     ptsToUninit (ab 0 + 1272#64) 24 ∗
                                     ptsToUninit (ab 0 + 1296#64) 400) ⊢
                                    |==> ptsToUninit (ab 0 + 536#64) 1160 := by
                                  rw [ptsToUninit_split2 (ab 0 + 536#64) 24 1136 (by decide),
                                      ptsToUninit_split2 (ab 0 + 536#64 + 24#64) 16 1120 (by decide),
                                      ptsToUninit_split2 (ab 0 + 536#64 + 24#64 + 16#64) 8 1112 (by decide),
                                      ptsToUninit_split2 (ab 0 + 536#64 + 24#64 + 16#64 + 8#64) 128 984 (by decide),
                                      ptsToUninit_split2 (ab 0 + 536#64 + 24#64 + 16#64 + 8#64 + 128#64) 456 528 (by decide),
                                      ptsToUninit_split2 (ab 0 + 536#64 + 24#64 + 16#64 + 8#64 + 128#64 + 456#64) 16 512 (by decide),
                                      ptsToUninit_split2 (ab 0 + 536#64 + 24#64 + 16#64 + 8#64 + 128#64 + 456#64 + 16#64) 16 496 (by decide),
                                      ptsToUninit_split2 (ab 0 + 536#64 + 24#64 + 16#64 + 8#64 + 128#64 + 456#64 + 16#64 + 16#64) 16 480 (by decide),
                                      ptsToUninit_split2 (ab 0 + 536#64 + 24#64 + 16#64 + 8#64 + 128#64 + 456#64 + 16#64 + 16#64 + 16#64) 8 472 (by decide),
                                      ptsToUninit_split2 (ab 0 + 536#64 + 24#64 + 16#64 + 8#64 + 128#64 + 456#64 + 16#64 + 16#64 + 16#64 + 8#64) 8 464 (by decide),
                                      ptsToUninit_split2 (ab 0 + 536#64 + 24#64 + 16#64 + 8#64 + 128#64 + 456#64 + 16#64 + 16#64 + 16#64 + 8#64 + 8#64) 8 456 (by decide),
                                      ptsToUninit_split2 (ab 0 + 536#64 + 24#64 + 16#64 + 8#64 + 128#64 + 456#64 + 16#64 + 16#64 + 16#64 + 8#64 + 8#64 + 8#64) 8 448 (by decide),
                                      ptsToUninit_split2 (ab 0 + 536#64 + 24#64 + 16#64 + 8#64 + 128#64 + 456#64 + 16#64 + 16#64 + 16#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 440 (by decide),
                                      ptsToUninit_split2 (ab 0 + 536#64 + 24#64 + 16#64 + 8#64 + 128#64 + 456#64 + 16#64 + 16#64 + 16#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 432 (by decide),
                                      ptsToUninit_split2 (ab 0 + 536#64 + 24#64 + 16#64 + 8#64 + 128#64 + 456#64 + 16#64 + 16#64 + 16#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 424 (by decide),
                                      ptsToUninit_split2 (ab 0 + 536#64 + 24#64 + 16#64 + 8#64 + 128#64 + 456#64 + 16#64 + 16#64 + 16#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 24 400 (by decide)]
                                  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame
                                refine Entails.trans (by sep_perm) (entails_bupd_wpOps_call hab536_1160 ?_)
                                refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hab0_136 Entails.rfl) ?_)
                                refine Entails.trans (by sep_perm)
                                  (hB9 pa5 sa5 (ptsToU64 outPtr .full vecNoneNicheWord ∗
                                    ptsTo (outPtr + 8#64) .full ct2sBs ∗ Hct2s ∗
                                    ptsTo (outPtr + 464#64) .full tail72)
                                    (by clear * - hpn hpa1 hpa2 hpa3 hpa4 hpa5; unfold ct1AckPhysNeedOf; omega)
                                    (by clear * - hsln hsa1 hsa2 hsa4 hsa5; unfold ct1AckSlotsNeedOf; omega) ?_)
                                rw [hdone_eq]; dsimp only [Ct1AckRecvEkResOwn]
                                sep_rw [hct2s_rec (outPtr + 8#64)
                                  (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 0x1c8) (by omega))]
                                apply Entails.trans _ (sepExists_intro _ tail72)
                                refine Entails.trans ?_ (pure_intro_left ⟨hout_bnd, htail72⟩)
                                sep_perm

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
