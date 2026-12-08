/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
import GeneratedLean.VDec.SpqrStatesRecvDecomp
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecSliceHelpers
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecSliceHelpers2
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3
import LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraidAck
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Ergonomics

/-!
# SPQR v1.6.0 `States::recv` VDec Arm 7 `Ct1Sampled` (`StatesRecvVDecArmCt1Sampled`)

VDec proof of Arm 7 (`Ct1Sampled`, niche-tagged `word0 ∈ {0, 1}`, jump-table index `7`, `blk 28`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmCt1Sampled

open Arm64 (leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails subPState
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  bupd_intro ptsTo_append ptsToUninit_add
  sepConj_mono_left sepConj_mono_right sepConj_assoc
  sepExists_elim sepExists_intro pure_sepConj_intro_left pure_sepConj_elim_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded TargetRef RelocSite)
open VDec.IR (IRReaches AllocaId AllocaBaseOk Val)
open VDec.Lift (abiCallSpec abiCallSpecSret)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch MlKem States StatesResult Message MessagePayload PolyEncoder PolyDecoder spqrPolyApi spqrAuthApi
)
open GeneratedLean.VDec.SpqrStatesRecvDecomp (
  spqrStatesRecvMachCFG spqrStatesRecvHints spqrStatesRecvIR
  spqrStatesRecv_decompiled spqrStatesRecv_all64 spqrStatesRecv_noVen
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord MessageOwn ChunkOwn PolyDecoderOwn PolyEncoderOwn
  PointSliceOwn PolySliceOwn SortedSetSliceOwn AuthenticatorOwn SpqrByteVecOwn
  SpqrOptByteVecOwn extMaxLogLevelFilterSym
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  StatesOwn PolyEncoderTag64Own polyEncoderTag64Own_entails_polyEncoderOwn
  UnchunkedCt1SentOwn UnchunkedCt1SentEkReceivedOwn UnchunkedCt2SentOwn
  ChunkedEkReceivedCt1SampledOwn ChunkedCt2SampledOwn dropGlueSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx StatesWf LogFilterOff statesRecvJtAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (
  SpqrRecvDeps freeBlockNoRefundSpec polyDecoderAddChunkCallSpec polyDecoderDecodedMsgCallSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (
  SpqrChunkedRecvContracts Ct1SentRecvEkResOwn SendCt2OutOwn
  ct1SentRecvEkSpec ct1SentEkRecvSendCt2Spec sendCt2EncoderSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  statesRecvAtom StatesRecvResultOwn OptEpochSecretOwn statesRecvSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvMaxCalleeSN statesRecvStackNeed statesRecvPhysNeed statesRecvSlotsNeed
  pack_tagged_statesOwn pack_optEpochSecret_none
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  Relocatable add_ofNat_bound ptsToUninit_split2
  relocatable_polyEncoderOwn relocatable_polyDecoderOwn relocatable_spqrByteVecOwn
  relocatable_pointSliceOwn relocatable_polySliceOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase (
  statesRecvJtAtom_bytes_len statesRecvJtAtom_entry_eq statesRecvCalleeEnv
  statesRecvEntryLocs statesRecvSymSigsPrefix statesRecvCalleeEnv_ok
  epilogueStateBytes epilogueStateBytes_length
  MessagePayloadOwn messageOwn_eq_split messageOwn_of_split
  statesRecvResultOwn_err_epochOutOfRange
  ByteVecTail spqrByteVecOwn_unpack byteVecTail_zero byteVecTail_reclaim cap_eq_zero_of_bv
  ptsTo_bytes8_eq_u64 ptsTo_discarded_elim slice_append_contig
  relocatable_unchunkedCt2SentOwn relocatable_chunkedCt2SampledOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecSliceHelpers (rustOrd64_eval)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecSliceHelpers2 (subPState_u8_ne_true)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3 (
  statesRecv_lift_spec epilogue_163_raw_ok
  addPState_eq_false_of_lt63 open_spqrErrorOwn open_authenticator_cap_lt
  messageOwn_open_tag_ne
  leBytes64_word64OfBytesLE_eq_take_drop leBytes128_word128OfBytesLE_eq_readSlice
  epilogueStateBytes_take464_off epilogueStateBytes_take536_off
  word128_take_drop_k word128_take_k word128_drop_k word64_take_drop word64_take0 word64_drop_k
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraidAck (send_ct2_lengths)

/-! ## 1. Private Spatial & Byte-Slice Helpers -/

private theorem slice_cons_right (bs : List (BitVec 8)) {off n1 n2 : Nat}
    {rest : List (BitVec 8)} (_h1 : off + n1 ≤ bs.length) (h2 : off + n1 + n2 ≤ bs.length) :
    List.take n1 (List.drop off bs) ++ (List.take n2 (List.drop (off + n1) bs) ++ rest) =
      List.take (n1 + n2) (List.drop off bs) ++ rest := by
  rw [← List.append_assoc, slice_append_contig bs rfl h2]

/-- Collapse a full `928`-byte `epilogueStateBytes` back to `bs` (`Ct1Sampled` niche layout). -/
private theorem epilogueStateBytes_eq_928 (bs : List (BitVec 8)) (hbs : bs.length = 928) :
    epilogueStateBytes
      (word64OfBytesLE bs 504) (word64OfBytesLE bs 24) (word64OfBytesLE bs 0)
      (word64OfBytesLE bs 8) (word64OfBytesLE bs 32) (word64OfBytesLE bs 56)
      (word64OfBytesLE bs 104) (word64OfBytesLE bs 128)
      (word64OfBytesLE bs 472) (word64OfBytesLE bs 480)
      (word128OfBytesLE bs 40) (word128OfBytesLE bs 64) (word128OfBytesLE bs 88)
      (word128OfBytesLE bs 112) (word128OfBytesLE bs 136) (word128OfBytesLE bs 152)
      (word128OfBytesLE bs 168) (word128OfBytesLE bs 184) (word128OfBytesLE bs 200)
      (word128OfBytesLE bs 216) (word128OfBytesLE bs 232) (word128OfBytesLE bs 248)
      (word128OfBytesLE bs 264) (word128OfBytesLE bs 280) (word128OfBytesLE bs 296)
      (word128OfBytesLE bs 312) (word128OfBytesLE bs 328) (word128OfBytesLE bs 344)
      (word128OfBytesLE bs 360) (word128OfBytesLE bs 376) (word128OfBytesLE bs 392)
      (word128OfBytesLE bs 408) (word128OfBytesLE bs 424) (word128OfBytesLE bs 440)
      (word64OfBytesLE bs 464) (word64OfBytesLE bs 80) (word64OfBytesLE bs 456)
      (word64OfBytesLE bs 16) (word64OfBytesLE bs 920)
      (leBytes128 (word128OfBytesLE bs 888) ++ leBytes128 (word128OfBytesLE bs 904))
      (List.take 376 (List.drop 512 bs))
      (leBytes128 (word128OfBytesLE bs 488)) = bs := by
  unfold epilogueStateBytes
  simp (discharger := omega) only [leBytes64_word64OfBytesLE_eq_take_drop bs,
    leBytes128_word128OfBytesLE_eq_readSlice bs, List.append_assoc]
  rw [slice_append_contig bs rfl (by omega)]
  repeat rw [slice_cons_right bs (by omega) (by omega)]
  rw [slice_append_contig bs rfl (by omega)]
  simp only [List.drop_zero, List.take_of_length_le (by omega : bs.length ≤ 928)]

private theorem join_b496_528 (base : BitVec 64) (w128 : BitVec 128) (w64 : BitVec 64)
    (rem352 : List (BitVec 8)) (hrem : rem352.length = 352) :
    (ptsTo (base + 496#64) .full (leBytes128 w128) ∗
      ptsToU64 (base + 512#64) .full w64 ∗
      ptsTo (base + 520#64) .full rem352) ⊢
    ptsTo (base + 496#64) .full (leBytes128 w128 ++ (leBytes64 w64 ++ rem352)) := by
  rw [ptsTo_append (by simp [hrem]), ptsTo_append (by simp [hrem])]
  have h16 : BitVec.ofNat 64 (leBytes128 w128).length = 16#64 := by simp
  have h8 : BitVec.ofNat 64 (leBytes64 w64).length = 8#64 := by simp
  rw [h16, h8]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  change _ ⊢ ptsTo (base + 496#64) .full (leBytes128 w128) ∗
    ptsToU64 (base + 512#64) .full w64 ∗ ptsTo (base + 520#64) .full rem352
  exact Entails.rfl

private theorem join_32_16_16 (addr : BitVec 64) (w0 w1 : BitVec 128) :
    (ptsTo addr .full (leBytes128 w0) ∗ ptsTo (addr + 16#64) .full (leBytes128 w1)) ⊢
    ptsTo addr .full (leBytes128 w0 ++ leBytes128 w1) := by
  rw [ptsTo_append (by simp)]
  have h16 : BitVec.ofNat 64 (leBytes128 w0).length = 16#64 := by simp
  rw [h16]; exact Entails.rfl

private theorem open_polyEncoderTag64Own (block : BitVec 64 → Nat → SepProp)
    (enc : PolyEncoder) (ptr : BitVec 64) :
    PolyEncoderTag64Own block ptr .full enc ⊢
      ∃ₛ (bs : List (BitVec 8)) (H : SepProp) (encTag : BitVec 64),
        ⌜bs.length = 400 ∧ word64OfBytesLE bs 0 = encTag ∧
          encTag = (match enc.s with | .points _ => 0#64 | .polys _ => 1#64) ∧
          (encTag = 0#64 ∨ encTag = 1#64) ∧
          (∀ dst : BitVec 64, dst.toNat + 400 ≤ 2 ^ 64 →
            (ptsTo dst .full bs ∗ H ⊢ PolyEncoderTag64Own block dst .full enc))⌝ ∗
        ptsTo ptr .full bs ∗ H := by
  dsimp only [PolyEncoderTag64Own]
  refine sepExists_elim fun pad1 => pure_sepConj_elim_left fun ⟨hbnd, hpad1⟩ => ?_
  cases hs : enc.s with
  | points pts =>
    dsimp only
    refine Entails.trans (by sep_perm : _ ⊢ ⌜pts.length = 16⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hpts => ?_
    have hopen := relocatable_pointSliceOwn block pts (ptr + 8#64)
      (by rw [hpts]; exact add_ofNat_bound (ptr := ptr) (n1 := 8) (n2 := 384) (by omega))
    dsimp only at hopen
    refine Entails.trans (by sep_perm : _ ⊢ PointSliceOwn block (ptr + 8#64) .full pts ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hopen) ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs384 => ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun H => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbs384, hrec384⟩ => ?_
    rw [hpts] at hbs384 hrec384
    have hbs384' : bs384.length = 384 := by omega
    let bsAll := leBytes64 0#64 ++ (bs384 ++ (Arm64.leBytes32 enc.idx ++ pad1))
    refine Entails.trans ?_ (sepExists_intro _ bsAll)
    refine Entails.trans ?_ (sepExists_intro _ H)
    refine Entails.trans ?_ (sepExists_intro _ 0#64)
    have hlen : bsAll.length = 400 := by simp [bsAll, hbs384', hpad1]
    have hw0 : word64OfBytesLE bsAll 0 = 0#64 := by
      rw [← VDec.IR.word64OfBytesLE_readSlice bsAll 0]
      have htk : AtomSep.Pure.readSlice bsAll 0 8 = leBytes64 0#64 := by
        dsimp only [bsAll, AtomSep.Pure.readSlice]; exact List.take_left' (by simp)
      rw [htk]; exact AtomSep.Pure.word64OfBytesLE_leBytes64 _
    refine pure_sepConj_intro_left ⟨hlen, hw0, rfl, Or.inl rfl, ?_⟩ ?_
    · intro dst hdst
      dsimp only [bsAll]
      rw [ptsTo_append (by simp [hbs384', hpad1]), ptsTo_append (by simp [hbs384', hpad1]),
          ptsTo_append (by simp [hpad1])]
      have h8 : BitVec.ofNat 64 (leBytes64 0#64).length = 8#64 := by decide
      have h384 : BitVec.ofNat 64 bs384.length = 384#64 := by rw [hbs384']
      have h4 : BitVec.ofNat 64 (Arm64.leBytes32 enc.idx).length = 4#64 := by simp
      rw [h8, h384, h4]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine Entails.trans ?_ (sepExists_intro _ pad1)
      refine pure_sepConj_intro_left ⟨hdst, hpad1⟩ ?_
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left hpts Entails.rfl)))
      have hr := hrec384 (dst + 8#64) (add_ofNat_bound (ptr := dst) (n1 := 8) (n2 := 384) (by omega))
      change _ ⊢ ptsTo (dst + 0x188#64) .full (Arm64.leBytes32 enc.idx) ∗
        ptsTo (dst + 0x18c#64) .full pad1 ∗ ptsTo dst .full (leBytes64 0#64) ∗
        PointSliceOwn block (dst + 8#64) .full pts
      sep_rw [hr]; sep_perm
    · dsimp only [bsAll]
      rw [ptsTo_append (by simp [hbs384', hpad1]), ptsTo_append (by simp [hbs384', hpad1]),
          ptsTo_append (by simp [hpad1])]
      have h8 : BitVec.ofNat 64 (leBytes64 0#64).length = 8#64 := by decide
      have h384 : BitVec.ofNat 64 bs384.length = 384#64 := by rw [hbs384']
      have h4 : BitVec.ofNat 64 (Arm64.leBytes32 enc.idx).length = 4#64 := by simp
      rw [h8, h384, h4]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      change _ ⊢ (ptsToU64 ptr .full 0#64 ∗ ptsTo (ptr + 8#64) .full bs384 ∗
        ptsToU32 (ptr + 0x188#64) .full enc.idx ∗ ptsTo (ptr + 0x18c#64) .full pad1) ∗ H
      sep_perm
  | polys polys =>
    dsimp only
    refine Entails.trans (by sep_perm : _ ⊢ ⌜polys.length = 16⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hpolys => ?_
    have hopen := relocatable_polySliceOwn block polys (ptr + 8#64)
      (by rw [hpolys]; exact add_ofNat_bound (ptr := ptr) (n1 := 8) (n2 := 384) (by omega))
    dsimp only at hopen
    refine Entails.trans (by sep_perm : _ ⊢ PolySliceOwn block (ptr + 8#64) .full polys ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hopen) ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs384 => ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun H => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbs384, hrec384⟩ => ?_
    rw [hpolys] at hbs384 hrec384
    have hbs384' : bs384.length = 384 := by omega
    let bsAll := leBytes64 1#64 ++ (bs384 ++ (Arm64.leBytes32 enc.idx ++ pad1))
    refine Entails.trans ?_ (sepExists_intro _ bsAll)
    refine Entails.trans ?_ (sepExists_intro _ H)
    refine Entails.trans ?_ (sepExists_intro _ 1#64)
    have hlen : bsAll.length = 400 := by simp [bsAll, hbs384', hpad1]
    have hw0 : word64OfBytesLE bsAll 0 = 1#64 := by
      rw [← VDec.IR.word64OfBytesLE_readSlice bsAll 0]
      have htk : AtomSep.Pure.readSlice bsAll 0 8 = leBytes64 1#64 := by
        dsimp only [bsAll, AtomSep.Pure.readSlice]; exact List.take_left' (by simp)
      rw [htk]; exact AtomSep.Pure.word64OfBytesLE_leBytes64 _
    refine pure_sepConj_intro_left ⟨hlen, hw0, rfl, Or.inr rfl, ?_⟩ ?_
    · intro dst hdst
      dsimp only [bsAll]
      rw [ptsTo_append (by simp [hbs384', hpad1]), ptsTo_append (by simp [hbs384', hpad1]),
          ptsTo_append (by simp [hpad1])]
      have h8 : BitVec.ofNat 64 (leBytes64 1#64).length = 8#64 := by decide
      have h384 : BitVec.ofNat 64 bs384.length = 384#64 := by rw [hbs384']
      have h4 : BitVec.ofNat 64 (Arm64.leBytes32 enc.idx).length = 4#64 := by simp
      rw [h8, h384, h4]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine Entails.trans ?_ (sepExists_intro _ pad1)
      refine pure_sepConj_intro_left ⟨hdst, hpad1⟩ ?_
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left hpolys Entails.rfl)))
      have hr := hrec384 (dst + 8#64) (add_ofNat_bound (ptr := dst) (n1 := 8) (n2 := 384) (by omega))
      change _ ⊢ ptsTo (dst + 0x188#64) .full (Arm64.leBytes32 enc.idx) ∗
        ptsTo (dst + 0x18c#64) .full pad1 ∗ ptsTo dst .full (leBytes64 1#64) ∗
        PolySliceOwn block (dst + 8#64) .full polys
      sep_rw [hr]; sep_perm
    · dsimp only [bsAll]
      rw [ptsTo_append (by simp [hbs384', hpad1]), ptsTo_append (by simp [hbs384', hpad1]),
          ptsTo_append (by simp [hpad1])]
      have h8 : BitVec.ofNat 64 (leBytes64 1#64).length = 8#64 := by decide
      have h384 : BitVec.ofNat 64 bs384.length = 384#64 := by rw [hbs384']
      have h4 : BitVec.ofNat 64 (Arm64.leBytes32 enc.idx).length = 4#64 := by simp
      rw [h8, h384, h4]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      change _ ⊢ (ptsToU64 ptr .full 1#64 ∗ ptsTo (ptr + 8#64) .full bs384 ∗
        ptsToU32 (ptr + 0x188#64) .full enc.idx ∗ ptsTo (ptr + 0x18c#64) .full pad1) ∗ H
      sep_perm

private theorem open_unchunkedCt1SentOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (u : CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1Sent (spqrAuthApi F))
    (ptr : BitVec 64) :
    UnchunkedCt1SentOwn block ptr .full u ⊢
      ∃ₛ (bs : List (BitVec 8)) (H : SepProp),
        ⌜bs.length = 128 ∧ (word64OfBytesLE bs 0).toNat < 2 ^ 63 ∧
          word64OfBytesLE bs 120 = u.epoch ∧
          ∀ dst : BitVec 64, dst.toNat + 128 ≤ 2 ^ 64 →
            (ptsTo dst .full bs ∗ H ⊢ UnchunkedCt1SentOwn block dst .full u)⌝ ∗
        ptsTo ptr .full bs ∗ H := by
  dsimp only [UnchunkedCt1SentOwn]
  refine pure_sepConj_elim_left fun hbnd => ?_
  have hrel72 := Relocatable.seq
    (Relocatable.seq (relocatable_spqrByteVecOwn block u.hdr) (relocatable_spqrByteVecOwn block u.es))
    (relocatable_spqrByteVecOwn block u.ct1)
  have hopen72 := hrel72 (ptr + 0x30#64) (add_ofNat_bound (ptr := ptr) (n1 := 0x30) (n2 := 72) (by omega))
  dsimp only at hopen72
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hopen72
  refine Entails.trans (by sep_perm : _ ⊢
    AuthenticatorOwn block ptr .full u.auth ∗
    ((SpqrByteVecOwn block (ptr + 0x30#64) .full u.hdr ∗
      SpqrByteVecOwn block (ptr + 0x48#64) .full u.es) ∗
     SpqrByteVecOwn block (ptr + 0x60#64) .full u.ct1) ∗
    ptsToU64 (ptr + 0x78#64) .full u.epoch) ?_
  refine Entails.trans (sepConj_mono_left _ (open_authenticator_cap_lt block u.auth ptr)) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs48 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Ha => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbs48, hcap, hreca⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ((SpqrByteVecOwn block (ptr + 0x30#64) .full u.hdr ∗
      SpqrByteVecOwn block (ptr + 0x48#64) .full u.es) ∗
     SpqrByteVecOwn block (ptr + 0x60#64) .full u.ct1) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hopen72) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs72 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun H72 => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbs72, hrec72⟩ => ?_
  let bsAll := bs48 ++ (bs72 ++ leBytes64 u.epoch)
  refine Entails.trans ?_ (sepExists_intro _ bsAll)
  refine Entails.trans ?_ (sepExists_intro _ (Ha ∗ H72))
  have hlen : bsAll.length = 128 := by simp [bsAll, hbs48, hbs72]
  have hw0 : word64OfBytesLE bsAll 0 = word64OfBytesLE bs48 0 := by
    rw [← VDec.IR.word64OfBytesLE_readSlice bsAll 0, ← VDec.IR.word64OfBytesLE_readSlice bs48 0]
    have htk : AtomSep.Pure.readSlice bsAll 0 8 = AtomSep.Pure.readSlice bs48 0 8 := by
      simp [bsAll, AtomSep.Pure.readSlice, List.take_append_of_le_length (by omega : 8 ≤ bs48.length)]
    rw [htk]
  have hw120 : word64OfBytesLE bsAll 120 = u.epoch := by
    rw [← VDec.IR.word64OfBytesLE_readSlice bsAll 120]
    have htk : AtomSep.Pure.readSlice bsAll 120 8 = leBytes64 u.epoch := by
      dsimp only [bsAll, AtomSep.Pure.readSlice]
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, show 120 - bs48.length = 72 by omega]
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, show 72 - bs72.length = 0 by omega, List.drop_zero]
      exact List.take_of_length_le (by simp)
    rw [htk]; exact AtomSep.Pure.word64OfBytesLE_leBytes64 _
  refine pure_sepConj_intro_left ⟨hlen, by rw [hw0]; exact hcap, hw120, ?_⟩ ?_
  · intro dst hdst
    dsimp only [bsAll]
    rw [ptsTo_append (by simp [hbs48, hbs72]), ptsTo_append (by simp [hbs72])]
    have h48 : BitVec.ofNat 64 bs48.length = 0x30#64 := by rw [hbs48]
    have h72 : BitVec.ofNat 64 bs72.length = 0x48#64 := by rw [hbs72]
    rw [h48, h72]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine pure_sepConj_intro_left hdst ?_
    have hra := hreca dst (by omega)
    have hr72 := hrec72 (dst + 0x30#64) (add_ofNat_bound (ptr := dst) (n1 := 0x30) (n2 := 72) (by omega))
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hr72
    change _ ⊢ AuthenticatorOwn block dst .full u.auth ∗
      SpqrByteVecOwn block (dst + 0x30#64) .full u.hdr ∗
      SpqrByteVecOwn block (dst + 0x48#64) .full u.es ∗
      SpqrByteVecOwn block (dst + 0x60#64) .full u.ct1 ∗
      ptsTo (dst + 0x78#64) .full (leBytes64 u.epoch)
    sep_rw [hra, hr72]; sep_perm
  · dsimp only [bsAll]
    rw [ptsTo_append (by simp [hbs48, hbs72]), ptsTo_append (by simp [hbs72])]
    have h48 : BitVec.ofNat 64 bs48.length = 0x30#64 := by rw [hbs48]
    have h72 : BitVec.ofNat 64 bs72.length = 0x48#64 := by rw [hbs72]
    rw [h48, h72]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    change _ ⊢ (ptsTo ptr .full bs48 ∗ ptsTo (ptr + 0x30#64) .full bs72 ∗
      ptsToU64 (ptr + 0x78#64) .full u.epoch) ∗ Ha ∗ H72
    sep_perm

private theorem open_unchunkedCt1SentEkReceivedOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (u : CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived (spqrAuthApi F))
    (ptr : BitVec 64) :
    UnchunkedCt1SentEkReceivedOwn block ptr .full u ⊢
      ∃ₛ (bs : List (BitVec 8)) (H : SepProp),
        ⌜bs.length = 128 ∧ (word64OfBytesLE bs 0).toNat < 2 ^ 63 ∧
          ∀ dst : BitVec 64, dst.toNat + 128 ≤ 2 ^ 64 →
            (ptsTo dst .full bs ∗ H ⊢ UnchunkedCt1SentEkReceivedOwn block dst .full u)⌝ ∗
        ptsTo ptr .full bs ∗ H := by
  dsimp only [UnchunkedCt1SentEkReceivedOwn]
  refine pure_sepConj_elim_left fun hbnd => ?_
  have hrel72 := Relocatable.seq
    (Relocatable.seq (relocatable_spqrByteVecOwn block u.es) (relocatable_spqrByteVecOwn block u.ek))
    (relocatable_spqrByteVecOwn block u.ct1)
  have hopen72 := hrel72 (ptr + 0x30#64) (add_ofNat_bound (ptr := ptr) (n1 := 0x30) (n2 := 72) (by omega))
  dsimp only at hopen72
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hopen72
  refine Entails.trans (by sep_perm : _ ⊢
    AuthenticatorOwn block ptr .full u.auth ∗
    ((SpqrByteVecOwn block (ptr + 0x30#64) .full u.es ∗
      SpqrByteVecOwn block (ptr + 0x48#64) .full u.ek) ∗
     SpqrByteVecOwn block (ptr + 0x60#64) .full u.ct1) ∗
    ptsToU64 (ptr + 0x78#64) .full u.epoch) ?_
  refine Entails.trans (sepConj_mono_left _ (open_authenticator_cap_lt block u.auth ptr)) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs48 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Ha => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbs48, hcap, hreca⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ((SpqrByteVecOwn block (ptr + 0x30#64) .full u.es ∗
      SpqrByteVecOwn block (ptr + 0x48#64) .full u.ek) ∗
     SpqrByteVecOwn block (ptr + 0x60#64) .full u.ct1) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hopen72) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs72 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun H72 => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbs72, hrec72⟩ => ?_
  let bsAll := bs48 ++ (bs72 ++ leBytes64 u.epoch)
  refine Entails.trans ?_ (sepExists_intro _ bsAll)
  refine Entails.trans ?_ (sepExists_intro _ (Ha ∗ H72))
  have hlen : bsAll.length = 128 := by simp [bsAll, hbs48, hbs72]
  have hw0 : word64OfBytesLE bsAll 0 = word64OfBytesLE bs48 0 := by
    rw [← VDec.IR.word64OfBytesLE_readSlice bsAll 0, ← VDec.IR.word64OfBytesLE_readSlice bs48 0]
    have htk : AtomSep.Pure.readSlice bsAll 0 8 = AtomSep.Pure.readSlice bs48 0 8 := by
      simp [bsAll, AtomSep.Pure.readSlice, List.take_append_of_le_length (by omega : 8 ≤ bs48.length)]
    rw [htk]
  refine pure_sepConj_intro_left ⟨hlen, by rw [hw0]; exact hcap, ?_⟩ ?_
  · intro dst hdst
    dsimp only [bsAll]
    rw [ptsTo_append (by simp [hbs48, hbs72]), ptsTo_append (by simp [hbs72])]
    have h48 : BitVec.ofNat 64 bs48.length = 0x30#64 := by rw [hbs48]
    have h72 : BitVec.ofNat 64 bs72.length = 0x48#64 := by rw [hbs72]
    rw [h48, h72]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine pure_sepConj_intro_left hdst ?_
    have hra := hreca dst (by omega)
    have hr72 := hrec72 (dst + 0x30#64) (add_ofNat_bound (ptr := dst) (n1 := 0x30) (n2 := 72) (by omega))
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hr72
    change _ ⊢ AuthenticatorOwn block dst .full u.auth ∗
      SpqrByteVecOwn block (dst + 0x30#64) .full u.es ∗
      SpqrByteVecOwn block (dst + 0x48#64) .full u.ek ∗
      SpqrByteVecOwn block (dst + 0x60#64) .full u.ct1 ∗
      ptsTo (dst + 0x78#64) .full (leBytes64 u.epoch)
    sep_rw [hra, hr72]; sep_perm
  · dsimp only [bsAll]
    rw [ptsTo_append (by simp [hbs48, hbs72]), ptsTo_append (by simp [hbs72])]
    have h48 : BitVec.ofNat 64 bs48.length = 0x30#64 := by rw [hbs48]
    have h72 : BitVec.ofNat 64 bs72.length = 0x48#64 := by rw [hbs72]
    rw [h48, h72]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    change _ ⊢ (ptsTo ptr .full bs48 ∗ ptsTo (ptr + 0x30#64) .full bs72 ∗
      ptsToU64 (ptr + 0x78#64) .full u.epoch) ∗ Ha ∗ H72
    sep_perm

/-- Pack `StatesOwn (.ct1Sampled s')` from `bsEnc400 ++ (bsUc128 ++ bsDec400)`. -/
private theorem pack_ct1Sampled_statesOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (outPtr : BitVec 64)
    (s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F))
    (bsEnc bsUc bsDec : List (BitVec 8)) (Henc Huc Hdec : SepProp)
    (hout : outPtr.toNat + 928 ≤ 2 ^ 64)
    (henc : bsEnc.length = 400) (huc : bsUc.length = 128) (hdec : bsDec.length = 400)
    (hrec_enc : ∀ dst : BitVec 64, dst.toNat + 400 ≤ 2 ^ 64 →
      (ptsTo dst .full bsEnc ∗ Henc ⊢ PolyEncoderTag64Own block dst .full s'.sending_ct1))
    (hrec_uc : ∀ dst : BitVec 64, dst.toNat + 128 ≤ 2 ^ 64 →
      (ptsTo dst .full bsUc ∗ Huc ⊢ UnchunkedCt1SentOwn block dst .full s'.uc))
    (hrec_dec : ∀ dst : BitVec 64, dst.toNat + 400 ≤ 2 ^ 64 →
      (ptsTo dst .full bsDec ∗ Hdec ⊢ PolyDecoderOwn block dst .full s'.receiving_ek)) :
    (ptsTo outPtr .full (bsEnc ++ (bsUc ++ bsDec)) ∗ Henc ∗ Huc ∗ Hdec) ⊢
      StatesOwn block outPtr .full (.ct1Sampled s') := by
  dsimp only [StatesOwn]
  rw [ptsTo_append (by simp [henc, huc, hdec]), ptsTo_append (by simp [huc, hdec])]
  have h400 : BitVec.ofNat 64 bsEnc.length = 0x190#64 := by rw [henc]
  have h128 : BitVec.ofNat 64 bsUc.length = 0x80#64 := by rw [huc]
  rw [h400, h128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine pure_sepConj_intro_left hout ?_
  have hr1 := hrec_enc outPtr (by omega)
  have hr2 := hrec_uc (outPtr + 0x190#64) (add_ofNat_bound (ptr := outPtr) (n1 := 0x190) (n2 := 128) (by omega))
  have hr3 := hrec_dec (outPtr + 0x210#64) (add_ofNat_bound (ptr := outPtr) (n1 := 0x210) (n2 := 400) (by omega))
  sep_rw [hr1, hr2, hr3]; sep_perm

/-- Step a `call 5 [arg]` (`dropGluePoly16Atom`) on `PolyEncoderTag64Own` at `ptr`, handling both
`.points` and `.polys` variants and returning `ptsToUninit ptr 400` + updated `m.Heap`. -/
private theorem wpOps_call5_polyEncoderTag64 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64)
    (argIdx : Nat) (ops : List VDec.IR.Op) (env : List Val)
    (Kpost : List Val → SepProp → Prop)
    (ptr : BitVec 64) (enc : PolyEncoder) (physAvail slotsAvail : Nat) (frame : SepProp)
    (harg : VDec.IR.envGet env argIdx = Val.i64 (ptr + 8#64))
    (hbnd : ptr.toNat + 0x190 ≤ 2 ^ 64)
    (hk : ∀ physMid, physAvail ≤ physMid →
      VDec.IR.wpOps (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab ops env
        (ptsToUninit ptr 400 ∗ m.Heap physMid slotsAvail ∗ frame) Kpost) :
    VDec.IR.wpOps (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
      (VDec.IR.Op.call 5 [argIdx] 0 :: ops) env
      (PolyEncoderTag64Own m.Block ptr .full enc ∗ m.Heap physAvail slotsAvail ∗ frame) Kpost := by
  have h1 : ∀ (w0 : BitVec 64) (pad1 : List (BitVec 8)), pad1.length = 4 →
      (ptsToU64 ptr .full w0 ∗ ptsToUninit (ptr + 8#64) 0x180 ∗
       ptsToU32 (ptr + 0x188#64) .full enc.idx ∗ ptsTo (ptr + 0x18c#64) .full pad1) ⊢
      |==> ptsToUninit ptr 400 := by
    intro w0 pad1 hpad1
    have hu0 : ptsToU64 ptr .full w0 ⊢ |==> ptsToUninit ptr 8 :=
      AtomSep.ptsTo_uninit_of_full ptr (leBytes64 w0)
    have hu1 : ptsToU32 (ptr + 0x188#64) .full enc.idx ⊢ |==> ptsToUninit (ptr + 0x188#64) 4 :=
      AtomSep.ptsTo_uninit_of_full (ptr + 0x188#64) (Arm64.leBytes32 enc.idx)
    have hu2 : ptsTo (ptr + 0x18c#64) .full pad1 ⊢ |==> ptsToUninit (ptr + 0x18c#64) 4 := by
      simpa [hpad1] using AtomSep.ptsTo_uninit_of_full (ptr + 0x18c#64) pad1
    refine Entails.trans (AtomSep.sepConj_mono hu0 (AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_mono hu1 hu2))) ?_
    refine Entails.trans (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.bupd_sepConj _ _))) ?_
    refine Entails.trans (AtomSep.sepConj_mono_right _ (AtomSep.bupd_frame_l _ _)) ?_
    refine Entails.trans (AtomSep.bupd_sepConj _ _) ?_
    refine AtomSep.bupd_mono ?_
    have ha1 := ptsToUninit_add (addr := ptr + 0x188#64) (m := 4) (n := 4) (by decide)
    have ha2 := ptsToUninit_add (addr := ptr + 8#64) (m := 384) (n := 8) (by decide)
    have ha3 := ptsToUninit_add (addr := ptr) (m := 8) (n := 392) (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at ha1 ha2
    exact Entails.trans (by sep_perm : _ ⊢ ptsToUninit ptr 8 ∗
        (ptsToUninit (ptr + 8#64) 384 ∗ (ptsToUninit (ptr + 0x188#64) 4 ∗ ptsToUninit (ptr + 0x18c#64) 4)))
      (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (Entails.of_eq ha1.symm)))
        (Entails.trans (sepConj_mono_right _ (Entails.of_eq ha2.symm)) (Entails.of_eq ha3.symm)))
  dsimp only [PolyEncoderTag64Own]
  rw [AtomSep.sepExists_sepConj_left]
  refine VDec.IR.wpOps.exists_left fun pad1 => ?_
  rw [sepConj_assoc]
  refine VDec.IR.wpOps.pure_left fun ⟨_, hpad1⟩ => ?_
  cases hs : enc.s with
  | points pts =>
    dsimp only
    refine VDec.IR.wpOps.conseq (by sep_perm : _ ⊢ ⌜pts.length = 16⌝ ∗ _) ?_
    refine VDec.IR.wpOps.pure_left fun hpts => ?_
    refine VDec.IR.wpOps_call0
      (spec := abiCallSpec 1 0 (dropGlueSpec m.Heap (ptr + 8#64) 0x180
        (PointSliceOwn m.Block (ptr + 8#64) .full pts) physAvail slotsAvail deps.dropPoly16SN))
      (R := ptsToU64 ptr .full 0#64 ∗ ptsToU32 (ptr + 0x188#64) .full enc.idx ∗
        ptsTo (ptr + 0x18c#64) .full pad1 ∗ frame)
      (Or.inl ⟨ptr + 8#64, pts, physAvail, slotsAvail, hpts, rfl⟩)
      (by simp only [VDec.IR.envGetList, harg]; dsimp only [VDec.Lift.abiCallSpec, VDec.Lift.abiCallPre, dropGlueSpec]
          change _ ⊢ (⌜ptr + 8#64 = ptr + 8#64 ∧ (ptr + 8#64).toNat + 0x180 ≤ 2 ^ 64⌝ ∗
            PointSliceOwn m.Block (ptr + 8#64) .full pts ∗ m.Heap physAvail slotsAvail) ∗ _
          refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
            ⟨rfl, add_ofNat_bound (ptr := ptr) (n1 := 8) (n2 := 0x180) (by omega)⟩ Entails.rfl))
          sep_perm)
      ?_
    dsimp only [VDec.Lift.abiCallSpec, VDec.Lift.abiCallPost, dropGlueSpec]
    change VDec.IR.wpOps _ ab ops env
      ((∃ₛ physAfter, ⌜physAvail ≤ physAfter⌝ ∗ ptsToUninit (ptr + 8#64) 0x180 ∗ m.Heap physAfter slotsAvail) ∗ _) Kpost
    rw [AtomSep.sepExists_sepConj_left]
    refine VDec.IR.wpOps.exists_left fun physMid => ?_
    rw [sepConj_assoc]
    refine VDec.IR.wpOps.pure_left fun hpmid => ?_
    refine VDec.IR.wpOps.conseq ?_ (VDec.IR.wpOps.bupd (hk physMid hpmid))
    refine Entails.trans (by sep_perm : _ ⊢ (ptsToU64 ptr .full 0#64 ∗ ptsToUninit (ptr + 8#64) 0x180 ∗
        ptsToU32 (ptr + 0x188#64) .full enc.idx ∗ ptsTo (ptr + 0x18c#64) .full pad1) ∗
        m.Heap physMid slotsAvail ∗ frame) ?_
    exact Entails.trans (sepConj_mono_left _ (h1 0#64 pad1 hpad1)) (AtomSep.bupd_frame_r _ _)
  | polys polys =>
    dsimp only
    refine VDec.IR.wpOps.conseq (by sep_perm : _ ⊢ ⌜polys.length = 16⌝ ∗ _) ?_
    refine VDec.IR.wpOps.pure_left fun hpolys => ?_
    refine VDec.IR.wpOps_call0
      (spec := abiCallSpec 1 0 (dropGlueSpec m.Heap (ptr + 8#64) 0x180
        (PolySliceOwn m.Block (ptr + 8#64) .full polys) physAvail slotsAvail deps.dropPoly16SN))
      (R := ptsToU64 ptr .full 1#64 ∗ ptsToU32 (ptr + 0x188#64) .full enc.idx ∗
        ptsTo (ptr + 0x18c#64) .full pad1 ∗ frame)
      (Or.inr ⟨ptr + 8#64, polys, physAvail, slotsAvail, hpolys, rfl⟩)
      (by simp only [VDec.IR.envGetList, harg]; dsimp only [VDec.Lift.abiCallSpec, VDec.Lift.abiCallPre, dropGlueSpec]
          change _ ⊢ (⌜ptr + 8#64 = ptr + 8#64 ∧ (ptr + 8#64).toNat + 0x180 ≤ 2 ^ 64⌝ ∗
            PolySliceOwn m.Block (ptr + 8#64) .full polys ∗ m.Heap physAvail slotsAvail) ∗ _
          refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
            ⟨rfl, add_ofNat_bound (ptr := ptr) (n1 := 8) (n2 := 0x180) (by omega)⟩ Entails.rfl))
          sep_perm)
      ?_
    dsimp only [VDec.Lift.abiCallSpec, VDec.Lift.abiCallPost, dropGlueSpec]
    change VDec.IR.wpOps _ ab ops env
      ((∃ₛ physAfter, ⌜physAvail ≤ physAfter⌝ ∗ ptsToUninit (ptr + 8#64) 0x180 ∗ m.Heap physAfter slotsAvail) ∗ _) Kpost
    rw [AtomSep.sepExists_sepConj_left]
    refine VDec.IR.wpOps.exists_left fun physMid => ?_
    rw [sepConj_assoc]
    refine VDec.IR.wpOps.pure_left fun hpmid => ?_
    refine VDec.IR.wpOps.conseq ?_ (VDec.IR.wpOps.bupd (hk physMid hpmid))
    refine Entails.trans (by sep_perm : _ ⊢ (ptsToU64 ptr .full 1#64 ∗ ptsToUninit (ptr + 8#64) 0x180 ∗
        ptsToU32 (ptr + 0x188#64) .full enc.idx ∗ ptsTo (ptr + 0x18c#64) .full pad1) ∗
        m.Heap physMid slotsAvail ∗ frame) ?_
    exact Entails.trans (sepConj_mono_left _ (h1 1#64 pad1 hpad1)) (AtomSep.bupd_frame_r _ _)

/-! ## 2. Shared Unchanged Return (`blk 128 → blk 163`) & Error Drop (`blk 30..40 → tailCall 4`) -/

/-- `blk 128 → blk 163` returning a `928`-byte `.ct1Sampled s` with `OptEpochSecret = none`. -/
private theorem ct1Sampled_blk128_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (hab : AllocaBaseOk [4064] ab)
    (post tailPost : List Val → SepProp) (frame : SepProp)
    (outPtr : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F))
    (bsEnc bsUc bsDec : List (BitVec 8)) (Henc Huc Hdec : SepProp)
    (hout_bnd : outPtr.toNat + 0x3c0 ≤ 2 ^ 64)
    (henc : bsEnc.length = 400) (huc : bsUc.length = 128) (hdec : bsDec.length = 400)
    (hrec_enc : ∀ dst : BitVec 64, dst.toNat + 400 ≤ 2 ^ 64 →
      (ptsTo dst .full bsEnc ∗ Henc ⊢ PolyEncoderTag64Own m.Block dst .full s.sending_ct1))
    (hrec_uc : ∀ dst : BitVec 64, dst.toNat + 128 ≤ 2 ^ 64 →
      (ptsTo dst .full bsUc ∗ Huc ⊢ UnchunkedCt1SentOwn m.Block dst .full s.uc))
    (hrec_dec : ∀ dst : BitVec 64, dst.toNat + 400 ≤ 2 ^ 64 →
      (ptsTo dst .full bsDec ∗ Hdec ⊢ PolyDecoderOwn m.Block dst .full s.receiving_ek))
    (hpost :
      (StatesOwn m.Block outPtr .full (.ct1Sampled s) ∗
        OptEpochSecretOwn m.Block (outPtr + 0x3a0#64) .full none ∗
        ptsToUninit (ab 0) 4064 ∗ frame) ⊢ |==> post []) :
    let bs928 := bsEnc ++ (bsUc ++ bsDec)
    IRReaches spqrStatesRecvIR (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
      post 128
      [.v128 (word128OfBytesLE bs928 888), .v128 (word128OfBytesLE bs928 904),
       .i64 (word64OfBytesLE bs928 920),
       .i64 outPtr, .i64 (word64OfBytesLE bs928 504), .i64 (word64OfBytesLE bs928 24),
       .i64 (word64OfBytesLE bs928 0), .i64 (word64OfBytesLE bs928 8),
       .i64 (word64OfBytesLE bs928 32), .v128 (word128OfBytesLE bs928 40),
       .i64 (word64OfBytesLE bs928 56), .v128 (word128OfBytesLE bs928 64),
       .v128 (word128OfBytesLE bs928 88), .i64 (word64OfBytesLE bs928 104),
       .v128 (word128OfBytesLE bs928 112), .i64 (word64OfBytesLE bs928 128),
       .v128 (word128OfBytesLE bs928 136), .v128 (word128OfBytesLE bs928 152),
       .v128 (word128OfBytesLE bs928 168), .v128 (word128OfBytesLE bs928 184),
       .v128 (word128OfBytesLE bs928 200), .v128 (word128OfBytesLE bs928 216),
       .v128 (word128OfBytesLE bs928 232), .v128 (word128OfBytesLE bs928 248),
       .i64 (outPtr + 0x108#64),
       .v128 (word128OfBytesLE bs928 264), .v128 (word128OfBytesLE bs928 280),
       .v128 (word128OfBytesLE bs928 296), .v128 (word128OfBytesLE bs928 312),
       .v128 (word128OfBytesLE bs928 328), .v128 (word128OfBytesLE bs928 344),
       .v128 (word128OfBytesLE bs928 360), .v128 (word128OfBytesLE bs928 376),
       .v128 (word128OfBytesLE bs928 392), .v128 (word128OfBytesLE bs928 408),
       .v128 (word128OfBytesLE bs928 424), .v128 (word128OfBytesLE bs928 440),
       .i64 (word64OfBytesLE bs928 472), .i64 (word64OfBytesLE bs928 480)]
      (ptsToUninit outPtr 0x3c0 ∗
        ptsToUninit (ab 0) 400 ∗
        ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE bs928 464) ∗
        ptsToU64 (ab 0 + 408#64) .full (word64OfBytesLE bs928 80) ∗
        ptsToU64 (ab 0 + 416#64) .full (word64OfBytesLE bs928 456) ∗
        ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE bs928 16) ∗
        ptsToUninit (ab 0 + 432#64) 64 ∗
        ptsTo (ab 0 + 496#64) .full (List.take 376 (List.drop 512 bs928)) ∗
        ptsToUninit (ab 0 + 872#64) 8 ∗
        ptsTo (ab 0 + 880#64) .full (leBytes128 (word128OfBytesLE bs928 488)) ∗
        ptsToUninit (ab 0 + 896#64) 3168 ∗
        Henc ∗ Huc ∗ Hdec ∗ frame)
      (tailPost := tailPost) := by
  intro bs928
  have hbs928 : bs928.length = 928 := by simp [bs928, henc, huc, hdec]
  ir_enter
  ir_alloca_split (ab 0 + 432#64) [16, 32, 8, 8]
  ir_steps_all
  ir_materialize_uninit (ab 0 + 432#64) b432 hb432
  ir_sep_apply (join_32_16_16 (ab 0 + 448#64) (word128OfBytesLE bs928 888) (word128OfBytesLE bs928 904))
  refine VDec.IR.IRReaches.conseq ?_
    (epilogue_163_raw_ok deps contracts ab hab post tailPost (Henc ∗ Huc ∗ Hdec ∗ frame)
      outPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (word64OfBytesLE bs928 464) (word64OfBytesLE bs928 80)
      (word64OfBytesLE bs928 456) (word64OfBytesLE bs928 16)
      (word64OfBytesLE bs928 920) b432
      (leBytes128 (word128OfBytesLE bs928 888) ++ leBytes128 (word128OfBytesLE bs928 904))
      (List.take 376 (List.drop 512 bs928))
      (leBytes128 (word128OfBytesLE bs928 488))
      hout_bnd hb432 (by simp) (by simp [hbs928]) (by simp) ?_)
  · simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
    sep_cancel
  · rw [epilogueStateBytes_eq_928 bs928 hbs928]
    have hpack := pack_ct1Sampled_statesOwn m.Block outPtr s bsEnc bsUc bsDec Henc Huc Hdec
      (by omega) henc huc hdec hrec_enc hrec_uc hrec_dec
    have hopt := pack_optEpochSecret_none m.Block (outPtr + 0x3a0#64) (word64OfBytesLE bs928 480) b432
      (add_ofNat_bound (ptr := outPtr) (n1 := 0x3a0) (n2 := 0x20) (by omega)) hb432
    refine Entails.trans ?_ hpost
    sep_rw [hpack, hopt]
    sep_perm

set_option maxHeartbeats 800000 in
/-- `blk 30 → 31..40 → tailCall 4`: write `epochOutOfRange` to `outPtr`, drop `s.uc` (5 ByteVecs),
`s.sending_ct1` (`sym 5`), and `s.receiving_ek` (`tailCall 4`). -/
private theorem ct1Sampled_err_drop_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hout_bnd : outPtr.toNat + 0x3c0 ≤ 2 ^ 64)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64) :
    let tailPost : List Val → SepProp := fun _ =>
      ∃ₛ physAfter slotsAfter,
        ⌜physAvail - statesRecvPhysNeed deps contracts (.ct1Sampled s) ≤ physAfter ∧
          slotsAvail - statesRecvSlotsNeed deps contracts (.ct1Sampled s) ≤ slotsAfter⌝ ∗
        StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err (.epochOutOfRange msg.epoch))) ∗
        ptsToUninit selfPtr 928 ∗ MessageOwn msgPtr dqMsg msg ∗
        m.Heap physAfter slotsAfter ∗ LogFilterOff pl dqLog logVal
    IRReaches spqrStatesRecvIR (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
      (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 4064 ∗ AtomSep.emp)
      30
      [.i64 selfPtr, .i64 outPtr, .i64 msg.epoch]
      (ptsToUninit outPtr 960 ∗
        StatesOwn m.Block selfPtr .full (.ct1Sampled s) ∗
        MessageOwn msgPtr dqMsg msg ∗
        ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
        m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗
        ptsToUninit (ab 0) 4064)
      (tailPost := tailPost) := by
  intro tailPost
  dsimp only [StatesOwn, UnchunkedCt1SentOwn, AuthenticatorOwn, PolyDecoderOwn]
  ir_pure_left _
  ir_pure_left _
  ir_exists decPad
  ir_pure_left ⟨_, hdec_pts16, _, hdec_pad7⟩
  ir_sep_apply (spqrByteVecOwn_unpack m.Block (selfPtr + 0x190#64) s.uc.auth.rootKey)
  ir_exists rkCap; ir_exists rkPtr; ir_pure_left ⟨_, hrk_le, hrk_cap, hrk_nn, _⟩
  ir_sep_apply (spqrByteVecOwn_unpack m.Block (selfPtr + 0x190#64 + 0x18#64) s.uc.auth.macKey)
  ir_exists mkCap; ir_exists mkPtr; ir_pure_left ⟨_, hmk_le, hmk_cap, hmk_nn, _⟩
  ir_sep_apply (spqrByteVecOwn_unpack m.Block (selfPtr + 0x190#64 + 0x30#64) s.uc.hdr)
  ir_exists hdrCap; ir_exists hdrPtr; ir_pure_left ⟨_, hhdr_le, hhdr_cap, hhdr_nn, _⟩
  ir_sep_apply (spqrByteVecOwn_unpack m.Block (selfPtr + 0x190#64 + 0x48#64) s.uc.es)
  ir_exists esCap; ir_exists esPtr; ir_pure_left ⟨_, hes_le, hes_cap, hes_nn, _⟩
  ir_sep_apply (spqrByteVecOwn_unpack m.Block (selfPtr + 0x190#64 + 0x60#64) s.uc.ct1)
  ir_exists ct1Cap; ir_exists ct1Ptr; ir_pure_left ⟨_, hct1_le, hct1_cap, hct1_nn, _⟩
  simp only [BitVec.add_assoc]
  ir_enter
  ir_alloca_split outPtr [8, 1, 7, 8, 8, 928]
  ir_materialize_uninit (outPtr + 9#64) pad7 hpad7
  ir_materialize_uninit (outPtr + 24#64) pad8 hpad8
  ir_materialize_uninit (outPtr + 32#64) tail928 htail928
  ir_steps
  have herr_pack := statesRecvResultOwn_err_epochOutOfRange (F := F) m.Block outPtr msg.epoch
    pad7 pad8 tail928 hout_bnd hpad7 hpad8 htail928
  have h4 : BitVec.truncate 8 4#32 = 4#8 := by decide
  let post30 : List Val → SepProp := fun rv => tailPost rv ∗ ptsToUninit (ab 0) 4064 ∗ AtomSep.emp
  -- `blk 40`: drop `s.sending_ct1` (`sym 5`), then `tailCall 4` (`dropGlueSortedSet16Atom` on `selfPtr + 0x210`)
  have hblk40 :
      IRReaches spqrStatesRecvIR (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
        post30 40 [.i64 selfPtr]
        (StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err (.epochOutOfRange msg.epoch))) ∗
          PolyEncoderTag64Own m.Block selfPtr .full s.sending_ct1 ∗
          ptsToUninit (selfPtr + 0x190#64) 128 ∗
          SortedSetSliceOwn m.Block (selfPtr + 0x210#64) .full s.receiving_ek.pts ∗
          ptsToUninit (selfPtr + 0x390#64) 16 ∗
          MessageOwn msgPtr dqMsg msg ∗
          m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗
          ptsToUninit (ab 0) 4064)
        (tailPost := tailPost) := by
    ir_enter
    refine VDec.IR.wpOps.conseq (by sep_perm : _ ⊢
      PolyEncoderTag64Own m.Block selfPtr .full s.sending_ct1 ∗ m.Heap physAvail slotsAvail ∗ _) ?_
    refine wpOps_call5_polyEncoderTag64 deps contracts ab _ _ _ _ selfPtr s.sending_ct1 physAvail slotsAvail _
      (by rfl) (by omega) fun physMid hpmid => ?_
    ir_steps
    ir_call (abiCallSpec 1 0
      (dropGlueSpec m.Heap (selfPtr + 0x210#64) 0x180
        (SortedSetSliceOwn m.Block (selfPtr + 0x210#64) .full s.receiving_ek.pts)
        physMid slotsAvail deps.dropSortedSet16SN))
    rotate_left 1
    · exact ⟨selfPtr + 0x210#64, s.receiving_ek.pts, physMid, slotsAvail, hdec_pts16, rfl⟩
    · exact ⟨rfl, add_ofNat_bound (ptr := selfPtr) (n1 := 0x210) (n2 := 0x180) (by omega)⟩
    intro rv
    dsimp only [VDec.Lift.abiCallPost, dropGlueSpec]
    cases rv with
    | nil =>
      change ((∃ₛ physAfter, ⌜physMid ≤ physAfter⌝ ∗ ptsToUninit (selfPtr + 0x210#64) 0x180 ∗
        m.Heap physAfter slotsAvail) ∗ _) ⊢ _
      rw [AtomSep.sepExists_sepConj_left]
      refine sepExists_elim fun physAfter => ?_
      refine Entails.trans (by sep_perm : _ ⊢ ⌜physMid ≤ physAfter⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun hpa => ?_
      refine Entails.trans ?_ (sepExists_intro _ physAfter)
      refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
      refine Entails.trans ?_ (pure_sepConj_intro_left
        ⟨Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans hpmid hpa), Nat.sub_le _ _⟩ Entails.rfl)
      have hself_reclaim :
          (ptsToUninit selfPtr 400 ∗ ptsToUninit (selfPtr + 0x190#64) 128 ∗
            ptsToUninit (selfPtr + 0x210#64) 0x180 ∗ ptsToUninit (selfPtr + 0x390#64) 16) ⊢
            ptsToUninit selfPtr 928 := by
        have h0 := ptsToUninit_add (addr := selfPtr) (m := 400) (n := 128) (by decide)
        have h1 := ptsToUninit_add (addr := selfPtr + 0x210#64) (m := 384) (n := 16) (by decide)
        have h2 := ptsToUninit_add (addr := selfPtr) (m := 528) (n := 400) (by decide)
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1
        exact Entails.trans (by sep_perm : _ ⊢ (ptsToUninit selfPtr 400 ∗ ptsToUninit (selfPtr + 0x190#64) 128) ∗
          (ptsToUninit (selfPtr + 0x210#64) 384 ∗ ptsToUninit (selfPtr + 0x390#64) 16))
          (Entails.trans (AtomSep.sepConj_mono (Entails.of_eq h0.symm) (Entails.of_eq h1.symm)) (Entails.of_eq h2.symm))
      sep_rw [hself_reclaim]; sep_cancel
    | cons _ _ =>
      change (⌜False⌝ ∗ _) ⊢ _; exact pure_sepConj_elim_left False.elim
  -- `blk 38 → 39/40`: drop `ct1` (`selfPtr + 0x1f0`)
  have hblk38 :
      IRReaches spqrStatesRecvIR (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
        post30 38 [.i64 selfPtr]
        (StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err (.epochOutOfRange msg.epoch))) ∗
          PolyEncoderTag64Own m.Block selfPtr .full s.sending_ct1 ∗
          ptsToUninit (selfPtr + 0x190#64) 96 ∗
          ptsToU64 (selfPtr + 0x1f0#64) .full (BitVec.ofNat 64 ct1Cap) ∗
          ptsToU64 (selfPtr + 0x1f8#64) .full ct1Ptr ∗
          ptsTo ct1Ptr .full s.uc.ct1 ∗ ByteVecTail m.Block ct1Cap ct1Ptr s.uc.ct1.length ∗
          ptsToUninit (selfPtr + 0x200#64) 16 ∗
          SortedSetSliceOwn m.Block (selfPtr + 0x210#64) .full s.receiving_ek.pts ∗
          ptsToUninit (selfPtr + 0x390#64) 16 ∗
          MessageOwn msgPtr dqMsg msg ∗
          m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗
          ptsToUninit (ab 0) 4064)
        (tailPost := tailPost) := by
    ir_enter; ir_steps
    ir_branch_bv hct10
    · have hz : ct1Cap = 0 := cap_eq_zero_of_bv hct1_cap (beq_iff_eq.mp hct10)
      subst hz; ir_sep_apply (byteVecTail_zero (block := m.Block) (bufPtr := ct1Ptr) hct1_le)
      ir_alloca_reclaim (selfPtr + 0x190#64) 128 [96, 8, 8, 16]
      exact VDec.IR.IRReaches.conseq (by sep_cancel) hblk40
    · have hnz : ct1Cap ≠ 0 := fun h => by subst h; simp at hct10
      ir_sep_apply (byteVecTail_reclaim m hnz hct1_le hct1_cap)
      ir_enter; ir_steps
      ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ct1Ptr ct1Cap physAvail slotsAvail deps.deallocSN))
      rotate_left 1
      · exact ⟨ct1Ptr, ct1Cap, physAvail, slotsAvail, rfl⟩
      ir_steps
      ir_alloca_reclaim (selfPtr + 0x190#64) 128 [96, 8, 8, 16]
      exact VDec.IR.IRReaches.conseq (by sep_cancel) hblk40
  -- `blk 36 → 37/38`: drop `es` (`selfPtr + 0x1d8`)
  have hblk36 :
      IRReaches spqrStatesRecvIR (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
        post30 36 [.i64 selfPtr]
        (StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err (.epochOutOfRange msg.epoch))) ∗
          PolyEncoderTag64Own m.Block selfPtr .full s.sending_ct1 ∗
          ptsToUninit (selfPtr + 0x190#64) 72 ∗
          ptsToU64 (selfPtr + 0x1d8#64) .full (BitVec.ofNat 64 esCap) ∗
          ptsToU64 (selfPtr + 0x1e0#64) .full esPtr ∗
          ptsTo esPtr .full s.uc.es ∗ ByteVecTail m.Block esCap esPtr s.uc.es.length ∗
          ptsToUninit (selfPtr + 0x1e8#64) 8 ∗
          ptsToU64 (selfPtr + 0x1f0#64) .full (BitVec.ofNat 64 ct1Cap) ∗
          ptsToU64 (selfPtr + 0x1f8#64) .full ct1Ptr ∗
          ptsTo ct1Ptr .full s.uc.ct1 ∗ ByteVecTail m.Block ct1Cap ct1Ptr s.uc.ct1.length ∗
          ptsToUninit (selfPtr + 0x200#64) 16 ∗
          SortedSetSliceOwn m.Block (selfPtr + 0x210#64) .full s.receiving_ek.pts ∗
          ptsToUninit (selfPtr + 0x390#64) 16 ∗
          MessageOwn msgPtr dqMsg msg ∗
          m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗
          ptsToUninit (ab 0) 4064)
        (tailPost := tailPost) := by
    ir_enter; ir_steps
    ir_branch_bv hes0
    · have hz : esCap = 0 := cap_eq_zero_of_bv hes_cap (beq_iff_eq.mp hes0)
      subst hz; ir_sep_apply (byteVecTail_zero (block := m.Block) (bufPtr := esPtr) hes_le)
      ir_alloca_reclaim (selfPtr + 0x190#64) 96 [72, 8, 8, 8]
      exact VDec.IR.IRReaches.conseq (by sep_cancel) hblk38
    · have hnz : esCap ≠ 0 := fun h => by subst h; simp at hes0
      ir_sep_apply (byteVecTail_reclaim m hnz hes_le hes_cap)
      ir_enter; ir_steps
      ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block esPtr esCap physAvail slotsAvail deps.deallocSN))
      rotate_left 1
      · exact ⟨esPtr, esCap, physAvail, slotsAvail, rfl⟩
      ir_steps
      ir_alloca_reclaim (selfPtr + 0x190#64) 96 [72, 8, 8, 8]
      exact VDec.IR.IRReaches.conseq (by sep_cancel) hblk38
  -- `blk 34 → 35/36`: drop `hdr` (`selfPtr + 0x1c0`)
  have hblk34 :
      IRReaches spqrStatesRecvIR (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
        post30 34 [.i64 selfPtr]
        (StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err (.epochOutOfRange msg.epoch))) ∗
          PolyEncoderTag64Own m.Block selfPtr .full s.sending_ct1 ∗
          ptsToUninit (selfPtr + 0x190#64) 48 ∗
          ptsToU64 (selfPtr + 0x1c0#64) .full (BitVec.ofNat 64 hdrCap) ∗
          ptsToU64 (selfPtr + 0x1c8#64) .full hdrPtr ∗
          ptsTo hdrPtr .full s.uc.hdr ∗ ByteVecTail m.Block hdrCap hdrPtr s.uc.hdr.length ∗
          ptsToUninit (selfPtr + 0x1d0#64) 8 ∗
          ptsToU64 (selfPtr + 0x1d8#64) .full (BitVec.ofNat 64 esCap) ∗
          ptsToU64 (selfPtr + 0x1e0#64) .full esPtr ∗
          ptsTo esPtr .full s.uc.es ∗ ByteVecTail m.Block esCap esPtr s.uc.es.length ∗
          ptsToUninit (selfPtr + 0x1e8#64) 8 ∗
          ptsToU64 (selfPtr + 0x1f0#64) .full (BitVec.ofNat 64 ct1Cap) ∗
          ptsToU64 (selfPtr + 0x1f8#64) .full ct1Ptr ∗
          ptsTo ct1Ptr .full s.uc.ct1 ∗ ByteVecTail m.Block ct1Cap ct1Ptr s.uc.ct1.length ∗
          ptsToUninit (selfPtr + 0x200#64) 16 ∗
          SortedSetSliceOwn m.Block (selfPtr + 0x210#64) .full s.receiving_ek.pts ∗
          ptsToUninit (selfPtr + 0x390#64) 16 ∗
          MessageOwn msgPtr dqMsg msg ∗
          m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗
          ptsToUninit (ab 0) 4064)
        (tailPost := tailPost) := by
    ir_enter; ir_steps
    ir_branch_bv hhdr0
    · have hz : hdrCap = 0 := cap_eq_zero_of_bv hhdr_cap (beq_iff_eq.mp hhdr0)
      subst hz; ir_sep_apply (byteVecTail_zero (block := m.Block) (bufPtr := hdrPtr) hhdr_le)
      ir_alloca_reclaim (selfPtr + 0x190#64) 72 [48, 8, 8, 8]
      exact VDec.IR.IRReaches.conseq (by sep_cancel) hblk36
    · have hnz : hdrCap ≠ 0 := fun h => by subst h; simp at hhdr0
      ir_sep_apply (byteVecTail_reclaim m hnz hhdr_le hhdr_cap)
      ir_enter; ir_steps
      ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block hdrPtr hdrCap physAvail slotsAvail deps.deallocSN))
      rotate_left 1
      · exact ⟨hdrPtr, hdrCap, physAvail, slotsAvail, rfl⟩
      ir_steps
      ir_alloca_reclaim (selfPtr + 0x190#64) 72 [48, 8, 8, 8]
      exact VDec.IR.IRReaches.conseq (by sep_cancel) hblk36
  -- `blk 32 → 33/34`: drop `mk` (`selfPtr + 0x1a8`)
  have hblk32 :
      IRReaches spqrStatesRecvIR (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
        post30 32 [.i64 selfPtr]
        (StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err (.epochOutOfRange msg.epoch))) ∗
          PolyEncoderTag64Own m.Block selfPtr .full s.sending_ct1 ∗
          ptsToUninit (selfPtr + 0x190#64) 24 ∗
          ptsToU64 (selfPtr + 0x1a8#64) .full (BitVec.ofNat 64 mkCap) ∗
          ptsToU64 (selfPtr + 0x1b0#64) .full mkPtr ∗
          ptsTo mkPtr .full s.uc.auth.macKey ∗ ByteVecTail m.Block mkCap mkPtr s.uc.auth.macKey.length ∗
          ptsToUninit (selfPtr + 0x1b8#64) 8 ∗
          ptsToU64 (selfPtr + 0x1c0#64) .full (BitVec.ofNat 64 hdrCap) ∗
          ptsToU64 (selfPtr + 0x1c8#64) .full hdrPtr ∗
          ptsTo hdrPtr .full s.uc.hdr ∗ ByteVecTail m.Block hdrCap hdrPtr s.uc.hdr.length ∗
          ptsToUninit (selfPtr + 0x1d0#64) 8 ∗
          ptsToU64 (selfPtr + 0x1d8#64) .full (BitVec.ofNat 64 esCap) ∗
          ptsToU64 (selfPtr + 0x1e0#64) .full esPtr ∗
          ptsTo esPtr .full s.uc.es ∗ ByteVecTail m.Block esCap esPtr s.uc.es.length ∗
          ptsToUninit (selfPtr + 0x1e8#64) 8 ∗
          ptsToU64 (selfPtr + 0x1f0#64) .full (BitVec.ofNat 64 ct1Cap) ∗
          ptsToU64 (selfPtr + 0x1f8#64) .full ct1Ptr ∗
          ptsTo ct1Ptr .full s.uc.ct1 ∗ ByteVecTail m.Block ct1Cap ct1Ptr s.uc.ct1.length ∗
          ptsToUninit (selfPtr + 0x200#64) 16 ∗
          SortedSetSliceOwn m.Block (selfPtr + 0x210#64) .full s.receiving_ek.pts ∗
          ptsToUninit (selfPtr + 0x390#64) 16 ∗
          MessageOwn msgPtr dqMsg msg ∗
          m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗
          ptsToUninit (ab 0) 4064)
        (tailPost := tailPost) := by
    ir_enter; ir_steps
    ir_branch_bv hmk0
    · have hz : mkCap = 0 := cap_eq_zero_of_bv hmk_cap (beq_iff_eq.mp hmk0)
      subst hz; ir_sep_apply (byteVecTail_zero (block := m.Block) (bufPtr := mkPtr) hmk_le)
      ir_alloca_reclaim (selfPtr + 0x190#64) 48 [24, 8, 8, 8]
      exact VDec.IR.IRReaches.conseq (by sep_cancel) hblk34
    · have hnz : mkCap ≠ 0 := fun h => by subst h; simp at hmk0
      ir_sep_apply (byteVecTail_reclaim m hnz hmk_le hmk_cap)
      ir_enter; ir_steps
      ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block mkPtr mkCap physAvail slotsAvail deps.deallocSN))
      rotate_left 1
      · exact ⟨mkPtr, mkCap, physAvail, slotsAvail, rfl⟩
      ir_steps
      ir_alloca_reclaim (selfPtr + 0x190#64) 48 [24, 8, 8, 8]
      exact VDec.IR.IRReaches.conseq (by sep_cancel) hblk34
  -- `blk 30 → 31/32`: drop `rk` (`selfPtr + 0x190`)
  ir_branch_bv hrk0
  · have hz : rkCap = 0 := cap_eq_zero_of_bv hrk_cap (beq_iff_eq.mp hrk0)
    subst hz; ir_sep_apply (byteVecTail_zero (block := m.Block) (bufPtr := rkPtr) hrk_le)
    ir_alloca_reclaim (selfPtr + 0x190#64) 24 [8, 8, 8]
    ir_alloca_reclaim (selfPtr + 0x1b8#64) 8 [8]
    ir_alloca_reclaim (selfPtr + 0x1d0#64) 8 [8]
    ir_alloca_reclaim (selfPtr + 0x1e8#64) 8 [8]
    ir_alloca_reclaim (selfPtr + 0x200#64) 16 [8, 8]
    ir_alloca_reclaim (selfPtr + 0x390#64) 16 [8, 1, 7]
    refine VDec.IR.IRReaches.conseq ?_ hblk32
    simp only [BitVec.ofNat_eq_ofNat, h4]
    dsimp only [vecNoneNicheWord] at herr_pack
    sep_rw [herr_pack, ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
    sep_cancel
  · have hnz : rkCap ≠ 0 := fun h => by subst h; simp at hrk0
    ir_sep_apply (byteVecTail_reclaim m hnz hrk_le hrk_cap)
    ir_enter; ir_steps
    ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block rkPtr rkCap physAvail slotsAvail deps.deallocSN))
    rotate_left 1
    · exact ⟨rkPtr, rkCap, physAvail, slotsAvail, rfl⟩
    ir_steps
    ir_alloca_reclaim (selfPtr + 0x190#64) 24 [8, 8, 8]
    ir_alloca_reclaim (selfPtr + 0x1b8#64) 8 [8]
    ir_alloca_reclaim (selfPtr + 0x1d0#64) 8 [8]
    ir_alloca_reclaim (selfPtr + 0x1e8#64) 8 [8]
    ir_alloca_reclaim (selfPtr + 0x200#64) 16 [8, 8]
    ir_alloca_reclaim (selfPtr + 0x390#64) 16 [8, 1, 7]
    refine VDec.IR.IRReaches.conseq ?_ hblk32
    simp only [BitVec.ofNat_eq_ofNat, h4]
    dsimp only [vecNoneNicheWord] at herr_pack
    sep_rw [herr_pack, ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
    sep_cancel

/-! ## 2b. Mod-16 Alloca Alignment & Lift Helper -/

/-- When `ab 0` is 16-byte aligned, `(ab 0 + 2672) ||| 8 = ab 0 + 2680` (`blk 138`). -/
private theorem or8_of_mod16 {a : BitVec 64} (h16 : a.toNat % 16 = 0) :
    ((a + 2672#64) ||| 8#64) = a + 2680#64 := by
  have h0 : (a + 2672#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_add]; change (a.toNat + 2672) % 2 ^ 64 % 16 = 0; omega
  have h15 : (a + 2672#64) &&& 15#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
    exact h0
  have hdisj : (a + 2672#64) &&& 8#64 = 0#64 := by
    have h8 : (15#64 : BitVec 64) &&& 8#64 = 8#64 := by decide
    rw [← h8, ← BitVec.and_assoc, h15, BitVec.zero_and]
  have h1 : ((a + 2672#64) ||| 8#64) = (a + 2672#64) + 8#64 :=
    (BitVec.add_eq_or_of_and_eq_zero (a + 2672#64) 8#64 hdisj).symm
  rw [h1, BitVec.add_assoc]; rfl

/-- `Ct1Sent.recv_ek` preserves `ct1`. -/
private theorem ct1Sent_recv_ek_ct1_eq {F : ShaCompress} {K : MlKem}
    {self : CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1Sent (spqrAuthApi F)}
    {ep : Epoch} {ek : List (BitVec 8)}
    {uc' : CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived (spqrAuthApi F)}
    (h : self.recv_ek K ep ek = .ok uc') :
    uc'.ct1 = self.ct1 := by
  unfold CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1Sent.recv_ek at h
  split at h
  · simp at h
  · split at h
    · cases h; rfl
    · simp at h

/-- Variant of `statesRecv_lift_abi` that additionally exposes `(ab 0).toNat % 16 = 0`
(needed by `blk 138`, which computes `(ab 0 + 2672) ||| 8`). -/
private theorem statesRecv_lift_abi_mod16 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (cfg : VDec.Lift.FnMachCFG) (hints : VDec.Lift.FnHints) (fn : VDec.IR.IRFn)
    {entryBin : VDec.Lift.FnBlockInHint}
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hdec : VDec.Lift.checkFnDecompiled statesRecvAtom cfg hints fn = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[cfg.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = statesRecvEntryLocs)
    (hframe : hints.layout.frameSize = 0x10a0)
    (hallocas : fn.allocas = [4064])
    (hallocasSizes : hints.layout.allocaSizes = [4064])
    (hallocaOffs : hints.layout.allocaOffs = [32])
    (hsret : cfg.sretSyms = [1])
    (hsigs : cfg.symSigs.take 23 = statesRecvSymSigsPrefix)
    (hnoVen : ∀ (sym : TargetRef) (r : RelocSite),
      r ∈ statesRecvAtom.relocs → (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = sym → pl.veneerAt statesRecvAtom.id r.offset = none)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : ({ hints.layout with maxCalleeStack := statesRecvMaxCalleeSN deps contracts } :
        VDec.Lift.FrameLayout).allAllocasNonNull = true)
    (abiSpec : AbiSpec)
    (hstack : abiSpec.stackNeed = 0x10a0 + statesRecvMaxCalleeSN deps contracts)
    (hpre_args : ∀ rb, abiSpec.pre rb = abiSpec.pre { x0 := rb.x0, x1 := rb.x1, x2 := rb.x2 })
    (hpost_indep : ∀ rb rb', abiSpec.post rb rb' = abiSpec.post {} {})
    (hok : ∀ (ab : AllocaId → BitVec 64) (x0 x1 x2 : BitVec 64) (v2 v3 : BitVec 128),
      AllocaBaseOk [4064] ab → (ab 0).toNat % 16 = 0 →
      IRReaches fn (statesRecvCalleeEnv deps contracts cfg.symSigs) ab
        (fun _ => abiSpec.post {} {} ∗ ptsToUninit (ab 0) 4064 ∗ AtomSep.emp)
        fn.entry [.i64 x0, .i64 x1, .i64 x2, .v128 v2, .v128 v3]
        (ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
          abiSpec.pre { x0 := x0, x1 := x1, x2 := x2 } ∗
          ptsToUninit (ab 0) 4064 ∗ AtomSep.emp)
        (tailPost := fun _ => abiSpec.post {} {}))
    (hsimd : cfg.symSimdSigs = [] := by decide) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx abiSpec := by
  have hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hjt : ctx ⊢ RODataAtomLoaded statesRecvJtAtom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hjt_pts : ctx ⊢ ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes :=
    Entails.trans hjt (Entails.trans
      (LibsignalBinary.Proofs.Spqr.ChainDefs.roDataAtomLoaded_ptsTo_bounds (atom := statesRecvJtAtom))
      (AtomSep.sepConj_elim_right _ _))
  let mcs := statesRecvMaxCalleeSN deps contracts
  let hints' : VDec.Lift.FnHints := { hints with layout := { hints.layout with maxCalleeStack := mcs } }
  let abiSpecJt : AbiSpec :=
    { stackNeed := abiSpec.stackNeed
      pre := fun rb => ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗ abiSpec.pre rb
      post := abiSpec.post }
  let irSpec : VDec.IR.IRCallSpec :=
    { pre := fun args =>
        match args with
        | [.i64 x0, .i64 x1, .i64 x2, .v128 _, .v128 _] =>
          ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
            abiSpec.pre { x0 := x0, x1 := x1, x2 := x2 }
        | _ => ⌜False⌝
      post := fun _ _ => abiSpec.post {} {} }
  have hcallees : VDec.Lift.CalleeAbiEnvTail onExit statesRecvAtom pl ctx mcs
      (hints'.layout.frameSize + mcs) cfg.symSigs
      (statesRecvCalleeEnv deps contracts cfg.symSigs) cfg.sretSyms
      (symSimdSigs := cfg.symSimdSigs) := by
    rw [hsret, hsimd]
    change VDec.Lift.CalleeAbiEnvTail onExit statesRecvAtom pl ctx mcs (hints.layout.frameSize + mcs)
      cfg.symSigs (statesRecvCalleeEnv deps contracts cfg.symSigs) [1]
    rw [hframe]
    exact statesRecvCalleeEnv_ok deps contracts cfg.symSigs hsigs hnoVen
  have hbridge : VDec.Lift.FnAbiBridge hints' entryBin irSpec abiSpecJt :=
    { stackEq := by dsimp only [abiSpecJt, hints']; rw [hframe]; exact hstack
      pre_ok := fun rb0 => by
        let args : List Val := [.i64 rb0.x0, .i64 rb0.x1, .i64 rb0.x2, .v128 rb0.simd.v2, .v128 rb0.simd.v3]
        refine Entails.trans ?_ (sepExists_intro _ args)
        have hmatch : VDec.Lift.valsMatchEntryLocs rb0 entryBin.ssaLocs args := by
          rw [hlocs]
          simp only [statesRecvEntryLocs, args, VDec.Lift.valsMatchEntryLocs]
          exact ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩
        refine pure_sepConj_intro_left hmatch ?_
        dsimp only [abiSpecJt, irSpec, args]
        rw [hpre_args rb0]
        exact Entails.rfl
      post_ok := fun rb0 rb' _ _ _ _ _ => by
        dsimp only [abiSpecJt, irSpec]
        rw [hpost_indep rb0 rb']
        exact Entails.rfl }
  have hdec' := VDec.Lift.checkFnDecompiled_withMaxCalleeStack mcs hdec
  let inv : BitVec 64 → (AllocaId → BitVec 64) → Prop :=
    fun _ ab => AllocaBaseOk [4064] ab ∧ (ab 0).toNat % 16 = 0
  have hir : ∀ sp0, VDec.IR.IRFnOkWith (inv sp0) fn (statesRecvCalleeEnv deps contracts cfg.symSigs) irSpec := by
    intro _ ab args ⟨hab, h16⟩
    rw [hallocas]
    dsimp only [VDec.IR.allocasUninit]
    have hfalse : ∀ {vs : List Val}, irSpec.pre vs = ⌜False⌝ →
        IRReaches fn (statesRecvCalleeEnv deps contracts cfg.symSigs) ab
          (fun retVals => irSpec.post vs retVals ∗ ptsToUninit (ab 0) 4064 ∗ AtomSep.emp) fn.entry vs
          (irSpec.pre vs ∗ ptsToUninit (ab 0) 4064 ∗ AtomSep.emp) (tailPost := irSpec.post vs) := by
      intro vs hEq
      rw [hEq]
      exact VDec.IR.IRReaches.pure_left False.elim
    match args with
    | [.i64 x0, .i64 x1, .i64 x2, .v128 v2, .v128 v3] =>
      exact VDec.IR.IRReaches.conseq (by dsimp only [irSpec]; sep_perm)
        (hok ab x0 x1 x2 v2 v3 hab h16)
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      exact hfalse (by simp [irSpec])
    | [.i32 _, _, _, _, _] | [.v128 _, _, _, _, _] | [.flags _, _, _, _, _]
    | [.i64 _, .i32 _, _, _, _] | [.i64 _, .v128 _, _, _, _] | [.i64 _, .flags _, _, _, _]
    | [.i64 _, .i64 _, .i32 _, _, _] | [.i64 _, .i64 _, .v128 _, _, _] | [.i64 _, .i64 _, .flags _, _, _]
    | [.i64 _, .i64 _, .i64 _, .i32 _, _] | [.i64 _, .i64 _, .i64 _, .i64 _, _] | [.i64 _, .i64 _, .i64 _, .flags _, _]
    | [.i64 _, .i64 _, .i64 _, .v128 _, .i32 _] | [.i64 _, .i64 _, .i64 _, .v128 _, .i64 _] | [.i64 _, .i64 _, .i64 _, .v128 _, .flags _] =>
      exact hfalse (by simp [irSpec])
  have habiJt : AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx abiSpecJt :=
    VDec.Lift.liftFnAtom_sound_tail_sp inv statesRecvAtom cfg hints' fn
      (fun _ => statesRecvCalleeEnv deps contracts cfg.symSigs) (fun _ => irSpec) abiSpecJt entryBin
      hcode hdec' (VDec.Lift.allBlockIn64_withMaxCalleeStack mcs hall64) hentryBin
      (fun sp0 => hcallees.toSp (sp0 - BitVec.ofNat 64 hints'.layout.frameSize) sp0)
      hbridge.toSp
      (fun sp0 hvalid hcap hsp_align hva_all => by
        refine ⟨?_, ?_⟩
        · have hs' : hints'.layout.allocaSizes = [4064] := hallocasSizes
          rw [← hs']
          intro i sz hi
          let ⟨_, hnn, hal8⟩ := VDec.Lift.allocaBaseOf_nonNull_and_align8 hvalid halign hnonnull hcap hsp_align hi
          exact ⟨hnn, hal8, hva_all i sz hi⟩
        · have hmod := VDec.Lift.allocaBaseOf_mod16 hvalid (Nat.le_trans (Nat.le_add_right _ _) hcap) hsp_align
          have hoff0 : hints'.layout.allocaOffs[0]? = some 32 := by
            change hints.layout.allocaOffs[0]? = some 32; rw [hallocaOffs]; rfl
          have hm0 := hmod 0 32 hoff0
          omega)
      hir
  intro rb cap hsp hneed
  have hdup : (ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗ abiSpec.pre rb) ⊢
      (ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗ abiSpecJt.pre rb) := by
    dsimp only [abiSpecJt]
    have h1 : ctx ⊢ ctx ∗ ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes := by
      conv_lhs => rw [AtomSep.pers_dup ctx]
      exact sepConj_mono_right _ hjt_pts
    refine Entails.trans (sepConj_mono_left _ h1) ?_
    sep_perm
  exact AtomSep.Reaches.mono_pre hdup (habiJt rb cap hsp hneed)

/-- Specialization of `statesRecv_lift_abi_mod16` to `spqrStatesRecvIR`. -/
private theorem statesRecv_lift_spec_mod16 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl) (hpl : SpqrRecvPlacement pl)
    (abiSpec : AbiSpec)
    (hstack : abiSpec.stackNeed = 0x10a0 + statesRecvMaxCalleeSN deps contracts)
    (hpre_args : ∀ rb, abiSpec.pre rb = abiSpec.pre { x0 := rb.x0, x1 := rb.x1, x2 := rb.x2 })
    (hpost_indep : ∀ rb rb', abiSpec.post rb rb' = abiSpec.post {} {})
    (hok : ∀ (ab : AllocaId → BitVec 64) (x0 x1 x2 : BitVec 64) (v2 v3 : BitVec 128),
      AllocaBaseOk [4064] ab → (ab 0).toNat % 16 = 0 →
      IRReaches spqrStatesRecvIR (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
        (fun _ => abiSpec.post {} {} ∗ ptsToUninit (ab 0) 4064 ∗ AtomSep.emp)
        0 [.i64 x0, .i64 x1, .i64 x2, .v128 v2, .v128 v3]
        (ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
          abiSpec.pre { x0 := x0, x1 := x1, x2 := x2 } ∗
          ptsToUninit (ab 0) 4064 ∗ AtomSep.emp)
        (tailPost := fun _ => abiSpec.post {} {})) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx abiSpec :=
  statesRecv_lift_abi_mod16 deps contracts spqrStatesRecvMachCFG spqrStatesRecvHints spqrStatesRecvIR
    hctx spqrStatesRecv_decompiled spqrStatesRecv_all64 rfl (by decide) (by decide)
    rfl (by decide) (by decide) rfl (by decide)
    (fun _ r hr hk ht => spqrStatesRecv_noVen pl hpl.ven_states_recv r hr hk ht)
    (by decide)
    (VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide))
    abiSpec hstack hpre_args hpost_indep hok

/-! ## 3. `blk 129` (`decoded = none`: `ack = false` → `blk 138`, `ack = true` → `blk 130`) -/

private theorem ptsTo_split_at (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (n : Nat)
    (hn : n ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo addr dq bs ⊢
      ptsTo addr dq (List.take n bs) ∗ ptsTo (addr + BitVec.ofNat 64 n) dq (List.drop n bs) := by
  have hcat : List.take n bs ++ List.drop n bs = bs := List.take_append_drop n bs
  have hlen : (List.take n bs).length = n := by simp [hn]
  have happ := ptsTo_append (addr := addr) (dq := dq) (bs1 := List.take n bs) (bs2 := List.drop n bs)
    (by simp [List.length_take, List.length_drop]; omega)
  rw [hcat, hlen] at happ
  exact Entails.of_eq happ

private theorem join_ptsTo_pair (addr : BitVec 64) (dq : Dfrac) (b1 b2 : List (BitVec 8))
    (n1 : Nat) (hn1 : b1.length = n1) (hbnd : b1.length + b2.length ≤ 2 ^ 64) :
    (ptsTo addr dq b1 ∗ ptsTo (addr + BitVec.ofNat 64 n1) dq b2) ⊢
      ptsTo addr dq (b1 ++ b2) := by
  have happ := ptsTo_append (addr := addr) (dq := dq) (bs1 := b1) (bs2 := b2) hbnd
  rw [hn1] at happ
  exact Entails.of_eq happ.symm

/-- Re-split an `80`-byte block `[32, 32, 16]` at `base` into `[16, 32, 32]` for `blk 150`/`blk 158`. -/
private theorem resplit_80_32_32_16_to_16_32_32 (base : BitVec 64)
    (b0 b1 b2 : List (BitVec 8)) (h0 : b0.length = 32) (h1 : b1.length = 32) (h2 : b2.length = 16) :
    (ptsTo base .full b0 ∗ ptsTo (base + 32#64) .full b1 ∗ ptsTo (base + 64#64) .full b2) ⊢
      ptsTo base .full (List.take 16 (b0 ++ b1 ++ b2)) ∗
      ptsTo (base + 16#64) .full (List.take 32 (List.drop 16 (b0 ++ b1 ++ b2))) ∗
      ptsTo (base + 48#64) .full (List.drop 48 (b0 ++ b1 ++ b2)) := by
  let bs := b0 ++ b1 ++ b2
  have hbs : bs.length = 80 := by simp [bs, h0, h1, h2]
  have h12 := join_ptsTo_pair base .full b0 b1 32 h0 (by omega)
  have h123 := join_ptsTo_pair base .full (b0 ++ b1) b2 64 (by simp [h0, h1]) (by simp [h0, h1, h2])
  have hjoin : (ptsTo base .full b0 ∗ ptsTo (base + 32#64) .full b1 ∗ ptsTo (base + 64#64) .full b2) ⊢
      ptsTo base .full bs :=
    Entails.trans (by sep_perm : _ ⊢ (ptsTo base .full b0 ∗ ptsTo (base + 32#64) .full b1) ∗
        ptsTo (base + 64#64) .full b2)
      (Entails.trans (sepConj_mono_left _ h12) h123)
  have hsp1 := ptsTo_split_at base .full bs 16 (by omega) (by omega)
  have hsp2 := ptsTo_split_at (base + 16#64) .full (List.drop 16 bs) 32 (by simp [hbs]) (by simp [hbs])
  simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop] at hsp2
  exact Entails.trans hjoin (Entails.trans hsp1 (sepConj_mono_right _ hsp2))

/-- Helper for `LogFilterOff` branch `LS (subFlags64 logVal 2#64) = true` (`blk 143/146/151`). -/
private theorem condHolds_LS_sub2_of_logOff {logVal : BitVec 64}
    (h : logVal.toNat ≤ 1) :
    Arm64.ConditionHolds .LS (subPState logVal 2#64) = true := by
  have hcases : logVal = 0#64 ∨ logVal = 1#64 := by
    cases h0 : logVal.toNat with
    | zero => left; exact BitVec.eq_of_toNat_eq (by simpa using h0)
    | succ k => right; exact BitVec.eq_of_toNat_eq (by simp; omega)
  rcases hcases with rfl | rfl <;> decide

private theorem word64OfBytesLE_append_left (b1 b2 : List (BitVec 8)) (off : Nat)
    (h : off + 8 ≤ b1.length) :
    word64OfBytesLE (b1 ++ b2) off = word64OfBytesLE b1 off := by
  rw [← VDec.IR.word64OfBytesLE_readSlice (b1 ++ b2) off, ← VDec.IR.word64OfBytesLE_readSlice b1 off]
  have htk : AtomSep.Pure.readSlice (b1 ++ b2) off 8 = AtomSep.Pure.readSlice b1 off 8 := by
    simp only [AtomSep.Pure.readSlice, List.drop_append]
    rw [List.take_append_of_le_length (by simp; omega)]
  rw [htk]

private theorem word128OfBytesLE_append_left (b1 b2 : List (BitVec 8)) (off : Nat)
    (h : off + 16 ≤ b1.length) :
    word128OfBytesLE (b1 ++ b2) off = word128OfBytesLE b1 off := by
  have h1 := leBytes128_word128OfBytesLE_eq_readSlice (b1 ++ b2) (off := off) (by simp; omega)
  have h2 := leBytes128_word128OfBytesLE_eq_readSlice b1 (off := off) h
  have htk : List.take 16 (List.drop off (b1 ++ b2)) = List.take 16 (List.drop off b1) := by
    rw [List.drop_append, List.take_append_of_le_length (by simp; omega)]
  have hle : leBytes128 (word128OfBytesLE (b1 ++ b2) off) = leBytes128 (word128OfBytesLE b1 off) := by
    rw [h1, h2, htk]
  simpa only [AtomSep.Pure.word128OfBytesLE_leBytes128] using congrArg (fun bs => word128OfBytesLE bs 0) hle

private theorem word64OfBytesLE_append_right (b1 b2 : List (BitVec 8)) (off : Nat)
    (h : b1.length ≤ off) :
    word64OfBytesLE (b1 ++ b2) off = word64OfBytesLE b2 (off - b1.length) := by
  rw [← VDec.IR.word64OfBytesLE_readSlice (b1 ++ b2) off, ← VDec.IR.word64OfBytesLE_readSlice b2 (off - b1.length)]
  have htk : AtomSep.Pure.readSlice (b1 ++ b2) off 8 = AtomSep.Pure.readSlice b2 (off - b1.length) 8 := by
    simp only [AtomSep.Pure.readSlice, List.drop_append, List.drop_eq_nil_of_le h, List.nil_append]
  rw [htk]

private theorem word128OfBytesLE_append_right (b1 b2 : List (BitVec 8)) (off : Nat)
    (h1 : b1.length ≤ off) (h2 : off + 16 ≤ b1.length + b2.length) :
    word128OfBytesLE (b1 ++ b2) off = word128OfBytesLE b2 (off - b1.length) := by
  have ha := leBytes128_word128OfBytesLE_eq_readSlice (b1 ++ b2) (off := off) (by simp; omega)
  have hb := leBytes128_word128OfBytesLE_eq_readSlice b2 (off := off - b1.length) (by omega)
  have htk : List.take 16 (List.drop off (b1 ++ b2)) = List.take 16 (List.drop (off - b1.length) b2) := by
    rw [List.drop_append, List.drop_eq_nil_of_le h1, List.nil_append]
  have hle : leBytes128 (word128OfBytesLE (b1 ++ b2) off) =
      leBytes128 (word128OfBytesLE b2 (off - b1.length)) := by
    rw [ha, hb, htk]
  simpa only [AtomSep.Pure.word128OfBytesLE_leBytes128] using congrArg (fun bs => word128OfBytesLE bs 0) hle

set_option maxHeartbeats 1200000 in
/-- `blk 129` (`decoded = none`): handles both `ack = false` (`stillReceivingStillSending`,
`blk 138 → 139 → 140 → 141 → 150 → 163`) and `ack = true` (`stillReceiving`,
`blk 130 → 139 → 140 → 146 → 148 → 149 → 150 → 163`). -/
private theorem ct1Sampled_blk129_none_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (hab : AllocaBaseOk [4064] ab) (h16 : (ab 0).toNat % 16 = 0)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F))
    (dec' : PolyDecoder) (ack : Bool) (encTag : BitVec 64)
    (bsEnc bsUc bsDec' : List (BitVec 8)) (Henc Huc Hdec' : SepProp)
    (msg : Message spqrPolyApi) (physAvail slotsAvail physMid slotsMid : Nat)
    (hout_bnd : outPtr.toNat + 0x3c0 ≤ 2 ^ 64)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (henc : bsEnc.length = 400) (huc : bsUc.length = 128) (hdec' : bsDec'.length = 400)
    (hw0_enc : word64OfBytesLE bsEnc 0 = encTag)
    (henc_tag : encTag = 0#64 ∨ encTag = 1#64)
    (hrec_enc : ∀ dst : BitVec 64, dst.toNat + 400 ≤ 2 ^ 64 →
      (ptsTo dst .full bsEnc ∗ Henc ⊢ PolyEncoderTag64Own m.Block dst .full s.sending_ct1))
    (hrec_uc : ∀ dst : BitVec 64, dst.toNat + 128 ≤ 2 ^ 64 →
      (ptsTo dst .full bsUc ∗ Huc ⊢ UnchunkedCt1SentOwn m.Block dst .full s.uc))
    (hrec_dec' : ∀ dst : BitVec 64, dst.toNat + 400 ≤ 2 ^ 64 →
      (ptsTo dst .full bsDec' ∗ Hdec' ⊢ PolyDecoderOwn m.Block dst .full dec'))
    (hpmid : physAvail - statesRecvPhysNeed deps contracts (.ct1Sampled s) ≤ physMid)
    (hsmid : slotsAvail - statesRecvSlotsNeed deps contracts (.ct1Sampled s) ≤ slotsMid) :
    let resSt : States spqrPolyApi (spqrAuthApi F) :=
      if ack then .ct1Acknowledged { uc := s.uc, receiving_ek := dec' }
      else .ct1Sampled { uc := s.uc, sending_ct1 := s.sending_ct1, receiving_ek := dec' }
    let tailPost : List Val → SepProp := fun _ =>
      ∃ₛ physAfter slotsAfter,
        ⌜physAvail - statesRecvPhysNeed deps contracts (.ct1Sampled s) ≤ physAfter ∧
          slotsAvail - statesRecvSlotsNeed deps contracts (.ct1Sampled s) ≤ slotsAfter⌝ ∗
        StatesRecvResultOwn (F := F) m.Block outPtr .full (.ok { key := none, state := resSt }) ∗
        ptsToUninit selfPtr 928 ∗ MessageOwn msgPtr dqMsg msg ∗
        m.Heap physAfter slotsAfter ∗ LogFilterOff pl dqLog logVal
    IRReaches spqrStatesRecvIR (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
      (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 4064 ∗ AtomSep.emp)
      129
      [.i64 (if ack then 1#64 else 0#64), .i64 selfPtr, .i64 (selfPtr + 0x108#64),
       .i64 encTag, .i64 outPtr, .i64 msgPtr]
      (ptsToUninit outPtr 960 ∗
        ptsTo selfPtr .full bsEnc ∗ Henc ∗
        ptsTo (selfPtr + 0x190#64) .full bsUc ∗ Huc ∗
        ptsToUninit (selfPtr + 0x210#64) 400 ∗
        ptsToUninit (ab 0) 2672 ∗
        ptsTo (ab 0 + 2672#64) .full bsDec' ∗ Hdec' ∗
        ptsToUninit (ab 0 + 3072#64) 992 ∗
        MessageOwn msgPtr dqMsg msg ∗
        m.Heap physMid slotsMid ∗ LogFilterOff pl dqLog logVal)
      (tailPost := tailPost) := by
  intro resSt tailPost
  have hab0_bnd : (ab 0).toNat + 4064 ≤ 2 ^ 64 := by
    have := (hab 0 4064 rfl).2.2; dsimp only [Arm64.USER_VA_LIMIT] at this; omega
  have hab_ab : ∀ off n : Nat, off + n ≤ 4064 → (ab 0 + BitVec.ofNat 64 off).toNat + n ≤ 2 ^ 64 :=
    fun off n hle => add_ofNat_bound (ptr := ab 0) (n1 := off) (n2 := n) (by omega)
  cases ack
  · -- `ack = false`: `blk 129 → 138 → 139 → 140 → 141 → 150 → 163`
    simp only [Bool.false_eq_true, ↓reduceIte]
    ir_enter
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    -- `blk 138`
    ir_enter
    ir_alloca_split (ab 0) [8, 8, 16, 32, 32, 32, 32, 32, 16, 32, 32, 16, 32, 32, 32, 16,
      8, 8, 8, 8, 64, 376, 8, 16, 16, 8, 392, 480, 400, 480]
    ir_alloca_split (ab 0 + 3072#64) [64, 16, 16, 16, 8, 376, 448, 16, 8, 24]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    -- `call 3`: `memcpy(ab 0 + 1792, ab 0 + 2672, 400)`
    ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full bsDec')) with _rvMc1
    rotate_left 1
    · exact ⟨.full, bsDec', rfl⟩
    · exact ⟨by simp [hdec'], hab_ab 1792 400 (by omega), hab_ab 2672 400 (by omega)⟩
    ir_pure_left _
    -- Join `selfPtr` (`bsEnc` 400B + `bsUc` 128B = `bs528`), and split `ab 0 + 2672` (`8 + 392`)
    let bs528 := bsEnc ++ bsUc
    have hbs528 : bs528.length = 528 := by simp [bs528, henc, huc]
    ir_sep_apply (join_ptsTo_pair selfPtr .full bsEnc bsUc 400 henc (by omega))
    ir_sep_apply (ptsTo_split_at (ab 0 + 2672#64) .full bsDec' 8 (by omega) (by omega))
    simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
    ir_steps
    -- `call 3`: `memcpy(ab 0 + 920, (ab 0 + 2672) ||| 8, 392)`
    have hor8 : ((ab 0 + BitVec.ofInt 64 2672) ||| 8#64) = ab 0 + 2680#64 := or8_of_mod16 h16
    rw [hor8]
    ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full (List.drop 8 bsDec'))) with _rvMc2
    rotate_left 1
    · exact ⟨.full, List.drop 8 bsDec', rfl⟩
    · exact ⟨by simp [hdec'], hab_ab 920 392 (by omega), hab_ab 2680 392 (by omega)⟩
    ir_pure_left _
    ir_steps
    -- Join `ab 0 + 896..1312` (`16 + 8 + 392 = 416` B) = `List.drop 512 bs928`, then split `[376, 40]`
    let bs928 := bs528 ++ bsDec'
    have hbs928 : bs928.length = 928 := by simp [bs928, hbs528, hdec']
    have hjoin416 :
        (ptsTo (ab 0 + 896#64) .full (leBytes128 (word128OfBytesLE (List.drop 512 (bsEnc ++ bsUc)) 0)) ∗
          ptsToU64 (ab 0 + 912#64) .full (word64OfBytesLE (List.take 8 bsDec') 0) ∗
          ptsTo (ab 0 + BitVec.ofInt 64 920) .full (List.drop 8 bsDec')) ⊢
        ptsTo (ab 0 + 896#64) .full (List.drop 512 bs928) := by
      have hle16 : leBytes128 (word128OfBytesLE (List.drop 512 (bsEnc ++ bsUc)) 0) = List.drop 512 bs528 := by
        have hlen16 : (List.drop 512 bs528).length = 16 := by simp [hbs528]
        rw [show List.drop 512 (bsEnc ++ bsUc) = List.drop 512 bs528 from rfl]
        rw [leBytes128_word128OfBytesLE_eq_readSlice (List.drop 512 bs528) (off := 0) (by omega)]
        simp [hlen16]
      have hle8 : leBytes64 (word64OfBytesLE (List.take 8 bsDec') 0) = List.take 8 bsDec' := by
        have hlen8 : (List.take 8 bsDec').length = 8 := by simp [hdec']
        rw [leBytes64_word64OfBytesLE_eq_take_drop (List.take 8 bsDec') (off := 0) (by omega)]
        simp [hlen8]
      dsimp only [ptsToU64]
      rw [hle16, hle8]
      have hcat : List.drop 512 bs528 ++ (List.take 8 bsDec' ++ List.drop 8 bsDec') = List.drop 512 bs928 := by
        rw [List.take_append_drop]
        exact (List.drop_append_of_le_length (by omega : 512 ≤ bs528.length)).symm
      rw [← hcat, ptsTo_append (by simp [hbs528, hdec']), ptsTo_append (by simp [hdec'])]
      have ha1 : BitVec.ofNat 64 (List.drop 512 bs528).length = 16#64 := by simp [hbs528]
      have ha2 : BitVec.ofNat 64 (List.take 8 bsDec').length = 8#64 := by simp [hdec']
      have h920 : (BitVec.ofInt 64 920 : BitVec 64) = 920#64 := rfl
      rw [ha1, ha2, h920]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
    ir_sep_apply hjoin416
    ir_sep_apply (ptsTo_split_at (ab 0 + 896#64) .full (List.drop 512 bs928) 376 (by simp [hbs928]) (by simp [hbs928]))
    simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, List.drop_drop]
    ir_sep_apply (ptsTo_split_at (ab 0 + 1272#64) .full (List.drop 888 bs928) 32 (by simp [hbs928]) (by simp [hbs928]))
    simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, List.drop_drop]
    -- `blk 139`
    ir_enter
    ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full (List.take 376 (List.drop 512 bs928)))) with _rvMc3
    rotate_left 1
    · exact ⟨.full, List.take 376 (List.drop 512 bs928), rfl⟩
    · exact ⟨by simp [hbs928], hab_ab 3192 376 (by omega), hab_ab 896 376 (by omega)⟩
    ir_pure_left _
    ir_steps
    have hv26_zero :
        encTag - BitVec.zeroExtend 64
          (if Arm64.ConditionHolds .EQ (subPState encTag 0#64) = true then 0#32 else 0#32 + 1#32) = 0#64 := by
      rcases henc_tag with rfl | rfl <;> decide
    rw [hv26_zero]
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    -- `blk 140 → 141`
    ir_enter; ir_steps
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    -- `blk 141`
    ir_enter
    ir_alloca_split (ab 0 + 432#64) [16, 32, 8, 8]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_steps
    ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full (List.take 376 (List.drop 512 bs928)))) with _rvMc4
    rotate_left 1
    · exact ⟨.full, List.take 376 (List.drop 512 bs928), rfl⟩
    · exact ⟨by simp [hbs928], hab_ab 496 376 (by omega), hab_ab 3192 376 (by omega)⟩
    ir_pure_left _
    ir_steps
    -- Split the `32`-byte cell at `ab 0 + 160` into `[16, 16]` so `blk 150`'s `loadPairQ 144` and `176` align
    ir_sep_apply (ptsTo_split_at (ab 0 + 160#64) .full (List.take 32 (List.drop 360 (bsEnc ++ bsUc))) 16
      (by simp [henc, huc]) (by simp [henc, huc]))
    simp only [BitVec.add_assoc]
    -- `blk 150`
    ir_enter
    ir_steps_all
    ir_materialize_uninit (ab 0 + 432#64) b432 hb432
    -- Reclaim `selfPtr` (928B) and alloca regions outside `epilogue_163_raw_ok`'s slots
    ir_alloca_reclaim selfPtr 928 [528, 400]
    ir_alloca_reclaim (ab 0) 400 [8, 8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 32, 16, 16, 16, 32, 16, 16, 16, 16, 16]
    ir_alloca_reclaim (ab 0 + 896#64) 3168 [376, 32, 8, 480, 400, 480, 8, 392, 64, 16, 16, 16, 8, 376, 448, 16, 8, 24]
    have hjoin448 := join_32_16_16 (ab 0 + 448#64)
      (word128OfBytesLE (leBytes128 (word128OfBytesLE bs928 888)) 0)
      (word128OfBytesLE (leBytes128 (word128OfBytesLE bs928 904)) 0)
    simp only [BitVec.add_assoc] at hjoin448
    ir_sep_apply hjoin448
    -- Normalize `simd`/byte expressions before `epilogue_163_raw_ok`
    conv => arg 6; simp +zetaDelta only [AtomSep.Pure.word128OfBytesLE_leBytes128, VDec.IR.evalSimdThreeSameVal_orr_self, BitVec.zero_or]
    conv => arg 7; simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
    refine VDec.IR.IRReaches.conseq ?_
      (epilogue_163_raw_ok deps contracts ab hab
        (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 4064 ∗ AtomSep.emp) tailPost
        (ptsToUninit selfPtr 928 ∗ Henc ∗ Huc ∗ Hdec' ∗ MessageOwn msgPtr dqMsg msg ∗
          m.Heap physMid slotsMid ∗ LogFilterOff pl dqLog logVal)
        outPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (word64OfBytesLE (bsEnc ++ bsUc) 464) (word64OfBytesLE (bsEnc ++ bsUc) 80)
        (word64OfBytesLE (bsEnc ++ bsUc) 456) (word64OfBytesLE (bsEnc ++ bsUc) 16)
        (word64OfBytesLE bs928 920) b432
        (leBytes128 (word128OfBytesLE bs928 888) ++ leBytes128 (word128OfBytesLE bs928 904))
        (List.take 376 (List.drop 512 bs928))
        (leBytes128 (word128OfBytesLE (bsEnc ++ bsUc) 488))
        hout_bnd hb432 (by simp) (by simp [hbs928]) (by simp) ?_)
    · sep_cancel
    · -- Show `epilogueStateBytes ... = bsEnc ++ (bsUc ++ bsDec')`
      have hw0_928 : encTag = word64OfBytesLE bs928 0 := by
        rw [← hw0_enc]; dsimp only [bs928, bs528]
        rw [word64OfBytesLE_append_left (bsEnc ++ bsUc) bsDec' 0 (by simp [henc, huc]),
            word64OfBytesLE_append_left bsEnc bsUc 0 (by omega)]
      have hpack := pack_ct1Sampled_statesOwn m.Block outPtr
        { uc := s.uc, sending_ct1 := s.sending_ct1, receiving_ek := dec' }
        bsEnc bsUc bsDec' Henc Huc Hdec' (by omega) henc huc hdec' hrec_enc hrec_uc hrec_dec'
      have h928eq : bsEnc ++ (bsUc ++ bsDec') = bs928 := by simp [bs928, bs528, List.append_assoc]
      rw [h928eq] at hpack
      have hopt := pack_optEpochSecret_none m.Block (outPtr + 0x3a0#64) (word64OfBytesLE bs928 480) b432
        (add_ofNat_bound (ptr := outPtr) (n1 := 0x3a0) (n2 := 0x20) (by omega)) hb432
      refine Entails.trans ?_ (AtomSep.bupd_intro _)
      dsimp only [tailPost, StatesRecvResultOwn]
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physMid))
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsMid))
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hpmid, hsmid⟩ Entails.rfl))
      rw [hw0_928]
      simp (discharger := omega) only [
        show bsEnc ++ bsUc = bs528 from rfl,
        ← word64OfBytesLE_append_left bs528 bsDec', ← word128OfBytesLE_append_left bs528 bsDec',
        show bs528 ++ bsDec' = bs928 from rfl]
      rw [epilogueStateBytes_eq_928 bs928 hbs928]
      sep_rw [hpack, hopt]
      sep_cancel
  · -- `ack = true`: `blk 129 → 130 → 139 → 140 → 146 → 148 → 149 → 150 → 163`
    simp only [↓reduceIte]
    ir_enter
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    -- `blk 130`
    ir_enter
    ir_alloca_split (ab 0) [8, 8, 16, 32, 32, 32, 32, 32, 16, 32, 32, 16, 32, 32, 32, 16,
      8, 8, 16, 64, 16, 8, 352, 8, 16, 16, 8, 392, 1360]
    ir_alloca_split (ab 0 + 3072#64) [64, 16, 16, 16, 8, 376, 208, 16, 272]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_sep_apply (hrec_enc selfPtr (by omega))
    ir_steps
    -- `call 5`: drop `s.sending_ct1` (`PolyEncoderTag64Own` at `selfPtr`)
    refine VDec.IR.wpOps.conseq (by sep_cancel; exact Entails.rfl : _ ⊢
      PolyEncoderTag64Own m.Block selfPtr .full s.sending_ct1 ∗ m.Heap physMid slotsMid ∗ _) ?_
    refine wpOps_call5_polyEncoderTag64 deps contracts ab _ _ _ _ selfPtr s.sending_ct1 physMid slotsMid _
      (by rfl) (by omega) fun physMid2 hpmid2 => ?_
    ir_steps_all
    -- Materialize `ab 0 + 920..1312` (392B) and join `ab 0 + 896..1312` (`[376, 40]`) for `blk 139`
    ir_materialize_uninit (ab 0 + 920#64) b920 hb920
    let b896_all := leBytes128 (word128OfBytesLE bsDec' 376) ++
      (leBytes64 (word64OfBytesLE bsDec' 392) ++ b920)
    have hb896_all : b896_all.length = 416 := by simp [b896_all, hb920]
    have hjoin896 :
        (ptsTo (ab 0 + 896#64) .full (leBytes128 (word128OfBytesLE bsDec' 376)) ∗
          ptsTo (ab 0 + 912#64) .full (leBytes64 (word64OfBytesLE bsDec' 392)) ∗
          ptsTo (ab 0 + 920#64) .full b920) ⊢
        ptsTo (ab 0 + 896#64) .full b896_all := by
      dsimp only [b896_all]
      rw [ptsTo_append (by simp [hb920]), ptsTo_append (by simp [hb920])]
      have h16' : BitVec.ofNat 64 (leBytes128 (word128OfBytesLE bsDec' 376)).length = 16#64 := by simp
      have h8' : BitVec.ofNat 64 (leBytes64 (word64OfBytesLE bsDec' 392)).length = 8#64 := by simp
      rw [h16', h8']; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
    dsimp only [ptsToU64]
    conv => arg 7; simp only [BitVec.ofNat_eq_ofNat]
    ir_sep_apply hjoin896
    ir_sep_apply (ptsTo_split_at (ab 0 + 896#64) .full b896_all 376 (by omega) (by omega))
    simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
    -- `blk 139`
    ir_enter
    ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full (List.take 376 b896_all))) with _rvMc5
    rotate_left 1
    · exact ⟨.full, List.take 376 b896_all, rfl⟩
    · exact ⟨by simp [hb896_all], hab_ab 3192 376 (by omega), hab_ab 896 376 (by omega)⟩
    ir_pure_left _
    ir_steps
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    -- `blk 140 → 146`
    ir_enter; ir_steps
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    -- `blk 146`: unpack `LogFilterOff`, split `ab 0 + 896` into `[16, 8, 352]` for stores at `896` and `912`
    have _hlog_sym : (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs).symAddr 24 =
        pl.symAddr extMaxLogLevelFilterSym := rfl
    ir_sep_apply (show LogFilterOff pl dqLog logVal ⊢
      ⌜logVal.toNat ≤ 1⌝ ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal from Entails.rfl)
    ir_pure_left hlog_le
    ir_enter
    ir_alloca_reclaim (ab 0 + 896#64) 376 [376]
    ir_alloca_split (ab 0 + 896#64) [16, 8, 352]
    simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
    ir_steps
    refine ⟨fun _ => ?_, fun h => absurd (condHolds_LS_sub2_of_logOff hlog_le) (by rw [h]; decide)⟩
    -- `blk 148 → 149`
    ir_enter; ir_steps
    ir_enter; ir_steps
    -- `blk 150`
    ir_enter
    ir_steps_all
    -- Prepare `epilogue_163_raw_ok`: materialize `432 (16)`, `448 (32)`, `480 (8)`, `520 (352)`
    ir_alloca_split (ab 0 + 432#64) [16, 32, 8, 8]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_materialize_uninit (ab 0 + 432#64) b432 hb432
    ir_materialize_uninit (ab 0 + 448#64) b448 hb448
    ir_materialize_uninit (ab 0 + 480#64) b480 hb480
    ir_materialize_uninit (ab 0 + 520#64) b520 hb520
    conv => arg 7; simp only [AtomSep.Pure.word128OfBytesLE_leBytes128, BitVec.ofNat_eq_ofNat]
    ir_sep_apply (join_b496_528 (ab 0) (word128OfBytesLE b896_all 0) (word64OfBytesLE b896_all 16) b520 hb520)
    ir_sep_apply (ptsTo_bytes8_eq_u64 (ab 0 + 480#64) b480 hb480)
    -- Reclaim `selfPtr` (928B) and alloca regions outside `epilogue_163_raw_ok`'s slots
    ir_alloca_reclaim selfPtr 928 [400, 128, 400]
    ir_alloca_reclaim (ab 0) 208 [8, 8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
    ir_alloca_reclaim (ab 0 + 208#64) 192 [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
    ir_alloca_reclaim (ab 0) 400 [208, 192]
    ir_alloca_reclaim (ab 0 + 896#64) 3168 [16, 8, 352, 40, 1360, 400, 64, 16, 16, 16, 8, 376, 208, 16, 272]
    conv => arg 6; simp +zetaDelta only [AtomSep.Pure.word128OfBytesLE_leBytes128, VDec.IR.evalSimdThreeSameVal_orr_self, BitVec.zero_or]
    refine VDec.IR.IRReaches.conseq ?_
      (epilogue_163_raw_ok deps contracts ab hab
        (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 4064 ∗ AtomSep.emp) tailPost
        (ptsToUninit selfPtr 928 ∗ Huc ∗ Hdec' ∗ MessageOwn msgPtr dqMsg msg ∗
          m.Heap physMid2 slotsMid ∗ LogFilterOff pl dqLog logVal)
        outPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (word64OfBytesLE bsDec' 328) (word64OfBytesLE bsUc 72)
        (word64OfBytesLE bsDec' 320) (word64OfBytesLE bsUc 8) (word64OfBytesLE b480 0)
        b432 b448
        (leBytes128 (word128OfBytesLE b896_all 0) ++ (leBytes64 (word64OfBytesLE b896_all 16) ++ b520))
        (leBytes128 (word128OfBytesLE bsDec' 352))
        hout_bnd hb432 hb448 (by simp [hb520]) (by simp) ?_)
    · dsimp only [ptsToU64]
      simp only [BitVec.ofNat_eq_ofNat]
      have hlog_repack : ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ⊢ LogFilterOff pl dqLog logVal :=
        pure_sepConj_intro_left hlog_le Entails.rfl
      sep_rw [hlog_repack]
      sep_cancel
    · let bs528' := bsUc ++ bsDec'
      have hbs528' : bs528'.length = 528 := by simp [bs528', huc, hdec']
      have hpack528 :
          (ptsTo (outPtr + 8#64) .full bs528' ∗ Huc ∗ Hdec') ⊢
            UnchunkedCt1SentOwn m.Block (outPtr + 8#64) .full s.uc ∗
            PolyDecoderOwn m.Block (outPtr + 0x88#64) .full dec' := by
        dsimp only [bs528']
        rw [ptsTo_append (by omega)]
        have h128 : BitVec.ofNat 64 bsUc.length = 0x80#64 := by rw [huc]
        rw [h128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        have hr1 := hrec_uc (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 128) (by omega))
        have hr2 := hrec_dec' (outPtr + 0x88#64) (add_ofNat_bound (ptr := outPtr) (n1 := 0x88) (n2 := 400) (by omega))
        sep_rw [hr1, hr2]; sep_perm
      have hstate : ∀ (w480 : BitVec 64),
          (ptsTo outPtr .full (epilogueStateBytes
              (word64OfBytesLE bs528' 496) (word64OfBytesLE bs528' 16) (BitVec.zeroExtend 64 11#32)
              (word64OfBytesLE bs528' 0) (word64OfBytesLE bs528' 24) (word64OfBytesLE bs528' 48)
              (word64OfBytesLE bs528' 96) (word64OfBytesLE bs528' 120)
              (word64OfBytesLE bs528' 464) (word64OfBytesLE bs528' 472)
              (word128OfBytesLE bs528' 32) (word128OfBytesLE bs528' 56) (word128OfBytesLE bs528' 80)
              (word128OfBytesLE bs528' 104) (word128OfBytesLE bs528' 128) (word128OfBytesLE bs528' 144)
              (word128OfBytesLE bs528' 160) (word128OfBytesLE bs528' 176) (word128OfBytesLE bs528' 192)
              (word128OfBytesLE bs528' 208) (word128OfBytesLE bs528' 224) (word128OfBytesLE bs528' 240)
              (word128OfBytesLE bs528' 256) (word128OfBytesLE bs528' 272) (word128OfBytesLE bs528' 288)
              (word128OfBytesLE bs528' 304) (word128OfBytesLE bs528' 320) (word128OfBytesLE bs528' 336)
              (word128OfBytesLE bs528' 352) (word128OfBytesLE bs528' 368) (word128OfBytesLE bs528' 384)
              (word128OfBytesLE bs528' 400) (word128OfBytesLE bs528' 416) (word128OfBytesLE bs528' 432)
              (word64OfBytesLE bs528' 456) (word64OfBytesLE bs528' 72) (word64OfBytesLE bs528' 448)
              (word64OfBytesLE bs528' 8) w480 b448
              (leBytes128 (word128OfBytesLE bs528' 504) ++ (leBytes64 (word64OfBytesLE bs528' 520) ++ b520))
              (leBytes128 (word128OfBytesLE bs528' 480))) ∗ Huc ∗ Hdec') ⊢
          StatesOwn m.Block outPtr .full (.ct1Acknowledged { uc := s.uc, receiving_ek := dec' }) := by
        intro w480
        set b496 := leBytes128 (word128OfBytesLE bs528' 504) ++ (leBytes64 (word64OfBytesLE bs528' 520) ++ b520)
        have hb496 : b496.length = 376 := by simp [b496, hb520]
        set stBytes := epilogueStateBytes
          (word64OfBytesLE bs528' 496) (word64OfBytesLE bs528' 16) (BitVec.zeroExtend 64 11#32)
          (word64OfBytesLE bs528' 0) (word64OfBytesLE bs528' 24) (word64OfBytesLE bs528' 48)
          (word64OfBytesLE bs528' 96) (word64OfBytesLE bs528' 120)
          (word64OfBytesLE bs528' 464) (word64OfBytesLE bs528' 472)
          (word128OfBytesLE bs528' 32) (word128OfBytesLE bs528' 56) (word128OfBytesLE bs528' 80)
          (word128OfBytesLE bs528' 104) (word128OfBytesLE bs528' 128) (word128OfBytesLE bs528' 144)
          (word128OfBytesLE bs528' 160) (word128OfBytesLE bs528' 176) (word128OfBytesLE bs528' 192)
          (word128OfBytesLE bs528' 208) (word128OfBytesLE bs528' 224) (word128OfBytesLE bs528' 240)
          (word128OfBytesLE bs528' 256) (word128OfBytesLE bs528' 272) (word128OfBytesLE bs528' 288)
          (word128OfBytesLE bs528' 304) (word128OfBytesLE bs528' 320) (word128OfBytesLE bs528' 336)
          (word128OfBytesLE bs528' 352) (word128OfBytesLE bs528' 368) (word128OfBytesLE bs528' 384)
          (word128OfBytesLE bs528' 400) (word128OfBytesLE bs528' 416) (word128OfBytesLE bs528' 432)
          (word64OfBytesLE bs528' 456) (word64OfBytesLE bs528' 72) (word64OfBytesLE bs528' 448)
          (word64OfBytesLE bs528' 8) w480 b448 b496 (leBytes128 (word128OfBytesLE bs528' 480))
        have hst_len : stBytes.length = 928 :=
          epilogueStateBytes_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
            hb448 hb496 (by simp)
        have hst_pref : stBytes.take 536 = leBytes64 11#64 ++ bs528' := by
          have h0 := epilogueStateBytes_take536_off 11#64 w480 bs528' b448 b520 0 (by omega)
          simp only [Nat.zero_add, List.drop_zero, List.take_of_length_le (by omega : bs528'.length ≤ 528)] at h0
          simpa [stBytes, b496] using h0
        refine pack_tagged_statesOwn m.Block outPtr 11#64 528
          (.ct1Acknowledged { uc := s.uc, receiving_ek := dec' }) stBytes bs528' (Huc ∗ Hdec')
          hst_len (by omega) hbs528' hst_pref ?_
        dsimp only [StatesOwn]
        refine Entails.trans ?_ (sepExists_intro _ (List.drop (8 + 528) stBytes))
        refine pure_sepConj_intro_left ⟨by omega, by simp [hst_len]⟩ ?_
        have h536 : BitVec.ofNat 64 (8 + 528) = 0x218#64 := by decide
        rw [h536]; sep_rw [hpack528]; sep_cancel
      -- Normalize `bsUc`/`bsDec'` word loads to `bs528' = bsUc ++ bsDec'`
      have hst_goal := hstate (word64OfBytesLE b480 0)
      have hopt := pack_optEpochSecret_none m.Block (outPtr + 0x3a0#64) (word64OfBytesLE bs528' 472) b432
        (add_ofNat_bound (ptr := outPtr) (n1 := 0x3a0) (n2 := 0x20) (by omega)) hb432
      refine Entails.trans ?_ (AtomSep.bupd_intro _)
      dsimp only [tailPost, resSt, StatesRecvResultOwn]
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physMid2))
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsMid))
      refine Entails.trans ?_ (sepConj_mono_left _
        (pure_sepConj_intro_left ⟨Nat.le_trans hpmid hpmid2, hsmid⟩ Entails.rfl))
      have hb896_0 : word128OfBytesLE b896_all 0 = word128OfBytesLE bsDec' 376 := by
        dsimp only [b896_all]
        rw [word128OfBytesLE_append_left _ _ 0 (by simp), AtomSep.Pure.word128OfBytesLE_leBytes128]
      have hb896_16 : word64OfBytesLE b896_all 16 = word64OfBytesLE bsDec' 392 := by
        dsimp only [b896_all]
        rw [word64OfBytesLE_append_right _ _ 16 (by simp)]
        simp only [AtomSep.Pure.leBytes128_length, Nat.sub_self]
        rw [word64OfBytesLE_append_left _ _ 0 (by simp), AtomSep.Pure.word64OfBytesLE_leBytes64]
      dsimp only [bs528'] at hst_goal hopt
      simp (discharger := omega) only [
        word64OfBytesLE_append_left bsUc bsDec', word128OfBytesLE_append_left bsUc bsDec',
        word64OfBytesLE_append_right bsUc bsDec', word128OfBytesLE_append_right bsUc bsDec',
        huc, Nat.reduceSub] at hst_goal hopt
      rw [← hb896_0, ← hb896_16] at hst_goal
      simp only [AtomSep.Pure.word64OfBytesLE_leBytes64]
      sep_rw [hst_goal, hopt]
      sep_cancel

/-! ## 4. `blk 120` (`decoded = some ek`: `.error` → `135 → 166`, `ack = false` → `136..163`, `ack = true` → `122..163`) -/

/-- Reassemble `128`-byte `bsUc'` stored into `base` as `[8, 8, 8, 8, 16, 16, 16, 16, 16, 16]` by `blk 121`. -/
private theorem join_128_blk121 (base : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 128) :
    (ptsToU64 base .full (word64OfBytesLE (List.take 8 bs) 0) ∗
      ptsToU64 (base + 8#64) .full (word64OfBytesLE (List.take 8 (List.drop 8 bs)) 0) ∗
      ptsToU64 (base + 16#64) .full (word64OfBytesLE (List.take 8 (List.drop 16 bs)) 0) ∗
      ptsToU64 (base + 24#64) .full (word64OfBytesLE (List.take 8 (List.drop 24 bs)) 0) ∗
      ptsTo (base + 32#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 32 bs)) 0)) ∗
      ptsTo (base + 48#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 48 bs)) 0)) ∗
      ptsTo (base + 64#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 64 bs)) 0)) ∗
      ptsTo (base + 80#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 80 bs)) 0)) ∗
      ptsTo (base + 96#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 96 bs)) 0)) ∗
      ptsTo (base + 112#64) .full (leBytes128 (word128OfBytesLE (List.drop 112 bs) 0))) ⊢
      ptsTo base .full bs := by
  dsimp only [ptsToU64]
  have hle64 : ∀ off, off + 8 ≤ 128 →
      leBytes64 (word64OfBytesLE (List.take 8 (List.drop off bs)) 0) = List.take 8 (List.drop off bs) := by
    intro off hoff
    have hl : (List.take 8 (List.drop off bs)).length = 8 := by simp [hbs]; omega
    rw [leBytes64_word64OfBytesLE_eq_take_drop _ (off := 0) (by omega)]; simp [hl]
  have hle128 : ∀ off, off + 16 ≤ 128 →
      leBytes128 (word128OfBytesLE (List.take 16 (List.drop off bs)) 0) = List.take 16 (List.drop off bs) := by
    intro off hoff
    have hl : (List.take 16 (List.drop off bs)).length = 16 := by simp [hbs]; omega
    rw [leBytes128_word128OfBytesLE_eq_readSlice _ (off := 0) (by omega)]; simp [hl]
  have hle112 : leBytes128 (word128OfBytesLE (List.drop 112 bs) 0) = List.take 16 (List.drop 112 bs) := by
    have hl : (List.drop 112 bs).length = 16 := by simp [hbs]
    rw [leBytes128_word128OfBytesLE_eq_readSlice _ (off := 0) (by omega)]; simp
  have hle0 : leBytes64 (word64OfBytesLE (List.take 8 bs) 0) = List.take 8 (List.drop 0 bs) := by
    simpa using hle64 0 (by omega)
  rw [hle0, hle64 8 (by omega), hle64 16 (by omega), hle64 24 (by omega),
      hle128 32 (by omega), hle128 48 (by omega), hle128 64 (by omega),
      hle128 80 (by omega), hle128 96 (by omega), hle112]
  have hjoin : ∀ (off n1 n2 : Nat), off + n1 + n2 ≤ 128 →
      (ptsTo (base + BitVec.ofNat 64 off) .full (List.take n1 (List.drop off bs)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + n1)) .full (List.take n2 (List.drop (off + n1) bs))) ⊢
      ptsTo (base + BitVec.ofNat 64 off) .full (List.take (n1 + n2) (List.drop off bs)) := by
    intro off n1 n2 hle
    have h1 := ptsTo_append (addr := base + BitVec.ofNat 64 off) (dq := .full)
      (bs1 := List.take n1 (List.drop off bs)) (bs2 := List.take n2 (List.drop (off + n1) bs))
      (by simp [hbs]; omega)
    rw [slice_append_contig bs rfl (by omega)] at h1
    have hlen1 : (List.take n1 (List.drop off bs)).length = n1 := by simp [hbs]; omega
    rw [hlen1, BitVec.add_assoc, ← BitVec.ofNat_add] at h1
    exact Entails.of_eq h1.symm
  have ha0 : base = base + BitVec.ofNat 64 0 := (BitVec.add_zero base).symm
  have h01 := hjoin 0 8 8 (by omega)
  have h02 := hjoin 0 16 8 (by omega)
  have h03 := hjoin 0 24 8 (by omega)
  have h04 := hjoin 0 32 16 (by omega)
  have h05 := hjoin 0 48 16 (by omega)
  have h06 := hjoin 0 64 16 (by omega)
  have h07 := hjoin 0 80 16 (by omega)
  have h08 := hjoin 0 96 16 (by omega)
  have h09 := hjoin 0 112 16 (by omega)
  rw [← ha0] at h01 h02 h03 h04 h05 h06 h07 h08 h09
  simp only [List.drop_zero, List.take_of_length_le (by omega : bs.length ≤ 128)] at h09
  sep_rw [h01, h02, h03, h04, h05, h06, h07, h08, h09]
  exact Entails.rfl

/-- Reassemble `56`-byte `bsUc2` stored into `base` as `[16, 16, 16, 8]` by `blk 122`. -/
private theorem join_56_blk122 (base : BitVec 64) (bs : List (BitVec 8)) (tail8 : List (BitVec 8))
    (hbs : bs.length = 56) :
    (ptsTo base .full (leBytes128 (word128OfBytesLE (List.take 16 (List.take 48 bs)) 0)) ∗
      ptsTo (base + 16#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 16 (List.take 48 bs))) 0)) ∗
      ptsTo (base + 32#64) .full (leBytes128 (word128OfBytesLE (List.drop 32 (List.take 48 bs)) 0)) ∗
      ptsToU64 (base + 48#64) .full (word64OfBytesLE (List.drop 48 bs ++ tail8) 0)) ⊢
      ptsTo base .full bs := by
  dsimp only [ptsToU64]
  have h0 : leBytes128 (word128OfBytesLE (List.take 16 (List.take 48 bs)) 0) = List.take 16 (List.drop 0 bs) := by
    have hl : (List.take 16 (List.take 48 bs)).length = 16 := by simp [hbs]
    rw [leBytes128_word128OfBytesLE_eq_readSlice _ (off := 0) (by omega)]; simp [List.take_take]
  have h16 : leBytes128 (word128OfBytesLE (List.take 16 (List.drop 16 (List.take 48 bs))) 0) =
      List.take 16 (List.drop 16 bs) := by
    have hl : (List.take 16 (List.drop 16 (List.take 48 bs))).length = 16 := by simp [hbs]
    rw [leBytes128_word128OfBytesLE_eq_readSlice _ (off := 0) (by omega)]
    simp [List.drop_take, List.take_take]
  have h32 : leBytes128 (word128OfBytesLE (List.drop 32 (List.take 48 bs)) 0) = List.take 16 (List.drop 32 bs) := by
    have hl : (List.drop 32 (List.take 48 bs)).length = 16 := by simp [hbs]
    rw [leBytes128_word128OfBytesLE_eq_readSlice _ (off := 0) (by omega)]
    simp [List.drop_take]
  have h48 : leBytes64 (word64OfBytesLE (List.drop 48 bs ++ tail8) 0) = List.take 8 (List.drop 48 bs) := by
    have hl : (List.drop 48 bs).length = 8 := by simp [hbs]
    rw [word64OfBytesLE_append_left (List.drop 48 bs) tail8 0 (by omega),
        leBytes64_word64OfBytesLE_eq_take_drop _ (off := 0) (by omega)]
    simp
  rw [h0, h16, h32, h48]
  have hjoin : ∀ (off n1 n2 : Nat), off + n1 + n2 ≤ 56 →
      (ptsTo (base + BitVec.ofNat 64 off) .full (List.take n1 (List.drop off bs)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + n1)) .full (List.take n2 (List.drop (off + n1) bs))) ⊢
      ptsTo (base + BitVec.ofNat 64 off) .full (List.take (n1 + n2) (List.drop off bs)) := by
    intro off n1 n2 hle
    have h1 := ptsTo_append (addr := base + BitVec.ofNat 64 off) (dq := .full)
      (bs1 := List.take n1 (List.drop off bs)) (bs2 := List.take n2 (List.drop (off + n1) bs))
      (by simp [hbs]; omega)
    rw [slice_append_contig bs rfl (by omega)] at h1
    have hlen1 : (List.take n1 (List.drop off bs)).length = n1 := by simp [hbs]; omega
    rw [hlen1, BitVec.add_assoc, ← BitVec.ofNat_add] at h1
    exact Entails.of_eq h1.symm
  have ha0 : base = base + BitVec.ofNat 64 0 := (BitVec.add_zero base).symm
  have h01 := hjoin 0 16 16 (by omega)
  have h02 := hjoin 0 32 16 (by omega)
  have h03 := hjoin 0 48 8 (by omega)
  rw [← ha0] at h01 h02 h03
  simp only [List.drop_zero, List.take_of_length_le (by omega : bs.length ≤ 56)] at h03
  sep_rw [h01, h02, h03]
  exact Entails.rfl

set_option maxHeartbeats 1600000 in
/-- `blk 120` (`decoded = some ek`):
- `s.uc.recv_ek K msg.epoch ek = .error (.err err)` → `blk 135 → blk 166`
- `.ok uc'`, `ack = false` → `blk 121 → 136 → 137 → 139 → 142 → 143 → 145 → 149 → 150 → 163`
- `.ok uc'`, `ack = true` → `blk 121 → 122 → 123..126 → 137 → 139 → 142 → 151 → 153 → 158 → 163` -/
private theorem ct1Sampled_blk120_some_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (hab : AllocaBaseOk [4064] ab)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F))
    (dec' : PolyDecoder) (ek : List (BitVec 8)) (ack : Bool) (encTag : BitVec 64)
    (msg : Message spqrPolyApi) (physAvail slotsAvail physMid slotsMid : Nat)
    (hout_bnd : outPtr.toNat + 0x3c0 ≤ 2 ^ 64)
    (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hphys_need : statesRecvPhysNeed deps contracts (.ct1Sampled s) ≤ physAvail)
    (hslots_need : statesRecvSlotsNeed deps contracts (.ct1Sampled s) ≤ slotsAvail)
    (hpmid : physAvail - (deps.addChunkPhysNeed + deps.decodedMsgPhysNeed s.receiving_ek.ptsNeeded) ≤ physMid)
    (hsmid : slotsAvail - (deps.addChunkSlotsNeed + deps.decodedMsgSlotsNeed s.receiving_ek.ptsNeeded) ≤ slotsMid)
    (hres_def : !(States.recv K (.ct1Sampled s) msg).isPanic)
    (hres_eq :
      States.recv K (.ct1Sampled s) msg =
        match s.uc.recv_ek K msg.epoch ek with
        | .error e => .error e
        | .ok uc' =>
          if ack then
            match uc'.send_ct2 K with
            | .error p => .error (.panic p)
            | .ok (uc2, ct2, mac) =>
              match CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.send_ct2_encoder spqrPolyApi ct2 mac with
              | .error p => .error (.panic p)
              | .ok enc2 => .ok { key := none, state := .ct2Sampled { uc := uc2, sending_ct2 := enc2 } }
          else .ok { key := none, state := .ekReceivedCt1Sampled { uc := uc', sending_ct1 := s.sending_ct1 } })
    (henc_tag_eq :
      (match s.sending_ct1.s with | .points _ => 0#64 | .polys _ => 1#64) = encTag) :
    let tailPost : List Val → SepProp := fun _ =>
      ∃ₛ physAfter slotsAfter,
        ⌜physAvail - statesRecvPhysNeed deps contracts (.ct1Sampled s) ≤ physAfter ∧
          slotsAvail - statesRecvSlotsNeed deps contracts (.ct1Sampled s) ≤ slotsAfter⌝ ∗
        StatesRecvResultOwn (F := F) m.Block outPtr .full (States.recv K (.ct1Sampled s) msg) ∗
        ptsToUninit selfPtr 928 ∗ MessageOwn msgPtr dqMsg msg ∗
        m.Heap physAfter slotsAfter ∗ LogFilterOff pl dqLog logVal
    IRReaches spqrStatesRecvIR (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
      (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 4064 ∗ AtomSep.emp)
      120
      [.i64 msg.epoch, .i64 selfPtr, .i64 outPtr, .i64 (if ack then 1#64 else 0#64),
       .i64 encTag, .i64 msgPtr]
      (ptsToUninit outPtr 960 ∗
        PolyEncoderTag64Own m.Block selfPtr .full s.sending_ct1 ∗
        ptsToUninit (selfPtr + 0x190#64) 528 ∗
        ptsToUninit (ab 0) 2672 ∗
        PolyDecoderOwn m.Block (ab 0 + 2672#64) .full dec' ∗
        ptsToUninit (ab 0 + 3072#64) 544 ∗
        UnchunkedCt1SentOwn m.Block (ab 0 + 3616#64) .full s.uc ∗
        ptsToUninit (ab 0 + 3744#64) 8 ∗
        SpqrByteVecOwn m.Block (ab 0 + 3752#64) .full ek ∗
        ptsToUninit (ab 0 + 3776#64) 288 ∗
        MessageOwn msgPtr dqMsg msg ∗
        m.Heap physMid slotsMid ∗ LogFilterOff pl dqLog logVal)
      (tailPost := tailPost) := by
  intro tailPost
  have hab0_bnd : (ab 0).toNat + 4064 ≤ 2 ^ 64 := by
    have := (hab 0 4064 rfl).2.2; dsimp only [Arm64.USER_VA_LIMIT] at this; omega
  have hab0_al8 : (ab 0).toNat % 8 = 0 := (hab 0 4064 rfl).2.1
  have hab_ab : ∀ off n : Nat, off + n ≤ 4064 → (ab 0 + BitVec.ofNat 64 off).toNat + n ≤ 2 ^ 64 :=
    fun off n hle => add_ofNat_bound (ptr := ab 0) (n1 := off) (n2 := n) (by omega)
  have hab_al8 : ∀ off : Nat, off % 8 = 0 → off < 4064 → (ab 0 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
    intro off h8 hle
    have hlt1 : off < 2 ^ 64 := by omega
    have hlt2 : (ab 0).toNat + off < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]; omega
  rw [hres_eq] at hres_def
  have hrek_not_panic : !(s.uc.recv_ek K msg.epoch ek).isPanic := by
    cases h : s.uc.recv_ek K msg.epoch ek with
    | ok _ => rfl
    | error e => cases e with
      | err _ => rfl
      | panic _ =>
        rw [h] at hres_def
        simp [CryptoVerification.LibsignalSpqrV1.StatesResult.isPanic,
          CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hres_def
  -- Unpack `PolyDecoderOwn` at `ab 0 + 2672` into `SortedSetSliceOwn` + `16` B tail
  dsimp only [PolyDecoderOwn]
  ir_exists decPad
  ir_pure_left ⟨_, hdec_pts16, _, hdec_pad7⟩
  -- `blk 120`: `call 13` (`ct1SentRecvEkSpec`)
  ir_enter
  ir_alloca_split (ab 0) [1776, 128, 768]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_call (abiCallSpec 4 0 (ct1SentRecvEkSpec F K m.Heap m.Block (ab 0 + 1776#64) (ab 0 + 3616#64)
    (ab 0 + 3752#64) s.uc msg.epoch ek physMid slotsMid contracts.ct1RecvEkSN))
  rotate_left 1
  · exact ⟨ab 0 + 1776#64, ab 0 + 3616#64, ab 0 + 3752#64, s.uc, msg.epoch, ek, physMid, slotsMid, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, hrek_not_panic,
      hab_al8 1776 (by decide) (by omega), hab_ab 1776 128 (by omega),
      hab_al8 3616 (by decide) (by omega), hab_ab 3616 128 (by omega),
      hab_al8 3752 (by decide) (by omega), hab_ab 3752 24 (by omega)⟩
  ir_exists physMid1
  ir_pure_left hpmid1
  -- Case split on `s.uc.recv_ek K msg.epoch ek`
  cases hrek : s.uc.recv_ek K msg.epoch ek with
  | error e =>
    cases e with
    | panic p =>
      rw [hrek] at hrek_not_panic
      simp [CryptoVerification.LibsignalSpqrV1.StatesResult.isPanic,
        CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hrek_not_panic
    | err err =>
      -- `.error (.err err)` → `blk 135 → blk 166`
      rw [hrek] at hres_eq
      dsimp only [Ct1SentRecvEkResOwn]
      ir_exists errTail96
      ir_pure_left ⟨_, herr_tail96⟩
      ir_sep_apply (open_spqrErrorOwn (ab 0 + 1776#64 + 8#64) err)
      ir_exists ew0; ir_exists ew1; ir_exists ew2; ir_exists Rerr
      ir_pure_left herr_rec
      simp only [BitVec.add_assoc]
      ir_steps
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      -- `blk 135`: `call 5` (`s.sending_ct1`), `call 4` (`dec'.pts`), write error to `outPtr`, jump `166`
      ir_enter
      refine VDec.IR.wpOps.conseq (by sep_cancel; exact Entails.rfl : _ ⊢
        PolyEncoderTag64Own m.Block selfPtr .full s.sending_ct1 ∗ m.Heap physMid1 slotsMid ∗ _) ?_
      refine wpOps_call5_polyEncoderTag64 deps contracts ab _ _ _ _ selfPtr s.sending_ct1 physMid1 slotsMid _
        (by rfl) (by omega) fun physMid2 hpmid2 => ?_
      ir_steps
      ir_call (abiCallSpec 1 0 (dropGlueSpec m.Heap (ab 0 + 2672#64) 0x180
        (SortedSetSliceOwn m.Block (ab 0 + 2672#64) .full dec'.pts) physMid2 slotsMid deps.dropSortedSet16SN))
      rotate_left 1
      · exact ⟨ab 0 + 2672#64, dec'.pts, physMid2, slotsMid, hdec_pts16, rfl⟩
      · exact ⟨rfl, hab_ab 2672 0x180 (by omega)⟩
      ir_exists physMid3
      ir_pure_left hpmid3
      ir_alloca_split outPtr [8, 8, 8, 8, 928]
      ir_steps
      ir_materialize_uninit (outPtr + 32#64) outTail928 houtTail928
      -- Reclaim `selfPtr` (928B) and `ab 0` (4064B)
      ir_alloca_reclaim selfPtr 928 [400, 528]
      ir_alloca_reclaim (ab 0) 4064 [1776, 8, 8, 8, 8, 96, 768, 384, 8, 1, 7, 544, 128, 8, 24, 288]
      ir_enter -- `blk 166` (ret)
      -- Pack `StatesRecvResultOwn (.error (.err err))`
      have hres_pack :
          (ptsToU64 outPtr .full vecNoneNicheWord ∗
            ptsToU64 (outPtr + 8#64) .full ew0 ∗
            ptsToU64 (outPtr + 16#64) .full ew1 ∗
            ptsToU64 (outPtr + 24#64) .full ew2 ∗ Rerr ∗
            ptsTo (outPtr + 32#64) .full outTail928) ⊢
          StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err err)) := by
        dsimp only [StatesRecvResultOwn]
        refine Entails.trans ?_ (sepExists_intro _ outTail928)
        refine pure_sepConj_intro_left ⟨hout_bnd, houtTail928⟩ ?_
        have hrec := herr_rec (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 24) (by omega))
        simp only [BitVec.add_assoc] at hrec
        sep_rw [hrec]; sep_cancel
      dsimp only [tailPost]
      rw [hres_eq]
      have hpa : physAvail - statesRecvPhysNeed deps contracts (.ct1Sampled s) ≤ physMid3 := by
        dsimp only [statesRecvPhysNeed]; omega
      have hsa : slotsAvail - statesRecvSlotsNeed deps contracts (.ct1Sampled s) ≤ slotsMid := by
        dsimp only [statesRecvSlotsNeed]; omega
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physMid3))
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsMid))
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hpa, hsa⟩ Entails.rfl))
      sep_rw [hres_pack]; sep_cancel
  | ok uc' =>
    -- `.ok uc'`: `open_unchunkedCt1SentEkReceivedOwn` at `ab 0 + 1776`, branch to `blk 121`
    rw [hrek] at hres_eq hres_def
    dsimp only at hres_eq hres_def
    dsimp only [Ct1SentRecvEkResOwn]
    ir_sep_apply (open_unchunkedCt1SentEkReceivedOwn m.Block uc' (ab 0 + 1776#64))
    ir_exists bsUc'; ir_exists Huc'
    ir_pure_left ⟨hbsUc', hcapUc', hrec_uc'⟩
    ir_steps
    have hcapUc0 : (word64OfBytesLE (List.take 8 bsUc') 0).toNat < 2 ^ 63 := by
      have heq0 : word64OfBytesLE (List.take 8 bsUc') 0 = word64OfBytesLE bsUc' 0 := by
        rw [← VDec.IR.word64OfBytesLE_readSlice (List.take 8 bsUc') 0,
            ← VDec.IR.word64OfBytesLE_readSlice bsUc' 0]
        simp [AtomSep.Pure.readSlice, List.take_take]
      rwa [heq0]
    have hneq0 := addPState_eq_false_of_lt63 _ (k := 1#64) hcapUc0 (by decide) (by decide)
    refine ⟨fun h => absurd h (by rw [hneq0]; decide), fun _ => ?_⟩
    -- `blk 121`: move `bsUc'` (`1776..1904`) to `ab 0 + 3776..3904`, branch on `ack`
    ir_enter
    ir_alloca_split (ab 0 + 3776#64) [8, 8, 8, 8, 16, 16, 16, 16, 16, 16, 160]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_steps
    have hj121 := join_128_blk121 (ab 0 + 3776#64) bsUc' hbsUc'
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hj121
    cases ack
    · -- `ack = false` → `blk 136 → 137 → 139 → 142 → 143 → 145 → 149 → 150 → 163`
      simp only [Bool.false_eq_true, ↓reduceIte] at hres_eq ⊢
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      ir_sep_apply hj121
      -- Open `PolyEncoderTag64Own` at `selfPtr` into `bsEnc` + `Henc`
      ir_sep_apply (open_polyEncoderTag64Own m.Block s.sending_ct1 selfPtr)
      ir_exists bsEnc; ir_exists Henc; ir_exists encTag'
      ir_pure_left ⟨hbsEnc, hw0_enc', htag_eq', _, hrec_enc⟩
      have henc_eq : encTag' = encTag := htag_eq'.trans henc_tag_eq
      -- `blk 136`
      ir_enter
      ir_alloca_split (ab 0) [8, 8, 16, 32, 32, 32, 16, 16, 32, 16, 32, 32, 16, 32, 32, 32, 16,
        16, 16, 64, 16, 8, 352, 8, 16, 16, 8, 392, 464]
      ir_alloca_split (ab 0 + 3072#64) [64, 16, 16, 16, 8, 376, 48]
      ir_alloca_split (ab 0 + 3904#64) [112, 16, 8, 24]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      ir_steps
      -- `blk 137`: `call 4 [ab 0 + 2672]` (`dropGlueSortedSet16Atom`)
      ir_enter
      ir_call (abiCallSpec 1 0 (dropGlueSpec m.Heap (ab 0 + 2672#64) 0x180
        (SortedSetSliceOwn m.Block (ab 0 + 2672#64) .full dec'.pts) physMid1 slotsMid deps.dropSortedSet16SN))
      rotate_left 1
      · exact ⟨ab 0 + 2672#64, dec'.pts, physMid1, slotsMid, hdec_pts16, rfl⟩
      · exact ⟨rfl, hab_ab 2672 0x180 (by omega)⟩
      ir_exists physMid2; ir_pure_left hpmid2
      ir_steps
      -- Materialize `ab 0 + 920..1312` (`392` B) and join `896..1312` (`[376, 32, 8]`) for `blk 139`
      ir_materialize_uninit (ab 0 + 920#64) b920 hb920
      let b896_all := leBytes128 (word128OfBytesLE (List.take 16 (List.drop 104 bsUc')) 0) ++
        (leBytes64 (word64OfBytesLE (List.drop 120 bsUc') 0) ++ b920)
      have hb896_all : b896_all.length = 416 := by simp [b896_all, hb920]
      have hjoin896 :
          (ptsTo (ab 0 + 896#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 104 bsUc')) 0)) ∗
            ptsToU64 (ab 0 + 912#64) .full (word64OfBytesLE (List.drop 120 bsUc') 0) ∗
            ptsTo (ab 0 + 920#64) .full b920) ⊢
          ptsTo (ab 0 + 896#64) .full b896_all := by
        dsimp only [b896_all, ptsToU64]
        rw [ptsTo_append (by simp [hb920]), ptsTo_append (by simp [hb920])]
        have h16' : BitVec.ofNat 64 (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 104 bsUc')) 0)).length = 16#64 := by simp
        have h8' : BitVec.ofNat 64 (leBytes64 (word64OfBytesLE (List.drop 120 bsUc') 0)).length = 8#64 := by simp
        rw [h16', h8']; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
      ir_sep_apply hjoin896
      ir_sep_apply (ptsTo_split_at (ab 0 + 896#64) .full b896_all 376 (by omega) (by omega))
      simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
      ir_sep_apply (ptsTo_split_at (ab 0 + 1272#64) .full (List.drop 376 b896_all) 32 (by simp [hb896_all]) (by simp [hb896_all]))
      simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, List.drop_drop]
      -- `blk 139` (`p0 = 3#64` → `v26 = 2` → `blk 142`)
      ir_enter
      ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full (List.take 376 b896_all))) with _rvMc
      rotate_left 1
      · exact ⟨.full, List.take 376 b896_all, rfl⟩
      · exact ⟨by simp [hb896_all], hab_ab 3192 376 (by omega), hab_ab 896 376 (by omega)⟩
      ir_pure_left _
      ir_steps
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      -- `blk 142` (`NE (2 - 2) = false` → `blk 143`)
      ir_enter; ir_steps
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      -- `blk 143`: `LogFilterOff` → `blk 145` (tag `10#64`)
      have _hlog_sym : (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs).symAddr 24 =
          pl.symAddr extMaxLogLevelFilterSym := rfl
      ir_sep_apply (show LogFilterOff pl dqLog logVal ⊢
        ⌜logVal.toNat ≤ 1⌝ ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal from Entails.rfl)
      ir_pure_left hlog_le
      ir_enter
      ir_alloca_reclaim (ab 0 + 896#64) 376 [376]
      ir_alloca_split (ab 0 + 896#64) [16, 8, 352]
      ir_alloca_reclaim (ab 0 + 3776#64) 128 [128]
      ir_alloca_split (ab 0 + 3776#64) [16, 112]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      ir_steps
      refine ⟨fun _ => ?_, fun h => absurd (condHolds_LS_sub2_of_logOff hlog_le) (by rw [h]; decide)⟩
      -- `blk 145 → 149`
      ir_enter; ir_steps
      ir_enter; ir_steps
      -- Split `ab 0 + 160` (`32` B) into `[16, 16]` for `blk 150`
      ir_sep_apply (ptsTo_split_at (ab 0 + 160#64) .full (List.take 32 (List.drop 352 bsEnc)) 16
        (by simp [hbsEnc]) (by simp [hbsEnc]))
      simp only [BitVec.add_assoc]
      -- `blk 150`
      ir_enter; ir_steps_all
      -- Prepare `epilogue_163_raw_ok`
      ir_alloca_split (ab 0 + 432#64) [16, 32, 8, 8]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      ir_materialize_uninit (ab 0 + 432#64) b432 hb432
      ir_materialize_uninit (ab 0 + 448#64) b448 hb448
      ir_materialize_uninit (ab 0 + 480#64) b480 hb480
      ir_materialize_uninit (ab 0 + 520#64) b520 hb520
      conv => arg 7; simp only [BitVec.ofNat_eq_ofNat, AtomSep.Pure.word128OfBytesLE_leBytes128]
      ir_sep_apply (join_b496_528 (ab 0) (word128OfBytesLE b896_all 0) (word64OfBytesLE b896_all 16) b520 hb520)
      ir_sep_apply (ptsTo_bytes8_eq_u64 (ab 0 + 480#64) b480 hb480)
      ir_alloca_reclaim selfPtr 928 [400, 528]
      ir_alloca_reclaim (ab 0) 400 [8, 8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 32, 16, 16, 16, 32, 16, 16, 16, 16, 16]
      ir_alloca_reclaim (ab 0 + 896#64) 3168 [16, 8, 352, 32, 8, 464, 128, 768, 384, 8, 1, 7, 64, 16, 16, 16, 8, 376, 48, 128, 8, 24, 16, 112, 112, 16, 8, 24]
      conv => arg 6; simp +zetaDelta only [AtomSep.Pure.word128OfBytesLE_leBytes128, VDec.IR.evalSimdThreeSameVal_orr_self, BitVec.zero_or]
      refine VDec.IR.IRReaches.conseq ?_
        (epilogue_163_raw_ok deps contracts ab hab
          (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 4064 ∗ AtomSep.emp) tailPost
          (ptsToUninit selfPtr 928 ∗ Henc ∗ Huc' ∗ MessageOwn msgPtr dqMsg msg ∗
            m.Heap physMid2 slotsMid ∗ LogFilterOff pl dqLog logVal)
          outPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          (word64OfBytesLE bsUc' 56) (word64OfBytesLE bsEnc 72)
          (word64OfBytesLE bsUc' 48) (word64OfBytesLE bsEnc 8)
          (word64OfBytesLE b480 0) b432 b448
          (leBytes128 (word128OfBytesLE b896_all 0) ++ (leBytes64 (word64OfBytesLE b896_all 16) ++ b520))
          (leBytes128 (word128OfBytesLE bsUc' 80))
          hout_bnd hb432 hb448 (by simp [hb520]) (by simp) ?_)
      · simp only [BitVec.ofNat_eq_ofNat]
        have hlog_repack : ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ⊢ LogFilterOff pl dqLog logVal :=
          pure_sepConj_intro_left hlog_le Entails.rfl
        sep_rw [hlog_repack]; sep_cancel
      · let bs528'' := bsEnc ++ bsUc'
        have hbs528'' : bs528''.length = 528 := by simp [bs528'', hbsEnc, hbsUc']
        have hpack528 :
            (ptsTo (outPtr + 8#64) .full bs528'' ∗ Henc ∗ Huc') ⊢
              ChunkedEkReceivedCt1SampledOwn m.Block (outPtr + 8#64) .full
                { uc := uc', sending_ct1 := s.sending_ct1 } := by
          dsimp only [ChunkedEkReceivedCt1SampledOwn, bs528'']
          rw [ptsTo_append (by omega)]
          have h400 : BitVec.ofNat 64 bsEnc.length = 0x190#64 := by rw [hbsEnc]
          rw [h400]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
          refine pure_sepConj_intro_left (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 0x210) (by omega)) ?_
          have hr1 := Entails.trans (hrec_enc (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 400) (by omega)))
            (polyEncoderTag64Own_entails_polyEncoderOwn m.Block (outPtr + 8#64) .full s.sending_ct1)
          have hr2 := hrec_uc' (outPtr + 0x198#64) (add_ofNat_bound (ptr := outPtr) (n1 := 0x198) (n2 := 128) (by omega))
          sep_rw [hr1, hr2]; sep_perm
        have hstate : ∀ (w480 : BitVec 64),
            (ptsTo outPtr .full (epilogueStateBytes
                (word64OfBytesLE bs528'' 496) (word64OfBytesLE bs528'' 16) (BitVec.zeroExtend 64 10#32)
                (word64OfBytesLE bs528'' 0) (word64OfBytesLE bs528'' 24) (word64OfBytesLE bs528'' 48)
                (word64OfBytesLE bs528'' 96) (word64OfBytesLE bs528'' 120)
                (word64OfBytesLE bs528'' 464) (word64OfBytesLE bs528'' 472)
                (word128OfBytesLE bs528'' 32) (word128OfBytesLE bs528'' 56) (word128OfBytesLE bs528'' 80)
                (word128OfBytesLE bs528'' 104) (word128OfBytesLE bs528'' 128) (word128OfBytesLE bs528'' 144)
                (word128OfBytesLE bs528'' 160) (word128OfBytesLE bs528'' 176) (word128OfBytesLE bs528'' 192)
                (word128OfBytesLE bs528'' 208) (word128OfBytesLE bs528'' 224) (word128OfBytesLE bs528'' 240)
                (word128OfBytesLE bs528'' 256) (word128OfBytesLE bs528'' 272) (word128OfBytesLE bs528'' 288)
                (word128OfBytesLE bs528'' 304) (word128OfBytesLE bs528'' 320) (word128OfBytesLE bs528'' 336)
                (word128OfBytesLE bs528'' 352) (word128OfBytesLE bs528'' 368) (word128OfBytesLE bs528'' 384)
                (word128OfBytesLE bs528'' 400) (word128OfBytesLE bs528'' 416) (word128OfBytesLE bs528'' 432)
                (word64OfBytesLE bs528'' 456) (word64OfBytesLE bs528'' 72) (word64OfBytesLE bs528'' 448)
                (word64OfBytesLE bs528'' 8) w480 b448
                (leBytes128 (word128OfBytesLE bs528'' 504) ++ (leBytes64 (word64OfBytesLE bs528'' 520) ++ b520))
                (leBytes128 (word128OfBytesLE bs528'' 480))) ∗ Henc ∗ Huc') ⊢
            StatesOwn m.Block outPtr .full (.ekReceivedCt1Sampled { uc := uc', sending_ct1 := s.sending_ct1 }) := by
          intro w480
          set b496 := leBytes128 (word128OfBytesLE bs528'' 504) ++ (leBytes64 (word64OfBytesLE bs528'' 520) ++ b520)
          have hb496 : b496.length = 376 := by simp [b496, hb520]
          set stBytes := epilogueStateBytes
            (word64OfBytesLE bs528'' 496) (word64OfBytesLE bs528'' 16) (BitVec.zeroExtend 64 10#32)
            (word64OfBytesLE bs528'' 0) (word64OfBytesLE bs528'' 24) (word64OfBytesLE bs528'' 48)
            (word64OfBytesLE bs528'' 96) (word64OfBytesLE bs528'' 120)
            (word64OfBytesLE bs528'' 464) (word64OfBytesLE bs528'' 472)
            (word128OfBytesLE bs528'' 32) (word128OfBytesLE bs528'' 56) (word128OfBytesLE bs528'' 80)
            (word128OfBytesLE bs528'' 104) (word128OfBytesLE bs528'' 128) (word128OfBytesLE bs528'' 144)
            (word128OfBytesLE bs528'' 160) (word128OfBytesLE bs528'' 176) (word128OfBytesLE bs528'' 192)
            (word128OfBytesLE bs528'' 208) (word128OfBytesLE bs528'' 224) (word128OfBytesLE bs528'' 240)
            (word128OfBytesLE bs528'' 256) (word128OfBytesLE bs528'' 272) (word128OfBytesLE bs528'' 288)
            (word128OfBytesLE bs528'' 304) (word128OfBytesLE bs528'' 320) (word128OfBytesLE bs528'' 336)
            (word128OfBytesLE bs528'' 352) (word128OfBytesLE bs528'' 368) (word128OfBytesLE bs528'' 384)
            (word128OfBytesLE bs528'' 400) (word128OfBytesLE bs528'' 416) (word128OfBytesLE bs528'' 432)
            (word64OfBytesLE bs528'' 456) (word64OfBytesLE bs528'' 72) (word64OfBytesLE bs528'' 448)
            (word64OfBytesLE bs528'' 8) w480 b448 b496 (leBytes128 (word128OfBytesLE bs528'' 480))
          have hst_len : stBytes.length = 928 :=
            epilogueStateBytes_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              hb448 hb496 (by simp)
          have hst_pref : stBytes.take 536 = leBytes64 10#64 ++ bs528'' := by
            have h0 := epilogueStateBytes_take536_off 10#64 w480 bs528'' b448 b520 0 (by omega)
            simp only [Nat.zero_add, List.drop_zero, List.take_of_length_le (by omega : bs528''.length ≤ 528)] at h0
            simpa [stBytes, b496] using h0
          refine pack_tagged_statesOwn m.Block outPtr 10#64 528
            (.ekReceivedCt1Sampled { uc := uc', sending_ct1 := s.sending_ct1 }) stBytes bs528'' (Henc ∗ Huc')
            hst_len (by omega) hbs528'' hst_pref ?_
          dsimp only [StatesOwn]
          refine Entails.trans ?_ (sepExists_intro _ (List.drop (8 + 528) stBytes))
          refine pure_sepConj_intro_left ⟨by omega, by simp [hst_len]⟩ ?_
          have h536 : BitVec.ofNat 64 (8 + 528) = 0x218#64 := by decide
          rw [h536]; sep_rw [hpack528]; sep_cancel
        have hst_goal := hstate (word64OfBytesLE b480 0)
        have hopt := pack_optEpochSecret_none m.Block (outPtr + 0x3a0#64) (word64OfBytesLE bs528'' 472) b432
          (add_ofNat_bound (ptr := outPtr) (n1 := 0x3a0) (n2 := 0x20) (by omega)) hb432
        refine Entails.trans ?_ (AtomSep.bupd_intro _)
        dsimp only [tailPost]; rw [hres_eq]; dsimp only [StatesRecvResultOwn]
        have hpa : physAvail - statesRecvPhysNeed deps contracts (.ct1Sampled s) ≤ physMid2 := by
          dsimp only [statesRecvPhysNeed]; omega
        have hsa : slotsAvail - statesRecvSlotsNeed deps contracts (.ct1Sampled s) ≤ slotsMid := by
          dsimp only [statesRecvSlotsNeed]; omega
        refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physMid2))
        refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsMid))
        refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hpa, hsa⟩ Entails.rfl))
        have hb896_0 : word128OfBytesLE b896_all 0 = word128OfBytesLE bsUc' 104 := by
          dsimp only [b896_all]
          rw [word128OfBytesLE_append_left _ _ 0 (by simp), AtomSep.Pure.word128OfBytesLE_leBytes128]
          exact word128_take_drop_k bsUc' 104 16 0 (by omega)
        have hb896_16 : word64OfBytesLE b896_all 16 = word64OfBytesLE bsUc' 120 := by
          dsimp only [b896_all]
          rw [word64OfBytesLE_append_right _ _ 16 (by simp)]
          simp only [AtomSep.Pure.leBytes128_length, Nat.sub_self]
          rw [word64OfBytesLE_append_left _ _ 0 (by simp), AtomSep.Pure.word64OfBytesLE_leBytes64]
          exact word64_drop_k bsUc' 120 0
        dsimp only [bs528''] at hst_goal hopt
        simp (discharger := omega) only [
          word64OfBytesLE_append_left bsEnc bsUc', word128OfBytesLE_append_left bsEnc bsUc',
          word64OfBytesLE_append_right bsEnc bsUc', word128OfBytesLE_append_right bsEnc bsUc',
          hbsEnc, Nat.reduceSub] at hst_goal hopt
        rw [hw0_enc', henc_eq, ← hb896_0, ← hb896_16] at hst_goal
        sep_rw [hst_goal, hopt]; sep_cancel
    · -- `ack = true` → `blk 122 → 123/124 → 125/126 → 137 → 139 → 142 → 151 → 153 → 158 → 163`
      simp only [↓reduceIte] at hres_eq hres_def ⊢
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      cases hsend2 : uc'.send_ct2 K with
      | error p =>
        rw [hsend2] at hres_def
        simp [CryptoVerification.LibsignalSpqrV1.StatesResult.isPanic,
          CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hres_def
      | ok res2 =>
        rcases res2 with ⟨uc2, ct2, mac⟩
        rw [hsend2] at hres_eq hres_def
        dsimp only at hres_eq hres_def
        cases henc2 : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.send_ct2_encoder spqrPolyApi ct2 mac with
        | error p =>
          rw [henc2] at hres_def
          simp [CryptoVerification.LibsignalSpqrV1.StatesResult.isPanic,
            CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hres_def
        | ok enc2 =>
          rw [henc2] at hres_eq
          dsimp only at hres_eq
          have ⟨_, hct2_len128, hmac_len32⟩ := send_ct2_lengths hsend2
          have hct1_eq : uc'.ct1 = s.uc.ct1 := ct1Sent_recv_ek_ct1_eq hrek
          have hpn2_le : contracts.sendCt2PN uc'.ct1.length ≤ physMid1 := by
            rw [hct1_eq]; dsimp only [statesRecvPhysNeed] at hphys_need; omega
          have hsln2_le : contracts.sendCt2SlN ≤ slotsMid := by
            dsimp only [statesRecvSlotsNeed] at hslots_need; omega
          -- Re-pack `UnchunkedCt1SentEkReceivedOwn` at `ab 0 + 3776` for `call 16`
          ir_sep_apply hj121
          ir_sep_apply (hrec_uc' (ab 0 + 3776#64) (hab_ab 3776 128 (by omega)))
          -- `blk 122`: `call 16` (`ct1SentEkRecvSendCt2Spec`)
          ir_enter
          ir_alloca_split (ab 0 + 3904#64) [8, 104, 48]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          ir_call (abiCallSpec 2 0 (ct1SentEkRecvSendCt2Spec F K m.Heap m.Block (ab 0 + 3912#64) (ab 0 + 3776#64)
            uc' (uc2, ct2, mac) (LogFilterOff pl dqLog logVal) physMid1 slotsMid
            (contracts.sendCt2PN uc'.ct1.length) contracts.sendCt2SlN contracts.sendCt2SN))
          rotate_left 1
          · exact ⟨ab 0 + 3912#64, ab 0 + 3776#64, uc', (uc2, ct2, mac), dqLog, logVal, physMid1, slotsMid, rfl⟩
          · exact ⟨rfl, rfl, hsend2,
              hab_al8 3912 (by decide) (by omega), hab_ab 3912 0x68 (by omega),
              hab_al8 3776 (by decide) (by omega), hab_ab 3776 0x80 (by omega),
              hpn2_le, hsln2_le⟩
          ir_exists physMid2; ir_exists slotsMid2
          ir_pure_left ⟨hpmid2, hsmid2⟩
          -- Open `SendCt2OutOwn`: `UnchunkedCt2SentOwn` (56B at `3912`), `ct2` (`3968`), `mac` (`3992`)
          dsimp only [SendCt2OutOwn]
          ir_pure_left _
          ir_sep_apply (relocatable_unchunkedCt2SentOwn m.Block uc2 (ab 0 + 3912#64) (hab_ab 3912 56 (by omega)))
          ir_exists bsUc2; ir_exists Huc2; ir_pure_left ⟨hbsUc2, hrec_uc2⟩
          ir_sep_apply (spqrByteVecOwn_unpack m.Block (ab 0 + 3912#64 + 0x38#64) ct2)
          ir_exists ct2Cap; ir_exists ct2Ptr; ir_pure_left ⟨hct2_bnd, hct2_le, hct2_cap, hct2_nn, _⟩
          ir_sep_apply (spqrByteVecOwn_unpack m.Block (ab 0 + 3912#64 + 0x50#64) mac)
          ir_exists macCap; ir_exists macPtr; ir_pure_left ⟨hmac_bnd, hmac_le, hmac_cap, hmac_nn, _⟩
          -- Split `ab 0 + 1904` (`768` B) to expose `2176..2232` (`[16, 16, 16, 8]`) for `bsUc2` copy,
          -- and join `(3960, 3968)`, `(3976, 3984)`, `(3992, 4000)` into `16`-B cells for `loadPair64`!
          ir_alloca_split (ab 0 + 1904#64) [272, 16, 16, 16, 8, 440]
          ir_sep_apply (ptsTo_split_at (ab 0 + 3912#64) .full bsUc2 48 (by omega) (by omega))
          simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
          have hpair3960 := join_ptsTo_pair (ab 0 + 3960#64) .full (List.drop 48 bsUc2)
            (leBytes64 (BitVec.ofNat 64 ct2Cap)) 8 (by simp [hbsUc2]) (by simp [hbsUc2])
          have hpair3976 := join_ptsTo_pair (ab 0 + 3976#64) .full (leBytes64 ct2Ptr)
            (leBytes64 (BitVec.ofNat 64 ct2.length)) 8 (by simp) (by simp)
          have hpair3992 := join_ptsTo_pair (ab 0 + 3992#64) .full (leBytes64 (BitVec.ofNat 64 macCap))
            (leBytes64 macPtr) 8 (by simp) (by simp)
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpair3960 hpair3976 hpair3992
          dsimp only [ptsToU64] at *
          ir_sep_apply hpair3960
          ir_sep_apply hpair3976
          ir_sep_apply hpair3992
          -- Reclaim `1776 (128)` + `1904 (272)` = `400` B at `ab 0 + 1776` for `call 22` (`sendCt2EncoderSpec`)
          ir_alloca_reclaim (ab 0 + 1776#64) 400 [128, 272]
          ir_steps
          -- `call 22`: `sendCt2EncoderSpec` at `ab 0 + 1776` (400B)
          have hpn3_le : contracts.sendCt2EncPN ≤ physMid2 := by
            rw [hct1_eq] at hpmid2; dsimp only [statesRecvPhysNeed] at hphys_need; omega
          have hsln3_le : contracts.sendCt2EncSlN ≤ slotsMid2 := by
            dsimp only [statesRecvSlotsNeed] at hslots_need; omega
          ir_call (abiCallSpec 5 1 (sendCt2EncoderSpec m.Heap m.Block (ab 0 + 1776#64) ct2Ptr macPtr .full .full
            ct2 mac enc2 physMid2 slotsMid2 contracts.sendCt2EncPN contracts.sendCt2EncSlN contracts.sendCt2EncSN))
            with _rvEnc2
          rotate_left 1
          · exact ⟨ab 0 + 1776#64, ct2Ptr, macPtr, .full, .full, ct2, mac, enc2, physMid2, slotsMid2,
              hct2_len128, hmac_len32, rfl⟩
          · exact ⟨rfl,
              by rw [word64OfBytesLE_append_left _ _ 0 (by simp)]; exact AtomSep.Pure.word64OfBytesLE_leBytes64 _,
              by rw [word64OfBytesLE_append_right _ _ 8 (by simp)]; exact AtomSep.Pure.word64OfBytesLE_leBytes64 _,
              by rw [word64OfBytesLE_append_right _ _ 8 (by simp)]; exact AtomSep.Pure.word64OfBytesLE_leBytes64 _,
              AtomSep.Pure.word64OfBytesLE_leBytes64 _, henc2,
              hab_al8 1776 (by decide) (by omega), hab_ab 1776 0x190 (by omega),
              by omega, by omega, hpn3_le, hsln3_le⟩
          ir_exists physMid3; ir_exists slotsMid3
          ir_pure_left ⟨hpmid3, hsmid3⟩
          -- Open `PolyEncoderOwn` at `ab 0 + 1776` (`bsEnc2` 400B), join `bsUc2` at `2176`, join `bs456` at `1776`!
          ir_sep_apply (relocatable_polyEncoderOwn m.Block enc2 (ab 0 + 1776#64) (hab_ab 1776 400 (by omega)))
          ir_exists bsEnc2; ir_exists Henc2; ir_pure_left ⟨hbsEnc2, hrec_enc2⟩
          have hj56 := join_56_blk122 (ab 0 + 2176#64) bsUc2 (leBytes64 (BitVec.ofNat 64 ct2Cap)) hbsUc2
          simp only [BitVec.add_assoc] at hj56
          conv => arg 5; simp only [BitVec.ofNat_eq_ofNat]
          ir_sep_apply hj56
          ir_sep_apply (join_ptsTo_pair (ab 0 + 1776#64) .full bsEnc2 bsUc2 400 hbsEnc2 (by omega))
          generalize hbs456_def : bsEnc2 ++ bsUc2 = bs456
          have hbs456 : bs456.length = 456 := by rw [← hbs456_def]; simp [hbsEnc2, hbsUc2]
          ir_alloca_split (ab 0) [8, 8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
            16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
            8, 8, 8, 8, 64, 376, 8, 16, 376, 32, 8, 464]
          ir_steps
          -- Normalize `mac`/`ct2` cap & ptr words from the `loadPair64` slices
          have hmacCap_w :
              word64OfBytesLE (leBytes64 (BitVec.ofNat 64 macCap) ++ leBytes64 macPtr) 0 =
                BitVec.ofNat 64 macCap := by
            rw [word64OfBytesLE_append_left _ _ 0 (by simp)]
            exact AtomSep.Pure.word64OfBytesLE_leBytes64 _
          have hmacPtr_w :
              word64OfBytesLE (leBytes64 (BitVec.ofNat 64 macCap) ++ leBytes64 macPtr) 8 = macPtr := by
            rw [word64OfBytesLE_append_right _ _ 8 (by simp)]
            exact AtomSep.Pure.word64OfBytesLE_leBytes64 _
          have hct2Cap_w :
              word64OfBytesLE (List.drop 48 bsUc2 ++ leBytes64 (BitVec.ofNat 64 ct2Cap)) 8 =
                BitVec.ofNat 64 ct2Cap := by
            have hlen8 : (List.drop 48 bsUc2).length = 8 := by simp [hbsUc2]
            rw [word64OfBytesLE_append_right _ _ 8 (by omega), hlen8]
            exact AtomSep.Pure.word64OfBytesLE_leBytes64 _
          have hct2Ptr_w :
              word64OfBytesLE (leBytes64 ct2Ptr ++ leBytes64 (BitVec.ofNat 64 ct2.length)) 0 = ct2Ptr := by
            rw [word64OfBytesLE_append_left _ _ 0 (by simp)]
            exact AtomSep.Pure.word64OfBytesLE_leBytes64 _
          rw [hmacCap_w, hmacPtr_w, hct2Cap_w, hct2Ptr_w]
          -- Drop `mac` (`blk 122 → 123 → 124`): `mac.length = 32` so `macCap ≠ 0`
          ir_branch_bv hmac0
          · exfalso
            have hz : macCap = 0 := cap_eq_zero_of_bv hmac_cap (beq_iff_eq.mp hmac0)
            omega
          · have hmac_nz : macCap ≠ 0 := by omega
            ir_sep_apply (byteVecTail_reclaim m hmac_nz hmac_le hmac_cap)
            ir_enter
            ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block macPtr macCap physMid3 slotsMid3 deps.deallocSN))
            rotate_left 1
            · exact ⟨macPtr, macCap, physMid3, slotsMid3, rfl⟩
            ir_steps
            -- Drop `ct2` (`blk 124 → 125 → 126`): `ct2.length = 128` so `ct2Cap ≠ 0`
            ir_enter
            ir_branch_bv hct20
            · exfalso
              have hz : ct2Cap = 0 := cap_eq_zero_of_bv hct2_cap (beq_iff_eq.mp hct20)
              omega
            · have hct2_nz : ct2Cap ≠ 0 := by omega
              ir_sep_apply (byteVecTail_reclaim m hct2_nz hct2_le hct2_cap)
              ir_enter
              ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ct2Ptr ct2Cap physMid3 slotsMid3 deps.deallocSN))
              rotate_left 1
              · exact ⟨ct2Ptr, ct2Cap, physMid3, slotsMid3, rfl⟩
              ir_steps
              -- `blk 126`: `call 5 [selfPtr + 8]`
              ir_enter
              refine VDec.IR.wpOps.conseq (by sep_cancel; exact Entails.rfl : _ ⊢
                PolyEncoderTag64Own m.Block selfPtr .full s.sending_ct1 ∗ m.Heap physMid3 slotsMid3 ∗ _) ?_
              refine wpOps_call5_polyEncoderTag64 deps contracts ab _ _ _ _ selfPtr s.sending_ct1 physMid3 slotsMid3 _
                (by rfl) (by omega) fun pCur2 hpCur2 => ?_
              ir_steps
              -- `blk 137`: `call 4 [ab 0 + 2672]`
              ir_enter
              ir_call (abiCallSpec 1 0 (dropGlueSpec m.Heap (ab 0 + 2672#64) 0x180
                (SortedSetSliceOwn m.Block (ab 0 + 2672#64) .full dec'.pts) pCur2 slotsMid3 deps.dropSortedSet16SN))
              rotate_left 1
              · exact ⟨ab 0 + 2672#64, dec'.pts, pCur2, slotsMid3, hdec_pts16, rfl⟩
              · exact ⟨rfl, hab_ab 2672 0x180 (by omega)⟩
              ir_exists pCur3; ir_pure_left hpCur3
              ir_steps
              -- Reclaim unused stack regions (`ab 0 + 1312..2672` and `ab 0 + 3056..4064`),
              -- then split `ab 0 + 3056..4064` for `blk 139` (`3192..3568` = 376B memcpy dst)
              ir_alloca_reclaim (ab 0 + 432#64) 2240 [64, 376, 8, 16, 376, 32, 8, 464, 456, 440]
              ir_alloca_reclaim (ab 0 + 3056#64) 1008 [8, 1, 7, 544, 128, 8, 24, 128, 8, 48, 16, 16, 16, 8, 48]
              ir_alloca_split (ab 0 + 432#64) [16, 32, 8, 8, 376, 8, 16, 376, 32, 8, 1360]
              ir_alloca_split (ab 0 + 3056#64) [96, 16, 16, 8, 376, 496]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]
              ir_materialize_uninit (ab 0 + 896#64) b896 hb896
              ir_materialize_uninit (ab 0 + 1272#64) b1272 hb1272
              ir_materialize_uninit (ab 0 + 1304#64) b1304 hb1304
              -- `blk 139` (`p0 = 4#64` → `v26 = 3` → `blk 142`)
              ir_enter
              ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full b896)) with _rvMc6
              rotate_left 1
              · exact ⟨.full, b896, rfl⟩
              · exact ⟨by simp [hb896], hab_ab 3192 376 (by omega), hab_ab 896 376 (by omega)⟩
              ir_pure_left _
              ir_steps
              refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
              -- `blk 142` (`NE (3 - 2) = true` → `blk 151`)
              ir_materialize_uninit (ab 0) b0_142 hb0_142
              ir_sep_apply (ptsTo_bytes8_eq_u64 (ab 0) b0_142 hb0_142)
              ir_enter; ir_steps
              refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
              -- `blk 151`: `LogFilterOff` → `blk 153` → `blk 158` (`ir_undef`) → `blk 163`
              have _hlog_sym : (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs).symAddr 24 =
                  pl.symAddr extMaxLogLevelFilterSym := rfl
              ir_sep_apply (show LogFilterOff pl dqLog logVal ⊢
                ⌜logVal.toNat ≤ 1⌝ ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal from Entails.rfl)
              ir_pure_left hlog_le
              ir_enter; ir_steps
              refine ⟨fun _ => ?_, fun h => absurd (condHolds_LS_sub2_of_logOff hlog_le) (by rw [h]; decide)⟩
              ir_enter; ir_steps
              ir_enter; ir_steps; ir_undef u64_158
              -- Prepare `epilogue_163_raw_ok`
              ir_materialize_uninit (ab 0 + 400#64) b400 hb400
              ir_materialize_uninit (ab 0 + 432#64) b432 hb432
              ir_materialize_uninit (ab 0 + 448#64) b448 hb448
              ir_materialize_uninit (ab 0 + 480#64) b480 hb480
              ir_materialize_uninit (ab 0 + 496#64) b496 hb496
              ir_materialize_uninit (ab 0 + 880#64) b880 hb880
              ir_sep_apply (ptsTo_bytes8_eq_u64 (ab 0 + 400#64) b400 hb400)
              ir_sep_apply (ptsTo_bytes8_eq_u64 (ab 0 + 480#64) b480 hb480)
              ir_alloca_reclaim selfPtr 928 [400, 528]
              ir_alloca_reclaim (ab 0) 208 [8, 8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
              ir_alloca_reclaim (ab 0 + 208#64) 192 [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
              ir_alloca_reclaim (ab 0) 400 [208, 192]
              ir_alloca_reclaim (ab 0 + 896#64) 3168 [376, 32, 8, 1360, 384, 96, 16, 16, 8, 376, 496]
              conv => arg 6; simp (discharger := omega) only [
                AtomSep.Pure.word128OfBytesLE_leBytes128, VDec.IR.evalSimdThreeSameVal_orr_self, BitVec.zero_or,
                word128_take_drop_k, word128_take_k, word128_drop_k, word64_take_drop, word64_take0, word64_drop_k,
                Nat.add_zero]
              conv => arg 7; simp (discharger := omega) only [
                AtomSep.Pure.word128OfBytesLE_leBytes128, word64_take_drop, word64_take0, word64_drop_k, Nat.add_zero]
              refine VDec.IR.IRReaches.conseq ?_
                (epilogue_163_raw_ok deps contracts ab hab
                  (fun rv => tailPost rv ∗ ptsToUninit (ab 0) 4064 ∗ AtomSep.emp) tailPost
                  (ptsToUninit selfPtr 928 ∗ Henc2 ∗ Huc2 ∗ MessageOwn msgPtr dqMsg msg ∗
                    m.Heap pCur3 slotsMid3 ∗ LogFilterOff pl dqLog logVal)
                  outPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  (word64OfBytesLE b400 0) (word64OfBytesLE bs456 72)
                  (word64OfBytesLE bs456 448) (word64OfBytesLE bs456 8) (word64OfBytesLE b480 0)
                  b432 b448 b496 b880
                  hout_bnd hb432 hb448 hb496 hb880 ?_)
              · simp only [BitVec.ofNat_eq_ofNat]
                have hlog_repack : ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ⊢ LogFilterOff pl dqLog logVal :=
                  pure_sepConj_intro_left hlog_le Entails.rfl
                sep_rw [hlog_repack]; sep_cancel
              · have hpack456 :
                    (ptsTo (outPtr + 8#64) .full bs456 ∗ Henc2 ∗ Huc2) ⊢
                      ChunkedCt2SampledOwn m.Block (outPtr + 8#64) .full { uc := uc2, sending_ct2 := enc2 } := by
                  dsimp only [ChunkedCt2SampledOwn]
                  rw [← hbs456_def, ptsTo_append (by omega)]
                  have h400 : BitVec.ofNat 64 bsEnc2.length = 0x190#64 := by rw [hbsEnc2]
                  rw [h400]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
                  refine pure_sepConj_intro_left (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 0x1c8) (by omega)) ?_
                  have hr1 := hrec_enc2 (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 400) (by omega))
                  have hr2 := hrec_uc2 (outPtr + 0x198#64) (add_ofNat_bound (ptr := outPtr) (n1 := 0x198) (n2 := 56) (by omega))
                  sep_rw [hr1, hr2]; sep_perm
                have hstate : ∀ (w0 w34 w35 w400 w480 : BitVec 64),
                    (ptsTo outPtr .full (epilogueStateBytes
                        w0 (word64OfBytesLE bs456 16) (BitVec.zeroExtend 64 12#32)
                        (word64OfBytesLE bs456 0) (word64OfBytesLE bs456 24) (word64OfBytesLE bs456 48)
                        (word64OfBytesLE bs456 96) (word64OfBytesLE bs456 120) w34 w35
                        (word128OfBytesLE bs456 32) (word128OfBytesLE bs456 56) (word128OfBytesLE bs456 80)
                        (word128OfBytesLE bs456 104) (word128OfBytesLE bs456 128) (word128OfBytesLE bs456 144)
                        (word128OfBytesLE bs456 160) (word128OfBytesLE bs456 176) (word128OfBytesLE bs456 192)
                        (word128OfBytesLE bs456 208) (word128OfBytesLE bs456 224) (word128OfBytesLE bs456 240)
                        (word128OfBytesLE bs456 256) (word128OfBytesLE bs456 272) (word128OfBytesLE bs456 288)
                        (word128OfBytesLE bs456 304) (word128OfBytesLE bs456 320) (word128OfBytesLE bs456 336)
                        (word128OfBytesLE bs456 352) (word128OfBytesLE bs456 368) (word128OfBytesLE bs456 384)
                        (word128OfBytesLE bs456 400) (word128OfBytesLE bs456 416) (word128OfBytesLE bs456 432)
                        w400 (word64OfBytesLE bs456 72) (word64OfBytesLE bs456 448)
                        (word64OfBytesLE bs456 8) w480 b448 b496 b880) ∗ Henc2 ∗ Huc2) ⊢
                    StatesOwn m.Block outPtr .full (.ct2Sampled { uc := uc2, sending_ct2 := enc2 }) := by
                  intro w0 w34 w35 w400 w480
                  set stBytes := epilogueStateBytes
                    w0 (word64OfBytesLE bs456 16) (BitVec.zeroExtend 64 12#32)
                    (word64OfBytesLE bs456 0) (word64OfBytesLE bs456 24) (word64OfBytesLE bs456 48)
                    (word64OfBytesLE bs456 96) (word64OfBytesLE bs456 120) w34 w35
                    (word128OfBytesLE bs456 32) (word128OfBytesLE bs456 56) (word128OfBytesLE bs456 80)
                    (word128OfBytesLE bs456 104) (word128OfBytesLE bs456 128) (word128OfBytesLE bs456 144)
                    (word128OfBytesLE bs456 160) (word128OfBytesLE bs456 176) (word128OfBytesLE bs456 192)
                    (word128OfBytesLE bs456 208) (word128OfBytesLE bs456 224) (word128OfBytesLE bs456 240)
                    (word128OfBytesLE bs456 256) (word128OfBytesLE bs456 272) (word128OfBytesLE bs456 288)
                    (word128OfBytesLE bs456 304) (word128OfBytesLE bs456 320) (word128OfBytesLE bs456 336)
                    (word128OfBytesLE bs456 352) (word128OfBytesLE bs456 368) (word128OfBytesLE bs456 384)
                    (word128OfBytesLE bs456 400) (word128OfBytesLE bs456 416) (word128OfBytesLE bs456 432)
                    w400 (word64OfBytesLE bs456 72) (word64OfBytesLE bs456 448)
                    (word64OfBytesLE bs456 8) w480 b448 b496 b880
                  have hst_len : stBytes.length = 928 :=
                    epilogueStateBytes_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                      hb448 hb496 hb880
                  have hst_pref : stBytes.take 464 = leBytes64 12#64 ++ bs456 := by
                    have h0 := epilogueStateBytes_take464_off 12#64 w0 w34 w35 w400 w480 bs456 b448 b496 b880 0 (by omega)
                    simp only [Nat.zero_add, List.drop_zero, List.take_of_length_le (by omega : bs456.length ≤ 456)] at h0
                    simpa [stBytes] using h0
                  refine pack_tagged_statesOwn m.Block outPtr 12#64 456
                    (.ct2Sampled { uc := uc2, sending_ct2 := enc2 }) stBytes bs456 (Henc2 ∗ Huc2)
                    hst_len (by omega) hbs456 hst_pref ?_
                  dsimp only [StatesOwn]
                  refine Entails.trans ?_ (sepExists_intro _ (List.drop (8 + 456) stBytes))
                  refine pure_sepConj_intro_left ⟨by omega, by simp [hst_len]⟩ ?_
                  have h464 : BitVec.ofNat 64 (8 + 456) = 0x1d0#64 := by decide
                  rw [h464]; sep_rw [hpack456]; sep_cancel
                have hst_goal := hstate u64_158 (word64OfBytesLE bsUc' 16) (word64OfBytesLE b0_142 0)
                  (word64OfBytesLE b400 0) (word64OfBytesLE b480 0)
                have hopt := pack_optEpochSecret_none m.Block (outPtr + 0x3a0#64) (word64OfBytesLE b0_142 0) b432
                  (add_ofNat_bound (ptr := outPtr) (n1 := 0x3a0) (n2 := 0x20) (by omega)) hb432
                refine Entails.trans ?_ (AtomSep.bupd_intro _)
                dsimp only [tailPost]; rw [hres_eq]; dsimp only [StatesRecvResultOwn]
                have hpa : physAvail - statesRecvPhysNeed deps contracts (.ct1Sampled s) ≤ pCur3 := by
                  rw [hct1_eq] at hpmid2; dsimp only [statesRecvPhysNeed]; omega
                have hsa : slotsAvail - statesRecvSlotsNeed deps contracts (.ct1Sampled s) ≤ slotsMid3 := by
                  dsimp only [statesRecvSlotsNeed]; omega
                refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pCur3))
                refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsMid3))
                refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hpa, hsa⟩ Entails.rfl))
                sep_rw [hst_goal, hopt]; sep_cancel

/-! ## 5. Top-Level Arm 7 Theorem (`arm_ct1Sampled_ok`) -/

/-- Reassemble `128`-byte `bsUc` stored into `base` as `[16×8]` by `blk 119`. -/
private theorem join_128_blk119 (base : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 128) :
    (ptsTo base .full (leBytes128 (word128OfBytesLE (List.take 16 (List.take 32 bs)) 0)) ∗
      ptsTo (base + 16#64) .full (leBytes128 (word128OfBytesLE (List.drop 16 (List.take 32 bs)) 0)) ∗
      ptsTo (base + 32#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.take 32 (List.drop 32 bs))) 0)) ∗
      ptsTo (base + 48#64) .full (leBytes128 (word128OfBytesLE (List.drop 16 (List.take 32 (List.drop 32 bs))) 0)) ∗
      ptsTo (base + 64#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.take 32 (List.drop 64 bs))) 0)) ∗
      ptsTo (base + 80#64) .full (leBytes128 (word128OfBytesLE (List.drop 16 (List.take 32 (List.drop 64 bs))) 0)) ∗
      ptsTo (base + 96#64) .full (leBytes128 (word128OfBytesLE (List.take 16 (List.drop 96 bs)) 0)) ∗
      ptsTo (base + 112#64) .full (leBytes128 (word128OfBytesLE (List.drop 16 (List.drop 96 bs)) 0))) ⊢
      ptsTo base .full bs := by
  have h16 : ∀ (l : List (BitVec 8)), l.length = 16 → leBytes128 (word128OfBytesLE l 0) = l := by
    intro l hl; rw [leBytes128_word128OfBytesLE_eq_readSlice l (off := 0) (by omega)]; simp [hl]
  have heq : ∀ off, off + 32 ≤ 128 →
      List.take 16 (List.take 32 (List.drop off bs)) = List.take 16 (List.drop off bs) ∧
      List.drop 16 (List.take 32 (List.drop off bs)) = List.take 16 (List.drop (off + 16) bs) := by
    intro off hoff
    constructor
    · simp [List.take_take]
    · simp [List.drop_take, List.drop_drop]
  rw [h16 _ (by simp [hbs]), h16 _ (by simp [hbs]), h16 _ (by simp [hbs]), h16 _ (by simp [hbs]),
      h16 _ (by simp [hbs]), h16 _ (by simp [hbs]), h16 _ (by simp [hbs]), h16 _ (by simp [hbs])]
  have h0a := heq 0 (by omega); have h32a := heq 32 (by omega); have h64a := heq 64 (by omega)
  simp only [List.drop_zero] at h0a
  rw [h0a.1, h0a.2, h32a.1, h32a.2, h64a.1, h64a.2]
  have h112 : List.drop 16 (List.drop 96 bs) = List.take 16 (List.drop 112 bs) := by
    rw [List.drop_drop, List.take_of_length_le (by simp [hbs])]
  rw [h112]
  have hjoin : ∀ (off n1 n2 : Nat), off + n1 + n2 ≤ 128 →
      (ptsTo (base + BitVec.ofNat 64 off) .full (List.take n1 (List.drop off bs)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + n1)) .full (List.take n2 (List.drop (off + n1) bs))) ⊢
      ptsTo (base + BitVec.ofNat 64 off) .full (List.take (n1 + n2) (List.drop off bs)) := by
    intro off n1 n2 hle
    have h1 := ptsTo_append (addr := base + BitVec.ofNat 64 off) (dq := .full)
      (bs1 := List.take n1 (List.drop off bs)) (bs2 := List.take n2 (List.drop (off + n1) bs))
      (by simp [hbs]; omega)
    rw [slice_append_contig bs rfl (by omega)] at h1
    have hlen1 : (List.take n1 (List.drop off bs)).length = n1 := by simp [hbs]; omega
    rw [hlen1, BitVec.add_assoc, ← BitVec.ofNat_add] at h1
    exact Entails.of_eq h1.symm
  have ha0 : base = base + BitVec.ofNat 64 0 := (BitVec.add_zero base).symm
  have h01 := hjoin 0 16 16 (by omega); have h02 := hjoin 0 32 16 (by omega)
  have h03 := hjoin 0 48 16 (by omega); have h04 := hjoin 0 64 16 (by omega)
  have h05 := hjoin 0 80 16 (by omega); have h06 := hjoin 0 96 16 (by omega)
  have h07 := hjoin 0 112 16 (by omega)
  rw [← ha0] at h01 h02 h03 h04 h05 h06 h07
  simp only [List.drop_zero, List.take_of_length_le (by omega : bs.length ≤ 128)] at h01 h07
  sep_rw [h01, h02, h03, h04, h05, h06, h07]
  exact Entails.rfl

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 2000 in
/-- Arm 7 (`Ct1Sampled`): `States::recv` via VDec (`blk 28`). -/
theorem arm_ct1Sampled_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled
      spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (hwf : StatesWf (.ct1Sampled s)) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.ct1Sampled s) msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.ct1Sampled s))
        (statesRecvSlotsNeed deps contracts (.ct1Sampled s))
        (statesRecvStackNeed deps contracts)) := by
  refine statesRecv_lift_spec_mod16 deps contracts hctx hpl _ rfl (fun _ => rfl) (fun _ _ => rfl) ?_
  intro ab x0 x1 x2 v2 v3 hab h16
  dsimp only [statesRecvSpec]
  ir_pure_left ⟨hx0, hx1, hx2, hout_nn, hout_al, hout_bnd, hself_nn, hself_al, hself_bnd,
    hmsg_nn, hmsg_al, hmsg_bnd, hnp, hphys, hslots⟩
  subst x0 x1 x2
  have ⟨hab_nn, hab_al, hab_va⟩ := hab 0 4064 rfl
  have hab_bnd : (ab 0).toNat + 4064 ≤ 2 ^ 64 := by
    have : Arm64.USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    omega
  have hab_ab : ∀ off n : Nat, off + n ≤ 4064 → (ab 0 + BitVec.ofNat 64 off).toNat + n ≤ 2 ^ 64 :=
    fun off n hle => add_ofNat_bound (ptr := ab 0) (n1 := off) (n2 := n) (by omega)
  have hab_al8 : ∀ off : Nat, off % 8 = 0 → off < 4064 → (ab 0 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
    intro off h8 hle
    have hlt1 : off < 2 ^ 64 := by omega
    have hlt2 : (ab 0).toNat + off < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]; omega
  -- Unpack `StatesOwn (.ct1Sampled s)` into `(bsEnc, Henc)`, `(bsUc, Huc)`, `(bsDec, Hdec)`
  dsimp only [StatesOwn]
  ir_pure_left _
  ir_sep_apply (open_polyEncoderTag64Own m.Block s.sending_ct1 selfPtr)
  ir_exists bsEnc; ir_exists Henc; ir_exists encTag
  ir_pure_left ⟨hbsEnc, hw0_enc, htag_match, henc_tag, hrec_enc⟩
  ir_sep_apply (open_unchunkedCt1SentOwn m.Block s.uc (selfPtr + 0x190#64))
  ir_exists bsUc; ir_exists Huc
  ir_pure_left ⟨hbsUc, _, hepoch_uc, hrec_uc⟩
  ir_sep_apply (relocatable_polyDecoderOwn m.Block s.receiving_ek (selfPtr + 0x210#64)
    (add_ofNat_bound (ptr := selfPtr) (n1 := 0x210) (n2 := 400) (by omega)))
  ir_exists bsDec; ir_exists Hdec
  ir_pure_left ⟨hbsDec, hrec_dec⟩
  -- `blk 0`: jump-table dispatch (`encTag ∈ {0, 1}` → index `7` → `231#64` → `blk 28`)
  have hjt : (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs).symAddr 23 =
      pl.atomAddr statesRecvJtAtom.id := BitVec.add_zero _
  have hw0_load : word64OfBytesLE (List.take 8 bsEnc) 0 = encTag := by
    rw [← hw0_enc, ← VDec.IR.word64OfBytesLE_readSlice (List.take 8 bsEnc) 0,
        ← VDec.IR.word64OfBytesLE_readSlice bsEnc 0]
    simp [AtomSep.Pure.readSlice, List.take_take]
  have hidx7 :
      (if Arm64.ConditionHolds .HI (subPState encTag 1#64) = true then
        encTag - 2#64 else BitVec.zeroExtend 64 7#32) = 7#64 := by
    rcases henc_tag with rfl | rfl <;> decide
  ir_enter
  ir_steps
  rw [hw0_load, hidx7]
  ir_load16_u32_slice_dq .discarded, (pl.atomAddr statesRecvJtAtom.id), 7, statesRecvJtAtom.bytes,
    (by dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; rw [hjt]; congr 1),
    (by rw [statesRecvJtAtom_bytes_len]; omega)
  rw [statesRecvJtAtom_entry_eq 7 (by omega)]
  ir_switch (231#64)
  -- `blk 28`: load `s.uc.epoch` (`selfPtr + 0x208`) and `msg.epoch` (`msgPtr`), compare
  ir_sep_rw [messageOwn_eq_split msgPtr dqMsg msg]
  ir_pure_left _
  ir_enter
  ir_steps_all
  rw [hepoch_uc]
  have hord := rustOrd64_eval msg.epoch s.uc.epoch
  simp only [AtomSep.logicalPState, hord]
  -- Shared closure for unchanged return via `blk 114` (`msg.epoch < s.uc.epoch`) or `blk 127` (other payload)
  have hunchanged : ∀ (bid : Nat), (bid = 114 ∨ bid = 127) →
      ∀ (tailPost : List Val → SepProp)
      (hr : States.recv K (.ct1Sampled s) msg = .ok { key := none, state := .ct1Sampled s }),
      IRReaches spqrStatesRecvIR (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
        (fun _ =>
          (∃ₛ physAfter slotsAfter,
            ⌜physAvail - statesRecvPhysNeed deps contracts (.ct1Sampled s) ≤ physAfter ∧
              slotsAvail - statesRecvSlotsNeed deps contracts (.ct1Sampled s) ≤ slotsAfter⌝ ∗
            StatesRecvResultOwn m.Block outPtr .full (States.recv K (.ct1Sampled s) msg) ∗
            ptsToUninit selfPtr 928 ∗ MessageOwn msgPtr dqMsg msg ∗
            m.Heap physAfter slotsAfter ∗ LogFilterOff pl dqLog logVal) ∗
          ptsToUninit (ab 0) 4064 ∗ AtomSep.emp)
        bid
        [.i64 selfPtr, .i64 (selfPtr + 0x108#64), .i64 outPtr, .i64 encTag]
        (ptsToUninit outPtr 960 ∗
          ptsTo selfPtr .full bsEnc ∗ Henc ∗
          ptsTo (selfPtr + 0x190#64) .full bsUc ∗ Huc ∗
          ptsTo (selfPtr + 0x210#64) .full bsDec ∗ Hdec ∗
          MessageOwn msgPtr dqMsg msg ∗
          ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
          m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗
          ptsToUninit (ab 0) 4064)
        (tailPost := tailPost) := by
    intro bid hbid tailPost hr
    rw [hr]
    have hjoin928 :
        (ptsTo selfPtr .full bsEnc ∗ ptsTo (selfPtr + 0x190#64) .full bsUc ∗ ptsTo (selfPtr + 0x210#64) .full bsDec) ⊢
        ptsTo selfPtr .full (bsEnc ++ (bsUc ++ bsDec)) := by
      have h1 := join_ptsTo_pair (selfPtr + 0x190#64) .full bsUc bsDec 128 hbsUc (by omega)
      have h2 := join_ptsTo_pair selfPtr .full bsEnc (bsUc ++ bsDec) 400 hbsEnc (by simp [hbsEnc, hbsUc, hbsDec])
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1
      exact Entails.trans (by sep_perm : _ ⊢ ptsTo selfPtr .full bsEnc ∗
          (ptsTo (selfPtr + 0x190#64) .full bsUc ∗ ptsTo (selfPtr + 0x210#64) .full bsDec))
        (Entails.trans (sepConj_mono_right _ h1) h2)
    ir_sep_apply hjoin928
    generalize hbs928_def : bsEnc ++ (bsUc ++ bsDec) = bs928
    have hbs928 : bs928.length = 928 := by rw [← hbs928_def]; simp [hbsEnc, hbsUc, hbsDec]
    have hsp928 := ptsTo_split_at selfPtr .full bs928 512 (by omega) (by omega)
    have hsp416 := ptsTo_split_at (selfPtr + 512#64) .full (List.drop 512 bs928) 376 (by simp [hbs928]) (by simp [hbs928])
    simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop] at hsp416
    -- Note: `blk 114` and `blk 127` both do `memcpy(ab 0 + 496, selfPtr + 512, 376)` and jump to `blk 128`!
    have hrun : ∀ (b : Nat), (b = 114 ∨ b = 127) →
        IRReaches spqrStatesRecvIR (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
          (fun _ =>
            (∃ₛ physAfter slotsAfter,
              ⌜physAvail - statesRecvPhysNeed deps contracts (.ct1Sampled s) ≤ physAfter ∧
                slotsAvail - statesRecvSlotsNeed deps contracts (.ct1Sampled s) ≤ slotsAfter⌝ ∗
              StatesRecvResultOwn m.Block outPtr .full (.ok { key := none, state := .ct1Sampled s }) ∗
              ptsToUninit selfPtr 928 ∗ MessageOwn msgPtr dqMsg msg ∗
              m.Heap physAfter slotsAfter ∗ LogFilterOff pl dqLog logVal) ∗
            ptsToUninit (ab 0) 4064 ∗ AtomSep.emp)
          b
          [.i64 selfPtr, .i64 (selfPtr + 0x108#64), .i64 outPtr, .i64 encTag]
          (ptsToUninit outPtr 960 ∗ ptsTo selfPtr .full bs928 ∗
            Henc ∗ Huc ∗ Hdec ∗ MessageOwn msgPtr dqMsg msg ∗
            ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
            m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗
            ptsToUninit (ab 0) 4064)
          (tailPost := tailPost) := by
      intro b hb
      rcases hb with rfl | rfl <;>
      · ir_enter
        ir_alloca_split (ab 0) [8, 8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
          16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 8, 8, 8, 8, 64, 376, 8, 16, 3168]
        ir_sep_apply hsp928
        ir_sep_apply hsp416
        ir_steps
        ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full (List.take 376 (List.drop 512 bs928)))) with _rvMcU
        rotate_left 1
        · exact ⟨.full, List.take 376 (List.drop 512 bs928), rfl⟩
        · exact ⟨by simp [hbs928], hab_ab 496 376 (by omega),
            add_ofNat_bound (ptr := selfPtr) (n1 := 512) (n2 := 376) (by omega)⟩
        ir_pure_left _
        simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
        ir_steps_all
        ir_alloca_reclaim selfPtr 928 [512, 376, 40]
        ir_alloca_reclaim (ab 0) 208 [8, 8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
        ir_alloca_reclaim (ab 0 + 208#64) 192 [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
        ir_alloca_reclaim (ab 0) 400 [208, 192]
        conv => arg 6; simp +zetaDelta only [AtomSep.Pure.word128OfBytesLE_leBytes128, VDec.IR.evalSimdThreeSameVal_orr_self, BitVec.zero_or]
        have hw0_928 : encTag = word64OfBytesLE bs928 0 := by
          rw [← hw0_enc, ← hbs928_def]
          exact (word64OfBytesLE_append_left bsEnc (bsUc ++ bsDec) 0 (by omega)).symm
        rw [hw0_928]
        rw [← hbs928_def]
        refine VDec.IR.IRReaches.conseq ?_
          (ct1Sampled_blk128_ok deps contracts ab hab _ tailPost
            (ptsToUninit selfPtr 928 ∗ MessageOwn msgPtr dqMsg msg ∗
              ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
              m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal)
            outPtr s bsEnc bsUc bsDec Henc Huc Hdec hout_bnd hbsEnc hbsUc hbsDec hrec_enc hrec_uc hrec_dec ?_)
        · sep_cancel
        · refine Entails.trans ?_ (AtomSep.bupd_intro _)
          dsimp only [StatesRecvResultOwn]
          refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physAvail))
          refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsAvail))
          refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩ Entails.rfl))
          sep_rw [ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
          sep_cancel
    exact VDec.IR.IRReaches.conseq (by sep_perm) (hrun bid hbid)
  -- Shared closure for `blk 119` (`.ek chunk` with `ack = false` or `.ekCt1Ack chunk` with `ack = true`)
  have hblk119 : ∀ (ack : Bool) (chunk : spqrPolyApi.Chunk) (p0 p1 : List (BitVec 8))
      (heq_ep : msg.epoch = s.uc.epoch)
      (hpay : msg.payload = if ack then .ekCt1Ack chunk else .ek chunk)
      (hp0 : p0.length = 1) (hp1 : p1.length = 4),
      IRReaches spqrStatesRecvIR (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
        (fun _ =>
          (∃ₛ physAfter slotsAfter,
            ⌜physAvail - statesRecvPhysNeed deps contracts (.ct1Sampled s) ≤ physAfter ∧
              slotsAvail - statesRecvSlotsNeed deps contracts (.ct1Sampled s) ≤ slotsAfter⌝ ∗
            StatesRecvResultOwn m.Block outPtr .full (States.recv K (.ct1Sampled s) msg) ∗
            ptsToUninit selfPtr 928 ∗ MessageOwn msgPtr dqMsg msg ∗
            m.Heap physAfter slotsAfter ∗ LogFilterOff pl dqLog logVal) ∗
          ptsToUninit (ab 0) 4064 ∗ AtomSep.emp)
        119
        [.i64 selfPtr, .i64 msgPtr, .i64 (if ack then 1#64 else 0#64), .i64 msg.epoch,
         .i64 (selfPtr + 0x108#64), .i64 outPtr, .i64 encTag]
        (ptsToUninit outPtr 960 ∗
          ptsTo selfPtr .full bsEnc ∗ Henc ∗
          ptsTo (selfPtr + 0x190#64) .full bsUc ∗ Huc ∗
          ptsTo (selfPtr + 0x210#64) .full bsDec ∗ Hdec ∗
          ptsToU64 msgPtr dqMsg msg.epoch ∗
          ptsToU8 (msgPtr + 8#64) dqMsg (if ack then 3#8 else 2#8) ∗
          ptsTo (msgPtr + 9#64) dqMsg p0 ∗
          ChunkOwn (msgPtr + 0x0a#64) dqMsg chunk ∗
          ptsTo (msgPtr + 0x2c#64) dqMsg p1 ∗
          ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
          m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗
          ptsToUninit (ab 0) 4064)
        (tailPost := fun _ =>
          ∃ₛ physAfter slotsAfter,
            ⌜physAvail - statesRecvPhysNeed deps contracts (.ct1Sampled s) ≤ physAfter ∧
              slotsAvail - statesRecvSlotsNeed deps contracts (.ct1Sampled s) ≤ slotsAfter⌝ ∗
            StatesRecvResultOwn m.Block outPtr .full (States.recv K (.ct1Sampled s) msg) ∗
            ptsToUninit selfPtr 928 ∗ MessageOwn msgPtr dqMsg msg ∗
            m.Heap physAfter slotsAfter ∗ LogFilterOff pl dqLog logVal) := by
    intro ack chunk p0 p1 heq_ep hpay hp0 hp1
    -- Unfold `States.recv` on `.ct1Sampled s` with `msg.epoch = s.uc.epoch` and `msg.payload`
    have hrecv_unfold :
        States.recv K (.ct1Sampled s) msg =
          match spqrPolyApi.add_chunk s.receiving_ek chunk with
          | .error p => .error (.panic (.spqr p))
          | .ok dec' =>
            match spqrPolyApi.decoded_message dec' with
            | .error p => .error (.panic (.spqr p))
            | .ok none =>
              if ack then .ok { key := none, state := .ct1Acknowledged { uc := s.uc, receiving_ek := dec' } }
              else .ok { key := none, state := .ct1Sampled { uc := s.uc, sending_ct1 := s.sending_ct1, receiving_ek := dec' } }
            | .ok (some ek) =>
              match s.uc.recv_ek K msg.epoch ek with
              | .error e => .error e
              | .ok uc' =>
                if ack then
                  match uc'.send_ct2 K with
                  | .error p => .error (.panic p)
                  | .ok (uc2, ct2, mac) =>
                    match CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.send_ct2_encoder spqrPolyApi ct2 mac with
                    | .error p => .error (.panic p)
                    | .ok enc2 => .ok { key := none, state := .ct2Sampled { uc := uc2, sending_ct2 := enc2 } }
                else .ok { key := none, state := .ekReceivedCt1Sampled { uc := uc', sending_ct1 := s.sending_ct1 } } := by
      have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by rw [heq_ep]; exact BitVec.lt_irrefl _
      have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq_ep]; exact BitVec.lt_irrefl _
      unfold States.recv CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.recv_ek_chunk
      dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.epoch]
      simp only [hgt_f, hlt_f, hpay, ↓reduceIte]
      cases ack <;>
      · cases h1 : spqrPolyApi.add_chunk s.receiving_ek chunk with
        | error p =>
          simp [h1, Bind.bind, Except.bind, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
            CryptoVerification.LibsignalSpqrV1.ToStatesPanic.toStatesPanic]
        | ok dec' =>
          cases h2 : spqrPolyApi.decoded_message dec' with
          | error p =>
            simp [h1, h2, Bind.bind, Except.bind, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
              CryptoVerification.LibsignalSpqrV1.ToStatesPanic.toStatesPanic]
          | ok o =>
            cases o with
            | none =>
              simp [h1, h2, Bind.bind, Except.bind, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic]
            | some ek =>
              cases h3 : s.uc.recv_ek K msg.epoch ek with
              | error e =>
                simp [h1, h2, h3, Bind.bind, Except.bind, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic]
              | ok uc' =>
                first
                | (simp [h1, h2, h3, Bind.bind, Except.bind, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic]; done)
                | (cases h4 : CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived.send_ct2 K uc' with
                  | error p =>
                    simp [h1, h2, h3, h4, Bind.bind, Except.bind, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
                      CryptoVerification.LibsignalSpqrV1.ToStatesPanic.toStatesPanic]
                  | ok v =>
                    rcases v with ⟨uc2, ct2, mac⟩
                    cases h5 : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.send_ct2_encoder spqrPolyApi ct2 mac with
                    | error p =>
                      simp [h1, h2, h3, h4, h5, Bind.bind, Except.bind, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
                        CryptoVerification.LibsignalSpqrV1.ToStatesPanic.toStatesPanic]
                    | ok enc2 =>
                      simp [h1, h2, h3, h4, h5, Bind.bind, Except.bind, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic])
    have hnp_u := hnp
    rw [hrecv_unfold] at hnp_u
    cases hadd : spqrPolyApi.add_chunk s.receiving_ek chunk with
    | error p =>
      rw [hadd] at hnp_u
      simp [CryptoVerification.LibsignalSpqrV1.StatesResult.isPanic,
        CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hnp_u
    | ok dec' =>
      rw [hadd] at hnp_u hrecv_unfold
      dsimp only at hnp_u hrecv_unfold
      cases hdec_msg : spqrPolyApi.decoded_message dec' with
      | error p =>
        rw [hdec_msg] at hnp_u
        simp [CryptoVerification.LibsignalSpqrV1.StatesResult.isPanic,
          CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hnp_u
      | ok optMsg =>
        rw [hdec_msg] at hnp_u hrecv_unfold
        -- `blk 119`: copy `s.uc` (`3616..3744`), `memcpy(2672, selfPtr+0x210, 400)`, `call 2` (`add_chunk`), `call 1` (`decoded_message`)
        ir_enter
        ir_alloca_split (ab 0) [2672, 400, 544, 16, 16, 16, 16, 16, 16, 16, 16, 8, 24, 288]
        ir_steps
        -- `call 3`: `memcpy(ab 0 + 2672, selfPtr + 0x210, 400)`
        ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full bsDec)) with _rvMc119
        rotate_left 1
        · exact ⟨.full, bsDec, rfl⟩
        · exact ⟨by simp [hbsDec], hab_ab 2672 400 (by omega),
            add_ofNat_bound (ptr := selfPtr) (n1 := 0x210) (n2 := 400) (by omega)⟩
        ir_pure_left _
        -- Re-pack `PolyDecoderOwn` at `ab 0 + 2672` for `call 2`
        ir_sep_apply (hrec_dec (ab 0 + 2672#64) (hab_ab 2672 400 (by omega)))
        ir_steps
        -- `call 2`: `polyDecoderAddChunkCallSpec`
        have hpn_add : deps.addChunkPhysNeed ≤ physAvail := by dsimp only [statesRecvPhysNeed] at hphys; omega
        have hsln_add : deps.addChunkSlotsNeed ≤ slotsAvail := by dsimp only [statesRecvSlotsNeed] at hslots; omega
        have hadd' : PolyDecoder.addChunk s.receiving_ek chunk = .ok dec' := by
          dsimp only [spqrPolyApi] at hadd
          cases h : PolyDecoder.addChunk s.receiving_ek chunk <;> simp [Except.mapError, h] at hadd
          exact congrArg Except.ok (Except.ok.inj hadd)
        have hdec_msg' : PolyDecoder.decodedMessage dec' = .ok optMsg := by
          dsimp only [spqrPolyApi] at hdec_msg
          cases h : PolyDecoder.decodedMessage dec' <;> simp [Except.mapError, h] at hdec_msg
          exact congrArg Except.ok hdec_msg
        ir_call (abiCallSpec 2 0 (polyDecoderAddChunkCallSpec m.Heap m.Block (ab 0 + 2672#64) (msgPtr + 0x0a#64) dqMsg
          s.receiving_ek dec' chunk physAvail slotsAvail deps.addChunkPhysNeed deps.addChunkSlotsNeed deps.addChunkSN))
        rotate_left 1
        · exact ⟨ab 0 + 2672#64, msgPtr + 0x0a#64, dqMsg, s.receiving_ek, dec', chunk, physAvail, slotsAvail, rfl⟩
        · exact ⟨rfl, rfl, hadd', hwf.1,
            hab_al8 2672 (by decide) (by omega), hab_ab 2672 0x190 (by omega),
            add_ofNat_bound (ptr := msgPtr) (n1 := 10) (n2 := 34) (by omega), hpn_add, hsln_add⟩
        ir_exists physMid1; ir_exists slotsMid1
        ir_pure_left ⟨hpmid1, hsmid1, hwf_dec', hpts_eq⟩
        ir_steps
        -- `call 1`: `polyDecoderDecodedMsgCallSpec` (self `ab 0 + 2672`, sret `ab 0 + 3752`)
        have hpn_dec : deps.decodedMsgPhysNeed dec'.ptsNeeded ≤ physMid1 := by
          rw [hpts_eq]; dsimp only [statesRecvPhysNeed] at hphys; omega
        have hsln_dec : deps.decodedMsgSlotsNeed dec'.ptsNeeded ≤ slotsMid1 := by
          rw [hpts_eq]; dsimp only [statesRecvSlotsNeed] at hslots; omega
        ir_call (abiCallSpecSret 1 0 (polyDecoderDecodedMsgCallSpec m.Heap m.Block (ab 0 + 2672#64) (ab 0 + 3752#64) .full
          dec' optMsg physMid1 slotsMid1 (deps.decodedMsgPhysNeed dec'.ptsNeeded)
          (deps.decodedMsgSlotsNeed dec'.ptsNeeded) deps.decodedMsgSN))
        rotate_left 1
        · exact ⟨ab 0 + 2672#64, ab 0 + 3752#64, .full, dec', optMsg, physMid1, slotsMid1, rfl⟩
        · exact ⟨rfl, rfl, hdec_msg', ⟨hwf_dec', hpts_eq ▸ hwf.2⟩,
            hab_al8 2672 (by decide) (by omega), hab_ab 2672 0x190 (by omega),
            hab_al8 3752 (by decide) (by omega), hab_ab 3752 24 (by omega), hpn_dec, hsln_dec⟩
        ir_exists physMid2; ir_exists slotsMid2
        ir_pure_left ⟨hpmid2, hsmid2⟩
        -- Re-pack `MessageOwn msgPtr dqMsg msg`
        have hmsg_repack :
            (ptsToU64 msgPtr dqMsg msg.epoch ∗
              ptsToU8 (msgPtr + 8#64) dqMsg (if ack then 3#8 else 2#8) ∗
              ptsTo (msgPtr + 9#64) dqMsg p0 ∗
              ChunkOwn (msgPtr + 0x0a#64) dqMsg chunk ∗
              ptsTo (msgPtr + 0x2c#64) dqMsg p1) ⊢
            MessageOwn msgPtr dqMsg msg := by
          refine Entails.trans ?_ (messageOwn_of_split msgPtr dqMsg msg hmsg_bnd)
          rw [hpay]
          cases ack <;>
          · dsimp only [MessagePayloadOwn, ↓reduceIte]
            refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ p0))
            refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ p1))
            refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hp0, hp1⟩ Entails.rfl))
            sep_cancel
        ir_sep_apply hmsg_repack
        ir_sep_apply (ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes)
        -- Branch on `optMsg` (`none` → `blk 129`, `some ek` → `blk 120`)
        cases optMsg with
        | none =>
          dsimp only [SpqrOptByteVecOwn]
          ir_exists optTail16; ir_pure_left ⟨_, hoptTail16⟩
          ir_steps
          refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
          -- `blk 129`: open `PolyDecoderOwn dec'` at `ab 0 + 2672`, reclaim `ab 0 + 3072..4064` & `selfPtr + 0x210`
          ir_sep_apply (relocatable_polyDecoderOwn m.Block dec' (ab 0 + 2672#64) (hab_ab 2672 400 (by omega)))
          ir_exists bsDec'; ir_exists Hdec'; ir_pure_left ⟨hbsDec', hrec_dec'⟩
          ir_alloca_reclaim (selfPtr + 0x210#64) 400 [400]
          ir_alloca_reclaim (ab 0 + 3072#64) 992 [544, 16, 16, 16, 16, 16, 16, 16, 16, 8, 8, 16, 288]
          have hpm : physAvail - statesRecvPhysNeed deps contracts (.ct1Sampled s) ≤ physMid2 := by
            rw [hpts_eq] at hpmid2; dsimp only [statesRecvPhysNeed]; omega
          have hsm : slotsAvail - statesRecvSlotsNeed deps contracts (.ct1Sampled s) ≤ slotsMid2 := by
            rw [hpts_eq] at hsmid2; dsimp only [statesRecvSlotsNeed]; omega
          have hres129 := ct1Sampled_blk129_none_ok deps contracts ab hab h16 outPtr selfPtr msgPtr dqMsg dqLog logVal
            s dec' ack encTag bsEnc bsUc bsDec' Henc Huc Hdec' msg physAvail slotsAvail physMid2 slotsMid2
            hout_bnd hself_bnd hbsEnc hbsUc hbsDec' hw0_enc henc_tag hrec_enc hrec_uc hrec_dec' hpm hsm
          have hreq : States.recv K (.ct1Sampled s) msg =
              .ok { key := none, state := if ack then .ct1Acknowledged { uc := s.uc, receiving_ek := dec' }
                                          else .ct1Sampled { uc := s.uc, sending_ct1 := s.sending_ct1, receiving_ek := dec' } } := by
            rw [hrecv_unfold]; cases ack <;> rfl
          rw [hreq]
          exact VDec.IR.IRReaches.conseq (by sep_perm) hres129
        | some ek =>
          dsimp only [SpqrOptByteVecOwn]
          ir_sep_apply (spqrByteVecOwn_unpack m.Block (ab 0 + 3752#64) ek)
          ir_exists ekCap; ir_exists ekPtr; ir_pure_left ⟨hek_bnd, hek_le, hek_cap, hek_nn, hek_cap63⟩
          ir_steps
          have hneq0 := addPState_eq_false_of_lt63 (BitVec.ofNat 64 ekCap) (k := 1#64)
            (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hek_cap) (by decide) (by decide)
          refine ⟨fun h => absurd h (by rw [hneq0]; decide), fun _ => ?_⟩
          -- Re-pack `SpqrByteVecOwn` at `3752`, `UnchunkedCt1SentOwn` at `3616`, `PolyEncoderTag64Own` at `selfPtr`
          have hek_repack :
              (ptsToU64 (ab 0 + 3752#64) .full (BitVec.ofNat 64 ekCap) ∗
                ptsToU64 (ab 0 + 3752#64 + 8#64) .full ekPtr ∗
                ptsToU64 (ab 0 + 3752#64 + 16#64) .full (BitVec.ofNat 64 ek.length) ∗
                ptsTo ekPtr .full ek ∗ ByteVecTail m.Block ekCap ekPtr ek.length) ⊢
              SpqrByteVecOwn m.Block (ab 0 + 3752#64) .full ek := by
            dsimp only [SpqrByteVecOwn, LibsignalBinary.Proofs.Spqr.Defs.SpqrByteVecOwn]
            refine Entails.trans ?_ (sepExists_intro _ ekCap)
            refine Entails.trans ?_ (sepExists_intro _ ekPtr)
            refine pure_sepConj_intro_left ⟨hek_bnd, hek_le, hek_cap, hek_nn, hek_cap63⟩ ?_
            dsimp only [ByteVecTail]
            by_cases hcap0 : ekCap = 0
            · subst hcap0
              have hek0 : ek = [] := List.eq_nil_of_length_eq_zero (by omega)
              simp only [hek0, ↓reduceIte, AtomSep.ptsTo_nil]; sep_cancel
            · simp only [hcap0, ↓reduceIte]; sep_cancel
          ir_sep_apply hek_repack
          have hj119 := join_128_blk119 (ab 0 + 3616#64) bsUc hbsUc
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at hj119
          ir_sep_apply hj119
          ir_sep_apply (hrec_uc (ab 0 + 3616#64) (hab_ab 3616 128 (by omega)))
          ir_sep_apply (hrec_enc selfPtr (by omega))
          ir_alloca_reclaim (selfPtr + 0x190#64) 528 [128, 400]
          have hpm : physAvail - (deps.addChunkPhysNeed + deps.decodedMsgPhysNeed s.receiving_ek.ptsNeeded) ≤ physMid2 := by
            rw [hpts_eq] at hpmid2; omega
          have hsm : slotsAvail - (deps.addChunkSlotsNeed + deps.decodedMsgSlotsNeed s.receiving_ek.ptsNeeded) ≤ slotsMid2 := by
            rw [hpts_eq] at hsmid2; omega
          exact VDec.IR.IRReaches.conseq (by sep_perm)
            (ct1Sampled_blk120_some_ok deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
              s dec' ek ack encTag msg physAvail slotsAvail physMid2 slotsMid2
              hout_bnd hself_bnd hphys hslots hpm hsm hnp hrecv_unfold htag_match.symm)
  -- Dispatch on `msg.epoch` vs `s.uc.epoch`
  by_cases heq : msg.epoch = s.uc.epoch
  · -- `msg.epoch = s.uc.epoch` → `blk 93`
    have hcmp_eq :
        (if msg.epoch.toNat < s.uc.epoch.toNat then 255#32
         else if msg.epoch = s.uc.epoch then 0#32 else 1#32) = 0#32 := by rw [heq]; simp
    rw [hcmp_eq]
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    cases hpay : msg.payload with
    | ek chunk =>
      dsimp only [MessagePayloadOwn]; ir_exists p0; ir_exists p1; ir_pure_left ⟨hp0, hp1⟩
      ir_enter; ir_steps
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      ir_enter
      exact VDec.IR.IRReaches.conseq (by sep_perm) (hblk119 false chunk p0 p1 heq hpay hp0 hp1)
    | ekCt1Ack chunk =>
      dsimp only [MessagePayloadOwn]; ir_exists p0; ir_exists p1; ir_pure_left ⟨hp0, hp1⟩
      ir_enter; ir_steps
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      ir_enter
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      ir_enter
      exact VDec.IR.IRReaches.conseq (by sep_perm) (hblk119 true chunk p0 p1 heq hpay hp0 hp1)
    | none | hdr _ | ct1 _ | ct1Ack _ | ct2 _ =>
      have hms := messageOwn_of_split msgPtr dqMsg msg hmsg_bnd
      rw [hpay] at hms
      ir_sep_apply hms
      ir_sep_apply (messageOwn_open_tag_ne msgPtr dqMsg msg (fun t => t ≠ 2#8 ∧ t ≠ 3#8)
        (by rw [hpay]; exact ⟨by decide, by decide⟩))
      ir_exists mtag; ir_exists mrest; ir_pure_left ⟨⟨hmtag_ne2, hmtag_ne3⟩, hmtag_close⟩
      ir_enter; ir_steps
      have hne2 : Arm64.ConditionHolds .EQ (subPState (BitVec.zeroExtend 32 mtag) 2#32) = false := by
        have := subPState_u8_ne_true mtag 2#8 hmtag_ne2
        revert this; cases h : (subPState (BitVec.zeroExtend 32 mtag) 2#32).z <;> simp [Arm64.ConditionHolds]
      refine ⟨fun h => absurd h (by rw [hne2]; decide), fun _ => ?_⟩
      ir_enter
      have hne3 : Arm64.ConditionHolds .NE (subPState (BitVec.zeroExtend 32 mtag) 3#32) = true :=
        subPState_u8_ne_true mtag 3#8 hmtag_ne3
      have htr : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 mtag)) =
          BitVec.zeroExtend 32 mtag := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.truncate, BitVec.zeroExtend]
      refine ⟨fun _ => ?_, fun h => absurd h (by rw [htr, hne3]; decide)⟩
      ir_sep_apply hmtag_close
      have hr : States.recv K (.ct1Sampled s) msg = .ok { key := none, state := .ct1Sampled s } := by
        have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
        have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
        unfold States.recv; dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.epoch]
        simp only [hgt_f, hlt_f, hpay, ↓reduceIte]
      exact VDec.IR.IRReaches.conseq (by sep_perm) (hunchanged 127 (Or.inr rfl) _ hr)
  · -- `msg.epoch ≠ s.uc.epoch` → `blk 29`
    by_cases hlt : msg.epoch.toNat < s.uc.epoch.toNat
    · -- `msg.epoch < s.uc.epoch` → `blk 29 → blk 114 → blk 128 → blk 163`
      have hcmp_lt :
          (if msg.epoch.toNat < s.uc.epoch.toNat then 255#32
           else if msg.epoch = s.uc.epoch then 0#32 else 1#32) = 255#32 := by simp [hlt]
      rw [hcmp_lt]
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      ir_sep_apply (messageOwn_of_split msgPtr dqMsg msg hmsg_bnd)
      ir_enter
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      have hr : States.recv K (.ct1Sampled s) msg = .ok { key := none, state := .ct1Sampled s } := by
        have hlt_bv : msg.epoch < s.uc.epoch := by simp [BitVec.lt_def, hlt]
        have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by simp [BitVec.lt_def]; omega
        unfold States.recv; dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.epoch]
        simp only [hgt_f, hlt_bv, ↓reduceIte]
      exact VDec.IR.IRReaches.conseq (by sep_perm) (hunchanged 114 (Or.inl rfl) _ hr)
    · -- `msg.epoch > s.uc.epoch` → `blk 29 → blk 30..40 → tailCall 4`
      have hcmp_gt :
          (if msg.epoch.toNat < s.uc.epoch.toNat then 255#32
           else if msg.epoch = s.uc.epoch then 0#32 else 1#32) = 1#32 := by simp [hlt, heq]
      rw [hcmp_gt]
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      ir_sep_apply (messageOwn_of_split msgPtr dqMsg msg hmsg_bnd)
      ir_enter
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      have hgt_bv : msg.epoch > s.uc.epoch := by
        have hne_nat : msg.epoch.toNat ≠ s.uc.epoch.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
        simp [BitVec.lt_def]; omega
      have hr : States.recv K (.ct1Sampled s) msg = .error (.err (.epochOutOfRange msg.epoch)) := by
        unfold States.recv; dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.epoch]
        simp only [hgt_bv, ↓reduceIte]
      rw [hr]
      have hself_repack :
          (ptsTo selfPtr .full bsEnc ∗ Henc ∗
            ptsTo (selfPtr + 0x190#64) .full bsUc ∗ Huc ∗
            ptsTo (selfPtr + 0x210#64) .full bsDec ∗ Hdec) ⊢
          StatesOwn m.Block selfPtr .full (.ct1Sampled s) := by
        dsimp only [StatesOwn]
        refine pure_sepConj_intro_left hself_bnd ?_
        have r1 := hrec_enc selfPtr (by omega)
        have r2 := hrec_uc (selfPtr + 0x190#64) (add_ofNat_bound (ptr := selfPtr) (n1 := 0x190) (n2 := 128) (by omega))
        have r3 := hrec_dec (selfPtr + 0x210#64) (add_ofNat_bound (ptr := selfPtr) (n1 := 0x210) (n2 := 400) (by omega))
        sep_rw [r1, r2, r3]; sep_perm
      ir_sep_apply hself_repack
      exact VDec.IR.IRReaches.conseq (by sep_perm)
        (ct1Sampled_err_drop_ok deps contracts ab outPtr selfPtr msgPtr dqMsg dqLog logVal
          s msg physAvail slotsAvail hout_bnd hself_bnd)

end LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmCt1Sampled
