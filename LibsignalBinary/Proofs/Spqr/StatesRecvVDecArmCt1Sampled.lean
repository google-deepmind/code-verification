/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import ProofLib.Arm64.V4.Arm64WpSteps
import GeneratedLean.VDec.SpqrV5StatesRecvDecomp
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3
import LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraidAck
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Common.FastSep

/-!
# SPQR v1.6.0 `States::recv` ProofLib V5 Arm 7 `Ct1Sampled` (`StatesRecvVDecArmCt1Sampled`)

ProofLib V5 proof of Arm 7 (`Ct1Sampled`, niche-tagged `word0 ∈ {0, 1}`, jump-table index `7`,
`blk 28`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmCt1Sampled

open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64 (leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add
  sepConj_comm sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_assoc
  sepExists_elim sepExists_intro pure_sepConj_intro_left pure_sepConj_elim_left
  bupd_mono
)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.V4 (
  V4Fn BlockId AllocaId SymId Val Op Term envGet envGetList wpOps wpTerm wpBlockTerm wpFnTerm
)
open ProofLib.Arm64.V4 (Arm64Loc Arm64EnvCtx Arm64CallCfg arm64V4Arch)
open ProofLib.Arm64.V5 (mkV4SretSpec)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch MlKem States Message PolyEncoder PolyDecoder spqrPolyApi spqrAuthApi
)
open GeneratedLean.VDec.SpqrV5StatesRecvDecomp (
  spqrStatesRecv_ccTable spqrStatesRecv_hints spqrStatesRecv_l1 spqrStatesRecv_atom_ok
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord MessageOwn ChunkOwn PolyDecoderOwn PolyEncoderOwn
  PointSliceOwn PolySliceOwn SortedSetSliceOwn AuthenticatorOwn SpqrByteVecOwn
  SpqrOptByteVecOwn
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
  statesRecvStackNeed statesRecvPhysNeed statesRecvSlotsNeed
  pack_optEpochSecret_none
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  Relocatable add_ofNat_bound ptsToUninit_split2
  relocatable_polyEncoderOwn relocatable_polyDecoderOwn relocatable_spqrByteVecOwn
  relocatable_pointSliceOwn relocatable_polySliceOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase (
  StatesRecvAbOk statesRecvPatchFn statesRecvEnvCtx
  mkV4AbiVoid mkV4Abi1 mkV4AbiSret1 withTailAlloca regsOfGprList
  statesRecvJtAtom_bytes_len statesRecvJtAtom_entry_eq
  epilogueStateBytes_length hab_ab_bnd hab_ab_al8
  MessagePayloadOwn messageOwn_eq_split messageOwn_of_split messageOwn_close_chunk
  statesRecvResultOwn_err_epochOutOfRange
  ByteVecTail spqrByteVecOwn_unpack spqrByteVecOwn_pack
  byteVecTail_zero byteVecTail_reclaim cap_eq_zero_of_bv
  ptsTo_bytes8_eq_u64 ptsTo_discarded_elim slice_append_contig
  relocatable_unchunkedCt2SentOwn
  statesRecvL2 epilogue_174_elimUninit epilogue_174_elimBupd epilogue_174_finish_ok
  wpOps_call_v5_sret1_args ptsTo_split_at reclaim_ab_probe_4096
  bupd_apply_left uninit_materialize_left bupd_uninit_step bupd_elim_left
  ptsToCells ptsTo_split_cells_full bv64_beq_zero_false_of_ne
  wpOps_call_freeBlockNoRefund wpOps_call_memcpy wpOps_call_dropGlue open_byteVec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3 (
  rustOrd64_v5_eval adrp_add_eq
  join_b528_560 epilogueSliceBytes epilogueStateBytes_eq_928
  statesRecvTailPost statesRecvIrPost StatesRecvReaches
  epilogue174Args epilogue174Pre epilogue174PreFlex
  pack_epilogue_result_none
  logFilterOff_ule2 logFilterOff_ult3 logFilterOff_open logFilterOff_repack
  open_spqrErrorOwn open_authenticator_cap_lt
  messageOwn_open_tag_ne
  leBytes64_word64OfBytesLE_eq_take_drop leBytes128_word128OfBytesLE_eq_readSlice
  epilogueStateBytes_take464_off epilogueStateBytes_take536_off
  word64OfBytesLE_readSlice word128OfBytesLE_readSlice
  word128_take_drop_k word128_take_k word128_drop_k word64_take_drop word64_take0 word64_drop_k
  wpOps_call_v5_void_args wpOps_call_v5_1_args wpTerm_tailCall_v5_void_args
  wpTerm_ret_v5 bupd_wpOps_store_erased
  ptsTo_leBytes64_eq_u64 ptsTo_bupd_uninit_len ptsToU64_bupd_uninit
  ptsTo_discarded_subslice val_decodeLE_w64_slice val_decodeLE_w128_slice
  val_eq_64 val_eq_128
  reclaim_ab_probe_432
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvCtBraidAck (send_ct2_lengths)

/-! ## 0. V5 Function Handle, Epilogue `blk 174` Wrapper, & Call Rules -/

private abbrev w128_8x16 : List Nat := [16, 16, 16, 16, 16, 16, 16, 16]
private abbrev w128_hd : List Nat := [8, 8, 8, 8, 16, 8, 16, 8, 16, 8, 16, 8]
private abbrev w400_dec : List Nat :=
  [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
   8, 8, 8, 8, 16, 8, 16, 8]
private abbrev w128_blk127 : List Nat := [8, 8, 8, 8, 16, 16, 16, 16, 16, 16]
private abbrev w128_blk146 : List Nat := [16, 16, 16, 8, 8, 8, 8, 16, 8, 16, 8]
private abbrev w456 : List Nat :=
  [8, 8, 8, 8, 16, 8, 16, 8, 16, 8, 16, 8,
   16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 8]
private abbrev w56_blk128 : List Nat := [16, 16, 16, 8]

local macro "split_cells " base:term "," bs:term "," ws:ident "," hlen:ident : tactic =>
  `(tactic| (
    have _hsp := ptsTo_split_cells_full $base .full $bs $ws (by decide) (by simp [$ws:ident, $hlen:ident]) (by decide)
    simp only [ptsToCells, $ws:ident, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at _hsp
    sep_rw [_hsp]; clear _hsp))

local macro "rejoin_cells " base:term "," bs:term "," ws:ident "," hlen:ident : tactic =>
  `(tactic| (
    have _hsp := ptsTo_split_cells_full $base .full $bs $ws (by decide) (by simp [$ws:ident, $hlen:ident]) (by decide)
    simp only [ptsToCells, $ws:ident, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at _hsp
    first
    | sep_rw [_hsp.symm]
    | (refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ _ ∗ _)
         (Entails.trans (sepConj_mono_left _ (Entails.of_eq _hsp.symm)) ?_))
    clear _hsp))

local macro "reclaim_from " base:term "," off:term : tactic =>
  `(tactic| (
    generalize hbase_p : ($base) + ($off) = _p
    have hbase_eq : ($base) = _p + (-($off)) := by rw [← hbase_p]; simp [BitVec.add_assoc]
    conv_lhs => rw [hbase_eq]; simp only [BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, BitVec.add_zero]
    prog_alloca_reclaim))

private abbrev Ct1St (F : ShaCompress) :=
  CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F)

private abbrev UcCt1Ek (F : ShaCompress) :=
  CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived (spqrAuthApi F)

private abbrev UcCt2 (F : ShaCompress) :=
  CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct2Sent (spqrAuthApi F)

private abbrev RelocFn (n : Nat) (bs : List (BitVec 8)) (H : SepProp) (P : BitVec 64 → SepProp) :
    Prop :=
  ∀ dst : BitVec 64, dst.toNat + n ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H ⊢ P dst)

private theorem leBytes64_word64_0 (l : List (BitVec 8)) (hl : l.length = 8) :
    leBytes64 (word64OfBytesLE l 0) = l := by
  rw [leBytes64_word64OfBytesLE_eq_take_drop l (off := 0) (by omega)]; simp [hl]

private theorem leBytes128_word128_0 (l : List (BitVec 8)) (hl : l.length = 16) :
    leBytes128 (word128OfBytesLE l 0) = l := by
  rw [leBytes128_word128OfBytesLE_eq_readSlice l (off := 0) (by omega)]; simp [hl]

private theorem join_32_16_16 (addr : BitVec 64) (w0 w1 : BitVec 128) :
    (ptsTo addr .full (leBytes128 w0) ∗ ptsTo (addr + 16#64) .full (leBytes128 w1)) ⊢
    ptsTo addr .full (leBytes128 w0 ++ leBytes128 w1) := by
  rw [ptsTo_append (by simp)]
  have h16 : BitVec.ofNat 64 (leBytes128 w0).length = 16#64 := by simp
  rw [h16]; exact Entails.rfl

private theorem join_ptsTo_pair (addr : BitVec 64) (dq : Dfrac) (b1 b2 : List (BitVec 8))
    (n1 : Nat) (hn1 : b1.length = n1) (hbnd : b1.length + b2.length ≤ 2 ^ 64) :
    (ptsTo addr dq b1 ∗ ptsTo (addr + BitVec.ofNat 64 n1) dq b2) ⊢
      ptsTo addr dq (b1 ++ b2) := by
  have happ := ptsTo_append (addr := addr) (dq := dq) (bs1 := b1) (bs2 := b2) hbnd
  rw [hn1] at happ
  exact Entails.of_eq happ.symm

private theorem join_16_8_rem (base : BitVec 64) (w128 : BitVec 128) (w64 : BitVec 64)
    (rem : List (BitVec 8)) (hrem : rem.length = 392) :
    (ptsTo base .full (leBytes128 w128) ∗ ptsTo (base + 16#64) .full (leBytes64 w64) ∗
      ptsTo (base + 24#64) .full rem) ⊢
    ptsTo base .full (leBytes128 w128 ++ (leBytes64 w64 ++ rem)) := by
  rw [ptsTo_append (by simp [hrem]), ptsTo_append (by simp [hrem])]
  have h16 : BitVec.ofNat 64 (leBytes128 w128).length = 16#64 := by simp
  have h8 : BitVec.ofNat 64 (leBytes64 w64).length = 8#64 := by simp
  rw [h16, h8]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

private theorem word64OfBytesLE_append_left (b1 b2 : List (BitVec 8)) (off : Nat)
    (h : off + 8 ≤ b1.length) :
    word64OfBytesLE (b1 ++ b2) off = word64OfBytesLE b1 off := by
  rw [← word64OfBytesLE_readSlice (b1 ++ b2) off, ← word64OfBytesLE_readSlice b1 off]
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
  simpa only [AtomSep.Pure.word128OfBytesLE_leBytes128] using
    congrArg (fun bs => word128OfBytesLE bs 0) hle

private theorem word64OfBytesLE_append_right (b1 b2 : List (BitVec 8)) (off : Nat)
    (h : b1.length ≤ off) :
    word64OfBytesLE (b1 ++ b2) off = word64OfBytesLE b2 (off - b1.length) := by
  rw [← word64OfBytesLE_readSlice (b1 ++ b2) off,
      ← word64OfBytesLE_readSlice b2 (off - b1.length)]
  have htk : AtomSep.Pure.readSlice (b1 ++ b2) off 8 =
      AtomSep.Pure.readSlice b2 (off - b1.length) 8 := by
    simp only [AtomSep.Pure.readSlice, List.drop_append, List.drop_eq_nil_of_le h, List.nil_append]
  rw [htk]

private theorem word128OfBytesLE_append_right (b1 b2 : List (BitVec 8)) (off : Nat)
    (h1 : b1.length ≤ off) (h2 : off + 16 ≤ b1.length + b2.length) :
    word128OfBytesLE (b1 ++ b2) off = word128OfBytesLE b2 (off - b1.length) := by
  have ha := leBytes128_word128OfBytesLE_eq_readSlice (b1 ++ b2) (off := off) (by simp; omega)
  have hb := leBytes128_word128OfBytesLE_eq_readSlice b2 (off := off - b1.length) (by omega)
  have htk : List.take 16 (List.drop off (b1 ++ b2)) =
      List.take 16 (List.drop (off - b1.length) b2) := by
    rw [List.drop_append, List.drop_eq_nil_of_le h1, List.nil_append]
  have hle : leBytes128 (word128OfBytesLE (b1 ++ b2) off) =
      leBytes128 (word128OfBytesLE b2 (off - b1.length)) := by
    rw [ha, hb, htk]
  simpa only [AtomSep.Pure.word128OfBytesLE_leBytes128] using
    congrArg (fun bs => word128OfBytesLE bs 0) hle

private theorem word128_16_8_rem_0 (w128 : BitVec 128) (w64 : BitVec 64) (rem : List (BitVec 8)) :
    word128OfBytesLE (leBytes128 w128 ++ (leBytes64 w64 ++ rem)) 0 = w128 := by
  rw [word128OfBytesLE_append_left _ _ 0 (by simp), AtomSep.Pure.word128OfBytesLE_leBytes128]

private theorem word64_16_8_rem_16 (w128 : BitVec 128) (w64 : BitVec 64) (rem : List (BitVec 8)) :
    word64OfBytesLE (leBytes128 w128 ++ (leBytes64 w64 ++ rem)) 16 = w64 := by
  rw [word64OfBytesLE_append_right _ _ 16 (by simp)]
  simp only [AtomSep.Pure.leBytes128_length, Nat.sub_self]
  rw [word64OfBytesLE_append_left _ _ 0 (by simp), AtomSep.Pure.word64OfBytesLE_leBytes64]

private theorem or8_of_mod16 {a : BitVec 64} (h16 : a.toNat % 16 = 0) :
    ((a + 2704#64) ||| 8#64) = a + 2712#64 := by
  have h0 : (a + 2704#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_add]; change (a.toNat + 2704) % 2 ^ 64 % 16 = 0; omega
  have h15 : (a + 2704#64) &&& 15#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
    exact h0
  have hdisj : (a + 2704#64) &&& 8#64 = 0#64 := by
    have h8 : (15#64 : BitVec 64) &&& 8#64 = 8#64 := by decide
    rw [← h8, ← BitVec.and_assoc, h15, BitVec.zero_and]
  have h1 : ((a + 2704#64) ||| 8#64) = (a + 2704#64) + 8#64 :=
    (BitVec.add_eq_or_of_and_eq_zero (a + 2704#64) 8#64 hdisj).symm
  rw [h1, BitVec.add_assoc]; rfl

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
  have hcore : ∀ (tag : BitVec 64) (sliceOwn : BitVec 64 → SepProp) (pad1 : List (BitVec 8)),
      ptr.toNat + 400 ≤ 2 ^ 64 → pad1.length = 4 →
      tag = (match enc.s with | .points _ => 0#64 | .polys _ => 1#64) →
      (tag = 0#64 ∨ tag = 1#64) →
      Relocatable 384 sliceOwn →
      (∀ dst, dst.toNat + 400 ≤ 2 ^ 64 →
        (ptsTo dst .full (leBytes64 tag) ∗ sliceOwn (dst + 8#64) ∗
          ptsTo (dst + 0x188#64) .full (Arm64.leBytes32 enc.idx) ∗
          ptsTo (dst + 0x18c#64) .full pad1) ⊢ PolyEncoderTag64Own block dst .full enc) →
      (ptsToU64 ptr .full tag ∗ sliceOwn (ptr + 8#64) ∗
        ptsToU32 (ptr + 0x188#64) .full enc.idx ∗ ptsTo (ptr + 0x18c#64) .full pad1) ⊢
        ∃ₛ (bs : List (BitVec 8)) (H : SepProp) (encTag : BitVec 64),
          ⌜bs.length = 400 ∧ word64OfBytesLE bs 0 = encTag ∧
            encTag = (match enc.s with | .points _ => 0#64 | .polys _ => 1#64) ∧
            (encTag = 0#64 ∨ encTag = 1#64) ∧
            (∀ dst : BitVec 64, dst.toNat + 400 ≤ 2 ^ 64 →
              (ptsTo dst .full bs ∗ H ⊢ PolyEncoderTag64Own block dst .full enc))⌝ ∗
          ptsTo ptr .full bs ∗ H := by
    intro tag sliceOwn pad1 hbnd hpad1 htag_m htag_or hrel hpack
    have hopen := hrel (ptr + 8#64) (add_ofNat_bound (ptr := ptr) (n1 := 8) (n2 := 384) (by omega))
    refine Entails.trans (by sep_perm : _ ⊢ sliceOwn (ptr + 8#64) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hopen) ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs384 => ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun H => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbs384, hrec384⟩ => ?_
    let bsAll := leBytes64 tag ++ (bs384 ++ (Arm64.leBytes32 enc.idx ++ pad1))
    refine Entails.trans ?_ (sepExists_intro _ bsAll)
    refine Entails.trans ?_ (sepExists_intro _ H)
    refine Entails.trans ?_ (sepExists_intro _ tag)
    have hlen : bsAll.length = 400 := by simp [bsAll, hbs384, hpad1]
    have hw0 : word64OfBytesLE bsAll 0 = tag := by
      rw [word64OfBytesLE_append_left (leBytes64 tag) _ 0 (by simp)]
      exact AtomSep.Pure.word64OfBytesLE_leBytes64 _
    have hsplit : ∀ p : BitVec 64,
        ptsTo p .full bsAll =
          ptsTo p .full (leBytes64 tag) ∗ ptsTo (p + 8#64) .full bs384 ∗
          ptsTo (p + 0x188#64) .full (Arm64.leBytes32 enc.idx) ∗
          ptsTo (p + 0x18c#64) .full pad1 := by
      intro p; dsimp only [bsAll]
      rw [ptsTo_append (by simp [hbs384, hpad1]), ptsTo_append (by simp [hbs384, hpad1]),
          ptsTo_append (by simp [hpad1])]
      have h8 : BitVec.ofNat 64 (leBytes64 tag).length = 8#64 := by simp
      have h384 : BitVec.ofNat 64 bs384.length = 384#64 := by rw [hbs384]
      have h4 : BitVec.ofNat 64 (Arm64.leBytes32 enc.idx).length = 4#64 := by simp
      rw [h8, h384, h4]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine pure_sepConj_intro_left ⟨hlen, hw0, htag_m, htag_or, ?_⟩ ?_
    · intro dst hdst; rw [hsplit dst]
      have hr := hrec384 (dst + 8#64) (add_ofNat_bound (ptr := dst) (n1 := 8) (n2 := 384) (by omega))
      refine Entails.trans ?_ (hpack dst hdst); sep_rw [hr]; sep_perm
    · rw [hsplit ptr]
      change _ ⊢ (ptsToU64 ptr .full tag ∗ ptsTo (ptr + 8#64) .full bs384 ∗
        ptsToU32 (ptr + 0x188#64) .full enc.idx ∗ ptsTo (ptr + 0x18c#64) .full pad1) ∗ H
      sep_perm
  refine Entails.trans (show PolyEncoderTag64Own block ptr .full enc ⊢
      ∃ₛ pad1 : List (BitVec 8), ⌜ptr.toNat + 400 ≤ 2 ^ 64 ∧ pad1.length = 4⌝ ∗
        ptsToU32 (ptr + 0x188#64) .full enc.idx ∗ ptsTo (ptr + 0x18c#64) .full pad1 ∗
        match enc.s with
        | .points pts => ⌜pts.length = 16⌝ ∗ ptsToU64 ptr .full 0#64 ∗
            PointSliceOwn block (ptr + 8#64) .full pts
        | .polys polys => ⌜polys.length = 16⌝ ∗ ptsToU64 ptr .full 1#64 ∗
            PolySliceOwn block (ptr + 8#64) .full polys
      from Entails.rfl) ?_
  refine sepExists_elim fun pad1 => pure_sepConj_elim_left fun ⟨hbnd, hpad1⟩ => ?_
  cases hs : enc.s with
  | points pts =>
    dsimp only
    refine Entails.trans (by sep_perm : _ ⊢ ⌜pts.length = 16⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hpts => ?_
    have hc := hcore 0#64 (fun p => PointSliceOwn block p .full pts) pad1 hbnd hpad1 (by rw [hs])
      (Or.inl rfl) (by simpa [hpts] using relocatable_pointSliceOwn block pts) fun dst hdst => by
        dsimp only [PolyEncoderTag64Own]; rw [hs]; dsimp only
        refine Entails.trans ?_ (sepExists_intro _ pad1)
        refine pure_sepConj_intro_left ⟨hdst, hpad1⟩ ?_
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _
          (pure_sepConj_intro_left hpts Entails.rfl)))
        sep_perm
    rw [hs] at hc
    exact Entails.trans (by sep_perm) hc
  | polys polys =>
    dsimp only
    refine Entails.trans (by sep_perm : _ ⊢ ⌜polys.length = 16⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hpolys => ?_
    have hc := hcore 1#64 (fun p => PolySliceOwn block p .full polys) pad1 hbnd hpad1 (by rw [hs])
      (Or.inr rfl) (by simpa [hpolys] using relocatable_polySliceOwn block polys) fun dst hdst => by
        dsimp only [PolyEncoderTag64Own]; rw [hs]; dsimp only
        refine Entails.trans ?_ (sepExists_intro _ pad1)
        refine pure_sepConj_intro_left ⟨hdst, hpad1⟩ ?_
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _
          (pure_sepConj_intro_left hpolys Entails.rfl)))
        sep_perm
    rw [hs] at hc
    exact Entails.trans (by sep_perm) hc

private theorem open_authVec3Epoch (block : BitVec 64 → Nat → SepProp)
    (auth : CryptoVerification.LibsignalSpqrV1.Authenticator)
    (v1 v2 v3 : List (BitVec 8)) (ep : Epoch) (ptr : BitVec 64) :
    (⌜ptr.toNat + 128 ≤ 2 ^ 64⌝ ∗ AuthenticatorOwn block ptr .full auth ∗
      SpqrByteVecOwn block (ptr + 0x30#64) .full v1 ∗
      SpqrByteVecOwn block (ptr + 0x48#64) .full v2 ∗
      SpqrByteVecOwn block (ptr + 0x60#64) .full v3 ∗
      ptsToU64 (ptr + 0x78#64) .full ep) ⊢
      ∃ₛ (bs : List (BitVec 8)) (H : SepProp),
        ⌜bs.length = 128 ∧ (word64OfBytesLE bs 0).toNat < 2 ^ 63 ∧
          word64OfBytesLE bs 120 = ep ∧
          ∀ dst : BitVec 64, dst.toNat + 128 ≤ 2 ^ 64 →
            (ptsTo dst .full bs ∗ H ⊢
              ⌜dst.toNat + 128 ≤ 2 ^ 64⌝ ∗ AuthenticatorOwn block dst .full auth ∗
              SpqrByteVecOwn block (dst + 0x30#64) .full v1 ∗
              SpqrByteVecOwn block (dst + 0x48#64) .full v2 ∗
              SpqrByteVecOwn block (dst + 0x60#64) .full v3 ∗
              ptsToU64 (dst + 0x78#64) .full ep)⌝ ∗
        ptsTo ptr .full bs ∗ H := by
  refine pure_sepConj_elim_left fun hbnd => ?_
  have hrel72 := Relocatable.seq
    (Relocatable.seq (relocatable_spqrByteVecOwn block v1) (relocatable_spqrByteVecOwn block v2))
    (relocatable_spqrByteVecOwn block v3)
  have hopen72 := hrel72 (ptr + 0x30#64) (add_ofNat_bound (ptr := ptr) (n1 := 0x30) (n2 := 72) (by omega))
  dsimp only at hopen72; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hopen72
  refine Entails.trans (by sep_perm : _ ⊢
    AuthenticatorOwn block ptr .full auth ∗
    ((SpqrByteVecOwn block (ptr + 0x30#64) .full v1 ∗
      SpqrByteVecOwn block (ptr + 0x48#64) .full v2) ∗
     SpqrByteVecOwn block (ptr + 0x60#64) .full v3) ∗
    ptsToU64 (ptr + 0x78#64) .full ep) ?_
  refine Entails.trans (sepConj_mono_left _ (open_authenticator_cap_lt block auth ptr)) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs48 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Ha => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbs48, hcap, hreca⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ((SpqrByteVecOwn block (ptr + 0x30#64) .full v1 ∗
      SpqrByteVecOwn block (ptr + 0x48#64) .full v2) ∗
     SpqrByteVecOwn block (ptr + 0x60#64) .full v3) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hopen72) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs72 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun H72 => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbs72, hrec72⟩ => ?_
  let bsAll := bs48 ++ (bs72 ++ leBytes64 ep)
  refine Entails.trans ?_ (sepExists_intro _ bsAll)
  refine Entails.trans ?_ (sepExists_intro _ (Ha ∗ H72))
  have hlen : bsAll.length = 128 := by simp [bsAll, hbs48, hbs72]
  have hw0 : word64OfBytesLE bsAll 0 = word64OfBytesLE bs48 0 :=
    word64OfBytesLE_append_left bs48 _ 0 (by omega)
  have hw120 : word64OfBytesLE bsAll 120 = ep := by
    dsimp only [bsAll]
    rw [word64OfBytesLE_append_right bs48 _ 120 (by omega), show 120 - bs48.length = 72 by omega,
        word64OfBytesLE_append_right bs72 _ 72 (by omega), show 72 - bs72.length = 0 by omega]
    exact AtomSep.Pure.word64OfBytesLE_leBytes64 _
  have hsplit : ∀ p : BitVec 64,
      ptsTo p .full bsAll =
        ptsTo p .full bs48 ∗ ptsTo (p + 0x30#64) .full bs72 ∗ ptsToU64 (p + 0x78#64) .full ep := by
    intro p; dsimp only [bsAll, ptsToU64]
    rw [ptsTo_append (by simp [hbs48, hbs72]), ptsTo_append (by simp [hbs72])]
    have h48 : BitVec.ofNat 64 bs48.length = 0x30#64 := by rw [hbs48]
    have h72 : BitVec.ofNat 64 bs72.length = 0x48#64 := by rw [hbs72]
    rw [h48, h72]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine pure_sepConj_intro_left ⟨hlen, by rw [hw0]; exact hcap, hw120, ?_⟩ ?_
  · intro dst hdst; rw [hsplit dst]
    refine pure_sepConj_intro_left hdst ?_
    have hra := hreca dst (by omega)
    have hr72 := hrec72 (dst + 0x30#64) (add_ofNat_bound (ptr := dst) (n1 := 0x30) (n2 := 72) (by omega))
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hr72
    sep_rw [hra, hr72]; sep_perm
  · rw [hsplit ptr]; sep_perm

private theorem open_unchunkedCt1SentOwn {F : ShaCompress} (block : BitVec 64 → Nat → SepProp)
    (u : CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1Sent (spqrAuthApi F))
    (ptr : BitVec 64) :
    UnchunkedCt1SentOwn block ptr .full u ⊢
      ∃ₛ (bs : List (BitVec 8)) (H : SepProp),
        ⌜bs.length = 128 ∧ (word64OfBytesLE bs 0).toNat < 2 ^ 63 ∧
          word64OfBytesLE bs 120 = u.epoch ∧
          ∀ dst : BitVec 64, dst.toNat + 128 ≤ 2 ^ 64 →
            (ptsTo dst .full bs ∗ H ⊢ UnchunkedCt1SentOwn block dst .full u)⌝ ∗
        ptsTo ptr .full bs ∗ H :=
  open_authVec3Epoch block u.auth u.hdr u.es u.ct1 u.epoch ptr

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
  refine Entails.trans (open_authVec3Epoch block u.auth u.es u.ek u.ct1 u.epoch ptr) ?_
  refine sepExists_elim fun bs => sepExists_elim fun H => pure_sepConj_elim_left fun ⟨hl, hc, _, hr⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ bs)
  refine Entails.trans ?_ (sepExists_intro _ H)
  exact pure_sepConj_intro_left ⟨hl, hc, hr⟩ Entails.rfl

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

private theorem wpOps_call7_polyEncoderTag64
    {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64)
    {argVar : ProofLib.V4.VarId} {ops : List Op} {env : List Val}
    {k : List Val → SepProp}
    (ptr : BitVec 64) (enc : PolyEncoder) (physAvail slotsAvail : Nat) (frame : SepProp)
    (harg : envGetList env [argVar] = [.int .w64 (ptr + 8#64)])
    (hbnd : ptr.toNat + 0x190 ≤ 2 ^ 64)
    (hCont : ∀ (physMid : Nat) (P400 : SepProp), physAvail ≤ physMid →
      (P400 ⊢ |==> ptsToUninit ptr 400) →
      (P400 ∗ m.Heap physMid slotsAvail ∗ frame) ⊢
        wpOps arm64V4Arch .erased
          (statesRecvEnvCtx deps contracts spqrStatesRecv_ccTable ab) {} ab
          (fun o _ => onExit o) ops env k) :
    (PolyEncoderTag64Own m.Block ptr .full enc ∗ m.Heap physAvail slotsAvail ∗ frame) ⊢
      wpOps arm64V4Arch .erased
        (statesRecvEnvCtx deps contracts spqrStatesRecv_ccTable ab) {} ab
        (fun o _ => onExit o) (.call 7 2 [argVar] :: ops) env k := by
  have hdrop : ∀ (w0 : BitVec 64) (pad1 : List (BitVec 8)) (sliceOwn : SepProp),
      pad1.length = 4 →
      (statesRecvEnvCtx deps contracts spqrStatesRecv_ccTable ab).calls 7 2
        (mkV4AbiVoid 2 1 (dropGlueSpec m.Heap (ptr + 8#64) 0x180
          sliceOwn physAvail slotsAvail deps.dropPoly16SN)) →
      (ptsToU64 ptr .full w0 ∗ sliceOwn ∗
        ptsToU32 (ptr + 0x188#64) .full enc.idx ∗ ptsTo (ptr + 0x18c#64) .full pad1 ∗
        m.Heap physAvail slotsAvail ∗ frame) ⊢
        wpOps arm64V4Arch .erased
          (statesRecvEnvCtx deps contracts spqrStatesRecv_ccTable ab) {} ab
          (fun o _ => onExit o) (.call 7 2 [argVar] :: ops) env k := by
    intro w0 pad1 sliceOwn hpad1 hcal
    refine wpOps_call_v5_void_args (nArgs := 1) (xs := [ptr + 8#64])
      (abi := dropGlueSpec m.Heap (ptr + 8#64) 0x180 sliceOwn physAvail slotsAvail deps.dropPoly16SN)
      (Q := sliceOwn ∗ m.Heap physAvail slotsAvail)
      (F := ptsToU64 ptr .full w0 ∗ ptsToU32 (ptr + 0x188#64) .full enc.idx ∗
        ptsTo (ptr + 0x18c#64) .full pad1 ∗ frame)
      hcal harg rfl ?_ (by sep_perm) ?_
    · dsimp only [dropGlueSpec, regsOfGprList, List.getD_cons_zero]
      exact pure_sepConj_intro_left
        ⟨rfl, add_ofNat_bound (ptr := ptr) (n1 := 8) (n2 := 0x180) (by omega)⟩ Entails.rfl
    · dsimp only [dropGlueSpec]
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun physMid => ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hpmid => ?_
      have hu0 : ptsToU64 ptr .full w0 ⊢ |==> ptsToUninit ptr 8 :=
        AtomSep.ptsTo_uninit_of_full ptr (leBytes64 w0)
      have hu1 : ptsToU32 (ptr + 0x188#64) .full enc.idx ⊢ |==> ptsToUninit (ptr + 0x188#64) 4 :=
        AtomSep.ptsTo_uninit_of_full (ptr + 0x188#64) (Arm64.leBytes32 enc.idx)
      have hu2 : ptsTo (ptr + 0x18c#64) .full pad1 ⊢ |==> ptsToUninit (ptr + 0x18c#64) 4 := by
        simpa [hpad1] using AtomSep.ptsTo_uninit_of_full (ptr + 0x18c#64) pad1
      have hreclaim :
          (ptsToU64 ptr .full w0 ∗ ptsToUninit (ptr + 8#64) 0x180 ∗
            ptsToU32 (ptr + 0x188#64) .full enc.idx ∗ ptsTo (ptr + 0x18c#64) .full pad1) ⊢
          |==> ptsToUninit ptr 400 := by
        refine Entails.trans (sepConj_mono hu0
          (sepConj_mono Entails.rfl (sepConj_mono hu1 hu2))) ?_
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
          (AtomSep.bupd_sepConj _ _))) ?_
        refine Entails.trans (sepConj_mono_right _ (AtomSep.bupd_frame_l _ _)) ?_
        refine Entails.trans (AtomSep.bupd_sepConj _ _) (bupd_mono ?_)
        have ha1 := ptsToUninit_add (addr := ptr + 0x188#64) (m := 4) (n := 4) (by decide)
        have ha2 := ptsToUninit_add (addr := ptr + 8#64) (m := 384) (n := 8) (by decide)
        have ha3 := ptsToUninit_add (addr := ptr) (m := 8) (n := 392) (by decide)
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at ha1 ha2
        exact Entails.trans (by sep_perm : _ ⊢ ptsToUninit ptr 8 ∗
            (ptsToUninit (ptr + 8#64) 384 ∗
              (ptsToUninit (ptr + 0x188#64) 4 ∗ ptsToUninit (ptr + 0x18c#64) 4)))
          (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (Entails.of_eq ha1.symm)))
            (Entails.trans (sepConj_mono_right _ (Entails.of_eq ha2.symm)) (Entails.of_eq ha3.symm)))
      refine Entails.trans (by sep_perm : _ ⊢ (ptsToU64 ptr .full w0 ∗
          ptsToUninit (ptr + 8#64) 0x180 ∗ ptsToU32 (ptr + 0x188#64) .full enc.idx ∗
          ptsTo (ptr + 0x18c#64) .full pad1) ∗ m.Heap physMid slotsAvail ∗ frame) ?_
      exact hCont physMid _ hpmid hreclaim
  dsimp only [PolyEncoderTag64Own]
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun pad1 => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hpad1⟩ => ?_
  cases hs : enc.s with
  | points pts =>
    dsimp only
    refine Entails.trans (by sep_perm : _ ⊢ ⌜pts.length = 16⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hpts => ?_
    exact Entails.trans (by sep_perm)
      (hdrop 0#64 pad1 (PointSliceOwn m.Block (ptr + 8#64) .full pts) hpad1
        (Or.inl ⟨ptr + 8#64, pts, physAvail, slotsAvail, hpts, rfl⟩))
  | polys polys =>
    dsimp only
    refine Entails.trans (by sep_perm : _ ⊢ ⌜polys.length = 16⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun hpolys => ?_
    exact Entails.trans (by sep_perm)
      (hdrop 1#64 pad1 (PolySliceOwn m.Block (ptr + 8#64) .full polys) hpad1
        (Or.inr ⟨ptr + 8#64, polys, physAvail, slotsAvail, hpolys, rfl⟩))

private theorem ct1_join_split928 (selfPtr : BitVec 64)
    (bsEnc bsUc bsDec : List (BitVec 8))
    (hbsEnc : bsEnc.length = 400) (hbsUc : bsUc.length = 128) (hbsDec : bsDec.length = 400) :
    (ptsTo selfPtr .full bsEnc ∗ ptsTo (selfPtr + 0x190#64) .full bsUc ∗
      ptsTo (selfPtr + 0x210#64) .full bsDec) ⊢
      ptsTo selfPtr .full (List.take 512 (bsEnc ++ (bsUc ++ bsDec))) ∗
      ptsTo (selfPtr + 512#64) .full (List.take 376 (List.drop 512 (bsEnc ++ (bsUc ++ bsDec)))) ∗
      ptsTo (selfPtr + 888#64) .full (List.drop 888 (bsEnc ++ (bsUc ++ bsDec))) := by
  have h1 := join_ptsTo_pair (selfPtr + 0x190#64) .full bsUc bsDec 128 hbsUc (by omega)
  have h2 := join_ptsTo_pair selfPtr .full bsEnc (bsUc ++ bsDec) 400 hbsEnc
    (by simp [hbsEnc, hbsUc, hbsDec])
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1
  have hlen : (bsEnc ++ (bsUc ++ bsDec)).length = 928 := by simp [hbsEnc, hbsUc, hbsDec]
  have hsp1 := ptsTo_split_at selfPtr .full (bsEnc ++ (bsUc ++ bsDec)) 512 (by omega) (by omega)
  have hsp2 := ptsTo_split_at (selfPtr + 512#64) .full (List.drop 512 (bsEnc ++ (bsUc ++ bsDec))) 376
    (by simp [hlen]) (by simp [hlen])
  simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop] at hsp2
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo selfPtr .full bsEnc ∗
      (ptsTo (selfPtr + 0x190#64) .full bsUc ∗ ptsTo (selfPtr + 0x210#64) .full bsDec))
    (Entails.trans (sepConj_mono_right _ h1)
      (Entails.trans h2 (Entails.trans (Entails.of_eq hsp1) (sepConj_mono_right _ (Entails.of_eq hsp2)))))

/-! ## 2. Local V5 Helpers, Unchanged Return (`blk 119`/`134`), & Error Drop (`blk 30..40`) -/

local macro "v5_memcpy_uninit " dst:term "," src:term "," n:term "," srcBs:term ","
    hlen:term "," hdst_bnd:term "," hsrc_bnd:term : tactic =>
  `(tactic| (
    apply wpOps_call_memcpy .full $dst $src $n $srcBs $hlen $hdst_bnd $hsrc_bnd
    · rfl
    · sep_frame; exact Entails.rfl))

section
variable {F : ShaCompress} {K : MlKem}
  {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} {m : MallocngIface onExit pl}
  (deps : SpqrRecvDeps F K onExit pl ctx m)
  (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)

private abbrev ct1SampledUnchangedGoal (ab : AllocaId → BitVec 64)
    (outPtr selfPtr msgPtr : BitVec 64)
    (dqMsg dqLog : Dfrac) (logVal : BitVec 64) (s : Ct1St F) (encTag : BitVec 64)
    (bsEnc bsUc bsDec : List (BitVec 8)) (Henc Huc Hdec : SepProp)
    (msg : Message spqrPolyApi) (physAvail slotsAvail bid : Nat) : Prop :=
  StatesRecvReaches statesRecvL2 spqrStatesRecv_ccTable deps contracts ab outPtr selfPtr
    (.ct1Sampled s) (.ok { key := none, state := .ct1Sampled s })
    (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal) physAvail slotsAvail bid
    [.int .w64 selfPtr, .int .w64 outPtr, .int .w64 (selfPtr + 0x108#64), .int .w64 encTag]
    (ptsToUninit outPtr 960 ∗
      ptsTo selfPtr .full bsEnc ∗ Henc ∗
      ptsTo (selfPtr + 0x190#64) .full bsUc ∗ Huc ∗
      ptsTo (selfPtr + 0x210#64) .full bsDec ∗ Hdec ∗
      MessageOwn msgPtr dqMsg msg ∗
      m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗
      ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 4088)

private theorem reclaim_ab_spills_432 (ab : AllocaId → BitVec 64)
    (w32 w40 : BitVec 64)
    (v48 v64 v80 v96 v112 v128 v144 v160 v176 v192 v208 v224 : BitVec 128)
    (v240 v256 v272 v288 v304 v320 v336 v352 v368 v384 v400 v416 : BitVec 128) :
    (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 24 ∗
      ptsToU64 (ab 0 + 32#64) .full w32 ∗ ptsToU64 (ab 0 + 40#64) .full w40 ∗
      ptsTo (ab 0 + 48#64) .full (leBytes128 v48) ∗ ptsTo (ab 0 + 64#64) .full (leBytes128 v64) ∗
      ptsTo (ab 0 + 80#64) .full (leBytes128 v80) ∗ ptsTo (ab 0 + 96#64) .full (leBytes128 v96) ∗
      ptsTo (ab 0 + 112#64) .full (leBytes128 v112) ∗ ptsTo (ab 0 + 128#64) .full (leBytes128 v128) ∗
      ptsTo (ab 0 + 144#64) .full (leBytes128 v144) ∗ ptsTo (ab 0 + 160#64) .full (leBytes128 v160) ∗
      ptsTo (ab 0 + 176#64) .full (leBytes128 v176) ∗ ptsTo (ab 0 + 192#64) .full (leBytes128 v192) ∗
      ptsTo (ab 0 + 208#64) .full (leBytes128 v208) ∗ ptsTo (ab 0 + 224#64) .full (leBytes128 v224) ∗
      ptsTo (ab 0 + 240#64) .full (leBytes128 v240) ∗ ptsTo (ab 0 + 256#64) .full (leBytes128 v256) ∗
      ptsTo (ab 0 + 272#64) .full (leBytes128 v272) ∗ ptsTo (ab 0 + 288#64) .full (leBytes128 v288) ∗
      ptsTo (ab 0 + 304#64) .full (leBytes128 v304) ∗ ptsTo (ab 0 + 320#64) .full (leBytes128 v320) ∗
      ptsTo (ab 0 + 336#64) .full (leBytes128 v336) ∗ ptsTo (ab 0 + 352#64) .full (leBytes128 v352) ∗
      ptsTo (ab 0 + 368#64) .full (leBytes128 v368) ∗ ptsTo (ab 0 + 384#64) .full (leBytes128 v384) ∗
      ptsTo (ab 0 + 400#64) .full (leBytes128 v400) ∗ ptsTo (ab 0 + 416#64) .full (leBytes128 v416)) ⊢
      |==> ptsToUninit (ab 0) 432 := by
  prog_alloca_reclaim

local macro "ct1_unchanged_body " deps:term "," contracts:term "," ab:term "," hab:term ","
    outPtr:term "," selfPtr:term "," msgPtr:term "," dqMsg:term "," dqLog:term "," logVal:term ","
    s:term "," encTag:term "," bsEnc:term "," bsUc:term "," bsDec:term ","
    Henc:term "," Huc:term "," Hdec:term "," msg:term "," physAvail:term "," slotsAvail:term ","
    hout_bnd:term "," hbsEnc:term "," hbsUc:term "," hbsDec:term ","
    hw0_enc:term "," hrec_enc:term "," hrec_uc:term "," hrec_dec:term : tactic =>
  `(tactic| (
    dsimp only [ct1SampledUnchangedGoal, StatesRecvReaches]
    sep_rw [ct1_join_split928 $selfPtr $bsEnc $bsUc $bsDec $hbsEnc $hbsUc $hbsDec]
    generalize hbs928_def : $bsEnc ++ ($bsUc ++ $bsDec) = bs928
    have hbs928 : bs928.length = 928 := by
      have h1 := $hbsEnc; have h2 := $hbsUc; have h3 := $hbsDec
      rw [← hbs928_def, List.length_append, List.length_append, h1, h2, h3]
    generalize hbs512_def : List.take 512 bs928 = bs512
    have hbs512 : bs512.length = 512 := by rw [← hbs512_def]; simp [hbs928]
    generalize hbs40_def : List.drop 888 bs928 = bs40
    have hbs40 : bs40.length = 40 := by rw [← hbs40_def]; simp [hbs928]
    prog_alloca_split ($ab 0 + 8#64) into [24, 208, 192, 32, 16, 48, 376, 8, 16, 3168]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_alloca_split ($ab 0 + 32#64) into [8, 8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
    prog_alloca_split ($ab 0 + 240#64) into [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]
    prog_alloca_split ($ab 0 + 432#64) into [8, 8, 8, 8]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_enter
    prog_steps 2
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit ($ab 0 + 464#64) 16 ∗ _) ?_
    refine uninit_materialize_left fun b432 hb432 => ?_
    prog_steps
    prog_steps
    v5_memcpy_uninit ($ab 0 + 528#64), ($selfPtr + 512#64), 376,
      (List.take 376 (List.drop 512 bs928)), (by simp [hbs928]),
      (hab_ab_bnd $hab 528 376 (by omega)),
      (add_ofNat_bound (ptr := $selfPtr) (n1 := 512) (n2 := 376) (by omega))
    simp (discharger := first | omega | (rw [hbs512]; omega)) only
      [ProofLib.V4.MemW.bytes, val_decodeLE_w64_slice, val_decodeLE_w128_slice,
       ProofLib.V4.Tactics.val_encodeLE_w64, ProofLib.V4.Tactics.val_encodeLE_w128,
       ptsTo_leBytes64_eq_u64]
    prog_steps
    sep_rw [LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase.ptsTo_take_drop_eq
      ($selfPtr + 888#64) .full bs40 16 (by omega) (by omega)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sep_rw [LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase.ptsTo_take_drop_eq
      ($selfPtr + 904#64) .full (List.drop 16 bs40) 16 (by simp [hbs40]) (by simp [hbs40])]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop, Nat.reduceAdd]
    have hbs40_mid : (List.take 16 (List.drop 16 bs40)).length = 16 := by simp [hbs40]
    have hbs40_hi : (List.drop 32 bs40).length = 8 := by simp [hbs40]
    prog_alloca_split ($ab 0 + 480#64) into [16, 16, 8, 8]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_steps 12
    refine ProofLib.Arm64.V4.wpOps_nil_erased (ProofLib.Arm64.V4.wpTerm_br_erased ?_)
    dsimp only [ProofLib.V4.envGetList, ProofLib.V4.envGet]
    simp only [List.map, List.getD_cons_zero, List.getD_cons_succ]
    have h480_dec : Val.decodeLE .w128 (List.take 16 (List.drop 0 bs40)) =
        .v128 (word128OfBytesLE bs40 0) := val_decodeLE_w128_slice bs40 0 (by omega)
    have h496_dec : Val.decodeLE .w128 (List.take 16 (List.drop 0 (List.take 16 (List.drop 16 bs40)))) =
        .v128 (word128OfBytesLE bs40 16) := by
      rw [val_decodeLE_w128_slice _ 0 (by omega), word128_take_k _ _ _ (by omega), word128_drop_k]
    simp only [ProofLib.V4.MemW.bytes, h480_dec, h496_dec, val_decodeLE_w64_slice,
      ProofLib.V4.Tactics.val_encodeLE_w64, ProofLib.V4.Tactics.val_encodeLE_w128,
      ptsTo_leBytes64_eq_u64, word64_drop_k]
    have hw0_928 : $encTag = word64OfBytesLE bs928 0 := by
      have h0 := $hw0_enc
      rw [← h0, ← hbs928_def]
      exact (word64OfBytesLE_append_left $bsEnc ($bsUc ++ $bsDec) 0 (by omega)).symm
    rw [← hbs512_def, ← hbs40_def, hw0_928]
    simp (discharger := omega) only [word64_take0, word128_take_k, word64_drop_k, word128_drop_k,
      Nat.reduceAdd]
    have hj32 := join_32_16_16 ($ab 0 + 480#64) (word128OfBytesLE bs928 888) (word128OfBytesLE bs928 904)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hj32
    sep_rw [hj32]
    have hself_rec :
        (ptsTo $selfPtr .full (List.take 512 bs928) ∗
          ptsTo ($selfPtr + 512#64) .full (List.take 376 (List.drop 512 bs928)) ∗
          ptsTo ($selfPtr + 888#64) .full (List.take 16 (List.drop 888 bs928)) ∗
          ptsTo ($selfPtr + 904#64) .full (List.take 16 (List.drop 16 (List.drop 888 bs928))) ∗
          ptsTo ($selfPtr + 920#64) .full (List.drop 32 (List.drop 888 bs928))) ⊢
          |==> ptsToUninit $selfPtr 928 := by
      have _hl1 : (List.take 512 bs928).length = 512 := by simp [hbs928]
      have _hl2 : (List.take 376 (List.drop 512 bs928)).length = 376 := by simp [hbs928]
      have _hl3 : (List.take 16 (List.drop 888 bs928)).length = 16 := by simp [hbs928]
      have _hl4 : (List.take 16 (List.drop 16 (List.drop 888 bs928))).length = 16 := by simp [hbs928]
      have _hl5 : (List.drop 32 (List.drop 888 bs928)).length = 8 := by simp [hbs928]
      prog_alloca_reclaim
    have habLo_rec := reclaim_ab_spills_432 $ab
      (word64OfBytesLE bs928 8) (word64OfBytesLE bs928 24)
      (word128OfBytesLE bs928 168) (word128OfBytesLE bs928 152) (word128OfBytesLE bs928 136)
      (word128OfBytesLE bs928 112) (word128OfBytesLE bs928 88) (word128OfBytesLE bs928 64)
      (word128OfBytesLE bs928 40) (word128OfBytesLE bs928 424) (word128OfBytesLE bs928 392)
      (word128OfBytesLE bs928 360) (word128OfBytesLE bs928 376) (word128OfBytesLE bs928 408)
      (word128OfBytesLE bs928 328) (word128OfBytesLE bs928 344) (word128OfBytesLE bs928 184)
      (word128OfBytesLE bs928 296) (word128OfBytesLE bs928 312) (word128OfBytesLE bs928 264)
      (word128OfBytesLE bs928 280) (word128OfBytesLE bs928 248) (word128OfBytesLE bs928 232)
      (word128OfBytesLE bs928 216) (word128OfBytesLE bs928 200) (word128OfBytesLE bs928 440)
    refine Entails.trans ?_
      (epilogue_174_finish_ok $deps $contracts $ab $hab $outPtr $selfPtr
        (word64OfBytesLE bs928 504) (word64OfBytesLE bs928 24) (word64OfBytesLE bs928 0)
        (word64OfBytesLE bs928 8) (word64OfBytesLE bs928 32) (word64OfBytesLE bs928 56)
        (word64OfBytesLE bs928 104) (word64OfBytesLE bs928 128) (word64OfBytesLE bs928 472)
        (word64OfBytesLE bs928 480) 18446744073709551615#64
        (word128OfBytesLE bs928 40) (word128OfBytesLE bs928 64) (word128OfBytesLE bs928 88)
        (word128OfBytesLE bs928 112) (word128OfBytesLE bs928 136) (word128OfBytesLE bs928 152)
        (word128OfBytesLE bs928 168) (word128OfBytesLE bs928 184) (word128OfBytesLE bs928 200)
        (word128OfBytesLE bs928 216) (word128OfBytesLE bs928 232) (word128OfBytesLE bs928 248)
        (word128OfBytesLE bs928 264) (word128OfBytesLE bs928 280) (word128OfBytesLE bs928 296)
        (word128OfBytesLE bs928 312) (word128OfBytesLE bs928 328) (word128OfBytesLE bs928 344)
        (word128OfBytesLE bs928 360) (word128OfBytesLE bs928 376) (word128OfBytesLE bs928 392)
        (word128OfBytesLE bs928 408) (word128OfBytesLE bs928 424) (word128OfBytesLE bs928 440)
        (word64OfBytesLE bs928 464) (word64OfBytesLE bs928 80) (word64OfBytesLE bs928 456)
        (word64OfBytesLE bs928 16) (word64OfBytesLE bs928 920)
        b432 (leBytes128 (word128OfBytesLE bs928 888) ++ leBytes128 (word128OfBytesLE bs928 904))
        (List.take 376 (List.drop 512 bs928)) (leBytes128 (word128OfBytesLE bs928 488))
        _ (ptsToUninit ($ab 0 + 928#64) 3168) _
        (.ct1Sampled $s) (.ok { key := none, state := .ct1Sampled $s })
        ($Henc ∗ $Huc ∗ $Hdec) (MessageOwn $msgPtr $dqMsg $msg) (LogFilterOff pl $dqLog $logVal)
        $physAvail $slotsAvail $physAvail $slotsAvail
        $hout_bnd hb432 (by simp) (by simp [hbs928]) (by simp)
        (Nat.sub_le _ _) (Nat.sub_le _ _) habLo_rec (AtomSep.bupd_intro _) hself_rec ?_)
    · sep_cancel
    · have h928 := epilogueStateBytes_eq_928 bs928 hbs928
      simp only [epilogueSliceBytes, Nat.reduceAdd] at h928
      rw [h928, ← hbs928_def]
      have hpack := pack_ct1Sampled_statesOwn m.Block $outPtr $s $bsEnc $bsUc $bsDec $Henc $Huc $Hdec
        (by omega) $hbsEnc $hbsUc $hbsDec $hrec_enc $hrec_uc $hrec_dec
      have hopt := pack_optEpochSecret_none m.Block ($outPtr + 0x3a0#64) (word64OfBytesLE bs928 480)
        b432 (add_ofNat_bound (ptr := $outPtr) (n1 := 0x3a0) (n2 := 0x20) (by omega)) hb432
      dsimp only [vecNoneNicheWord] at hopt
      rw [← hbs928_def] at hopt
      dsimp only [StatesRecvResultOwn]
      sep_rw [hpack, hopt]; sep_perm))

private theorem ct1Sampled_blk119_unchanged (ab : AllocaId → BitVec 64) (hab : StatesRecvAbOk ab)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : Ct1St F) (encTag : BitVec 64) (bsEnc bsUc bsDec : List (BitVec 8))
    (Henc Huc Hdec : SepProp) (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hout_bnd : outPtr.toNat + 0x3c0 ≤ 2 ^ 64) (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hbsEnc : bsEnc.length = 400) (hbsUc : bsUc.length = 128) (hbsDec : bsDec.length = 400)
    (hw0_enc : word64OfBytesLE bsEnc 0 = encTag)
    (hrec_enc : RelocFn 400 bsEnc Henc (fun d => PolyEncoderTag64Own m.Block d .full s.sending_ct1))
    (hrec_uc : RelocFn 128 bsUc Huc (fun d => UnchunkedCt1SentOwn m.Block d .full s.uc))
    (hrec_dec : RelocFn 400 bsDec Hdec (fun d => PolyDecoderOwn m.Block d .full s.receiving_ek)) :
    ct1SampledUnchangedGoal deps contracts ab outPtr selfPtr msgPtr dqMsg dqLog logVal
      s encTag bsEnc bsUc bsDec Henc Huc Hdec msg physAvail slotsAvail 119 := by
  ct1_unchanged_body deps, contracts, ab, hab, outPtr, selfPtr, msgPtr, dqMsg, dqLog, logVal,
    s, encTag, bsEnc, bsUc, bsDec, Henc, Huc, Hdec, msg, physAvail, slotsAvail,
    hout_bnd, hbsEnc, hbsUc, hbsDec, hw0_enc, hrec_enc, hrec_uc, hrec_dec

private theorem ct1Sampled_blk134_unchanged (ab : AllocaId → BitVec 64) (hab : StatesRecvAbOk ab)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : Ct1St F) (encTag : BitVec 64) (bsEnc bsUc bsDec : List (BitVec 8))
    (Henc Huc Hdec : SepProp) (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hout_bnd : outPtr.toNat + 0x3c0 ≤ 2 ^ 64) (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hbsEnc : bsEnc.length = 400) (hbsUc : bsUc.length = 128) (hbsDec : bsDec.length = 400)
    (hw0_enc : word64OfBytesLE bsEnc 0 = encTag)
    (hrec_enc : RelocFn 400 bsEnc Henc (fun d => PolyEncoderTag64Own m.Block d .full s.sending_ct1))
    (hrec_uc : RelocFn 128 bsUc Huc (fun d => UnchunkedCt1SentOwn m.Block d .full s.uc))
    (hrec_dec : RelocFn 400 bsDec Hdec (fun d => PolyDecoderOwn m.Block d .full s.receiving_ek)) :
    ct1SampledUnchangedGoal deps contracts ab outPtr selfPtr msgPtr dqMsg dqLog logVal
      s encTag bsEnc bsUc bsDec Henc Huc Hdec msg physAvail slotsAvail 134 := by
  ct1_unchanged_body deps, contracts, ab, hab, outPtr, selfPtr, msgPtr, dqMsg, dqLog, logVal,
    s, encTag, bsEnc, bsUc, bsDec, Henc, Huc, Hdec, msg, physAvail, slotsAvail,
    hout_bnd, hbsEnc, hbsUc, hbsDec, hw0_enc, hrec_enc, hrec_uc, hrec_dec

/-- `blk 30 → 31..40 → tailCall 905 2`: write `epochOutOfRange` to `outPtr`, drop `s.uc` (5 ByteVecs),
`s.sending_ct1` (`sym 7`), and `s.receiving_ek` (`tailCall 905 2`). -/
private theorem ct1Sampled_err_drop_ok (ab : AllocaId → BitVec 64) (hab : StatesRecvAbOk ab)
    (outPtr selfPtr msgPtr : BitVec 64)
    (dqMsg dqLog : Dfrac) (logVal : BitVec 64) (s : Ct1St F)
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hout_bnd : outPtr.toNat + 0x3c0 ≤ 2 ^ 64) (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64) :
    StatesRecvReaches statesRecvL2 spqrStatesRecv_ccTable deps contracts ab outPtr selfPtr
      (.ct1Sampled s) (.error (.err (.epochOutOfRange msg.epoch)))
      (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal) physAvail slotsAvail 30
      [.int .w64 selfPtr, .int .w64 outPtr, .int .w64 msg.epoch]
      (ptsToUninit outPtr 960 ∗ StatesOwn m.Block selfPtr .full (.ct1Sampled s) ∗
        MessageOwn msgPtr dqMsg msg ∗
        m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗
        ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 4088) := by
  let resErr : CryptoVerification.LibsignalSpqrV1.StatesResult
      (CryptoVerification.LibsignalSpqrV1.V1Recv spqrPolyApi (spqrAuthApi F)) :=
    .error (.err (.epochOutOfRange msg.epoch))
  dsimp only [StatesRecvReaches, StatesOwn, UnchunkedCt1SentOwn, AuthenticatorOwn, PolyDecoderOwn]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜selfPtr.toNat + 928 ≤ 2 ^ 64⌝ ∗ _)
    (pure_sepConj_elim_left fun _ => ?_)
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(selfPtr + 0x190#64).toNat + 128 ≤ 2 ^ 64⌝ ∗ _)
    (pure_sepConj_elim_left fun _ => ?_)
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(selfPtr + 0x190#64).toNat + 48 ≤ 2 ^ 64⌝ ∗ _)
    (pure_sepConj_elim_left fun _ => ?_)
  refine Entails.trans (by sep_perm : _ ⊢
    (∃ₛ (decPad : List (BitVec 8)),
      ⌜(selfPtr + 0x210#64).toNat + 0x190 ≤ 2 ^ 64 ∧ s.receiving_ek.pts.length = 16 ∧
        s.receiving_ek.ptsNeeded < 2 ^ 64 ∧ decPad.length = 7⌝ ∗
      SortedSetSliceOwn m.Block (selfPtr + 0x210#64) .full s.receiving_ek.pts ∗
      ptsToU64 (selfPtr + 0x210#64 + 0x180#64) .full (BitVec.ofNat 64 s.receiving_ek.ptsNeeded) ∗
      ptsToU8 (selfPtr + 0x210#64 + 0x188#64) .full (if s.receiving_ek.isComplete then 1#8 else 0#8) ∗
      ptsTo (selfPtr + 0x210#64 + 0x189#64) .full decPad) ∗ _) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun decPad => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hdec_pts16, _, hdec_pad7⟩ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_alloca_split outPtr into [8, 1, 7, 8, 8, 928]
  -- Step to the first Op.load (rootKey.cap) in blk 30 (has both ElimUninit & ElimBupd!):
  prog_enter
  prog_steps
  -- Materialize outPtr padding & reclaim ab 0 probe while head op is Op.load:
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (outPtr + 9#64) 7 ∗ _) ?_
  refine uninit_materialize_left fun pad7 hpad7 => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (outPtr + 24#64) 8 ∗ _) ?_
  refine uninit_materialize_left fun pad8 hpad8 => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (outPtr + 32#64) 928 ∗ _) ?_
  refine uninit_materialize_left fun tail928 htail928 => ?_
  have herr_pack := statesRecvResultOwn_err_epochOutOfRange (F := F) m.Block outPtr msg.epoch
    pad7 pad8 tail928 hout_bnd hpad7 hpad8 htail928
  dsimp only [vecNoneNicheWord] at herr_pack
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 4088) ∗ _) ?_
  refine bupd_apply_left (reclaim_ab_probe_4096 ab) ?_
  -- Unpack all 5 ByteVecs of s.uc and reclaim their tails upfront:
  have hfree_tail : ∀ (cap : Nat) (ptr : BitVec 64) (bs : List (BitVec 8)),
      cap < 2 ^ 63 → bs.length ≤ cap →
      (ptsTo ptr .full bs ∗ ByteVecTail m.Block cap ptr bs.length) ⊢
        |==> (if cap = 0 then AtomSep.emp else ptsToUninit ptr cap ∗ m.Block ptr cap) := by
    intro cap ptr bs hcap hle
    by_cases h0 : cap = 0
    · subst h0; simp only [↓reduceIte]
      exact Entails.trans (byteVecTail_zero hle) (AtomSep.bupd_intro _)
    · simp only [h0, ↓reduceIte]
      exact byteVecTail_reclaim m h0 hle hcap
  have unpack5 : ∀ (off : BitVec 64) (bs : List (BitVec 8)) (R Q : SepProp) [AtomSep.IPM.ElimBupd Q],
      (∀ (cap : Nat) (ptr : BitVec 64), bs.length ≤ cap → cap < 2 ^ 63 → ptr ≠ 0#64 →
        (ptsToU64 (selfPtr + off) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (selfPtr + off + 8#64) .full ptr ∗
          ptsToU64 (selfPtr + off + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
          (if cap = 0 then AtomSep.emp else ptsToUninit ptr cap ∗ m.Block ptr cap) ∗ R) ⊢ Q) →
      (SpqrByteVecOwn m.Block (selfPtr + off) .full bs ∗ R) ⊢ Q := by
    intro off bs R Q _ hk
    refine open_byteVec fun cap ptr _ hle hcap hnn _ => ?_
    refine Entails.trans (by sep_perm : _ ⊢ (ptsTo ptr .full bs ∗ ByteVecTail m.Block cap ptr bs.length) ∗ _)
      (bupd_apply_left (hfree_tail cap ptr bs hcap hle) ?_)
    exact Entails.trans (by sep_perm) (hk cap ptr hle hcap hnn)
  refine Entails.trans (by sep_perm : _ ⊢ SpqrByteVecOwn m.Block (selfPtr + 0x190#64) .full s.uc.auth.rootKey ∗ _)
    (unpack5 0x190#64 s.uc.auth.rootKey _ _ fun rkCap rkPtr _ hrk_cap hrk_nn => ?_)
  refine Entails.trans (by sep_perm : _ ⊢ SpqrByteVecOwn m.Block (selfPtr + 0x1a8#64) .full s.uc.auth.macKey ∗ _)
    (unpack5 0x1a8#64 s.uc.auth.macKey _ _ fun mkCap mkPtr _ hmk_cap hmk_nn => ?_)
  refine Entails.trans (by sep_perm : _ ⊢ SpqrByteVecOwn m.Block (selfPtr + 0x1c0#64) .full s.uc.hdr ∗ _)
    (unpack5 0x1c0#64 s.uc.hdr _ _ fun hdCap hdPtr _ hhd_cap hhd_nn => ?_)
  refine Entails.trans (by sep_perm : _ ⊢ SpqrByteVecOwn m.Block (selfPtr + 0x1d8#64) .full s.uc.es ∗ _)
    (unpack5 0x1d8#64 s.uc.es _ _ fun esCap esPtr _ hes_cap hes_nn => ?_)
  refine Entails.trans (by sep_perm : _ ⊢ SpqrByteVecOwn m.Block (selfPtr + 0x1f0#64) .full s.uc.ct1 ∗ _)
    (unpack5 0x1f0#64 s.uc.ct1 _ _ fun ctCap ctPtr _ hct_cap hct_nn => ?_)
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  let errWp (bid : Nat) (args : List Val) : SepProp :=
    wpBlockTerm arm64V4Arch .erased (statesRecvEnvCtx deps contracts spqrStatesRecv_ccTable ab)
      {} statesRecvL2 ab
      (statesRecvIrPost deps contracts ab outPtr selfPtr (.ct1Sampled s) resErr
        (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal) physAvail slotsAvail)
      (statesRecvTailPost deps contracts outPtr selfPtr (.ct1Sampled s) resErr
        (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal) physAvail slotsAvail)
      (fun o _ => onExit o) bid args
  let coreFrame : SepProp :=
    StatesRecvResultOwn m.Block outPtr .full resErr ∗
    PolyEncoderTag64Own m.Block selfPtr .full s.sending_ct1 ∗
    SortedSetSliceOwn m.Block (selfPtr + 0x210#64) .full s.receiving_ek.pts ∗
    ptsToU64 (selfPtr + 0x390#64) .full (BitVec.ofNat 64 s.receiving_ek.ptsNeeded) ∗
    ptsToU8 (selfPtr + 0x398#64) .full (if s.receiving_ek.isComplete then 1#8 else 0#8) ∗
    ptsTo (selfPtr + 0x399#64) .full decPad ∗
    ptsToU64 (selfPtr + 0x190#64) .full (BitVec.ofNat 64 rkCap) ∗
    ptsToU64 (selfPtr + 0x198#64) .full rkPtr ∗
    ptsToU64 (selfPtr + 0x1a0#64) .full (BitVec.ofNat 64 s.uc.auth.rootKey.length) ∗
    ptsToU64 (selfPtr + 0x1a8#64) .full (BitVec.ofNat 64 mkCap) ∗
    ptsToU64 (selfPtr + 0x1b0#64) .full mkPtr ∗
    ptsToU64 (selfPtr + 0x1b8#64) .full (BitVec.ofNat 64 s.uc.auth.macKey.length) ∗
    ptsToU64 (selfPtr + 0x1c0#64) .full (BitVec.ofNat 64 hdCap) ∗
    ptsToU64 (selfPtr + 0x1c8#64) .full hdPtr ∗
    ptsToU64 (selfPtr + 0x1d0#64) .full (BitVec.ofNat 64 s.uc.hdr.length) ∗
    ptsToU64 (selfPtr + 0x1d8#64) .full (BitVec.ofNat 64 esCap) ∗
    ptsToU64 (selfPtr + 0x1e0#64) .full esPtr ∗
    ptsToU64 (selfPtr + 0x1e8#64) .full (BitVec.ofNat 64 s.uc.es.length) ∗
    ptsToU64 (selfPtr + 0x1f0#64) .full (BitVec.ofNat 64 ctCap) ∗
    ptsToU64 (selfPtr + 0x1f8#64) .full ctPtr ∗
    ptsToU64 (selfPtr + 0x200#64) .full (BitVec.ofNat 64 s.uc.ct1.length) ∗
    ptsToU64 (selfPtr + 0x208#64) .full s.uc.epoch ∗
    MessageOwn msgPtr dqMsg msg ∗ LogFilterOff pl dqLog logVal ∗ ptsToUninit (ab 0) 4096
  have hblk40 : (coreFrame ∗ m.Heap physAvail slotsAvail) ⊢ errWp 40 [.int .w64 selfPtr] := by
    dsimp only [coreFrame, errWp]
    prog_enter; prog_steps
    refine Entails.trans (by sep_perm : _ ⊢
      PolyEncoderTag64Own m.Block selfPtr .full s.sending_ct1 ∗ m.Heap physAvail slotsAvail ∗ _) ?_
    refine wpOps_call7_polyEncoderTag64 deps contracts ab selfPtr s.sending_ct1
      physAvail slotsAvail _ rfl (by omega) fun physMid P400 hpmid hP400 => ?_
    prog_steps
    refine wpTerm_tailCall_v5_void_args (sym := 905) (ccId := 2) (nArgs := 1)
      (abi := dropGlueSpec m.Heap (selfPtr + 0x210#64) 0x180
        (SortedSetSliceOwn m.Block (selfPtr + 0x210#64) .full s.receiving_ek.pts)
        physMid slotsAvail deps.dropSortedSet16SN)
      (xs := [selfPtr + 0x210#64])
      (Q := SortedSetSliceOwn m.Block (selfPtr + 0x210#64) .full s.receiving_ek.pts ∗
            m.Heap physMid slotsAvail)
      hab ⟨selfPtr + 0x210#64, s.receiving_ek.pts, physMid, slotsAvail, hdec_pts16, rfl⟩
      rfl rfl
      (by
        dsimp only [dropGlueSpec, regsOfGprList]
        simp only [List.getD_cons_zero]
        exact pure_sepConj_intro_left
          ⟨trivial, add_ofNat_bound (ptr := selfPtr) (n1 := 0x210) (n2 := 0x180) (by omega)⟩ Entails.rfl)
      (by sep_frame; exact Entails.rfl) ?_
    dsimp only [dropGlueSpec, statesRecvTailPost]
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun physAfter => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hpa => ?_
    refine Entails.trans (by sep_perm : _ ⊢ P400 ∗ _) (bupd_elim_left hP400 ?_)
    refine Entails.trans ?_ (AtomSep.bupd_mono (sepExists_intro _ physAfter))
    refine Entails.trans ?_ (AtomSep.bupd_mono (sepExists_intro _ slotsAvail))
    refine Entails.trans ?_ (AtomSep.bupd_mono (pure_sepConj_intro_left
      ⟨Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans hpmid hpa), Nat.sub_le _ _⟩ Entails.rfl))
    refine Entails.trans ?_ (AtomSep.bupd_mono (by sep_perm :
      (ptsToUninit selfPtr 928 ∗ (StatesRecvResultOwn m.Block outPtr .full resErr ∗
        MessageOwn msgPtr dqMsg msg ∗ m.Heap physAfter slotsAvail ∗
        LogFilterOff pl dqLog logVal)) ⊢ _))
    prog_alloca_reclaim
    sep_cancel
  have hdo_free : ∀ (freeBlk nextBlk : Nat) (ptrOff : BitVec 64) (cap : Nat) (ptr : BitVec 64)
      (P R : SepProp),
      ((freeBlk = 31 ∧ nextBlk = 32 ∧ ptrOff = 0x198#64) ∨
       (freeBlk = 33 ∧ nextBlk = 34 ∧ ptrOff = 0x1b0#64) ∨
       (freeBlk = 35 ∧ nextBlk = 36 ∧ ptrOff = 0x1c8#64) ∨
       (freeBlk = 37 ∧ nextBlk = 38 ∧ ptrOff = 0x1e0#64) ∨
       (freeBlk = 39 ∧ nextBlk = 40 ∧ ptrOff = 0x1f8#64)) →
      cap < 2 ^ 63 → ptr ≠ 0#64 →
      (P ⊢ ((if cap = 0 then AtomSep.emp else ptsToUninit ptr cap ∗ m.Block ptr cap) ∗
        ptsToU64 (selfPtr + ptrOff) .full ptr ∗ m.Heap physAvail slotsAvail) ∗ R) →
      ((ptsToU64 (selfPtr + ptrOff) .full ptr ∗ m.Heap physAvail slotsAvail ∗ R) ⊢
        errWp nextBlk [.int .w64 selfPtr]) →
      (P ⊢ if (BitVec.ofNat 64 cap == 0#64) = true then errWp nextBlk [.int .w64 selfPtr]
           else errWp freeBlk [.int .w64 selfPtr, .int .w64 (BitVec.ofNat 64 cap)]) := by
    intro freeBlk nextBlk ptrOff cap ptr P R hpair hcap hnn hpre hnext
    refine Entails.trans hpre ?_
    by_cases h0 : cap = 0
    · subst h0; simp only [↓reduceIte, beq_self_eq_true, AtomSep.emp_sepConj]
      exact Entails.trans (by sep_perm) hnext
    · have hne := bv64_beq_zero_false_of_ne hcap h0
      simp only [h0, hne, Bool.false_eq_true, ↓reduceIte, errWp]
      rcases hpair with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> (
        prog_enter; prog_steps
        apply wpOps_call_freeBlockNoRefund ptr cap physAvail slotsAvail hnn
        · rfl
        · sep_frame; exact Entails.rfl
        · prog_steps 1
          refine ProofLib.Arm64.V4.wpTerm_br_erased ?_
          dsimp only [ProofLib.V4.envGetList, ProofLib.V4.envGet]
          simp only [List.map, List.getD_cons_zero]
          exact Entails.trans (by sep_perm) hnext)
  have hblk38 : ((if ctCap = 0 then AtomSep.emp else ptsToUninit ctPtr ctCap ∗ m.Block ctPtr ctCap) ∗
        coreFrame ∗ m.Heap physAvail slotsAvail) ⊢ errWp 38 [.int .w64 selfPtr] := by
    dsimp only [coreFrame, errWp]; prog_enter; prog_steps
    exact hdo_free 39 40 0x1f8#64 ctCap ctPtr _ _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))
      hct_cap hct_nn (by sep_frame; exact Entails.rfl) (Entails.trans (by dsimp only [coreFrame]; sep_perm) hblk40)
  have hblk36 : ((if esCap = 0 then AtomSep.emp else ptsToUninit esPtr esCap ∗ m.Block esPtr esCap) ∗
        (if ctCap = 0 then AtomSep.emp else ptsToUninit ctPtr ctCap ∗ m.Block ctPtr ctCap) ∗
        coreFrame ∗ m.Heap physAvail slotsAvail) ⊢ errWp 36 [.int .w64 selfPtr] := by
    dsimp only [coreFrame, errWp]; prog_enter; prog_steps
    exact hdo_free 37 38 0x1e0#64 esCap esPtr _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
      hes_cap hes_nn (by sep_frame; exact Entails.rfl) (Entails.trans (by dsimp only [coreFrame]; sep_perm) hblk38)
  have hblk34 : ((if hdCap = 0 then AtomSep.emp else ptsToUninit hdPtr hdCap ∗ m.Block hdPtr hdCap) ∗
        (if esCap = 0 then AtomSep.emp else ptsToUninit esPtr esCap ∗ m.Block esPtr esCap) ∗
        (if ctCap = 0 then AtomSep.emp else ptsToUninit ctPtr ctCap ∗ m.Block ctPtr ctCap) ∗
        coreFrame ∗ m.Heap physAvail slotsAvail) ⊢ errWp 34 [.int .w64 selfPtr] := by
    dsimp only [coreFrame, errWp]; prog_enter; prog_steps
    exact hdo_free 35 36 0x1c8#64 hdCap hdPtr _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
      hhd_cap hhd_nn (by sep_frame; exact Entails.rfl) (Entails.trans (by dsimp only [coreFrame]; sep_perm) hblk36)
  have hblk32 : ((if mkCap = 0 then AtomSep.emp else ptsToUninit mkPtr mkCap ∗ m.Block mkPtr mkCap) ∗
        (if hdCap = 0 then AtomSep.emp else ptsToUninit hdPtr hdCap ∗ m.Block hdPtr hdCap) ∗
        (if esCap = 0 then AtomSep.emp else ptsToUninit esPtr esCap ∗ m.Block esPtr esCap) ∗
        (if ctCap = 0 then AtomSep.emp else ptsToUninit ctPtr ctCap ∗ m.Block ctPtr ctCap) ∗
        coreFrame ∗ m.Heap physAvail slotsAvail) ⊢ errWp 32 [.int .w64 selfPtr] := by
    dsimp only [coreFrame, errWp]; prog_enter; prog_steps
    exact hdo_free 33 34 0x1b0#64 mkCap mkPtr _ _ (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      hmk_cap hmk_nn (by sep_frame; exact Entails.rfl) (Entails.trans (by dsimp only [coreFrame]; sep_perm) hblk34)
  prog_steps
  simp only [ProofLib.V4.Tactics.val_encodeLE_w64, ProofLib.V4.Tactics.val_encodeLE_w8,
    ptsTo_leBytes64_eq_u64]
  have h4_u8 : ptsTo (outPtr + 8#64) .full [4#8] = ptsToU8 (outPtr + 8#64) .full 4#8 := rfl
  rw [h4_u8]; sep_rw [herr_pack]
  exact hdo_free 31 32 0x198#64 rkCap rkPtr _ _ (Or.inl ⟨rfl, rfl, rfl⟩) hrk_cap hrk_nn
    (by sep_frame; exact Entails.rfl) (Entails.trans (by dsimp only [coreFrame]; sep_perm) hblk32)

local macro "v5_drop_sorted16 " m:term "," deps:term "," ptr:term "," sets:term ","
    pa:term "," sa:term "," hlen:term "," hbnd:term "," pa':ident "," hpa':ident : tactic => `(tactic| (
  apply wpOps_call_dropGlue (Own := SortedSetSliceOwn ($m).Block ($ptr) .full ($sets))
    ($ptr) 0x180 ($pa) ($sa) ($deps).dropSortedSet16SN
  · exact ⟨$ptr, $sets, $pa, $sa, $hlen, rfl⟩
  · exact $hbnd
  · rfl
  · sep_frame; exact Entails.rfl
  intro $pa' $hpa'
))

/-! ## 3. `blk 137` (`decoded = none`: `ack = false` → `blk 148`, `ack = true` → `blk 138`) -/

private abbrev ct1Blk137Pre (ab : AllocaId → BitVec 64) (outPtr selfPtr msgPtr : BitVec 64)
    (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (bsEnc bsUc bsDec bsDec' : List (BitVec 8)) (Henc Huc Hdec' : SepProp)
    (optTail16 : List (BitVec 8)) (msg : Message spqrPolyApi) (physMid slotsMid : Nat) : SepProp :=
  ptsToUninit outPtr 960 ∗ ptsTo selfPtr .full bsEnc ∗ Henc ∗
    ptsTo (selfPtr + 0x190#64) .full bsUc ∗ Huc ∗ ptsTo (selfPtr + 0x210#64) .full bsDec ∗
    ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 2696 ∗
    ptsTo (ab 0 + 2704#64) .full bsDec' ∗ Hdec' ∗
    ptsToUninit (ab 0 + 3104#64) 544 ∗ ptsTo (ab 0 + 3648#64) .full bsUc ∗
    ptsToUninit (ab 0 + 3776#64) 8 ∗
    ptsToU64 (ab 0 + 3784#64) .full 18446744073709551615#64 ∗
    ptsTo (ab 0 + 3792#64) .full optTail16 ∗
    ptsToUninit (ab 0 + 3808#64) 288 ∗
    MessageOwn msgPtr dqMsg msg ∗
    m.Heap physMid slotsMid ∗ LogFilterOff pl dqLog logVal

private theorem epilogue_161_finish_ok (ab : AllocaId → BitVec 64) (hab : StatesRecvAbOk ab)
    (outPtr p1 p2 p3 p4 p5 p7 p10 p12 p34 p35 p36 : BitVec 64)
    (p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20 : BitVec 128)
    (p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : BitVec 128)
    (w400 w408 w416 w424 w480 : BitVec 64)
    (b432 b448 b496 b880 : List (BitVec 8))
    (P32 abHi selfFrame : SepProp)
    (selfPtr : BitVec 64)
    (stIn : States spqrPolyApi (spqrAuthApi F))
    (res : CryptoVerification.LibsignalSpqrV1.StatesResult
      (CryptoVerification.LibsignalSpqrV1.V1Recv spqrPolyApi (spqrAuthApi F)))
    (Hpay msgFull extraPost : SepProp)
    (physAvail slotsAvail physAfter slotsAfter : Nat)
    (hout_bnd : outPtr.toNat + 0x3c0 ≤ 2 ^ 64)
    (hb432 : b432.length = 16) (hb448 : b448.length = 32)
    (hb496 : b496.length = 376) (hb880 : b880.length = 16)
    (hpa : physAvail - statesRecvPhysNeed deps contracts stIn ≤ physAfter)
    (hsa : slotsAvail - statesRecvSlotsNeed deps contracts stIn ≤ slotsAfter)
    (hP32 : P32 ⊢ |==> ptsToUninit (ab 0 + 32#64) 8)
    (habHi : abHi ⊢ |==> ptsToUninit (ab 0 + 928#64) 3168)
    (hself : selfFrame ⊢ |==> ptsToUninit selfPtr 928)
    (hpack :
      (ptsTo outPtr .full
          (LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase.epilogueStateBytes
            p1 p2 p3 p4 p5 p7 p10 p12 p34 p35
            p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20
            p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33
            w400 w408 w416 w424 w480 b448 b496 b880) ∗
        ptsTo (outPtr + 0x3a0#64) .full (leBytes64 p36 ++ (leBytes64 p35 ++ b432)) ∗
        Hpay) ⊢
      StatesRecvResultOwn (F := F) m.Block outPtr .full res) :
    StatesRecvReaches statesRecvL2 spqrStatesRecv_ccTable deps contracts ab outPtr selfPtr
      stIn res msgFull extraPost physAvail slotsAvail 161
      [.int .w64 outPtr, .int .w64 p35, .int .w64 p12, .int .w64 p34,
       .int .w64 p36, .int .w64 p1, .int .w64 p3, .int .w64 p4]
      (epilogue174PreFlex ab outPtr w400 w408 w416 w424 w480 b432 b448 b496 b880
        (ptsToU64 (ab 0) .full 0#64 ∗
         ptsToU64 (ab 0 + 8#64) .full p7 ∗
         ptsToU64 (ab 0 + 16#64) .full p10 ∗
         ptsToU64 (ab 0 + 24#64) .full p5 ∗
         P32 ∗
         ptsToU64 (ab 0 + 40#64) .full p2 ∗
         ptsTo (ab 0 + 48#64) .full (leBytes128 p15) ∗
         ptsTo (ab 0 + 64#64) .full (leBytes128 p14) ∗
         ptsTo (ab 0 + 80#64) .full (leBytes128 p13) ∗
         ptsTo (ab 0 + 96#64) .full (leBytes128 p11) ∗
         ptsTo (ab 0 + 112#64) .full (leBytes128 p9) ∗
         ptsTo (ab 0 + 128#64) .full (leBytes128 p8) ∗
         ptsTo (ab 0 + 144#64) .full (leBytes128 p6) ∗
         ptsTo (ab 0 + 160#64) .full (leBytes128 p32) ∗
         ptsTo (ab 0 + 176#64) .full (leBytes128 p30) ∗
         ptsTo (ab 0 + 192#64) .full (leBytes128 p28) ∗
         ptsTo (ab 0 + 208#64) .full (leBytes128 p29) ∗
         ptsTo (ab 0 + 224#64) .full (leBytes128 p31) ∗
         ptsTo (ab 0 + 240#64) .full (leBytes128 p26) ∗
         ptsTo (ab 0 + 256#64) .full (leBytes128 p27) ∗
         ptsTo (ab 0 + 272#64) .full (leBytes128 p16) ∗
         ptsTo (ab 0 + 288#64) .full (leBytes128 p24) ∗
         ptsTo (ab 0 + 304#64) .full (leBytes128 p25) ∗
         ptsTo (ab 0 + 320#64) .full (leBytes128 p22) ∗
         ptsTo (ab 0 + 336#64) .full (leBytes128 p23) ∗
         ptsTo (ab 0 + 352#64) .full (leBytes128 p20) ∗
         ptsTo (ab 0 + 368#64) .full (leBytes128 p19) ∗
         ptsTo (ab 0 + 384#64) .full (leBytes128 p18) ∗
         ptsTo (ab 0 + 400#64) .full (leBytes128 p17) ∗
         ptsTo (ab 0 + 416#64) .full (leBytes128 p33))
        abHi
        (selfFrame ∗ Hpay ∗ msgFull ∗ m.Heap physAfter slotsAfter ∗ extraPost)) := by
  dsimp only [StatesRecvReaches, epilogue174PreFlex]
  prog_enter
  prog_steps 56
  refine ProofLib.Arm64.V4.wpOps_nil_erased (ProofLib.Arm64.V4.wpTerm_br_erased ?_)
  dsimp only [ProofLib.V4.envGetList, ProofLib.V4.envGet]
  simp only [List.map, List.getD_cons_zero, List.getD_cons_succ]
  have habLo :
      (ptsToU64 (ab 0) .full 0#64 ∗ ptsToU64 (ab 0 + 8#64) .full p7 ∗
        ptsToU64 (ab 0 + 16#64) .full p10 ∗ ptsToU64 (ab 0 + 24#64) .full p5 ∗ P32 ∗
        ptsToU64 (ab 0 + 40#64) .full p2 ∗
        ptsTo (ab 0 + 48#64) .full (leBytes128 p15) ∗ ptsTo (ab 0 + 64#64) .full (leBytes128 p14) ∗
        ptsTo (ab 0 + 80#64) .full (leBytes128 p13) ∗ ptsTo (ab 0 + 96#64) .full (leBytes128 p11) ∗
        ptsTo (ab 0 + 112#64) .full (leBytes128 p9) ∗ ptsTo (ab 0 + 128#64) .full (leBytes128 p8) ∗
        ptsTo (ab 0 + 144#64) .full (leBytes128 p6) ∗ ptsTo (ab 0 + 160#64) .full (leBytes128 p32) ∗
        ptsTo (ab 0 + 176#64) .full (leBytes128 p30) ∗ ptsTo (ab 0 + 192#64) .full (leBytes128 p28) ∗
        ptsTo (ab 0 + 208#64) .full (leBytes128 p29) ∗ ptsTo (ab 0 + 224#64) .full (leBytes128 p31) ∗
        ptsTo (ab 0 + 240#64) .full (leBytes128 p26) ∗ ptsTo (ab 0 + 256#64) .full (leBytes128 p27) ∗
        ptsTo (ab 0 + 272#64) .full (leBytes128 p16) ∗ ptsTo (ab 0 + 288#64) .full (leBytes128 p24) ∗
        ptsTo (ab 0 + 304#64) .full (leBytes128 p25) ∗ ptsTo (ab 0 + 320#64) .full (leBytes128 p22) ∗
        ptsTo (ab 0 + 336#64) .full (leBytes128 p23) ∗ ptsTo (ab 0 + 352#64) .full (leBytes128 p20) ∗
        ptsTo (ab 0 + 368#64) .full (leBytes128 p19) ∗ ptsTo (ab 0 + 384#64) .full (leBytes128 p18) ∗
        ptsTo (ab 0 + 400#64) .full (leBytes128 p17) ∗ ptsTo (ab 0 + 416#64) .full (leBytes128 p33)) ⊢
        |==> ptsToUninit (ab 0) 432 := by
    refine Entails.trans (by sep_perm : _ ⊢ P32 ∗ _) (bupd_elim_left hP32 ?_)
    prog_alloca_reclaim
  exact Entails.trans (by sep_perm)
    (epilogue_174_finish_ok deps contracts ab hab outPtr selfPtr p1 p2 p3 p4 p5 p7 p10 p12 p34 p35 p36
      p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33
      w400 w408 w416 w424 w480 b432 b448 b496 b880 _ abHi selfFrame stIn res Hpay msgFull
      extraPost physAvail slotsAvail physAfter slotsAfter hout_bnd hb432 hb448 hb496 hb880
      hpa hsa habLo habHi hself hpack)

private theorem pack_ct1Ack_epilogue (block : BitVec 64 → Nat → SepProp) (outPtr w480 : BitVec 64)
    (uc : CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1Sent (spqrAuthApi F))
    (dec' : PolyDecoder) (bsUc bsDec' b432 b448 b520 : List (BitVec 8)) (Huc Hdec' : SepProp)
    (hout_bnd : outPtr.toNat + 0x3c0 ≤ 2 ^ 64)
    (huc : bsUc.length = 128) (hdec' : bsDec'.length = 400)
    (hb432 : b432.length = 16) (hb448 : b448.length = 32) (hb520 : b520.length = 352)
    (hrec_uc : RelocFn 128 bsUc Huc (fun d => UnchunkedCt1SentOwn block d .full uc))
    (hrec_dec' : RelocFn 400 bsDec' Hdec' (fun d => PolyDecoderOwn block d .full dec')) :
    let bs528' := bsUc ++ bsDec'
    (ptsTo outPtr .full
      (epilogueSliceBytes (word64OfBytesLE bs528' 496) (BitVec.zeroExtend 64 11#32)
        (word64OfBytesLE bs528' 464) (word64OfBytesLE bs528' 472)
        (word64OfBytesLE bs528' 456) (word64OfBytesLE bs528' 448) w480 bs528' b448
        (leBytes128 (word128OfBytesLE bs528' 504) ++
          (leBytes64 (word64OfBytesLE bs528' 520) ++ b520))
        (leBytes128 (word128OfBytesLE bs528' 480)) 0) ∗
      ptsTo (outPtr + 0x3a0#64) .full
        (leBytes64 18446744073709551615#64 ++
          (leBytes64 (word64OfBytesLE bs528' 472) ++ b432)) ∗ (Huc ∗ Hdec')) ⊢
      StatesRecvResultOwn (F := F) block outPtr .full
        (.ok { key := none, state := .ct1Acknowledged { uc := uc, receiving_ek := dec' } }) := by
  intro bs528'
  have hbs528' : bs528'.length = 528 := by simp [bs528', huc, hdec']
  have hpref := epilogueStateBytes_take536_off 11#64 w480 bs528' b448 b520 0 (by omega)
  rw [List.drop_zero, List.take_of_length_le (by omega : bs528'.length ≤ 528)] at hpref
  refine pack_epilogue_result_none block outPtr 11#64 528
    (.ct1Acknowledged { uc := uc, receiving_ek := dec' }) _ bs528' b432 (Huc ∗ Hdec')
    (word64OfBytesLE bs528' 472) hout_bnd
    (epilogueStateBytes_length hb448 (by simp [hb520]) (by simp))
    (by omega) hbs528' hb432
    (by simpa only [BitVec.reduceZeroExtend, Nat.zero_add] using hpref) fun tail htail => ?_
  dsimp only [StatesOwn, bs528']
  refine Entails.trans ?_ (sepExists_intro _ tail)
  refine pure_sepConj_intro_left ⟨by omega, htail⟩ ?_
  have h536 : BitVec.ofNat 64 (8 + 528) = 0x218#64 := by decide
  rw [h536, ptsTo_append (by omega)]
  have h128 : BitVec.ofNat 64 bsUc.length = 0x80#64 := by rw [huc]
  rw [h128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hr1 := hrec_uc (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 128) (by omega))
  have hr2 := hrec_dec' (outPtr + 0x88#64) (add_ofNat_bound (ptr := outPtr) (n1 := 0x88) (n2 := 400) (by omega))
  sep_rw [hr1, hr2]; sep_cancel

private theorem ct1Sampled_blk137_ack_false (ab : AllocaId → BitVec 64) (hab : StatesRecvAbOk ab)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : Ct1St F) (dec' : PolyDecoder) (encTag : BitVec 64)
    (bsEnc bsUc bsDec bsDec' optTail16 : List (BitVec 8)) (Henc Huc Hdec' : SepProp)
    (msg : Message spqrPolyApi) (physAvail slotsAvail physMid slotsMid : Nat)
    (hout_bnd : outPtr.toNat + 0x3c0 ≤ 2 ^ 64)
    (henc : bsEnc.length = 400) (huc : bsUc.length = 128) (hdec : bsDec.length = 400)
    (hdec' : bsDec'.length = 400) (hopt : optTail16.length = 16)
    (hw0_enc : word64OfBytesLE bsEnc 0 = encTag) (henc_tag : encTag = 0#64 ∨ encTag = 1#64)
    (hrec_enc : RelocFn 400 bsEnc Henc (fun d => PolyEncoderTag64Own m.Block d .full s.sending_ct1))
    (hrec_uc : RelocFn 128 bsUc Huc (fun d => UnchunkedCt1SentOwn m.Block d .full s.uc))
    (hrec_dec' : RelocFn 400 bsDec' Hdec' (fun d => PolyDecoderOwn m.Block d .full dec'))
    (hpmid : physAvail - statesRecvPhysNeed deps contracts (.ct1Sampled s) ≤ physMid)
    (hsmid : slotsAvail - statesRecvSlotsNeed deps contracts (.ct1Sampled s) ≤ slotsMid) :
    let resSt : States spqrPolyApi (spqrAuthApi F) :=
      .ct1Sampled { uc := s.uc, sending_ct1 := s.sending_ct1, receiving_ek := dec' }
    StatesRecvReaches statesRecvL2 spqrStatesRecv_ccTable deps contracts ab outPtr selfPtr
      (.ct1Sampled s) (.ok { key := none, state := resSt }) (MessageOwn msgPtr dqMsg msg)
      (LogFilterOff pl dqLog logVal) physAvail slotsAvail 137
      [.int .w64 outPtr, .int .w64 msgPtr, .int .w64 0#64, .int .w64 (selfPtr + 264#64),
       .int .w64 selfPtr, .int .w64 encTag, .int .w64 (ab 0 + 4160#64)]
      (ct1Blk137Pre (pl := pl) (m := m) ab outPtr selfPtr msgPtr dqMsg dqLog logVal
        bsEnc bsUc bsDec bsDec' Henc Huc Hdec' optTail16 msg physMid slotsMid) := by
  intro resSt
  dsimp only [StatesRecvReaches, ct1Blk137Pre]
  prog_alloca_split (ab 0 + 8#64) into
    [8, 8, 8, 8, 8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
     16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
     8, 8, 8, 8, 16, 16, 16, 8, 8, 376, 8, 16, 16, 8, 392, 480, 400, 480]
  prog_alloca_split (ab 0 + 3104#64) into [64, 16, 16, 16, 8, 376, 48]
  prog_alloca_split (ab 0 + 3808#64) into [240, 16, 8, 24]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_enter
  prog_steps
  v5_memcpy_uninit (ab 0 + 1824#64), (ab 0 + 2704#64), 400, bsDec',
    hdec', (hab_ab_bnd hab 1824 400 (by omega)), (hab_ab_bnd hab 2704 400 (by omega))
  sep_rw [join_ptsTo_pair selfPtr .full bsEnc bsUc 400 henc (by omega)]
  generalize hbs528_def : bsEnc ++ bsUc = bs528
  have hbs528 : bs528.length = 528 := by rw [← hbs528_def]; simp [henc, huc]
  sep_rw [ptsTo_split_at (ab 0 + 2704#64) .full bsDec' 8 (by omega) (by omega)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  generalize hbsDec8_def : List.take 8 bsDec' = bsDec8
  have hbsDec8 : bsDec8.length = 8 := by rw [← hbsDec8_def]; simp [hdec']
  generalize hbsDec392_def : List.drop 8 bsDec' = bsDec392
  have hbsDec392 : bsDec392.length = 392 := by rw [← hbsDec392_def]; simp [hdec']
  prog_steps; prog_steps
  rw [or8_of_mod16 hab.1]
  v5_memcpy_uninit (ab 0 + 952#64), (ab 0 + 2712#64), 392, bsDec392,
    hbsDec392, (hab_ab_bnd hab 952 392 (by omega)), (hab_ab_bnd hab 2712 392 (by omega))
  prog_steps
  simp (discharger := first | omega | (rw [hbs528]; omega) | (rw [hbsDec8]; omega)) only [
    ProofLib.V4.MemW.bytes, val_decodeLE_w64_slice, val_decodeLE_w128_slice,
    ProofLib.V4.Tactics.val_encodeLE_w64, ProofLib.V4.Tactics.val_encodeLE_w128,
    ptsTo_leBytes64_eq_u64]
  let bs928 := bs528 ++ bsDec'
  have hbs928 : bs928.length = 928 := by simp [bs928, hbs528, hdec']
  have hjoin416 :
      (ptsTo (ab 0 + 928#64) .full (leBytes128 (word128OfBytesLE bs528 512)) ∗
        ptsToU64 (ab 0 + 944#64) .full (word64OfBytesLE bsDec' 0) ∗
        ptsTo (ab 0 + 952#64) .full bsDec392) ⊢
      ptsTo (ab 0 + 928#64) .full (List.drop 512 bs928) := by
    dsimp only [ptsToU64]
    rw [← hbsDec392_def, ← word64_take0 bsDec' 8 0 (by omega), leBytes64_word64_0 _ (by simp [hdec'])]
    have h512 : leBytes128 (word128OfBytesLE bs528 512) = List.drop 512 bs528 := by
      have h := word128_drop_k bs528 512 0; simp only [Nat.add_zero] at h
      rw [← h]; exact leBytes128_word128_0 _ (by simp [hbs528])
    rw [h512]
    have hcat : List.drop 512 bs528 ++ (List.take 8 bsDec' ++ List.drop 8 bsDec') = List.drop 512 bs928 := by
      rw [List.take_append_drop]
      exact (List.drop_append_of_le_length (by omega : 512 ≤ bs528.length)).symm
    rw [← hcat, ptsTo_append (by simp [hbs528, hdec']), ptsTo_append (by simp [hdec'])]
    have ha1 : BitVec.ofNat 64 (List.drop 512 bs528).length = 16#64 := by simp [hbs528]
    have ha2 : BitVec.ofNat 64 (List.take 8 bsDec').length = 8#64 := by simp [hdec']
    rw [ha1, ha2]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  sep_rw [hjoin416]
  sep_rw [ptsTo_split_at (ab 0 + 928#64) .full (List.drop 512 bs928) 376
    (by simp [hbs928]) (by simp [hbs928])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop]
  sep_rw [ptsTo_split_at (ab 0 + 1304#64) .full (List.drop 888 bs928) 16
    (by simp [hbs928]) (by simp [hbs928])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop]
  sep_rw [ptsTo_split_at (ab 0 + 1320#64) .full (List.drop 904 bs928) 16
    (by simp [hbs928]) (by simp [hbs928])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop]
  generalize hbs376_def : List.take 376 (List.drop 512 bs928) = bs376
  have hbs376 : bs376.length = 376 := by rw [← hbs376_def]; simp [hbs928]
  generalize hbs16a_def : List.take 16 (List.drop 888 bs928) = bs16a
  have hbs16a : bs16a.length = 16 := by rw [← hbs16a_def]; simp [hbs928]
  generalize hbs16b_def : List.take 16 (List.drop 904 bs928) = bs16b
  have hbs16b : bs16b.length = 16 := by rw [← hbs16b_def]; simp [hbs928]
  generalize hbs8_def : List.drop 920 bs928 = bs8
  have hbs8 : bs8.length = 8 := by rw [← hbs8_def]; simp [hbs928]
  v5_memcpy_uninit (ab 0 + 3224#64), (ab 0 + 928#64), 376, bs376,
    hbs376, (hab_ab_bnd hab 3224 376 (by omega)), (hab_ab_bnd hab 928 376 (by omega))
  prog_steps
  have henc_zero :
      encTag - BitVec.zeroExtend 64 (if (encTag == 0#64) = true then 0#32 else 1#32) = 0#64 := by
    rcases henc_tag with rfl | rfl <;> decide
  rw [henc_zero]
  simp only [show (1#64 : BitVec 64).slt 0#64 = false from rfl, Bool.false_eq_true, ↓reduceIte]
  prog_enter
  prog_steps
  v5_memcpy_uninit (ab 0 + 528#64), (ab 0 + 3224#64), 376, bs376,
    hbs376, (hab_ab_bnd hab 528 376 (by omega)), (hab_ab_bnd hab 3224 376 (by omega))
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 464#64) 16 ∗ _) ?_
  refine uninit_materialize_left fun b432 hb432 => ?_
  prog_steps 12
  refine ProofLib.Arm64.V4.wpOps_nil_erased (ProofLib.Arm64.V4.wpTerm_br_erased ?_)
  dsimp only [ProofLib.V4.envGetList, ProofLib.V4.envGet]
  simp only [List.map, List.getD_cons_zero, List.getD_cons_succ]
  simp (discharger := first | omega | (rw [hbs16a]; omega) | (rw [hbs16b]; omega) | (rw [hbs8]; omega)) only [
    val_decodeLE_w64_slice, val_decodeLE_w128_slice,
    ProofLib.V4.Tactics.val_encodeLE_w64, ProofLib.V4.Tactics.val_encodeLE_w128,
    ptsTo_leBytes64_eq_u64]
  rw [Val.encodeLE_decodeLE .w64 (by simp), Val.encodeLE_decodeLE .w128 (by simp),
    Val.encodeLE_decodeLE .w128 (by simp), ptsTo_leBytes64_eq_u64]
  have h16a : word128OfBytesLE bs16a 0 = word128OfBytesLE bs928 888 := by
    rw [← hbs16a_def]; exact word128_take_drop_k bs928 888 16 0 (by omega)
  have h16b : word128OfBytesLE bs16b 0 = word128OfBytesLE bs928 904 := by
    rw [← hbs16b_def]; exact word128_take_drop_k bs928 904 16 0 (by omega)
  have hw8 : word64OfBytesLE bs8 0 = word64OfBytesLE bs928 920 := by
    rw [← hbs8_def]; exact word64_drop_k bs928 920 0
  rw [h16a, h16b, hw8]
  have hjoin480 := join_32_16_16 (ab 0 + 480#64) (word128OfBytesLE bs928 888) (word128OfBytesLE bs928 904)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hjoin480
  sep_rw [hjoin480]
  have hself_reclaim : (ptsTo selfPtr .full bs528 ∗ ptsTo (selfPtr + 528#64) .full bsDec) ⊢
      |==> ptsToUninit selfPtr 928 :=
    bupd_uninit_step (addr := selfPtr) (m := 528) (n := 400) (by decide)
      (ptsTo_bupd_uninit_len hbs528) (ptsTo_bupd_uninit_len hdec)
  have habHi_reclaim :
      (ptsTo (ab 0 + 928#64) .full bs376 ∗ ptsTo (ab 0 + 1304#64) .full bs16a ∗
        ptsTo (ab 0 + 1320#64) .full bs16b ∗ ptsTo (ab 0 + 1336#64) .full bs8 ∗
        ptsToUninit (ab 0 + 1344#64) 480 ∗ ptsTo (ab 0 + 1824#64) .full bsDec' ∗
        ptsToUninit (ab 0 + 2224#64) 480 ∗ ptsTo (ab 0 + 2704#64) .full bsDec8 ∗
        ptsTo (ab 0 + 2712#64) .full bsDec392 ∗ ptsToUninit (ab 0 + 3104#64) 64 ∗
        ptsTo (ab 0 + 3168#64) .full (leBytes128 (word128OfBytesLE bs528 488)) ∗
        ptsTo (ab 0 + 3184#64) .full (leBytes128 (word128OfBytesLE bs928 888)) ∗
        ptsTo (ab 0 + 3200#64) .full (leBytes128 (word128OfBytesLE bs928 904)) ∗
        ptsToU64 (ab 0 + 3216#64) .full (word64OfBytesLE bs928 920) ∗
        ptsTo (ab 0 + 3224#64) .full bs376 ∗ ptsToUninit (ab 0 + 3600#64) 48 ∗
        ptsTo (ab 0 + 3648#64) .full bsUc ∗ ptsToUninit (ab 0 + 3776#64) 8 ∗
        ptsToU64 (ab 0 + 3784#64) .full 18446744073709551615#64 ∗
        ptsTo (ab 0 + 3792#64) .full optTail16 ∗ ptsToUninit (ab 0 + 3808#64) 240 ∗
        ptsTo (ab 0 + 4048#64) .full (leBytes128 (word128OfBytesLE bs528 512)) ∗
        ptsToU64 (ab 0 + 4064#64) .full (word64OfBytesLE bsDec' 0) ∗
        ptsToUninit (ab 0 + 4072#64) 24) ⊢ |==> ptsToUninit (ab 0 + 928#64) 3168 := by
    reclaim_from ab 0, 928#64
  refine Entails.trans ?_
    (epilogue_161_finish_ok deps contracts ab hab outPtr
      (word64OfBytesLE bs528 504) (word64OfBytesLE bs528 24) encTag
      (word64OfBytesLE bs528 8) (word64OfBytesLE bs528 32) (word64OfBytesLE bs528 56)
      (word64OfBytesLE bs528 104) (word64OfBytesLE bs528 128) (word64OfBytesLE bs528 472)
      (word64OfBytesLE bs528 480) 18446744073709551615#64
      (word128OfBytesLE bs528 40) (word128OfBytesLE bs528 64) (word128OfBytesLE bs528 88)
      (word128OfBytesLE bs528 112) (word128OfBytesLE bs528 136) (word128OfBytesLE bs528 152)
      (word128OfBytesLE bs528 168) (word128OfBytesLE bs528 184) (word128OfBytesLE bs528 200)
      (word128OfBytesLE bs528 216) (word128OfBytesLE bs528 232) (word128OfBytesLE bs528 248)
      (word128OfBytesLE bs528 264) (word128OfBytesLE bs528 280) (word128OfBytesLE bs528 296)
      (word128OfBytesLE bs528 312) (word128OfBytesLE bs528 328) (word128OfBytesLE bs528 344)
      (word128OfBytesLE bs528 360) (word128OfBytesLE bs528 376) (word128OfBytesLE bs528 392)
      (word128OfBytesLE bs528 408) (word128OfBytesLE bs528 424) (word128OfBytesLE bs528 440)
      (word64OfBytesLE bs528 464) (word64OfBytesLE bs528 80) (word64OfBytesLE bs528 456)
      (word64OfBytesLE bs528 16) (word64OfBytesLE bs928 920)
      b432
      (leBytes128 (word128OfBytesLE bs928 888) ++ leBytes128 (word128OfBytesLE bs928 904))
      bs376 (leBytes128 (word128OfBytesLE bs528 488))
      (ptsToU64 (ab 0 + 32#64) .full (word64OfBytesLE bs528 480)) _ _ selfPtr
      (.ct1Sampled s) (.ok { key := none, state := resSt }) (Henc ∗ Huc ∗ Hdec')
      (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal)
      physAvail slotsAvail physMid slotsMid hout_bnd hb432 (by simp) hbs376 (by simp)
      hpmid hsmid (ptsToU64_bupd_uninit _ _) habHi_reclaim hself_reclaim ?_)
  · dsimp only [epilogue174PreFlex]
    sep_perm
  · have hw0_928 : encTag = word64OfBytesLE bs928 0 := by
      rw [← hw0_enc]; dsimp only [bs928]
      rw [word64OfBytesLE_append_left bs528 bsDec' 0 (by omega), ← hbs528_def,
          word64OfBytesLE_append_left bsEnc bsUc 0 (by omega)]
    have hpack := pack_ct1Sampled_statesOwn m.Block outPtr
      { uc := s.uc, sending_ct1 := s.sending_ct1, receiving_ek := dec' }
      bsEnc bsUc bsDec' Henc Huc Hdec' (by omega) henc huc hdec' hrec_enc hrec_uc hrec_dec'
    have h928eq : bsEnc ++ (bsUc ++ bsDec') = bs928 := by
      dsimp only [bs928]; rw [← hbs528_def, List.append_assoc]
    rw [h928eq] at hpack
    have hopt_none := pack_optEpochSecret_none m.Block (outPtr + 0x3a0#64) (word64OfBytesLE bs928 480)
      b432 (add_ofNat_bound (ptr := outPtr) (n1 := 0x3a0) (n2 := 0x20) (by omega)) hb432
    dsimp only [vecNoneNicheWord] at hopt_none
    dsimp only [resSt, StatesRecvResultOwn]
    rw [hw0_928, ← hbs376_def]
    simp (discharger := omega) only [
      ← word64OfBytesLE_append_left bs528 bsDec', ← word128OfBytesLE_append_left bs528 bsDec',
      show bs528 ++ bsDec' = bs928 from rfl]
    have h928 := epilogueStateBytes_eq_928 bs928 hbs928
    simp only [epilogueSliceBytes, Nat.reduceAdd] at h928
    rw [h928]
    sep_rw [hpack, hopt_none]; sep_cancel

private theorem ct1Sampled_blk137_ack_true (ab : AllocaId → BitVec 64) (hab : StatesRecvAbOk ab)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : Ct1St F) (dec' : PolyDecoder) (encTag : BitVec 64)
    (bsEnc bsUc bsDec bsDec' optTail16 : List (BitVec 8)) (Henc Huc Hdec' : SepProp)
    (msg : Message spqrPolyApi) (physAvail slotsAvail physMid slotsMid : Nat)
    (hout_bnd : outPtr.toNat + 0x3c0 ≤ 2 ^ 64) (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (_henc : bsEnc.length = 400) (huc : bsUc.length = 128) (hdec : bsDec.length = 400)
    (hdec' : bsDec'.length = 400) (hopt : optTail16.length = 16)
    (hrec_enc : RelocFn 400 bsEnc Henc (fun d => PolyEncoderTag64Own m.Block d .full s.sending_ct1))
    (hrec_uc : RelocFn 128 bsUc Huc (fun d => UnchunkedCt1SentOwn m.Block d .full s.uc))
    (hrec_dec' : RelocFn 400 bsDec' Hdec' (fun d => PolyDecoderOwn m.Block d .full dec'))
    (hpmid : physAvail - statesRecvPhysNeed deps contracts (.ct1Sampled s) ≤ physMid)
    (hsmid : slotsAvail - statesRecvSlotsNeed deps contracts (.ct1Sampled s) ≤ slotsMid) :
    let resSt : States spqrPolyApi (spqrAuthApi F) :=
      .ct1Acknowledged { uc := s.uc, receiving_ek := dec' }
    StatesRecvReaches statesRecvL2 spqrStatesRecv_ccTable deps contracts ab outPtr selfPtr
      (.ct1Sampled s) (.ok { key := none, state := resSt }) (MessageOwn msgPtr dqMsg msg)
      (LogFilterOff pl dqLog logVal) physAvail slotsAvail 137
      [.int .w64 outPtr, .int .w64 msgPtr, .int .w64 1#64, .int .w64 (selfPtr + 264#64),
       .int .w64 selfPtr, .int .w64 encTag, .int .w64 (ab 0 + 4160#64)]
      (ct1Blk137Pre (pl := pl) (m := m) ab outPtr selfPtr msgPtr dqMsg dqLog logVal
        bsEnc bsUc bsDec bsDec' Henc Huc Hdec' optTail16 msg physMid slotsMid) := by
  intro resSt
  dsimp only [StatesRecvReaches, ct1Blk137Pre]
  prog_alloca_split (ab 0 + 8#64) into
    [8, 8, 8, 8, 8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
     16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
     8, 8, 8, 8, 16, 32, 8, 8, 16, 8, 352, 8, 16, 16, 8, 392, 1360]
  prog_alloca_split (ab 0 + 3104#64) into [64, 16, 16, 16, 8, 376, 48]
  prog_alloca_split (ab 0 + 3808#64) into [16, 272]
  split_cells (selfPtr + 0x190#64), bsUc, w128_hd, huc
  split_cells (ab 0 + 2704#64), bsDec', w400_dec, hdec'
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [hrec_enc selfPtr (by omega)]
  prog_enter
  prog_steps 4
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 952#64) 392 ∗ _) ?_
  refine uninit_materialize_left fun b920 hb920 => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 464#64) 16 ∗ _) ?_
  refine uninit_materialize_left fun b432 hb432 => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 480#64) 32 ∗ _) ?_
  refine uninit_materialize_left fun b448 hb448 => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 512#64) 8 ∗ _) ?_
  refine uninit_materialize_left fun b480 hb480 => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 552#64) 352 ∗ _) ?_
  refine uninit_materialize_left fun b520 hb520 => ?_
  prog_steps; prog_steps
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
    PolyEncoderTag64Own m.Block selfPtr .full s.sending_ct1 ∗ m.Heap physMid slotsMid ∗ _) ?_
  refine wpOps_call7_polyEncoderTag64 deps contracts ab
    selfPtr s.sending_ct1 physMid slotsMid _ rfl (by omega)
    fun physMid2 P400 hpmid2 hP400 => ?_
  prog_steps
  simp only [ProofLib.V4.Tactics.val_encodeLE_w64, ProofLib.V4.Tactics.val_encodeLE_w128,
    ptsTo_leBytes64_eq_u64]
  let b896_all := leBytes128 (word128OfBytesLE bsDec' 376) ++
    (leBytes64 (word64OfBytesLE bsDec' 392) ++ b920)
  have hb896_all : b896_all.length = 416 := by simp [b896_all, hb920]
  have hjoin896 := join_16_8_rem (ab 0 + 928#64)
    (word128OfBytesLE bsDec' 376) (word64OfBytesLE bsDec' 392) b920 hb920
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hjoin896
  sep_rw [hjoin896]
  sep_rw [ptsTo_split_at (ab 0 + 928#64) .full b896_all 376 (by omega) (by omega)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [ptsTo_split_at (ab 0 + 1304#64) .full (List.drop 376 b896_all) 16
    (by simp [hb896_all]) (by simp [hb896_all])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop]
  sep_rw [ptsTo_split_at (ab 0 + 1320#64) .full (List.drop 392 b896_all) 16
    (by simp [hb896_all]) (by simp [hb896_all])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop]
  generalize hb376_def : List.take 376 b896_all = b376
  have hb376 : b376.length = 376 := by rw [← hb376_def]; simp [hb896_all]
  generalize hb16a_def : List.take 16 (List.drop 376 b896_all) = b16a
  have hb16a : b16a.length = 16 := by rw [← hb16a_def]; simp [hb896_all]
  generalize hb16b_def : List.take 16 (List.drop 392 b896_all) = b16b
  have hb16b : b16b.length = 16 := by rw [← hb16b_def]; simp [hb896_all]
  generalize hb8_def : List.drop 408 b896_all = b8
  have hb8 : b8.length = 8 := by rw [← hb8_def]; simp [hb896_all]
  v5_memcpy_uninit (ab 0 + 3224#64), (ab 0 + 928#64), 376, b376,
    hb376, (hab_ab_bnd hab 3224 376 (by omega)), (hab_ab_bnd hab 928 376 (by omega))
  sep_rw [ptsTo_split_at (ab 0 + 928#64) .full b376 16 (by omega) (by omega)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [ptsTo_split_at (ab 0 + 944#64) .full (List.drop 16 b376) 8 (by simp [hb376]) (by simp [hb376])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop]
  sep_rw [ptsTo_split_at (ab 0 + 3224#64) .full b376 16 (by omega) (by omega)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [ptsTo_split_at (ab 0 + 3240#64) .full (List.drop 16 b376) 8 (by simp [hb376]) (by simp [hb376])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop]
  generalize hb376_0_def : List.take 16 b376 = b376_0
  have hb376_0 : b376_0.length = 16 := by rw [← hb376_0_def]; simp [hb376]
  generalize hb376_16_def : List.take 8 (List.drop 16 b376) = b376_16
  have hb376_16 : b376_16.length = 8 := by rw [← hb376_16_def]; simp [hb376]
  sep_rw [logFilterOff_open pl dqLog logVal]
  refine pure_sepConj_elim_left fun hlog_le => ?_
  prog_steps
  have hule2 : BitVec.ule logVal 2#64 = true := by
    change decide (logVal.toNat ≤ (2#64 : BitVec 64).toNat) = true
    simp only [decide_eq_true_eq, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  rw [ite_eq_left_iff.mpr fun h => absurd hule2 h]
  prog_enter
  prog_steps 7
  refine ProofLib.Arm64.V4.wpTerm_br_erased ?_
  dsimp only [ProofLib.V4.envGetList, ProofLib.V4.envGet]
  simp only [List.map, List.getD_cons_zero, List.getD_cons_succ]
  prog_enter
  prog_steps 6
  refine ProofLib.Arm64.V4.wpOps_nil_erased (ProofLib.Arm64.V4.wpTerm_br_erased ?_)
  dsimp only [ProofLib.V4.envGetList, ProofLib.V4.envGet]
  simp only [List.map, List.getD_cons_zero, List.getD_cons_succ]
  simp (discharger := first | omega | (rw [hb376_0]; omega) | (rw [hb376_16]; omega) | (rw [hb16a]; omega) | (rw [hb16b]; omega) | (rw [hb8]; omega)) only [
    val_decodeLE_w64_slice, val_decodeLE_w128_slice,
    ProofLib.V4.Tactics.val_encodeLE_w64, ProofLib.V4.Tactics.val_encodeLE_w128,
    ptsTo_leBytes64_eq_u64]
  rw [Val.encodeLE_decodeLE .w64 (by simp), Val.encodeLE_decodeLE .w128 (by simp),
    ptsTo_leBytes64_eq_u64]
  have hb376_0_w : word128OfBytesLE b376_0 0 = word128OfBytesLE b896_all 0 := by
    rw [← hb376_0_def, ← hb376_def]; exact word128_take_k _ _ _ (by omega)
  have hb376_16_w : word64OfBytesLE b376_16 0 = word64OfBytesLE b896_all 16 := by
    rw [← hb376_16_def, ← hb376_def, word64_take_drop _ _ _ _ (by omega)]
    exact word64_take0 _ _ _ (by omega)
  rw [hb376_0_w, hb376_16_w]
  have hjoin528 := join_b528_560 (ab 0) (word128OfBytesLE b896_all 0)
    (word64OfBytesLE b896_all 16) b520 hb520
  sep_rw [hjoin528]
  sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 512#64) b480 hb480]
  sep_rw [logFilterOff_repack pl dqLog logVal hlog_le]
  rejoin_cells (selfPtr + 0x190#64), bsUc, w128_hd, huc
  rejoin_cells (ab 0 + 2704#64), bsDec', w400_dec, hdec'
  have hself_reclaim : (P400 ∗ ptsTo (selfPtr + 400#64) .full bsUc ∗ ptsTo (selfPtr + 528#64) .full bsDec) ⊢
      |==> ptsToUninit selfPtr 928 := by
    have h2 : (ptsTo (selfPtr + 400#64) .full bsUc ∗ ptsTo (selfPtr + 528#64) .full bsDec) ⊢
        |==> ptsToUninit (selfPtr + 400#64) 528 := by
      have h := bupd_uninit_step (addr := selfPtr + 400#64) (m := 128) (n := 400) (by decide)
        (ptsTo_bupd_uninit_len huc) (ptsTo_bupd_uninit_len hdec)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
    exact Entails.trans (by sep_perm)
      (bupd_uninit_step (addr := selfPtr) (m := 400) (n := 528) (by decide) hP400 h2)
  have habHi_reclaim :
      (ptsTo (ab 0 + 928#64) .full (leBytes128 (word128OfBytesLE b896_all 0)) ∗
        ptsToU64 (ab 0 + 944#64) .full (word64OfBytesLE b896_all 16) ∗
        ptsTo (ab 0 + 952#64) .full (List.drop (16 + 8) b376) ∗
        ptsTo (ab 0 + 1304#64) .full b16a ∗ ptsTo (ab 0 + 1320#64) .full b16b ∗
        ptsTo (ab 0 + 1336#64) .full b8 ∗ ptsToUninit (ab 0 + 1344#64) 1360 ∗
        ptsTo (ab 0 + 2704#64) .full bsDec' ∗ ptsToUninit (ab 0 + 3104#64) 64 ∗
        ptsTo (ab 0 + 3168#64) .full (leBytes128 (word128OfBytesLE bsDec' 352)) ∗
        ptsTo (ab 0 + 3184#64) .full (leBytes128 (word128OfBytesLE b16a 0)) ∗
        ptsTo (ab 0 + 3200#64) .full (leBytes128 (word128OfBytesLE b16b 0)) ∗
        ptsToU64 (ab 0 + 3216#64) .full (word64OfBytesLE b8 0) ∗
        ptsTo (ab 0 + 3224#64) .full b376_0 ∗ ptsTo (ab 0 + 3240#64) .full b376_16 ∗
        ptsTo (ab 0 + 3248#64) .full (List.drop (16 + 8) b376) ∗
        ptsToUninit (ab 0 + 3600#64) 48 ∗
        ptsTo (ab 0 + 3648#64) .full bsUc ∗ ptsToUninit (ab 0 + 3776#64) 8 ∗
        ptsToU64 (ab 0 + 3784#64) .full 18446744073709551615#64 ∗
        ptsTo (ab 0 + 3792#64) .full optTail16 ∗
        ptsTo (ab 0 + 3808#64) .full (leBytes128 (word128OfBytesLE bsDec' 352)) ∗
        ptsToUninit (ab 0 + 3824#64) 272) ⊢ |==> ptsToUninit (ab 0 + 928#64) 3168 := by
    have _hrem352 : (List.drop (16 + 8) b376).length = 352 := by simp [hb376]
    reclaim_from ab 0, 928#64
  refine Entails.trans ?_
    (epilogue_161_finish_ok deps contracts ab hab outPtr
      (word64OfBytesLE bsDec' 368) (word64OfBytesLE bsUc 16) (BitVec.zeroExtend 64 11#32)
      (word64OfBytesLE bsUc 0) (word64OfBytesLE bsUc 24) (word64OfBytesLE bsUc 48)
      (word64OfBytesLE bsUc 96) (word64OfBytesLE bsUc 120) (word64OfBytesLE bsDec' 336)
      (word64OfBytesLE bsDec' 344) 18446744073709551615#64
      (word128OfBytesLE bsUc 32) (word128OfBytesLE bsUc 56) (word128OfBytesLE bsUc 80)
      (word128OfBytesLE bsUc 104) (word128OfBytesLE bsDec' 0) (word128OfBytesLE bsDec' 16)
      (word128OfBytesLE bsDec' 32) (word128OfBytesLE bsDec' 48) (word128OfBytesLE bsDec' 64)
      (word128OfBytesLE bsDec' 80) (word128OfBytesLE bsDec' 96) (word128OfBytesLE bsDec' 112)
      (word128OfBytesLE bsDec' 128) (word128OfBytesLE bsDec' 144) (word128OfBytesLE bsDec' 160)
      (word128OfBytesLE bsDec' 176) (word128OfBytesLE bsDec' 192) (word128OfBytesLE bsDec' 208)
      (word128OfBytesLE bsDec' 224) (word128OfBytesLE bsDec' 240) (word128OfBytesLE bsDec' 256)
      (word128OfBytesLE bsDec' 272) (word128OfBytesLE bsDec' 288) (word128OfBytesLE bsDec' 304)
      (word64OfBytesLE bsDec' 328) (word64OfBytesLE bsUc 72) (word64OfBytesLE bsDec' 320)
      (word64OfBytesLE bsUc 8) (word64OfBytesLE b480 0)
      b432 b448
      (leBytes128 (word128OfBytesLE b896_all 0) ++ (leBytes64 (word64OfBytesLE b896_all 16) ++ b520))
      (leBytes128 (word128OfBytesLE bsDec' 352))
      (ptsToU64 (ab 0 + 32#64) .full (word64OfBytesLE bsDec' 344)) _ _ selfPtr
      (.ct1Sampled s) (.ok { key := none, state := resSt }) (Huc ∗ Hdec')
      (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal)
      physAvail slotsAvail physMid2 slotsMid hout_bnd hb432 hb448 (by simp [hb520]) (by simp)
      (Nat.le_trans hpmid hpmid2) hsmid (ptsToU64_bupd_uninit _ _) habHi_reclaim hself_reclaim ?_)
  · dsimp only [epilogue174PreFlex]
    sep_perm
  · have hb896_0 : word128OfBytesLE b896_all 0 = word128OfBytesLE bsDec' 376 :=
      word128_16_8_rem_0 _ _ _
    have hb896_16 : word64OfBytesLE b896_all 16 = word64OfBytesLE bsDec' 392 :=
      word64_16_8_rem_16 _ _ _
    have hpack := pack_ct1Ack_epilogue m.Block outPtr (word64OfBytesLE b480 0) s.uc dec'
      bsUc bsDec' b432 b448 b520 Huc Hdec' hout_bnd huc hdec' hb432 hb448 hb520 hrec_uc hrec_dec'
    dsimp only at hpack
    simp only [epilogueSliceBytes, Nat.zero_add] at hpack
    simp (discharger := omega) only [
      word64OfBytesLE_append_left bsUc bsDec', word128OfBytesLE_append_left bsUc bsDec',
      word64OfBytesLE_append_right bsUc bsDec', word128OfBytesLE_append_right bsUc bsDec',
      huc, Nat.reduceSub] at hpack
    rw [← hb896_0, ← hb896_16] at hpack
    exact hpack

/-! ## 4. `blk 126` (`decoded = some ek`: `145 → 175`, `146..161`, `128..174`) -/

private abbrev ct1PostRekFrame (ab : AllocaId → BitVec 64) (outPtr selfPtr msgPtr : BitVec 64)
    (dqMsg dqLog : Dfrac) (logVal : BitVec 64) (s : Ct1St F)
    (dec' : PolyDecoder) (decPad : List (BitVec 8))
    (msg : Message spqrPolyApi) (physMid1 slotsMid : Nat)
    (selfRest slot1808 slot3808 : SepProp) : SepProp :=
  ptsToUninit outPtr 960 ∗ PolyEncoderTag64Own m.Block selfPtr .full s.sending_ct1 ∗
    selfRest ∗ ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 1800 ∗
    slot1808 ∗ ptsToUninit (ab 0 + 1936#64) 768 ∗
    SortedSetSliceOwn m.Block (ab 0 + 2704#64) .full dec'.pts ∗
    ptsToU64 (ab 0 + 3088#64) .full (BitVec.ofNat 64 dec'.ptsNeeded) ∗
    ptsToU8 (ab 0 + 3096#64) .full (if dec'.isComplete then 1#8 else 0#8) ∗
    ptsTo (ab 0 + 3097#64) .full decPad ∗ ptsToUninit (ab 0 + 3104#64) 544 ∗
    ptsToUninit (ab 0 + 3648#64) 128 ∗ ptsToUninit (ab 0 + 3776#64) 8 ∗
    ptsToUninit (ab 0 + 3784#64) 24 ∗ slot3808 ∗
    MessageOwn msgPtr dqMsg msg ∗ m.Heap physMid1 slotsMid ∗ LogFilterOff pl dqLog logVal

private theorem ct1Sampled_blk145_err (ab : AllocaId → BitVec 64) (hab : StatesRecvAbOk ab)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : Ct1St F) (dec' : PolyDecoder) (err : CryptoVerification.LibsignalSpqrV1.Error)
    (msg : Message spqrPolyApi) (physAvail slotsAvail physMid1 slotsMid : Nat)
    (ew0 ew1 ew2 : BitVec 64) (Rerr selfRest : SepProp) (errTail96 decPad outTail928 : List (BitVec 8))
    (hselfRest : selfRest ⊢ |==> ptsToUninit (selfPtr + 0x190#64) 528)
    (hout_bnd : outPtr.toNat + 0x3c0 ≤ 2 ^ 64) (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hdec_pts16 : dec'.pts.length = 16) (herr_tail96 : errTail96.length = 96)
    (hdec_pad7 : decPad.length = 7) (houtTail928 : outTail928.length = 928)
    (hpmid1 : physAvail - statesRecvPhysNeed deps contracts (.ct1Sampled s) ≤ physMid1)
    (hsmid : slotsAvail - statesRecvSlotsNeed deps contracts (.ct1Sampled s) ≤ slotsMid)
    (herr_rec : ∀ p : BitVec 64, p.toNat + 24 ≤ 2 ^ 64 →
      (ptsToU64 p .full ew0 ∗ ptsToU64 (p + 8#64) .full ew1 ∗
        ptsToU64 (p + 16#64) .full ew2 ∗ Rerr) ⊢
        LibsignalBinary.Proofs.Spqr.Defs.SpqrErrorOwn p .full err)
    (hres_eq : States.recv K (.ct1Sampled s) msg = .error (.err err)) :
    StatesRecvReaches statesRecvL2 spqrStatesRecv_ccTable deps contracts ab outPtr selfPtr
      (.ct1Sampled s) (States.recv K (.ct1Sampled s) msg) (MessageOwn msgPtr dqMsg msg)
      (LogFilterOff pl dqLog logVal) physAvail slotsAvail 145
      [.int .w64 outPtr, .int .w64 ew2, .int .w64 ew1, .int .w64 selfPtr, .int .w64 ew0]
      (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 8 ∗
        ptsToUninit (outPtr + 16#64) 8 ∗ ptsToUninit (outPtr + 24#64) 8 ∗
        ptsTo (outPtr + 32#64) .full outTail928 ∗
        PolyEncoderTag64Own m.Block selfPtr .full s.sending_ct1 ∗
        selfRest ∗ ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 1800 ∗
        (ptsToU64 (ab 0 + 1808#64) .full 18446744073709551615#64 ∗
          ptsToU64 (ab 0 + 1816#64) .full ew0 ∗ ptsToU64 (ab 0 + 1824#64) .full ew1 ∗
          ptsToU64 (ab 0 + 1832#64) .full ew2 ∗ Rerr ∗ ptsTo (ab 0 + 1840#64) .full errTail96) ∗
        ptsToUninit (ab 0 + 1936#64) 768 ∗
        SortedSetSliceOwn m.Block (ab 0 + 2704#64) .full dec'.pts ∗
        ptsToU64 (ab 0 + 3088#64) .full (BitVec.ofNat 64 dec'.ptsNeeded) ∗
        ptsToU8 (ab 0 + 3096#64) .full (if dec'.isComplete then 1#8 else 0#8) ∗
        ptsTo (ab 0 + 3097#64) .full decPad ∗ ptsToUninit (ab 0 + 3104#64) 544 ∗
        ptsToUninit (ab 0 + 3648#64) 128 ∗ ptsToUninit (ab 0 + 3776#64) 8 ∗
        ptsToUninit (ab 0 + 3784#64) 24 ∗ ptsToUninit (ab 0 + 3808#64) 288 ∗
        MessageOwn msgPtr dqMsg msg ∗ m.Heap physMid1 slotsMid ∗ LogFilterOff pl dqLog logVal) := by
  dsimp only [StatesRecvReaches]
  prog_enter
  prog_steps
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
    PolyEncoderTag64Own m.Block selfPtr .full s.sending_ct1 ∗ m.Heap physMid1 slotsMid ∗ _) ?_
  refine wpOps_call7_polyEncoderTag64 deps contracts ab
    selfPtr s.sending_ct1 physMid1 slotsMid _ rfl (by omega)
    fun physMid2 P400 hpmid2 hP400 => ?_
  prog_steps
  v5_drop_sorted16 m, deps, (ab 0 + 2704#64), dec'.pts, physMid2, slotsMid,
    hdec_pts16, (hab_ab_bnd hab 2704 0x180 (by omega)), physMid3, hpmid3
  prog_steps
  dsimp only [statesRecvIrPost, ProofLib.V4.envGetList, ProofLib.V4.envGet]
  simp only [ProofLib.V4.Tactics.val_encodeLE_w64, ptsTo_leBytes64_eq_u64]
  have hself_reclaim : (P400 ∗ selfRest) ⊢ |==> ptsToUninit selfPtr 928 :=
    bupd_uninit_step (addr := selfPtr) (m := 400) (n := 528) (by decide) hP400 hselfRest
  have hab_reclaim :
      (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 1800 ∗
        ptsToU64 (ab 0 + 1808#64) .full 18446744073709551615#64 ∗
        ptsToU64 (ab 0 + 1816#64) .full ew0 ∗ ptsToU64 (ab 0 + 1824#64) .full ew1 ∗
        ptsToU64 (ab 0 + 1832#64) .full ew2 ∗ ptsTo (ab 0 + 1840#64) .full errTail96 ∗
        ptsToUninit (ab 0 + 1936#64) 768 ∗ ptsToUninit (ab 0 + 2704#64) 384 ∗
        ptsToU64 (ab 0 + 3088#64) .full (BitVec.ofNat 64 dec'.ptsNeeded) ∗
        ptsToU8 (ab 0 + 3096#64) .full (if dec'.isComplete then 1#8 else 0#8) ∗
        ptsTo (ab 0 + 3097#64) .full decPad ∗ ptsToUninit (ab 0 + 3104#64) 544 ∗
        ptsToUninit (ab 0 + 3648#64) 128 ∗ ptsToUninit (ab 0 + 3776#64) 8 ∗
        ptsToUninit (ab 0 + 3784#64) 24 ∗ ptsToUninit (ab 0 + 3808#64) 288) ⊢
      |==> ptsToUninit (ab 0) 4096 := by
    prog_alloca_reclaim
  refine Entails.trans (by sep_perm : _ ⊢ (_ ∗ _))
    (bupd_apply_left hab_reclaim
      (Entails.trans (by sep_perm : _ ⊢ ((P400 ∗ selfRest) ∗ _))
        (bupd_apply_left hself_reclaim ?_)))
  refine AtomSep.bupd_intro _ |> Entails.trans ?_
  have hres_pack :
      (ptsToU64 outPtr .full 18446744073709551615#64 ∗ ptsToU64 (outPtr + 8#64) .full ew0 ∗
        ptsToU64 (outPtr + 16#64) .full ew1 ∗ ptsToU64 (outPtr + 24#64) .full ew2 ∗ Rerr ∗
        ptsTo (outPtr + 32#64) .full outTail928) ⊢
      StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err err)) := by
    dsimp only [StatesRecvResultOwn, vecNoneNicheWord]
    refine Entails.trans ?_ (sepExists_intro _ outTail928)
    refine pure_sepConj_intro_left ⟨hout_bnd, houtTail928⟩ ?_
    have hrec := herr_rec (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 24) (by omega))
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrec; sep_rw [hrec]; sep_cancel
  rw [hres_eq]
  refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ physMid3))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ slotsMid))
  refine Entails.trans ?_ (sepConj_mono_right _
    (pure_sepConj_intro_left ⟨by omega, hsmid⟩ Entails.rfl))
  sep_rw [hres_pack]; sep_cancel

private theorem pack_ekReceivedCt1Sampled_epilogue
    (block : BitVec 64 → Nat → SepProp) (outPtr w480 : BitVec 64)
    (enc : PolyEncoder) (uc' : UcCt1Ek F)
    (bsEnc bsUc' b432 b448 b520 : List (BitVec 8)) (Henc Huc' : SepProp)
    (hout_bnd : outPtr.toNat + 0x3c0 ≤ 2 ^ 64)
    (hbsEnc : bsEnc.length = 400) (hbsUc' : bsUc'.length = 128)
    (hb432 : b432.length = 16) (hb448 : b448.length = 32) (hb520 : b520.length = 352)
    (hrec_enc : RelocFn 400 bsEnc Henc (fun d => PolyEncoderTag64Own block d .full enc))
    (hrec_uc' : RelocFn 128 bsUc' Huc' (fun d => UnchunkedCt1SentEkReceivedOwn block d .full uc')) :
    let bs528'' := bsEnc ++ bsUc'
    (ptsTo outPtr .full
      (epilogueSliceBytes (word64OfBytesLE bs528'' 496) (BitVec.zeroExtend 64 10#32)
        (word64OfBytesLE bs528'' 464) (word64OfBytesLE bs528'' 472)
        (word64OfBytesLE bs528'' 456) (word64OfBytesLE bs528'' 448)
        w480 bs528'' b448
        (leBytes128 (word128OfBytesLE bs528'' 504) ++
          (leBytes64 (word64OfBytesLE bs528'' 520) ++ b520))
        (leBytes128 (word128OfBytesLE bs528'' 480)) 0) ∗
      ptsTo (outPtr + 0x3a0#64) .full
        (leBytes64 18446744073709551615#64 ++
          (leBytes64 (word64OfBytesLE bs528'' 472) ++ b432)) ∗ (Henc ∗ Huc')) ⊢
      StatesRecvResultOwn (F := F) block outPtr .full
        (.ok { key := none, state := .ekReceivedCt1Sampled { uc := uc', sending_ct1 := enc } }) := by
  intro bs528''
  have hbs528'' : bs528''.length = 528 := by simp [bs528'', hbsEnc, hbsUc']
  have hpref := epilogueStateBytes_take536_off 10#64 w480 bs528'' b448 b520 0 (by omega)
  rw [List.drop_zero, List.take_of_length_le (by omega : bs528''.length ≤ 528)] at hpref
  refine pack_epilogue_result_none block outPtr 10#64 528
    (.ekReceivedCt1Sampled { uc := uc', sending_ct1 := enc }) _ bs528'' b432
    (Henc ∗ Huc') (word64OfBytesLE bs528'' 472) hout_bnd
    (epilogueStateBytes_length hb448 (by simp [hb520]) (by simp))
    (by omega) hbs528'' hb432
    (by simpa only [BitVec.reduceZeroExtend, Nat.zero_add] using hpref) fun tail htail => ?_
  dsimp only [StatesOwn, ChunkedEkReceivedCt1SampledOwn, bs528'']
  refine Entails.trans ?_ (sepExists_intro _ tail)
  refine pure_sepConj_intro_left ⟨by omega, htail⟩ ?_
  have h536 : BitVec.ofNat 64 (8 + 528) = 0x218#64 := by decide
  rw [h536, ptsTo_append (by omega)]
  have h400 : BitVec.ofNat 64 bsEnc.length = 0x190#64 := by rw [hbsEnc]
  rw [h400]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
    (pure_sepConj_intro_left (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 0x210) (by omega))
      Entails.rfl)))
  have hr1 := Entails.trans
    (hrec_enc (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 400) (by omega)))
    (polyEncoderTag64Own_entails_polyEncoderOwn block (outPtr + 8#64) .full enc)
  have hr2 := hrec_uc' (outPtr + 0x198#64)
    (add_ofNat_bound (ptr := outPtr) (n1 := 0x198) (n2 := 128) (by omega))
  sep_rw [hr1, hr2]; sep_cancel

private theorem pack_ct2Sampled_epilogue
    (block : BitVec 64 → Nat → SepProp)
    (outPtr u64_158 w34 w0_142 w400 w480 : BitVec 64)
    (uc2 : UcCt2 F) (enc2 : PolyEncoder)
    (bsEnc2 bsUc2 bs456 b432 b448 b496 b880 : List (BitVec 8)) (Henc2 Huc2 : SepProp)
    (hout_bnd : outPtr.toNat + 0x3c0 ≤ 2 ^ 64)
    (hbsEnc2 : bsEnc2.length = 400) (hbsUc2 : bsUc2.length = 56)
    (hbs456_def : bsEnc2 ++ bsUc2 = bs456)
    (hb432 : b432.length = 16) (hb448 : b448.length = 32)
    (hb496 : b496.length = 376) (hb880 : b880.length = 16)
    (hrec_enc2 : RelocFn 400 bsEnc2 Henc2 (fun d => PolyEncoderOwn block d .full enc2))
    (hrec_uc2 : RelocFn 56 bsUc2 Huc2 (fun d => UnchunkedCt2SentOwn block d .full uc2)) :
    (ptsTo outPtr .full
      (epilogueSliceBytes u64_158 (BitVec.zeroExtend 64 12#32)
        w34 w0_142 w400 (word64OfBytesLE bs456 448) w480
        bs456 b448 b496 b880 0) ∗
      ptsTo (outPtr + 0x3a0#64) .full
        (leBytes64 18446744073709551615#64 ++ (leBytes64 w0_142 ++ b432)) ∗ (Henc2 ∗ Huc2)) ⊢
      StatesRecvResultOwn (F := F) block outPtr .full
        (.ok { key := none, state := .ct2Sampled { uc := uc2, sending_ct2 := enc2 } }) := by
  have hbs456 : bs456.length = 456 := by rw [← hbs456_def]; simp [hbsEnc2, hbsUc2]
  have hpref := epilogueStateBytes_take464_off 12#64 u64_158 w34 w0_142 w400 w480
    bs456 b448 b496 b880 0 (by omega)
  rw [List.drop_zero, List.take_of_length_le (by omega : bs456.length ≤ 456)] at hpref
  refine pack_epilogue_result_none block outPtr 12#64 456
    (.ct2Sampled { uc := uc2, sending_ct2 := enc2 }) _ bs456 b432 (Henc2 ∗ Huc2)
    w0_142 hout_bnd (epilogueStateBytes_length hb448 hb496 hb880)
    (by omega) hbs456 hb432
    (by simpa only [BitVec.reduceZeroExtend, Nat.zero_add] using hpref) fun tail htail => ?_
  dsimp only [StatesOwn, ChunkedCt2SampledOwn]
  refine Entails.trans ?_ (sepExists_intro _ tail)
  refine pure_sepConj_intro_left ⟨by omega, htail⟩ ?_
  have h464 : BitVec.ofNat 64 (8 + 456) = 0x1d0#64 := by decide
  rw [h464, ← hbs456_def, ptsTo_append (by omega)]
  have h400 : BitVec.ofNat 64 bsEnc2.length = 0x190#64 := by rw [hbsEnc2]
  rw [h400]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
    (pure_sepConj_intro_left (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 0x1c8) (by omega))
      Entails.rfl)))
  have hr1 := hrec_enc2 (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 400) (by omega))
  have hr2 := hrec_uc2 (outPtr + 0x198#64) (add_ofNat_bound (ptr := outPtr) (n1 := 0x198) (n2 := 56) (by omega))
  sep_rw [hr1, hr2]; sep_cancel

private theorem ct1Sampled_blk146_ack_false (ab : AllocaId → BitVec 64) (hab : StatesRecvAbOk ab)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : Ct1St F) (uc' : UcCt1Ek F) (dec' : PolyDecoder) (encTag : BitVec 64)
    (bsUc' decPad : List (BitVec 8)) (Huc' selfRest : SepProp)
    (msg : Message spqrPolyApi) (physAvail slotsAvail physMid1 slotsMid : Nat)
    (hselfRest : selfRest ⊢ |==> ptsToUninit (selfPtr + 0x190#64) 528)
    (hout_bnd : outPtr.toNat + 0x3c0 ≤ 2 ^ 64)
    (hbsUc' : bsUc'.length = 128) (hdec_pts16 : dec'.pts.length = 16) (hdec_pad7 : decPad.length = 7)
    (hpmid1 : physAvail - statesRecvPhysNeed deps contracts (.ct1Sampled s) ≤ physMid1)
    (hsmid : slotsAvail - statesRecvSlotsNeed deps contracts (.ct1Sampled s) ≤ slotsMid)
    (hrec_uc' : RelocFn 128 bsUc' Huc' (fun d => UnchunkedCt1SentEkReceivedOwn m.Block d .full uc'))
    (henc_tag_eq : (match s.sending_ct1.s with | .points _ => 0#64 | .polys _ => 1#64) = encTag)
    (hres_eq : States.recv K (.ct1Sampled s) msg =
      .ok { key := none, state := .ekReceivedCt1Sampled { uc := uc', sending_ct1 := s.sending_ct1 } }) :
    StatesRecvReaches statesRecvL2 spqrStatesRecv_ccTable deps contracts ab outPtr selfPtr
      (.ct1Sampled s) (States.recv K (.ct1Sampled s) msg) (MessageOwn msgPtr dqMsg msg)
      (LogFilterOff pl dqLog logVal) physAvail slotsAvail 146
      [.v128 (word128OfBytesLE bsUc' 0), .v128 (word128OfBytesLE bsUc' 16),
       .int .w64 outPtr, .int .w64 msgPtr, .int .w64 selfPtr, .int .w64 encTag,
       .int .w64 (ab 0 + 3808#64), .int .w64 (ab 0 + 4160#64)]
      (ct1PostRekFrame (pl := pl) (m := m) ab outPtr selfPtr msgPtr dqMsg dqLog logVal s dec'
        decPad msg physMid1 slotsMid selfRest
        (ptsTo (ab 0 + 1808#64) .full bsUc')
        (ptsTo (ab 0 + 3808#64) .full bsUc' ∗ ptsToUninit (ab 0 + 3936#64) 160 ∗ Huc')) := by
  dsimp only [StatesRecvReaches, ct1PostRekFrame]
  refine Entails.trans (by sep_perm : _ ⊢ PolyEncoderTag64Own m.Block selfPtr .full s.sending_ct1 ∗ _) ?_
  sep_rw [open_polyEncoderTag64Own m.Block s.sending_ct1 selfPtr]
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bsEnc => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Henc => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun encTag' => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbsEnc, hw0_enc', htag_eq', _, hrec_enc⟩ => ?_
  have henc_eq : encTag' = encTag := htag_eq'.trans henc_tag_eq
  prog_alloca_split (ab 0 + 8#64) into
    [8, 8, 8, 8, 8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
     16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
     8, 8, 8, 8, 16, 32, 8, 8, 16, 8, 352, 8, 16, 16, 8, 392, 464]
  prog_alloca_split (ab 0 + 3104#64) into [64, 16, 16, 16, 8, 376, 48]
  prog_alloca_split (ab 0 + 3936#64) into [112, 16, 8, 24]
  split_cells (ab 0 + 3808#64), bsUc', w128_blk146, hbsUc'
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_enter
  prog_steps 3
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 952#64) 392 ∗ _) ?_
  refine uninit_materialize_left fun b920 hb920 => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 464#64) 16 ∗ _) ?_
  refine uninit_materialize_left fun b432 hb432 => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 480#64) 32 ∗ _) ?_
  refine uninit_materialize_left fun b448 hb448 => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 512#64) 8 ∗ _) ?_
  refine uninit_materialize_left fun b480 hb480 => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 552#64) 352 ∗ _) ?_
  refine uninit_materialize_left fun b520 hb520 => ?_
  prog_steps; prog_steps
  v5_drop_sorted16 m, deps, (ab 0 + 2704#64), dec'.pts, physMid1, slotsMid,
    hdec_pts16, (hab_ab_bnd hab 2704 0x180 (by omega)), physMid2, hpmid2
  prog_steps
  simp only [ProofLib.V4.Tactics.val_encodeLE_w128, ptsTo_leBytes64_eq_u64]
  let b896_all := leBytes128 (word128OfBytesLE bsUc' 104) ++
    (leBytes64 (word64OfBytesLE bsUc' 120) ++ b920)
  have hb896_all : b896_all.length = 416 := by simp [b896_all, hb920]
  have hjoin896 := join_16_8_rem (ab 0 + 928#64)
    (word128OfBytesLE bsUc' 104) (word64OfBytesLE bsUc' 120) b920 hb920
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hjoin896
  sep_rw [hjoin896]
  sep_rw [ptsTo_split_at (ab 0 + 928#64) .full b896_all 376 (by omega) (by omega)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [ptsTo_split_at (ab 0 + 1304#64) .full (List.drop 376 b896_all) 16
    (by simp [hb896_all]) (by simp [hb896_all])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop]
  sep_rw [ptsTo_split_at (ab 0 + 1320#64) .full (List.drop 392 b896_all) 16
    (by simp [hb896_all]) (by simp [hb896_all])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop]
  generalize hb376_def : List.take 376 b896_all = b376
  have hb376 : b376.length = 376 := by rw [← hb376_def]; simp [hb896_all]
  generalize hb16a_def : List.take 16 (List.drop 376 b896_all) = b16a
  have hb16a : b16a.length = 16 := by rw [← hb16a_def]; simp [hb896_all]
  generalize hb16b_def : List.take 16 (List.drop 392 b896_all) = b16b
  have hb16b : b16b.length = 16 := by rw [← hb16b_def]; simp [hb896_all]
  generalize hb8_def : List.drop 408 b896_all = b8
  have hb8 : b8.length = 8 := by rw [← hb8_def]; simp [hb896_all]
  v5_memcpy_uninit (ab 0 + 3224#64), (ab 0 + 928#64), 376, b376,
    hb376, (hab_ab_bnd hab 3224 376 (by omega)), (hab_ab_bnd hab 928 376 (by omega))
  sep_rw [ptsTo_split_at (ab 0 + 928#64) .full b376 16 (by omega) (by omega)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [ptsTo_split_at (ab 0 + 944#64) .full (List.drop 16 b376) 8 (by simp [hb376]) (by simp [hb376])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop]
  sep_rw [ptsTo_split_at (ab 0 + 3224#64) .full b376 16 (by omega) (by omega)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [ptsTo_split_at (ab 0 + 3240#64) .full (List.drop 16 b376) 8 (by simp [hb376]) (by simp [hb376])]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_drop]
  generalize hb376_0_def : List.take 16 b376 = b376_0
  have hb376_0 : b376_0.length = 16 := by rw [← hb376_0_def]; simp [hb376]
  generalize hb376_16_def : List.take 8 (List.drop 16 b376) = b376_16
  have hb376_16 : b376_16.length = 8 := by rw [← hb376_16_def]; simp [hb376]
  sep_rw [logFilterOff_open pl dqLog logVal]
  refine pure_sepConj_elim_left fun hlog_le => ?_
  prog_steps
  have hule2 : BitVec.ule logVal 2#64 = true := by
    change decide (logVal.toNat ≤ (2#64 : BitVec 64).toNat) = true
    simp only [decide_eq_true_eq, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  conv_rhs => rw [ite_eq_left_iff.mpr fun h => absurd hule2 h]
  prog_enter
  prog_steps 7
  refine ProofLib.Arm64.V4.wpTerm_br_erased ?_
  dsimp only [ProofLib.V4.envGetList, ProofLib.V4.envGet]
  simp only [List.map, List.getD_cons_zero, List.getD_cons_succ]
  prog_enter
  prog_steps 6
  refine ProofLib.Arm64.V4.wpOps_nil_erased (ProofLib.Arm64.V4.wpTerm_br_erased ?_)
  dsimp only [ProofLib.V4.envGetList, ProofLib.V4.envGet]
  simp only [List.map, List.getD_cons_zero, List.getD_cons_succ]
  simp (discharger := first | omega | (rw [hb376_0]; omega) | (rw [hb376_16]; omega) | (rw [hb16a]; omega) | (rw [hb16b]; omega) | (rw [hb8]; omega)) only [
    val_decodeLE_w64_slice, val_decodeLE_w128_slice,
    ProofLib.V4.Tactics.val_encodeLE_w64, ProofLib.V4.Tactics.val_encodeLE_w128,
    ptsTo_leBytes64_eq_u64]
  rw [Val.encodeLE_decodeLE .w64 (by simp), Val.encodeLE_decodeLE .w128 (by simp),
    ptsTo_leBytes64_eq_u64]
  have hb376_0_w : word128OfBytesLE b376_0 0 = word128OfBytesLE b896_all 0 := by
    rw [← hb376_0_def, ← hb376_def]; exact word128_take_k _ _ _ (by omega)
  have hb376_16_w : word64OfBytesLE b376_16 0 = word64OfBytesLE b896_all 16 := by
    rw [← hb376_16_def, ← hb376_def, word64_take_drop _ _ _ _ (by omega)]
    exact word64_take0 _ _ _ (by omega)
  rw [hb376_0_w, hb376_16_w]
  have hjoin528 := join_b528_560 (ab 0) (word128OfBytesLE b896_all 0)
    (word64OfBytesLE b896_all 16) b520 hb520
  sep_rw [hjoin528]
  sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 512#64) b480 hb480]
  sep_rw [logFilterOff_repack pl dqLog logVal hlog_le]
  have hself_reclaim : (ptsTo selfPtr .full bsEnc ∗ selfRest) ⊢ |==> ptsToUninit selfPtr 928 := by
    exact bupd_uninit_step (addr := selfPtr) (m := 400) (n := 528) (by decide)
      (ptsTo_bupd_uninit_len hbsEnc) hselfRest
  have habHi_reclaim :
      (ptsTo (ab 0 + 928#64) .full (leBytes128 (word128OfBytesLE b896_all 0)) ∗
        ptsToU64 (ab 0 + 944#64) .full (word64OfBytesLE b896_all 16) ∗
        ptsTo (ab 0 + 952#64) .full (List.drop (16 + 8) b376) ∗
        ptsTo (ab 0 + 1304#64) .full b16a ∗ ptsTo (ab 0 + 1320#64) .full b16b ∗
        ptsTo (ab 0 + 1336#64) .full b8 ∗ ptsToUninit (ab 0 + 1344#64) 464 ∗
        ptsTo (ab 0 + 1808#64) .full bsUc' ∗ ptsToUninit (ab 0 + 1936#64) 768 ∗
        ptsToUninit (ab 0 + 2704#64) 384 ∗
        ptsToU64 (ab 0 + 3088#64) .full (BitVec.ofNat 64 dec'.ptsNeeded) ∗
        ptsToU8 (ab 0 + 3096#64) .full (if dec'.isComplete then 1#8 else 0#8) ∗
        ptsTo (ab 0 + 3097#64) .full decPad ∗ ptsToUninit (ab 0 + 3104#64) 64 ∗
        ptsTo (ab 0 + 3168#64) .full (leBytes128 (word128OfBytesLE bsUc' 80)) ∗
        ptsTo (ab 0 + 3184#64) .full (leBytes128 (word128OfBytesLE b16a 0)) ∗
        ptsTo (ab 0 + 3200#64) .full (leBytes128 (word128OfBytesLE b16b 0)) ∗
        ptsToU64 (ab 0 + 3216#64) .full (word64OfBytesLE b8 0) ∗
        ptsTo (ab 0 + 3224#64) .full b376_0 ∗ ptsTo (ab 0 + 3240#64) .full b376_16 ∗
        ptsTo (ab 0 + 3248#64) .full (List.drop (16 + 8) b376) ∗
        ptsToUninit (ab 0 + 3600#64) 48 ∗
        ptsToUninit (ab 0 + 3648#64) 128 ∗ ptsToUninit (ab 0 + 3776#64) 8 ∗
        ptsToUninit (ab 0 + 3784#64) 24 ∗
        ptsTo (ab 0 + 3808#64) .full (leBytes128 (word128OfBytesLE bsUc' 80)) ∗
        ptsTo (ab 0 + 3824#64) .full (leBytes128 (word128OfBytesLE bsUc' 16)) ∗
        ptsTo (ab 0 + 3840#64) .full (leBytes128 (word128OfBytesLE bsUc' 32)) ∗
        ptsToU64 (ab 0 + 3856#64) .full (word64OfBytesLE bsUc' 48) ∗
        ptsToU64 (ab 0 + 3864#64) .full (word64OfBytesLE bsUc' 56) ∗
        ptsToU64 (ab 0 + 3872#64) .full (word64OfBytesLE bsUc' 64) ∗
        ptsToU64 (ab 0 + 3880#64) .full (word64OfBytesLE bsUc' 72) ∗
        ptsTo (ab 0 + 3888#64) .full (leBytes128 (word128OfBytesLE bsUc' 80)) ∗
        ptsToU64 (ab 0 + 3904#64) .full (word64OfBytesLE bsUc' 96) ∗
        ptsTo (ab 0 + 3912#64) .full (leBytes128 (word128OfBytesLE bsUc' 104)) ∗
        ptsToU64 (ab 0 + 3928#64) .full (word64OfBytesLE bsUc' 120) ∗
        ptsToUninit (ab 0 + 3936#64) 112 ∗
        ptsTo (ab 0 + 4048#64) .full (leBytes128 (word128OfBytesLE bsUc' 104)) ∗
        ptsToU64 (ab 0 + 4064#64) .full (word64OfBytesLE bsUc' 120) ∗
        ptsToUninit (ab 0 + 4072#64) 24) ⊢ |==> ptsToUninit (ab 0 + 928#64) 3168 := by
    have _hdrop24 : (List.drop (16 + 8) b376).length = 352 := by simp [hb376]
    reclaim_from ab 0, 928#64
  rw [hres_eq]
  refine Entails.trans ?_
    (epilogue_161_finish_ok deps contracts ab hab outPtr
      (word64OfBytesLE bsUc' 96) (word64OfBytesLE bsEnc 16) 10#64 encTag
      (word64OfBytesLE bsEnc 24) (word64OfBytesLE bsEnc 48) (word64OfBytesLE bsEnc 96)
      (word64OfBytesLE bsEnc 120) (word64OfBytesLE bsUc' 64) (word64OfBytesLE bsUc' 72)
      18446744073709551615#64
      (word128OfBytesLE bsEnc 32) (word128OfBytesLE bsEnc 56) (word128OfBytesLE bsEnc 80)
      (word128OfBytesLE bsEnc 104) (word128OfBytesLE bsEnc 128) (word128OfBytesLE bsEnc 144)
      (word128OfBytesLE bsEnc 160) (word128OfBytesLE bsEnc 176) (word128OfBytesLE bsEnc 192)
      (word128OfBytesLE bsEnc 208) (word128OfBytesLE bsEnc 224) (word128OfBytesLE bsEnc 240)
      (word128OfBytesLE bsEnc 256) (word128OfBytesLE bsEnc 272) (word128OfBytesLE bsEnc 288)
      (word128OfBytesLE bsEnc 304) (word128OfBytesLE bsEnc 320) (word128OfBytesLE bsEnc 336)
      (word128OfBytesLE bsEnc 352) (word128OfBytesLE bsEnc 368) (word128OfBytesLE bsEnc 384)
      (word128OfBytesLE bsUc' 0) (word128OfBytesLE bsUc' 16) (word128OfBytesLE bsUc' 32)
      (word64OfBytesLE bsUc' 56) (word64OfBytesLE bsEnc 72) (word64OfBytesLE bsUc' 48)
      (word64OfBytesLE bsEnc 8) (word64OfBytesLE b480 0)
      b432 b448
      (leBytes128 (word128OfBytesLE b896_all 0) ++
        (leBytes64 (word64OfBytesLE b896_all 16) ++ b520))
      (leBytes128 (word128OfBytesLE bsUc' 80))
      (ptsToU64 (ab 0 + 32#64) .full (word64OfBytesLE bsUc' 72)) _ _ selfPtr
      (.ct1Sampled s) (.ok { key := none, state := .ekReceivedCt1Sampled { uc := uc', sending_ct1 := s.sending_ct1 } })
      (Henc ∗ Huc') (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal)
      physAvail slotsAvail physMid2 slotsMid hout_bnd hb432 hb448 (by simp [hb520]) (by simp)
      (by omega) hsmid (ptsToU64_bupd_uninit (ab 0 + 32#64) (word64OfBytesLE bsUc' 72))
      habHi_reclaim hself_reclaim ?_)
  · dsimp only [epilogue174PreFlex]; sep_perm
  · have hb896_0 : word128OfBytesLE b896_all 0 = word128OfBytesLE bsUc' 104 :=
      word128_16_8_rem_0 _ _ _
    have hb896_16 : word64OfBytesLE b896_all 16 = word64OfBytesLE bsUc' 120 :=
      word64_16_8_rem_16 _ _ _
    have hpack := pack_ekReceivedCt1Sampled_epilogue m.Block outPtr (word64OfBytesLE b480 0)
      s.sending_ct1 uc' bsEnc bsUc' b432 b448 b520 Henc Huc' hout_bnd hbsEnc hbsUc'
      hb432 hb448 hb520 hrec_enc hrec_uc'
    dsimp only at hpack
    simp only [epilogueSliceBytes, Nat.zero_add] at hpack
    simp (discharger := omega) only [
      word64OfBytesLE_append_left bsEnc bsUc', word128OfBytesLE_append_left bsEnc bsUc',
      word64OfBytesLE_append_right bsEnc bsUc', word128OfBytesLE_append_right bsEnc bsUc',
      hbsEnc, Nat.reduceSub] at hpack
    rw [hw0_enc', henc_eq, ← hb896_0, ← hb896_16] at hpack
    exact hpack

private theorem ct1Sampled_blk128_ack_true (ab : AllocaId → BitVec 64) (hab : StatesRecvAbOk ab)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : Ct1St F) (uc' : UcCt1Ek F) (dec' : PolyDecoder) (w34 : BitVec 64)
    (bsUc' decPad : List (BitVec 8)) (selfRest : SepProp) (msg : Message spqrPolyApi)
    (physAvail slotsAvail physMid1 slotsMid : Nat)
    (hselfRest : selfRest ⊢ |==> ptsToUninit (selfPtr + 0x190#64) 528)
    (hout_bnd : outPtr.toNat + 0x3c0 ≤ 2 ^ 64) (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hbsUc' : bsUc'.length = 128) (hdec_pts16 : dec'.pts.length = 16) (hdec_pad7 : decPad.length = 7)
    (hct1_eq : uc'.ct1 = s.uc.ct1)
    (hphys_need : statesRecvPhysNeed deps contracts (.ct1Sampled s) ≤ physAvail)
    (hslots_need : statesRecvSlotsNeed deps contracts (.ct1Sampled s) ≤ slotsAvail)
    (hpmid1 : physAvail - (deps.addChunkPhysNeed + deps.decodedMsgPhysNeed s.receiving_ek.ptsNeeded) ≤ physMid1)
    (hsmid : slotsAvail - (deps.addChunkSlotsNeed + deps.decodedMsgSlotsNeed s.receiving_ek.ptsNeeded) ≤ slotsMid)
    (hres_def : !(States.recv K (.ct1Sampled s) msg).isPanic)
    (hres_eq : States.recv K (.ct1Sampled s) msg =
      match uc'.send_ct2 K with
      | .error p => .error (.panic p)
      | .ok (uc2, ct2, mac) =>
        match CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.send_ct2_encoder spqrPolyApi ct2 mac with
        | .error p => .error (.panic p)
        | .ok enc2 => .ok { key := none, state := .ct2Sampled { uc := uc2, sending_ct2 := enc2 } }) :
    StatesRecvReaches statesRecvL2 spqrStatesRecv_ccTable deps contracts ab outPtr selfPtr
      (.ct1Sampled s) (States.recv K (.ct1Sampled s) msg) (MessageOwn msgPtr dqMsg msg)
      (LogFilterOff pl dqLog logVal) physAvail slotsAvail 128
      [.int .w64 outPtr, .int .w64 msgPtr, .int .w64 w34, .int .w64 (ab 0 + 1808#64),
       .int .w64 selfPtr, .int .w64 (ab 0 + 3808#64), .int .w64 (ab 0 + 4160#64)]
      (ct1PostRekFrame (pl := pl) (m := m) ab outPtr selfPtr msgPtr dqMsg dqLog logVal s dec'
        decPad msg physMid1 slotsMid selfRest
        (ptsTo (ab 0 + 1808#64) .full bsUc')
        (UnchunkedCt1SentEkReceivedOwn m.Block (ab 0 + 3808#64) .full uc' ∗
          ptsToUninit (ab 0 + 3936#64) 160)) := by
  dsimp only [StatesRecvReaches, ct1PostRekFrame]
  rw [hres_eq] at hres_def
  cases hsend2 : uc'.send_ct2 K with
  | error p =>
    rw [hsend2] at hres_def
    simp [CryptoVerification.LibsignalSpqrV1.StatesResult.isPanic,
      CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hres_def
  | ok res2 =>
    rcases res2 with ⟨uc2, ct2, mac⟩
    rw [hsend2] at hres_eq hres_def; dsimp only at hres_eq hres_def
    cases henc2 : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.send_ct2_encoder spqrPolyApi ct2 mac with
    | error p =>
      rw [henc2] at hres_def
      simp [CryptoVerification.LibsignalSpqrV1.StatesResult.isPanic,
        CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hres_def
    | ok enc2 =>
      rw [henc2] at hres_eq; dsimp only at hres_eq
      have ⟨_, hct2_len128, hmac_len32⟩ := send_ct2_lengths hsend2
      have hpn2_le : contracts.sendCt2PN uc'.ct1.length ≤ physMid1 := by
        rw [hct1_eq]; dsimp only [statesRecvPhysNeed] at hphys_need; omega
      have hsln2_le : contracts.sendCt2SlN ≤ slotsMid := by
        dsimp only [statesRecvSlotsNeed] at hslots_need; omega
      prog_alloca_split (ab 0 + 3936#64) into [8, 104, 48]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      prog_enter
      prog_steps
      apply wpOps_call_v5_void_args
        (nArgs := 2)
        (abi := ct1SentEkRecvSendCt2Spec F K m.Heap m.Block (ab 0 + 3944#64) (ab 0 + 3808#64)
          uc' (uc2, ct2, mac) (LogFilterOff pl dqLog logVal) physMid1 slotsMid
          (contracts.sendCt2PN uc'.ct1.length) contracts.sendCt2SlN contracts.sendCt2SN)
        (xs := [ab 0 + 3944#64, ab 0 + 3808#64])
        (Q := ptsToUninit (ab 0 + 3944#64) 104 ∗
          UnchunkedCt1SentEkReceivedOwn m.Block (ab 0 + 3808#64) .full uc' ∗
          m.Heap physMid1 slotsMid ∗ LogFilterOff pl dqLog logVal)
      · exact ⟨ab 0 + 3944#64, ab 0 + 3808#64, uc', (uc2, ct2, mac), dqLog, logVal, physMid1, slotsMid, rfl⟩
      · rfl
      · rfl
      · dsimp only [ct1SentEkRecvSendCt2Spec, regsOfGprList]
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        exact pure_sepConj_intro_left
          ⟨trivial, trivial, hsend2,
           hab_ab_al8 hab 3944 (by decide) (by omega), hab_ab_bnd hab 3944 0x68 (by omega),
           hab_ab_al8 hab 3808 (by decide) (by omega), hab_ab_bnd hab 3808 0x80 (by omega),
           hpn2_le, hsln2_le⟩
          Entails.rfl
      · sep_frame; exact Entails.rfl
      dsimp only [ct1SentEkRecvSendCt2Spec]
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun physMid2 => ?_
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun slotsMid2 => ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hpmid2, hsmid2⟩ => ?_
      dsimp only [SendCt2OutOwn]
      rw [sepConj_assoc, sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
      sep_rw [relocatable_unchunkedCt2SentOwn m.Block uc2 (ab 0 + 3944#64) (hab_ab_bnd hab 3944 56 (by omega))]
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bsUc2 => ?_
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Huc2 => ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbsUc2, hrec_uc2⟩ => ?_
      sep_rw [spqrByteVecOwn_unpack m.Block (ab 0 + 3944#64 + 0x38#64) ct2]
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun ct2Cap => ?_
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun ct2Ptr => ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hct2_bnd, hct2_le, hct2_cap, hct2_nn, _⟩ => ?_
      sep_rw [spqrByteVecOwn_unpack m.Block (ab 0 + 3944#64 + 0x50#64) mac]
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun macCap => ?_
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun macPtr => ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hmac_bnd, hmac_le, hmac_cap, hmac_nn, _⟩ => ?_
      prog_alloca_split (ab 0 + 1936#64) into [272, 16, 16, 16, 8, 440]
      split_cells (ab 0 + 3944#64), bsUc2, w56_blk128, hbsUc2
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hreclaim_1808 : (ptsTo (ab 0 + 1808#64) .full bsUc' ∗ ptsToUninit (ab 0 + 1936#64) 272) ⊢
          |==> ptsToUninit (ab 0 + 1808#64) 400 := by
        have h := bupd_uninit_step (addr := ab 0 + 1808#64) (m := 128) (n := 272) (by decide)
          (ptsTo_bupd_uninit_len hbsUc') (AtomSep.bupd_intro _)
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
      prog_steps 1
      refine Entails.trans (by sep_perm : _ ⊢ ((ptsTo (ab 0 + 1808#64) .full bsUc' ∗ ptsToUninit (ab 0 + 1936#64) 272) ∗ _))
        (bupd_apply_left hreclaim_1808 ?_)
      prog_steps
      have hpn3_le : contracts.sendCt2EncPN ≤ physMid2 := by
        rw [hct1_eq] at hpmid2; dsimp only [statesRecvPhysNeed] at hphys_need; omega
      have hsln3_le : contracts.sendCt2EncSlN ≤ slotsMid2 := by
        dsimp only [statesRecvSlotsNeed] at hslots_need; omega
      apply wpOps_call_v5_1_args
        (nArgs := 5)
        (abi := sendCt2EncoderSpec m.Heap m.Block (ab 0 + 1808#64) ct2Ptr macPtr .full .full
          ct2 mac enc2 physMid2 slotsMid2 contracts.sendCt2EncPN contracts.sendCt2EncSlN contracts.sendCt2EncSN)
        (xs := [ab 0 + 1808#64, ct2Ptr, BitVec.ofNat 64 ct2.length, macPtr, BitVec.ofNat 64 mac.length])
        (Q := ptsToUninit (ab 0 + 1808#64) 400 ∗ ptsTo ct2Ptr .full ct2 ∗ ptsTo macPtr .full mac ∗
          m.Heap physMid2 slotsMid2)
      · exact ⟨ab 0 + 1808#64, ct2Ptr, macPtr, .full, .full, ct2, mac, enc2, physMid2, slotsMid2,
          hct2_len128, hmac_len32, rfl⟩
      · rfl
      · rfl
      · dsimp only [sendCt2EncoderSpec, regsOfGprList]
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        exact pure_sepConj_intro_left
          ⟨trivial, trivial, trivial, trivial, trivial, henc2,
           hab_ab_al8 hab 1808 (by decide) (by omega), hab_ab_bnd hab 1808 0x190 (by omega),
           by omega, by omega, hpn3_le, hsln3_le⟩
          Entails.rfl
      · sep_frame; exact Entails.rfl
      intro _rvEnc2
      dsimp only [sendCt2EncoderSpec]
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun physMid3 => ?_
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun slotsMid3 => ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hpmid3, hsmid3⟩ => ?_
      sep_rw [relocatable_polyEncoderOwn m.Block enc2 (ab 0 + 1808#64) (hab_ab_bnd hab 1808 400 (by omega))]
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bsEnc2 => ?_
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Henc2 => ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbsEnc2, hrec_enc2⟩ => ?_
      simp only [ProofLib.V4.Tactics.val_encodeLE_w64, ProofLib.V4.Tactics.val_encodeLE_w128,
        ptsTo_leBytes64_eq_u64]
      rejoin_cells (ab 0 + 2208#64), bsUc2, w56_blk128, hbsUc2
      sep_rw [join_ptsTo_pair (ab 0 + 1808#64) .full bsEnc2 bsUc2 400 hbsEnc2 (by omega)]
      generalize hbs456_def : bsEnc2 ++ bsUc2 = bs456
      have hbs456 : bs456.length = 456 := by rw [← hbs456_def]; simp [hbsEnc2, hbsUc2]
      split_cells (ab 0 + 1808#64), bs456, w456, hbs456
      prog_alloca_split (ab 0 + 8#64) into
        [8, 8, 8, 8, 8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
         16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
         8, 8, 8, 8, 16, 32, 8, 8, 376, 8, 16, 376, 16, 16, 8, 464]
      prog_alloca_split (ab 0 + 3104#64) into [64, 16, 16, 16, 8, 376, 48]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hmac_nz : macCap ≠ 0 := by omega
      have hct2_nz : ct2Cap ≠ 0 := by omega
      prog_steps 1
      refine Entails.trans (by sep_perm : _ ⊢ ((ptsTo macPtr .full mac ∗ ByteVecTail m.Block macCap macPtr mac.length) ∗ _))
        (bupd_apply_left (byteVecTail_reclaim m hmac_nz hmac_le hmac_cap) ?_)
      refine Entails.trans (by sep_perm : _ ⊢ ((ptsTo ct2Ptr .full ct2 ∗ ByteVecTail m.Block ct2Cap ct2Ptr ct2.length) ∗ _))
        (bupd_apply_left (byteVecTail_reclaim m hct2_nz hct2_le hct2_cap) ?_)
      refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 32#64) 8 ∗ _) ?_
      refine uninit_materialize_left fun b0_142 hb0_142 => ?_
      refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 432#64) 8 ∗ _) ?_
      refine uninit_materialize_left fun b400 hb400 => ?_
      refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 464#64) 16 ∗ _) ?_
      refine uninit_materialize_left fun b432 hb432 => ?_
      refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 480#64) 32 ∗ _) ?_
      refine uninit_materialize_left fun b448 hb448 => ?_
      refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 512#64) 8 ∗ _) ?_
      refine uninit_materialize_left fun b480 hb480 => ?_
      refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 528#64) 376 ∗ _) ?_
      refine uninit_materialize_left fun b496 hb496 => ?_
      refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 912#64) 16 ∗ _) ?_
      refine uninit_materialize_left fun b880 hb880 => ?_
      refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 928#64) 376 ∗ _) ?_
      refine uninit_materialize_left fun b896 hb896 => ?_
      refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 1304#64) 16 ∗ _) ?_
      refine uninit_materialize_left fun b1272a hb1272a => ?_
      refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 1320#64) 16 ∗ _) ?_
      refine uninit_materialize_left fun b1272b hb1272b => ?_
      refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 1336#64) 8 ∗ _) ?_
      refine uninit_materialize_left fun b1304 hb1304 => ?_
      sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 32#64) b0_142 hb0_142]
      sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 432#64) b400 hb400]
      sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 512#64) b480 hb480]
      prog_steps; prog_steps
      have hmac_neq0 := bv64_beq_zero_false_of_ne hmac_cap hmac_nz
      conv_rhs => rw [ite_eq_right_iff.mpr fun h => absurd h (by rw [hmac_neq0]; decide)]
      prog_enter; prog_steps
      apply wpOps_call_freeBlockNoRefund macPtr macCap physMid3 slotsMid3 hmac_nn
      · rfl
      · sep_frame; exact Entails.rfl
      prog_steps
      have hct2_neq0 := bv64_beq_zero_false_of_ne hct2_cap hct2_nz
      conv_rhs => rw [ite_eq_right_iff.mpr fun h => absurd h (by rw [hct2_neq0]; decide)]
      prog_enter; prog_steps
      apply wpOps_call_freeBlockNoRefund ct2Ptr ct2Cap physMid3 slotsMid3 hct2_nn
      · rfl
      · sep_frame; exact Entails.rfl
      prog_steps
      refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
        PolyEncoderTag64Own m.Block selfPtr .full s.sending_ct1 ∗ m.Heap physMid3 slotsMid3 ∗ _) ?_
      refine wpOps_call7_polyEncoderTag64 deps contracts ab
        selfPtr s.sending_ct1 physMid3 slotsMid3 _ rfl (by omega)
        fun physMid4 P400 hpmid4 hP400 => ?_
      prog_steps
      v5_drop_sorted16 m, deps, (ab 0 + 2704#64), dec'.pts, physMid4, slotsMid3,
        hdec_pts16, (hab_ab_bnd hab 2704 0x180 (by omega)), physMid5, hpmid5
      prog_steps
      v5_memcpy_uninit (ab 0 + 3224#64), (ab 0 + 928#64), 376, b896,
        hb896, (hab_ab_bnd hab 3224 376 (by omega)), (hab_ab_bnd hab 928 376 (by omega))
      sep_rw [logFilterOff_open pl dqLog logVal]
      refine pure_sepConj_elim_left fun hlog_le => ?_
      prog_steps
      have hule2 : BitVec.ule logVal 2#64 = true := by
        change decide (logVal.toNat ≤ (2#64 : BitVec 64).toNat) = true
        simp only [decide_eq_true_eq, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
      conv_rhs => rw [ite_eq_left_iff.mpr fun h => absurd hule2 h]
      prog_enter
      prog_steps 1
      rename_i uVal huVal
      rcases val_eq_64 huVal with ⟨u64_158, rfl⟩
      prog_steps 22
      refine ProofLib.Arm64.V4.wpOps_nil_erased (ProofLib.Arm64.V4.wpTerm_br_erased ?_)
      dsimp only [ProofLib.V4.envGetList, ProofLib.V4.envGet]
      simp only [List.map, List.getD_cons_zero, List.getD_cons_succ]
      prog_enter
      prog_steps 34
      refine ProofLib.Arm64.V4.wpOps_nil_erased (ProofLib.Arm64.V4.wpTerm_br_erased ?_)
      dsimp only [ProofLib.V4.envGetList, ProofLib.V4.envGet]
      simp only [List.map, List.getD_cons_zero, List.getD_cons_succ]
      simp (discharger := first | omega | (rw [hb1272a]; omega) | (rw [hb1272b]; omega) | (rw [hb1304]; omega)) only [
        val_decodeLE_w64_slice, val_decodeLE_w128_slice,
        ProofLib.V4.Tactics.val_encodeLE_w64, ProofLib.V4.Tactics.val_encodeLE_w128,
        ptsTo_leBytes64_eq_u64]
      sep_rw [logFilterOff_repack pl dqLog logVal hlog_le]
      rejoin_cells (ab 0 + 1808#64), bs456, w456, hbs456
      rejoin_cells (ab 0 + 3944#64), bsUc2, w56_blk128, hbsUc2
      have hself_reclaim : (P400 ∗ selfRest) ⊢ |==> ptsToUninit selfPtr 928 :=
        bupd_uninit_step (addr := selfPtr) (m := 400) (n := 528) (by decide) hP400 hselfRest
      have habHi_reclaim :
          (ptsTo (ab 0 + 928#64) .full b896 ∗
           ptsTo (ab 0 + 1304#64) .full b1272a ∗ ptsTo (ab 0 + 1320#64) .full b1272b ∗
           ptsTo (ab 0 + 1336#64) .full b1304 ∗ ptsToUninit (ab 0 + 1344#64) 464 ∗
           ptsTo (ab 0 + 1808#64) .full bs456 ∗ ptsToUninit (ab 0 + 2264#64) 440 ∗
           ptsToUninit (ab 0 + 2704#64) 384 ∗
           ptsToU64 (ab 0 + 3088#64) .full (BitVec.ofNat 64 dec'.ptsNeeded) ∗
           ptsToU8 (ab 0 + 3096#64) .full (if dec'.isComplete then 1#8 else 0#8) ∗
           ptsTo (ab 0 + 3097#64) .full decPad ∗ ptsToUninit (ab 0 + 3104#64) 64 ∗
           ptsToUninit (ab 0 + 3168#64) 16 ∗
           ptsTo (ab 0 + 3184#64) .full (leBytes128 (word128OfBytesLE b1272a 0)) ∗
           ptsTo (ab 0 + 3200#64) .full (leBytes128 (word128OfBytesLE b1272b 0)) ∗
           ptsToU64 (ab 0 + 3216#64) .full (word64OfBytesLE b1304 0) ∗
           ptsTo (ab 0 + 3224#64) .full b896 ∗ ptsToUninit (ab 0 + 3600#64) 48 ∗
           ptsToUninit (ab 0 + 3648#64) 128 ∗ ptsToUninit (ab 0 + 3776#64) 8 ∗
           ptsToUninit (ab 0 + 3784#64) 24 ∗ ptsToUninit (ab 0 + 3808#64) 128 ∗
           ptsToUninit (ab 0 + 3936#64) 8 ∗ ptsTo (ab 0 + 3944#64) .full bsUc2 ∗
           ptsToU64 (ab 0 + 4000#64) .full (BitVec.ofNat 64 ct2Cap) ∗
           ptsToU64 (ab 0 + 4008#64) .full ct2Ptr ∗
           ptsToU64 (ab 0 + 4016#64) .full (BitVec.ofNat 64 ct2.length) ∗
           ptsToU64 (ab 0 + 4024#64) .full (BitVec.ofNat 64 macCap) ∗
           ptsToU64 (ab 0 + 4032#64) .full macPtr ∗
           ptsToU64 (ab 0 + 4040#64) .full (BitVec.ofNat 64 mac.length) ∗
           ptsToUninit (ab 0 + 4048#64) 48) ⊢ |==> ptsToUninit (ab 0 + 928#64) 3168 := by
        reclaim_from ab 0, 928#64
      have hpa_base : physAvail - statesRecvPhysNeed deps contracts (.ct1Sampled s) ≤ physMid5 := by
        rw [hct1_eq] at hpmid2; dsimp only [statesRecvPhysNeed]; omega
      have hsa_base : slotsAvail - statesRecvSlotsNeed deps contracts (.ct1Sampled s) ≤ slotsMid3 := by
        dsimp only [statesRecvSlotsNeed]; omega
      have habLo :
          (ptsToU64 (ab 0) .full 0#64 ∗ ptsToU64 (ab 0 + 8#64) .full (word64OfBytesLE bs456 48) ∗
           ptsToU64 (ab 0 + 16#64) .full (word64OfBytesLE bs456 96) ∗
           ptsToU64 (ab 0 + 24#64) .full (word64OfBytesLE bs456 24) ∗
           ptsToU64 (ab 0 + 32#64) .full (word64OfBytesLE b0_142 0) ∗
           ptsToU64 (ab 0 + 40#64) .full (word64OfBytesLE bs456 16) ∗
           ptsTo (ab 0 + 48#64) .full (leBytes128 (word128OfBytesLE bs456 160)) ∗
           ptsTo (ab 0 + 64#64) .full (leBytes128 (word128OfBytesLE bs456 144)) ∗
           ptsTo (ab 0 + 80#64) .full (leBytes128 (word128OfBytesLE bs456 128)) ∗
           ptsTo (ab 0 + 96#64) .full (leBytes128 (word128OfBytesLE bs456 104)) ∗
           ptsTo (ab 0 + 112#64) .full (leBytes128 (word128OfBytesLE bs456 80)) ∗
           ptsTo (ab 0 + 128#64) .full (leBytes128 (word128OfBytesLE bs456 56)) ∗
           ptsTo (ab 0 + 144#64) .full (leBytes128 (word128OfBytesLE bs456 32)) ∗
           ptsTo (ab 0 + 160#64) .full (leBytes128 (word128OfBytesLE bs456 416)) ∗
           ptsTo (ab 0 + 176#64) .full (leBytes128 (word128OfBytesLE bs456 384)) ∗
           ptsTo (ab 0 + 192#64) .full (leBytes128 (word128OfBytesLE bs456 352)) ∗
           ptsTo (ab 0 + 208#64) .full (leBytes128 (word128OfBytesLE bs456 368)) ∗
           ptsTo (ab 0 + 224#64) .full (leBytes128 (word128OfBytesLE bs456 400)) ∗
           ptsTo (ab 0 + 240#64) .full (leBytes128 (word128OfBytesLE bs456 320)) ∗
           ptsTo (ab 0 + 256#64) .full (leBytes128 (word128OfBytesLE bs456 336)) ∗
           ptsTo (ab 0 + 272#64) .full (leBytes128 (word128OfBytesLE bs456 176)) ∗
           ptsTo (ab 0 + 288#64) .full (leBytes128 (word128OfBytesLE bs456 288)) ∗
           ptsTo (ab 0 + 304#64) .full (leBytes128 (word128OfBytesLE bs456 304)) ∗
           ptsTo (ab 0 + 320#64) .full (leBytes128 (word128OfBytesLE bs456 256)) ∗
           ptsTo (ab 0 + 336#64) .full (leBytes128 (word128OfBytesLE bs456 272)) ∗
           ptsTo (ab 0 + 352#64) .full (leBytes128 (word128OfBytesLE bs456 240)) ∗
           ptsTo (ab 0 + 368#64) .full (leBytes128 (word128OfBytesLE bs456 224)) ∗
           ptsTo (ab 0 + 384#64) .full (leBytes128 (word128OfBytesLE bs456 208)) ∗
           ptsTo (ab 0 + 400#64) .full (leBytes128 (word128OfBytesLE bs456 192)) ∗
           ptsTo (ab 0 + 416#64) .full (leBytes128 (word128OfBytesLE bs456 432))) ⊢
          |==> ptsToUninit (ab 0) 432 := by
        prog_alloca_reclaim
      rw [hres_eq]
      refine Entails.trans ?_
        (epilogue_174_finish_ok deps contracts ab hab outPtr selfPtr
          u64_158 (word64OfBytesLE bs456 16) 12#64 (word64OfBytesLE bs456 0)
          (word64OfBytesLE bs456 24) (word64OfBytesLE bs456 48) (word64OfBytesLE bs456 96)
          (word64OfBytesLE bs456 120) w34 (word64OfBytesLE b0_142 0) 18446744073709551615#64
          (word128OfBytesLE bs456 32) (word128OfBytesLE bs456 56) (word128OfBytesLE bs456 80)
          (word128OfBytesLE bs456 104) (word128OfBytesLE bs456 128) (word128OfBytesLE bs456 144)
          (word128OfBytesLE bs456 160) (word128OfBytesLE bs456 176) (word128OfBytesLE bs456 192)
          (word128OfBytesLE bs456 208) (word128OfBytesLE bs456 224) (word128OfBytesLE bs456 240)
          (word128OfBytesLE bs456 256) (word128OfBytesLE bs456 272) (word128OfBytesLE bs456 288)
          (word128OfBytesLE bs456 304) (word128OfBytesLE bs456 320) (word128OfBytesLE bs456 336)
          (word128OfBytesLE bs456 352) (word128OfBytesLE bs456 368) (word128OfBytesLE bs456 384)
          (word128OfBytesLE bs456 400) (word128OfBytesLE bs456 416) (word128OfBytesLE bs456 432)
          (word64OfBytesLE b400 0) (word64OfBytesLE bs456 72) (word64OfBytesLE bs456 448)
          (word64OfBytesLE bs456 8) (word64OfBytesLE b480 0)
          b432 b448 b496 b880 _ _ _
          (.ct1Sampled s) (.ok { key := none, state := .ct2Sampled { uc := uc2, sending_ct2 := enc2 } })
          (Henc2 ∗ Huc2) (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal)
          physAvail slotsAvail physMid5 slotsMid3 hout_bnd hb432 hb448 hb496 hb880
          hpa_base hsa_base habLo habHi_reclaim hself_reclaim ?_)
      · sep_perm
      · simpa only [epilogueSliceBytes, Nat.zero_add, BitVec.reduceZeroExtend] using
          pack_ct2Sampled_epilogue m.Block outPtr u64_158 w34
            (word64OfBytesLE b0_142 0) (word64OfBytesLE b400 0) (word64OfBytesLE b480 0)
            uc2 enc2 bsEnc2 bsUc2 bs456 b432 b448 b496 b880 Henc2 Huc2
            hout_bnd hbsEnc2 hbsUc2 hbs456_def hb432 hb448 hb496 hb880 hrec_enc2 hrec_uc2

private theorem ct1Sampled_blk126_some_ok (ab : AllocaId → BitVec 64) (hab : StatesRecvAbOk ab)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : Ct1St F) (dec' : PolyDecoder) (ek : List (BitVec 8)) (ack : Bool) (encTag : BitVec 64)
    (msg : Message spqrPolyApi) (physAvail slotsAvail physMid slotsMid : Nat)
    (selfRest : SepProp)
    (hselfRest : selfRest ⊢ |==> ptsToUninit (selfPtr + 0x190#64) 528)
    (hout_bnd : outPtr.toNat + 0x3c0 ≤ 2 ^ 64) (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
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
    (henc_tag_eq : (match s.sending_ct1.s with | .points _ => 0#64 | .polys _ => 1#64) = encTag) :
    StatesRecvReaches statesRecvL2 spqrStatesRecv_ccTable deps contracts ab outPtr selfPtr
      (.ct1Sampled s) (States.recv K (.ct1Sampled s) msg) (MessageOwn msgPtr dqMsg msg)
      (LogFilterOff pl dqLog logVal) physAvail slotsAvail 126
      [.int .w64 outPtr, .int .w64 msg.epoch, .int .w64 msgPtr,
       .int .w64 (if ack then 1#64 else 0#64), .int .w64 (ab 0 + 1808#64),
       .int .w64 selfPtr, .int .w64 encTag, .int .w64 (ab 0 + 3808#64),
       .int .w64 (ab 0 + 4160#64)]
      (ptsToUninit outPtr 960 ∗ PolyEncoderTag64Own m.Block selfPtr .full s.sending_ct1 ∗
        selfRest ∗ ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 2696 ∗
        PolyDecoderOwn m.Block (ab 0 + 2704#64) .full dec' ∗ ptsToUninit (ab 0 + 3104#64) 544 ∗
        UnchunkedCt1SentOwn m.Block (ab 0 + 3648#64) .full s.uc ∗ ptsToUninit (ab 0 + 3776#64) 8 ∗
        SpqrByteVecOwn m.Block (ab 0 + 3784#64) .full ek ∗ ptsToUninit (ab 0 + 3808#64) 288 ∗
        MessageOwn msgPtr dqMsg msg ∗ m.Heap physMid slotsMid ∗ LogFilterOff pl dqLog logVal) := by
  have hrek_not_panic : !(s.uc.recv_ek K msg.epoch ek).isPanic := by
    cases h : s.uc.recv_ek K msg.epoch ek with
    | ok _ => rfl
    | error e => cases e with
      | err _ => rfl
      | panic _ =>
        rw [hres_eq, h] at hres_def
        simp [CryptoVerification.LibsignalSpqrV1.StatesResult.isPanic,
          CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hres_def
  dsimp only [StatesRecvReaches]
  refine Entails.trans (by sep_perm : _ ⊢
    PolyDecoderOwn m.Block (ab 0 + 2704#64) .full dec' ∗ _) ?_
  dsimp only [PolyDecoderOwn]
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun decPad => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hdec_pts16, _, hdec_pad7⟩ => ?_
  prog_alloca_split (ab 0 + 8#64) into [1800, 128, 768]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_enter
  prog_steps
  apply wpOps_call_v5_void_args
    (nArgs := 4)
    (abi := ct1SentRecvEkSpec F K m.Heap m.Block (ab 0 + 1808#64) (ab 0 + 3648#64)
      (ab 0 + 3784#64) s.uc msg.epoch ek physMid slotsMid contracts.ct1RecvEkSN)
    (xs := [ab 0 + 1808#64, ab 0 + 3648#64, msg.epoch, ab 0 + 3784#64])
    (Q := ptsToUninit (ab 0 + 1808#64) 128 ∗
      UnchunkedCt1SentOwn m.Block (ab 0 + 3648#64) .full s.uc ∗
      SpqrByteVecOwn m.Block (ab 0 + 3784#64) .full ek ∗ m.Heap physMid slotsMid)
  · exact ⟨ab 0 + 1808#64, ab 0 + 3648#64, ab 0 + 3784#64, s.uc, msg.epoch, ek, physMid, slotsMid, rfl⟩
  · rfl
  · rfl
  · dsimp only [ct1SentRecvEkSpec, regsOfGprList]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    exact pure_sepConj_intro_left
      ⟨trivial, trivial, trivial, trivial, hrek_not_panic,
       hab_ab_al8 hab 1808 (by decide) (by omega), hab_ab_bnd hab 1808 128 (by omega),
       hab_ab_al8 hab 3648 (by decide) (by omega), hab_ab_bnd hab 3648 128 (by omega),
       hab_ab_al8 hab 3784 (by decide) (by omega), hab_ab_bnd hab 3784 24 (by omega)⟩
      Entails.rfl
  · sep_frame; exact Entails.rfl
  dsimp only [ct1SentRecvEkSpec]
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun physMid1 => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hpmid1 => ?_
  cases hrek : s.uc.recv_ek K msg.epoch ek with
  | error e =>
    cases e with
    | panic p =>
      rw [hrek] at hrek_not_panic
      simp [CryptoVerification.LibsignalSpqrV1.StatesResult.isPanic,
        CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hrek_not_panic
    | err err =>
      rw [hrek] at hres_eq
      dsimp only [Ct1SentRecvEkResOwn, vecNoneNicheWord]
      rw [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_left]
      refine sepExists_elim fun errTail96 => ?_
      rw [sepConj_assoc, sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨_, herr_tail96⟩ => ?_
      sep_rw [open_spqrErrorOwn (ab 0 + 1808#64 + 8#64) err]
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun ew0 => ?_
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun ew1 => ?_
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun ew2 => ?_
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Rerr => ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun herr_rec => ?_
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      prog_alloca_split outPtr into [8, 8, 8, 8, 928]
      prog_steps 1
      refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (outPtr + 32#64) 928 ∗ _) ?_
      refine uninit_materialize_left fun outTail928 houtTail928 => ?_
      prog_steps 10
      conv_rhs => rw [ite_eq_left_iff.mpr fun h => absurd (by decide : (18446744073709551615#64 + 1#64 == 0#64) = true) h]
      have hpm : physAvail - statesRecvPhysNeed deps contracts (.ct1Sampled s) ≤ physMid1 := by
        dsimp only [statesRecvPhysNeed]; omega
      have hsm : slotsAvail - statesRecvSlotsNeed deps contracts (.ct1Sampled s) ≤ slotsMid := by
        dsimp only [statesRecvSlotsNeed]; omega
      exact Entails.trans (by sep_perm)
        (ct1Sampled_blk145_err deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
          s dec' err msg physAvail slotsAvail physMid1 slotsMid ew0 ew1 ew2 Rerr selfRest
          errTail96 decPad outTail928 hselfRest hout_bnd hself_bnd hdec_pts16 herr_tail96 hdec_pad7
          houtTail928 hpm hsm herr_rec hres_eq)
  | ok uc' =>
    rw [hrek] at hres_eq; dsimp only at hres_eq
    dsimp only [Ct1SentRecvEkResOwn]
    sep_rw [open_unchunkedCt1SentEkReceivedOwn m.Block uc' (ab 0 + 1808#64)]
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bsUc' => ?_
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Huc' => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbsUc', hcapUc', hrec_uc'⟩ => ?_
    split_cells (ab 0 + 1808#64), bsUc', w128_blk127, hbsUc'
    prog_steps 11
    have hneq0 : ((word64OfBytesLE bsUc' 0 + 1#64 == 0#64)) = false := by
      cases h : (word64OfBytesLE bsUc' 0 + 1#64 == 0#64)
      · rfl
      · exfalso
        have h' : word64OfBytesLE bsUc' 0 + 1#64 = 0#64 := by simpa using h
        have ht := congrArg BitVec.toNat h'
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at ht
        omega
    conv_rhs => rw [ite_eq_right_iff.mpr fun h => absurd h (by rw [hneq0]; decide)]
    rejoin_cells (ab 0 + 1808#64), bsUc', w128_blk127, hbsUc'
    split_cells (ab 0 + 1808#64), bsUc', w128_8x16, hbsUc'
    prog_alloca_split (ab 0 + 3808#64) into [8, 8, 8, 8, 16, 16, 16, 16, 16, 16, 160]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_enter
    prog_steps
    simp only [ProofLib.V4.Tactics.val_encodeLE_w64, ProofLib.V4.Tactics.val_encodeLE_w128,
      ptsTo_leBytes64_eq_u64]
    rejoin_cells (ab 0 + 1808#64), bsUc', w128_8x16, hbsUc'
    rejoin_cells (ab 0 + 3808#64), bsUc', w128_blk127, hbsUc'
    cases ack
    · simp only [Bool.false_eq_true, ↓reduceIte] at hres_eq ⊢
      conv_rhs => rw [ite_eq_left_iff.mpr fun h => absurd (by decide : ((0#64 &&& 1#64) == 0#64) = true) h]
      have hpm : physAvail - statesRecvPhysNeed deps contracts (.ct1Sampled s) ≤ physMid1 := by
        dsimp only [statesRecvPhysNeed]; omega
      have hsm : slotsAvail - statesRecvSlotsNeed deps contracts (.ct1Sampled s) ≤ slotsMid := by
        dsimp only [statesRecvSlotsNeed]; omega
      exact Entails.trans (by dsimp only [ct1PostRekFrame]; sep_perm)
        (ct1Sampled_blk146_ack_false deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
          s uc' dec' encTag bsUc' decPad Huc' selfRest msg physAvail slotsAvail physMid1 slotsMid
          hselfRest hout_bnd hbsUc' hdec_pts16 hdec_pad7 hpm hsm hrec_uc' henc_tag_eq hres_eq)
    · simp only [↓reduceIte] at hres_eq ⊢
      conv_rhs => rw [ite_eq_right_iff.mpr fun h => absurd h (by decide : ¬(((1#64 &&& 1#64) == 0#64) = true))]
      sep_rw [hrec_uc' (ab 0 + 3808#64) (hab_ab_bnd hab 3808 128 (by omega))]
      exact Entails.trans (by dsimp only [ct1PostRekFrame]; sep_perm)
        (ct1Sampled_blk128_ack_true deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
          s uc' dec' (word64OfBytesLE bsUc' 16) bsUc' decPad selfRest msg
          physAvail slotsAvail physMid1 slotsMid hselfRest hout_bnd hself_bnd hbsUc' hdec_pts16 hdec_pad7
          (ct1Sent_recv_ek_ct1_eq hrek) hphys_need hslots_need (by omega) hsmid hres_def hres_eq)

/-! ## 5. `blk 125` (`.ek`/`.ekCt1Ack` chunk) -/

private theorem ct1Sampled_blk125_chunk (ab : AllocaId → BitVec 64) (hab : StatesRecvAbOk ab)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : Ct1St F) (encTag : BitVec 64) (bsEnc bsUc bsDec : List (BitVec 8))
    (Henc Huc Hdec : SepProp) (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hwf : StatesWf (.ct1Sampled s))
    (hout_bnd : outPtr.toNat + 0x3c0 ≤ 2 ^ 64) (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hmsg_bnd : msgPtr.toNat + 0x30 ≤ 2 ^ 64)
    (hnp : !(States.recv K (.ct1Sampled s) msg).isPanic)
    (hphys : statesRecvPhysNeed deps contracts (.ct1Sampled s) ≤ physAvail)
    (hslots : statesRecvSlotsNeed deps contracts (.ct1Sampled s) ≤ slotsAvail)
    (hbsEnc : bsEnc.length = 400) (hbsUc : bsUc.length = 128) (hbsDec : bsDec.length = 400)
    (hw0_enc : word64OfBytesLE bsEnc 0 = encTag)
    (htag_match : encTag = (match s.sending_ct1.s with | .points _ => 0#64 | .polys _ => 1#64))
    (henc_tag : encTag = 0#64 ∨ encTag = 1#64)
    (hrec_enc : RelocFn 400 bsEnc Henc (fun d => PolyEncoderTag64Own m.Block d .full s.sending_ct1))
    (hrec_uc : RelocFn 128 bsUc Huc (fun d => UnchunkedCt1SentOwn m.Block d .full s.uc))
    (hrec_dec : RelocFn 400 bsDec Hdec (fun d => PolyDecoderOwn m.Block d .full s.receiving_ek))
    (ack : Bool) (chunk : spqrPolyApi.Chunk) (p0 p1 : List (BitVec 8))
    (heq_ep : msg.epoch = s.uc.epoch)
    (hpay : msg.payload = if ack then .ekCt1Ack chunk else .ek chunk)
    (hp0 : p0.length = 1) (hp1 : p1.length = 4) :
    StatesRecvReaches statesRecvL2 spqrStatesRecv_ccTable deps contracts ab outPtr selfPtr
      (.ct1Sampled s) (States.recv K (.ct1Sampled s) msg) (MessageOwn msgPtr dqMsg msg)
      (LogFilterOff pl dqLog logVal) physAvail slotsAvail 125
      [.int .w64 selfPtr, .int .w64 outPtr, .int .w64 msg.epoch, .int .w64 msgPtr,
       .int .w64 (if ack then 1#64 else 0#64), .int .w64 (selfPtr + 264#64),
       .int .w64 (ab 0 + 1808#64), .int .w64 encTag, .int .w64 (ab 0 + 3808#64),
       .int .w64 (ab 0 + 4160#64)]
      (ptsToUninit outPtr 960 ∗ ptsTo selfPtr .full bsEnc ∗ Henc ∗
        ptsTo (selfPtr + 0x190#64) .full bsUc ∗ Huc ∗ ptsTo (selfPtr + 0x210#64) .full bsDec ∗ Hdec ∗
        ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg (if ack then 3#8 else 2#8) ∗
        ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg chunk ∗
        ptsTo (msgPtr + 0x2c#64) dqMsg p1 ∗
        m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗
        ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 4088) := by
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
      | error _ =>
        simp [h1, Bind.bind, Except.bind, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
          CryptoVerification.LibsignalSpqrV1.ToStatesPanic.toStatesPanic]
      | ok dec' =>
        cases h2 : spqrPolyApi.decoded_message dec' with
        | error _ =>
          simp [h1, h2, Bind.bind, Except.bind, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
            CryptoVerification.LibsignalSpqrV1.ToStatesPanic.toStatesPanic]
        | ok o => cases o with
          | none => simp [h1, h2, Bind.bind, Except.bind, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic]
          | some ek =>
            cases h3 : s.uc.recv_ek K msg.epoch ek with
            | error _ => simp [h1, h2, h3, Bind.bind, Except.bind, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic]
            | ok uc' =>
              first
              | (simp [h1, h2, h3, Bind.bind, Except.bind, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic]; done)
              | (cases h4 : CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived.send_ct2 K uc' with
                | error _ =>
                  simp [h1, h2, h3, h4, Bind.bind, Except.bind, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
                    CryptoVerification.LibsignalSpqrV1.ToStatesPanic.toStatesPanic]
                | ok v =>
                  rcases v with ⟨uc2, ct2, mac⟩
                  cases h5 : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.send_ct2_encoder spqrPolyApi ct2 mac <;>
                    simp [h1, h2, h3, h4, h5, Bind.bind, Except.bind, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
                      CryptoVerification.LibsignalSpqrV1.ToStatesPanic.toStatesPanic])
  have hnp_u := hnp; rw [hrecv_unfold] at hnp_u
  cases hadd : spqrPolyApi.add_chunk s.receiving_ek chunk with
  | error p =>
    rw [hadd] at hnp_u
    simp [CryptoVerification.LibsignalSpqrV1.StatesResult.isPanic,
      CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hnp_u
  | ok dec' =>
    rw [hadd] at hnp_u hrecv_unfold; dsimp only at hnp_u hrecv_unfold
    cases hdec_msg : spqrPolyApi.decoded_message dec' with
    | error p =>
      rw [hdec_msg] at hnp_u
      simp [CryptoVerification.LibsignalSpqrV1.StatesResult.isPanic,
        CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hnp_u
    | ok optMsg =>
      rw [hdec_msg] at hnp_u hrecv_unfold
      dsimp only [StatesRecvReaches]
      prog_alloca_split (ab 0 + 8#64) into
        [2696, 400, 544, 16, 16, 16, 16, 16, 16, 16, 16, 8, 24, 288]
      split_cells (selfPtr + 0x190#64), bsUc, w128_8x16, hbsUc
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      prog_enter
      prog_steps
      simp only [ProofLib.V4.Tactics.val_encodeLE_w128]
      rejoin_cells (selfPtr + 0x190#64), bsUc, w128_8x16, hbsUc
      rejoin_cells (ab 0 + 3648#64), bsUc, w128_8x16, hbsUc
      v5_memcpy_uninit (ab 0 + 2704#64), (selfPtr + 0x210#64), 400, bsDec,
        hbsDec, (hab_ab_bnd hab 2704 400 (by omega)),
        (add_ofNat_bound (ptr := selfPtr) (n1 := 0x210) (n2 := 400) (by omega))
      sep_rw [hrec_dec (ab 0 + 2704#64) (hab_ab_bnd hab 2704 400 (by omega))]
      prog_steps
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
      apply wpOps_call_v5_void_args
        (nArgs := 2)
        (abi := polyDecoderAddChunkCallSpec m.Heap m.Block (ab 0 + 2704#64) (msgPtr + 0x0a#64) dqMsg
          s.receiving_ek dec' chunk physAvail slotsAvail deps.addChunkPhysNeed deps.addChunkSlotsNeed
          deps.addChunkSN)
        (xs := [ab 0 + 2704#64, msgPtr + 0x0a#64])
        (Q := PolyDecoderOwn m.Block (ab 0 + 2704#64) .full s.receiving_ek ∗
          ChunkOwn (msgPtr + 0x0a#64) dqMsg chunk ∗ m.Heap physAvail slotsAvail)
      · exact ⟨ab 0 + 2704#64, msgPtr + 0x0a#64, dqMsg, s.receiving_ek, dec', chunk, physAvail, slotsAvail, rfl⟩
      · rfl
      · rfl
      · dsimp only [polyDecoderAddChunkCallSpec, regsOfGprList]
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        exact pure_sepConj_intro_left
          ⟨trivial, trivial, hadd', hwf.1,
           hab_ab_al8 hab 2704 (by decide) (by omega), hab_ab_bnd hab 2704 0x190 (by omega),
           add_ofNat_bound (ptr := msgPtr) (n1 := 10) (n2 := 34) (by omega), hpn_add, hsln_add⟩
          Entails.rfl
      · sep_frame; exact Entails.rfl
      dsimp only [polyDecoderAddChunkCallSpec]
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun physMid1 => ?_
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun slotsMid1 => ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hpmid1, hsmid1, hwf_dec', hpts_eq⟩ => ?_
      prog_steps
      have hpn_dec : deps.decodedMsgPhysNeed dec'.ptsNeeded ≤ physMid1 := by
        rw [hpts_eq]; dsimp only [statesRecvPhysNeed] at hphys; omega
      have hsln_dec : deps.decodedMsgSlotsNeed dec'.ptsNeeded ≤ slotsMid1 := by
        rw [hpts_eq]; dsimp only [statesRecvSlotsNeed] at hslots; omega
      apply wpOps_call_v5_sret1_args
        (abi := polyDecoderDecodedMsgCallSpec m.Heap m.Block (ab 0 + 2704#64) (ab 0 + 3784#64) .full
          dec' optMsg physMid1 slotsMid1 (deps.decodedMsgPhysNeed dec'.ptsNeeded)
          (deps.decodedMsgSlotsNeed dec'.ptsNeeded) deps.decodedMsgSN)
        (x0 := ab 0 + 2704#64) (sretPtr := ab 0 + 3784#64)
        (Q := PolyDecoderOwn m.Block (ab 0 + 2704#64) .full dec' ∗
          ptsToUninit (ab 0 + 3784#64) 24 ∗ m.Heap physMid1 slotsMid1)
      · exact ⟨ab 0 + 2704#64, ab 0 + 3784#64, .full, dec', optMsg, physMid1, slotsMid1, rfl⟩
      · rfl
      · dsimp only [polyDecoderDecodedMsgCallSpec]
        exact pure_sepConj_intro_left
          ⟨rfl, rfl, hdec_msg', ⟨hwf_dec', hpts_eq ▸ hwf.2⟩,
           hab_ab_al8 hab 2704 (by decide) (by omega), hab_ab_bnd hab 2704 0x190 (by omega),
           hab_ab_al8 hab 3784 (by decide) (by omega), hab_ab_bnd hab 3784 24 (by omega),
           hpn_dec, hsln_dec⟩
          (by sep_perm)
      · sep_frame; exact Entails.rfl
      dsimp only [polyDecoderDecodedMsgCallSpec]
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun physMid2 => ?_
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun slotsMid2 => ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hpmid2, hsmid2⟩ => ?_
      sep_rw [messageOwn_close_chunk msgPtr dqMsg msg (if ack then 3#8 else 2#8) chunk p0 p1
        hmsg_bnd hp0 hp1 (by cases ack
                             · exact .inr (.inl ⟨hpay, rfl⟩)
                             · exact .inr (.inr (.inl ⟨hpay, rfl⟩)))]
      cases optMsg with
      | none =>
        refine Entails.trans (by sep_perm : _ ⊢
          SpqrOptByteVecOwn m.Block (ab 0 + 3784#64) .full none ∗ _) ?_
        dsimp only [SpqrOptByteVecOwn, vecNoneNicheWord]
        rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun optTail16 => ?_
        rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hoptTail16⟩ => ?_
        prog_steps 6
        simp only [show (18446744073709551615#64 + 1#64 == 0#64) = true from rfl, ↓reduceIte]
        sep_rw [relocatable_polyDecoderOwn m.Block dec' (ab 0 + 2704#64)
          (hab_ab_bnd hab 2704 400 (by omega))]
        rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bsDec' => ?_
        rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Hdec' => ?_
        rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbsDec', hrec_dec'⟩ => ?_
        have hpm : physAvail - statesRecvPhysNeed deps contracts (.ct1Sampled s) ≤ physMid2 := by
          rw [hpts_eq] at hpmid2; dsimp only [statesRecvPhysNeed]; omega
        have hsm : slotsAvail - statesRecvSlotsNeed deps contracts (.ct1Sampled s) ≤ slotsMid2 := by
          rw [hpts_eq] at hsmid2; dsimp only [statesRecvSlotsNeed]; omega
        cases ack with
        | false =>
          rw [hrecv_unfold]; dsimp only
          exact Entails.trans (by dsimp only [ct1Blk137Pre]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
            (ct1Sampled_blk137_ack_false deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
              s dec' encTag bsEnc bsUc bsDec bsDec' optTail16 Henc Huc Hdec' msg physAvail slotsAvail
              physMid2 slotsMid2 hout_bnd hbsEnc hbsUc hbsDec hbsDec' hoptTail16 hw0_enc henc_tag
              hrec_enc hrec_uc hrec_dec' hpm hsm)
        | true =>
          rw [hrecv_unfold]; dsimp only
          exact Entails.trans (by dsimp only [ct1Blk137Pre]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
            (ct1Sampled_blk137_ack_true deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
              s dec' encTag bsEnc bsUc bsDec bsDec' optTail16 Henc Huc Hdec' msg physAvail slotsAvail
              physMid2 slotsMid2 hout_bnd hself_bnd hbsEnc hbsUc hbsDec hbsDec' hoptTail16
              hrec_enc hrec_uc hrec_dec' hpm hsm)
      | some ek =>
        refine Entails.trans (by sep_perm : _ ⊢
          SpqrOptByteVecOwn m.Block (ab 0 + 3784#64) .full (some ek) ∗ _) ?_
        dsimp only [SpqrOptByteVecOwn]
        sep_rw [spqrByteVecOwn_unpack m.Block (ab 0 + 3784#64) ek]
        rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun ekCap => ?_
        rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun ekPtr => ?_
        rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hek_bnd, hek_le, hek_cap, hek_nn, hek_cap63⟩ => ?_
        prog_steps 6
        have hneq0 : ((BitVec.ofNat 64 ekCap + 1#64 == 0#64)) = false := by
          cases h : (BitVec.ofNat 64 ekCap + 1#64 == 0#64)
          · rfl
          · exfalso
            have h' : BitVec.ofNat 64 ekCap + 1#64 = 0#64 := by simpa using h
            have ht := congrArg BitVec.toNat h'
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at ht
            omega
        simp only [hneq0, Bool.false_eq_true, ↓reduceIte]
        sep_rw [spqrByteVecOwn_pack m.Block (ab 0 + 3784#64) ekPtr ekCap ek
          hek_bnd hek_le hek_cap hek_nn hek_cap63]
        sep_rw [hrec_uc (ab 0 + 3648#64) (hab_ab_bnd hab 3648 128 (by omega))]
        sep_rw [hrec_enc selfPtr (by omega)]
        have hselfRest :
            (ptsTo (selfPtr + 400#64) .full bsUc ∗ ptsTo (selfPtr + 528#64) .full bsDec) ⊢
            |==> ptsToUninit (selfPtr + 0x190#64) 528 := by
          have h := bupd_uninit_step (addr := selfPtr + 400#64) (m := 128) (n := 400) (by decide)
            (ptsTo_bupd_uninit_len hbsUc) (ptsTo_bupd_uninit_len hbsDec)
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
        have hpm : physAvail - (deps.addChunkPhysNeed + deps.decodedMsgPhysNeed s.receiving_ek.ptsNeeded) ≤ physMid2 := by
          rw [hpts_eq] at hpmid2; omega
        have hsm : slotsAvail - (deps.addChunkSlotsNeed + deps.decodedMsgSlotsNeed s.receiving_ek.ptsNeeded) ≤ slotsMid2 := by
          rw [hpts_eq] at hsmid2; omega
        exact Entails.trans (by sep_perm)
          (ct1Sampled_blk126_some_ok deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
            s dec' ek ack encTag msg physAvail slotsAvail physMid2 slotsMid2 _ hselfRest
            hout_bnd hself_bnd hphys hslots hpm hsm hnp hrecv_unfold htag_match.symm)

end

/-! ## 5. Top-Level Dispatch Probe (`arm_ct1Sampled_ok`) -/

/-- Arm 7 (`Ct1Sampled`): `States::recv` via ProofLib V5 (`blk 28`). -/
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
  v5_statesRecv_lift deps, contracts, hctx, hpl,
    spqrStatesRecv_ccTable, spqrStatesRecv_hints, spqrStatesRecv_l1, statesRecvL2, spqrStatesRecv_atom_ok
  intro ab x0 x1 x2 v0 v1 v2 v3 hab
  dsimp only [statesRecvSpec]
  rw [sepConj_comm (ptsTo _ .discarded _), sepConj_assoc, sepConj_assoc]
  refine pure_sepConj_elim_left fun
    ⟨hx0, hx1, hx2, hout_nn, hout_al, hout_bnd, hself_nn, hself_al, hself_bnd,
     hmsg_nn, hmsg_al, hmsg_bnd, hnp, hphys, hslots⟩ => ?_
  subst x0 x1 x2
  dsimp only [StatesOwn]
  rw [sepConj_comm (ptsToUninit outPtr _)]
  repeat rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun _ => ?_
  sep_rw [open_polyEncoderTag64Own m.Block s.sending_ct1 selfPtr]
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bsEnc => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Henc => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun encTag => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun
    ⟨hbsEnc, hw0_enc, htag_match, henc_tag, hrec_enc⟩ => ?_
  sep_rw [open_unchunkedCt1SentOwn m.Block s.uc (selfPtr + 0x190#64)]
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bsUc => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Huc => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun
    ⟨hbsUc, _, hepoch_uc, hrec_uc⟩ => ?_
  sep_rw [relocatable_polyDecoderOwn m.Block s.receiving_ek (selfPtr + 0x210#64)
    (add_ofNat_bound (ptr := selfPtr) (n1 := 0x210) (n2 := 400) (by omega))]
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bsDec => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Hdec => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun
    ⟨hbsDec, hrec_dec⟩ => ?_
  have hjt_len : statesRecvJtAtom.bytes.length = 22 := statesRecvJtAtom_bytes_len
  have hjt14 : ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ⊢
      ptsTo (pl.atomAddr statesRecvJtAtom.id + 14#64) .discarded
        ((statesRecvJtAtom.bytes.drop 14).take 2) :=
    ptsTo_discarded_subslice (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes 14 2
      (by omega) (by omega)
  sep_rw [hjt14]
  have hjt_val : Val.decodeLE .w16 (List.take 2 ((statesRecvJtAtom.bytes.drop 14).take 2)) =
      .int .w16 0x00e7#16 := by
    have h1 := statesRecvJtAtom_entry_eq 7 (by omega)
    change Arm64.word16OfBytesLE statesRecvJtAtom.bytes 14 = 0x00e7#16 at h1
    rw [List.take_of_length_le (by simp [hjt_len])]
    change Val.int .w16 (Arm64.word16OfBytesLE ((statesRecvJtAtom.bytes.drop 14).take 2) 0) = _
    rw [← h1]; rfl
  have hsym0 : arm64V4Arch.symAddr (statesRecvEnvCtx deps contracts spqrStatesRecv_ccTable ab) 0 =
      pl.atomAddr statesRecvJtAtom.id := rfl
  have hw0_load : Val.decodeLE .w64 (List.take 8 (List.drop 0 bsEnc)) = .int .w64 encTag := by
    rw [val_decodeLE_w64_slice bsEnc 0, hw0_enc]
  have henc_ult : (1#64 : BitVec 64).ult encTag = false := by rcases henc_tag with rfl | rfl <;> decide
  have hbsUc_split :
      ptsTo (selfPtr + 0x190#64) .full bsUc =
        (ptsTo (selfPtr + 0x190#64) .full (bsUc.take 120) ∗
         ptsToU64 (selfPtr + 520#64) .full s.uc.epoch) := by
    have h1 := LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase.ptsTo_take_drop_eq
      (selfPtr + 0x190#64) .full bsUc 120 (by omega) (by omega)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1
    have h2 : ptsTo (selfPtr + 520#64) .full (List.drop 120 bsUc) =
        ptsToU64 (selfPtr + 520#64) .full s.uc.epoch := by
      rw [ptsTo_bytes8_eq_u64 _ _ (by simp [hbsUc]), word64_drop_k, hepoch_uc]
    exact h1.trans (congrArg (ptsTo (selfPtr + 400#64) .full (List.take 120 bsUc) ∗ ·) h2)
  sep_rw [hbsUc_split]
  sep_rw [messageOwn_eq_split msgPtr dqMsg msg]
  refine pure_sepConj_elim_left fun _ => ?_
  sep_rw [ptsToUninit_split2 (ab 0) 8 4088 (by omega)]
  prog_enter
  prog_steps
  simp only [ProofLib.V4.MemW.bytes, hw0_load, hsym0, ProofLib.V4.evalCorePureOp,
    ProofLib.V4.evalBinOp, ProofLib.V4.evalCmpPred, ProofLib.V4.argAt,
    List.getD_cons_zero, List.getD_cons_succ,
    ProofLib.V4.Val.asInt, ProofLib.V4.Val.asBool, ProofLib.V4.Val.ty,
    ↓reduceDIte, henc_ult, Bool.false_eq_true, ↓reduceIte,
    ProofLib.V4.W.bits, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    show (7#64 : BitVec 64) <<< 1 = 14#64 from rfl]
  prog_steps 1
  simp only [ProofLib.V4.MemW.bytes, List.drop_zero, hjt_val]
  prog_steps
  simp only [ProofLib.V4.Tactics.val_encodeLE_w64, ptsTo_leBytes64_eq_u64]
  sep_rw [hbsUc_split.symm]
  have hord_eval :
      ((if BitVec.ule s.uc.epoch msg.epoch = true then
          if BitVec.ule msg.epoch s.uc.epoch = true then 0#32 else 1#32
        else 4294967295#32) &&& 255#32) =
      (if msg.epoch.toNat < s.uc.epoch.toNat then 255#32
       else if msg.epoch = s.uc.epoch then 0#32 else 1#32) := by
    by_cases heq : msg.epoch = s.uc.epoch
    · rw [heq]; simp [BitVec.ule]
    · by_cases hlt : msg.epoch.toNat < s.uc.epoch.toNat
      · have h1 : BitVec.ule s.uc.epoch msg.epoch = false := by
          simp [BitVec.ule]; omega
        simp [h1, hlt]
      · have hne : msg.epoch.toNat ≠ s.uc.epoch.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
        have h1 : BitVec.ule s.uc.epoch msg.epoch = true := by
          simp [BitVec.ule]; omega
        have h2 : BitVec.ule msg.epoch s.uc.epoch = false := by
          simp [BitVec.ule]; omega
        simp [h1, h2, hlt, heq]
  rw [hord_eval]
  by_cases heq : msg.epoch = s.uc.epoch
  · have hcmp_eq :
        (if msg.epoch.toNat < s.uc.epoch.toNat then 255#32
         else if msg.epoch = s.uc.epoch then 0#32 else 1#32) = 0#32 := by rw [heq]; simp
    rw [hcmp_eq]; simp only [beq_self_eq_true, ↓reduceIte]
    by_cases hek : (∃ c, msg.payload = .ek c) ∨ (∃ c, msg.payload = .ekCt1Ack c)
    · rcases hek with ⟨chunk, hpay⟩ | ⟨chunk, hpay⟩
      · rw [hpay]
        refine Entails.trans (by sep_perm : _ ⊢ MessagePayloadOwn msgPtr dqMsg (.ek chunk) ∗ _) ?_
        dsimp only [MessagePayloadOwn]
        rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun p0 => ?_
        rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun p1 => ?_
        rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hp0, hp1⟩ => ?_
        generalize hm2 : (2#8 : BitVec 8) = m2
        prog_enter; prog_steps
        rw [show (BitVec.zeroExtend 32 m2 == 2#32) = true by rw [← hm2]; decide]
        simp only [↓reduceIte]
        subst m2
        prog_enter; prog_steps 1
        refine ProofLib.Arm64.V4.wpTerm_br_erased ?_
        dsimp only [ProofLib.V4.envGetList, ProofLib.V4.envGet]
        simp only [List.map, List.getD_cons_zero, List.getD_cons_succ]
        exact Entails.trans (by sep_perm)
          (ct1Sampled_blk125_chunk deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
            s encTag bsEnc bsUc bsDec Henc Huc Hdec msg physAvail slotsAvail hwf
            hout_bnd hself_bnd hmsg_bnd hnp hphys hslots hbsEnc hbsUc hbsDec
            hw0_enc htag_match henc_tag hrec_enc hrec_uc hrec_dec
            false chunk p0 p1 heq hpay hp0 hp1)
      · rw [hpay]
        refine Entails.trans (by sep_perm : _ ⊢ MessagePayloadOwn msgPtr dqMsg (.ekCt1Ack chunk) ∗ _) ?_
        dsimp only [MessagePayloadOwn]
        rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun p0 => ?_
        rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun p1 => ?_
        rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hp0, hp1⟩ => ?_
        generalize hm3 : (3#8 : BitVec 8) = m3
        prog_enter; prog_steps
        rw [show (BitVec.zeroExtend 32 m3 == 2#32) = false by rw [← hm3]; decide]
        simp only [Bool.false_eq_true, ↓reduceIte]
        prog_enter; prog_steps
        rw [show (BitVec.truncate 32 (BitVec.zeroExtend 64 m3) != 3#32) = false by rw [← hm3]; decide]
        simp only [Bool.false_eq_true, ↓reduceIte]
        subst m3
        prog_enter; prog_steps 1
        refine ProofLib.Arm64.V4.wpTerm_br_erased ?_
        dsimp only [ProofLib.V4.envGetList, ProofLib.V4.envGet]
        simp only [List.map, List.getD_cons_zero, List.getD_cons_succ]
        exact Entails.trans (by sep_perm)
          (ct1Sampled_blk125_chunk deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
            s encTag bsEnc bsUc bsDec Henc Huc Hdec msg physAvail slotsAvail hwf
            hout_bnd hself_bnd hmsg_bnd hnp hphys hslots hbsEnc hbsUc hbsDec
            hw0_enc htag_match henc_tag hrec_enc hrec_uc hrec_dec
            true chunk p0 p1 heq hpay hp0 hp1)
    · have hne_ek : ∀ c, msg.payload ≠ .ek c := fun c h => hek (Or.inl ⟨c, h⟩)
      have hne_ekAck : ∀ c, msg.payload ≠ .ekCt1Ack c := fun c h => hek (Or.inr ⟨c, h⟩)
      sep_rw [messageOwn_of_split msgPtr dqMsg msg hmsg_bnd]
      sep_rw [messageOwn_open_tag_ne msgPtr dqMsg msg (fun t => t ≠ 2#8 ∧ t ≠ 3#8)
        (by cases h : msg.payload <;> simp_all)]
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun mtag => ?_
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun mrest => ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨⟨hmtag_ne2, hmtag_ne3⟩, hmtag_close⟩ => ?_
      prog_enter; prog_steps
      have hne2 : (BitVec.zeroExtend 32 mtag == 2#32) = false := by
        cases h : (BitVec.zeroExtend 32 mtag == 2#32)
        · rfl
        · exfalso; apply hmtag_ne2
          have h' : BitVec.zeroExtend 32 mtag = 2#32 := by simpa using h
          have ht := congrArg BitVec.toNat h'
          simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
            Nat.reducePow, Nat.reduceMod] at ht
          have hm : mtag.toNat < 256 := mtag.isLt
          exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega)
      simp only [hne2, Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps
      have hne3_64 : (BitVec.truncate 32 (BitVec.zeroExtend 64 mtag) != 3#32) = true := by
        cases h : (BitVec.truncate 32 (BitVec.zeroExtend 64 mtag) != 3#32)
        · exfalso; apply hmtag_ne3
          have h' : BitVec.truncate 32 (BitVec.zeroExtend 64 mtag) = 3#32 := by simpa using h
          have ht := congrArg BitVec.toNat h'
          simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
            Nat.reducePow, Nat.reduceMod] at ht
          have hm : mtag.toNat < 256 := mtag.isLt
          exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega)
        · rfl
      simp only [hne3_64, ↓reduceIte]
      sep_rw [hmtag_close]
      have hr : States.recv K (.ct1Sampled s) msg = .ok { key := none, state := .ct1Sampled s } := by
        have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
        have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
        cases h : msg.payload <;>
          simp_all [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.epoch]
      rw [hr]
      exact Entails.trans (by sep_perm)
        (ct1Sampled_blk134_unchanged deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
          s encTag bsEnc bsUc bsDec Henc Huc Hdec msg physAvail slotsAvail hout_bnd hself_bnd
          hbsEnc hbsUc hbsDec hw0_enc hrec_enc hrec_uc hrec_dec)
  · by_cases hlt : msg.epoch.toNat < s.uc.epoch.toNat
    · have hcmp_lt :
          (if msg.epoch.toNat < s.uc.epoch.toNat then 255#32
           else if msg.epoch = s.uc.epoch then 0#32 else 1#32) = 255#32 := by simp [hlt]
      rw [hcmp_lt]
      simp only [show (255#32 == 0#32) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      sep_rw [messageOwn_of_split msgPtr dqMsg msg hmsg_bnd]
      prog_enter; prog_steps 2
      have hr : States.recv K (.ct1Sampled s) msg = .ok { key := none, state := .ct1Sampled s } := by
        have hlt_bv : msg.epoch < s.uc.epoch := by simp [BitVec.lt_def, hlt]
        have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by simp [BitVec.lt_def]; omega
        unfold States.recv; dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.epoch]
        simp only [hgt_f, hlt_bv, ↓reduceIte]
      rw [hr]
      exact Entails.trans (by sep_perm)
        (ct1Sampled_blk119_unchanged deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
          s encTag bsEnc bsUc bsDec Henc Huc Hdec msg physAvail slotsAvail hout_bnd hself_bnd
          hbsEnc hbsUc hbsDec hw0_enc hrec_enc hrec_uc hrec_dec)
    · have hcmp_gt :
          (if msg.epoch.toNat < s.uc.epoch.toNat then 255#32
           else if msg.epoch = s.uc.epoch then 0#32 else 1#32) = 1#32 := by simp [hlt, heq]
      rw [hcmp_gt]
      simp only [show (1#32 == 0#32) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      sep_rw [messageOwn_of_split msgPtr dqMsg msg hmsg_bnd]
      prog_enter; prog_steps 2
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
      sep_rw [hself_repack]
      exact Entails.trans (by sep_perm)
        (ct1Sampled_err_drop_ok deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
          s msg physAvail slotsAvail hout_bnd hself_bnd)

end LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmCt1Sampled
