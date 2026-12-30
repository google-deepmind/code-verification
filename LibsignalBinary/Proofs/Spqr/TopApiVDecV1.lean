/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.TopApiVDecBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.TopApiVDecCleanup -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.TopApiV1Pure
import LibsignalBinary.Proofs.Spqr.TopApiV1Reloc
import LibsignalBinary.Proofs.Spqr.TopApiV1Helpers
import LibsignalBinary.Proofs.Spqr.StatesFromPbWf
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import GeneratedLean.VDec.SpqrV5TopRecvDecomp
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# SPQR v1.6.0 `spqr::recv` VDec V5 V1 Post-Negotiation Proof (`TopApiVDecV1`)

Proves `TopApiReaches` (`TopApiWP`) for the V1 post-negotiation blocks (`B62..B71`, `B75`, `B82`,
`B89..B90`, `B95..B100`, `B105`) of `GeneratedLean.VDec.SpqrV5TopRecvDecomp.spqrTopRecv_l2` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.TopApiVDecV1

open Arm64
open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
)
open AtomSep.Pure (
  leBytes64_length leBytes128_length
  leBytes64_word64OfBytesLE leBytes128_word128OfBytesLE
  word64OfBytesLE_leBytes64 word128OfBytesLE_leBytes128
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Epoch MsgPreamble ChainPB VersionNegotiationPB PqRatchetState PqRatchetStatePB
  V1State States Message V1Recv EpochSecret Chain Error SpqrApiResult
  spqrPolyApi spqrAuthApi spqrDeps spqrHkdfWith chainFrom recv pbToPqRatchetState
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn SpqrOptByteVecOwn ChainOwn ChainPBOwn OptChainPBOwn
  OptVersionNegotiationPBOwn MessageOwn ChainResultOwn ByteVecResultOwn SpqrErrorOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (EpochSecretOwn)
open LibsignalBinary.Proofs.Spqr.StatesFromPbWf (states_from_pb_wf)
open LibsignalBinary.Proofs.Spqr.MsgCodecDefs (
  MessageOwnCt1AckByte MessageDeserializeOutOwnCt1AckByte
  messageDeserializeCt1AckByteSpec
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  V1StatePBOwn OptPqRatchetInnerPBOwn PqRatchetStatePBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (pqRatchetEncodeToVecSpec)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (StatesWf)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  StatesOwn StatesResultOwn dropGlueSpec statesIntoPbSpec statesFromPbSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (StatesRecvResultOwn OptEpochSecretOwn RecvResultOwn)
open LibsignalBinary.Proofs.Spqr.StatesRecv (statesRecvCt1AckByteSpec)
open LibsignalBinary.Proofs.Spqr.TopApiSpecs (
  OptVnRefOwn ChainRecvKeyPostOwn
  chainFromSpec chainAddEpochSpec chainRecvKeySpec chainIntoPbCallSpec
)
open LibsignalBinary.Proofs.Spqr.TopApiDefs (
  SpqrTopApiDeps recvPhysNeed recvSlotsNeed recvV1CoreCost
  opt_req_le_max_of_phys_avail recv_encode_len_lt
)
open LibsignalBinary.Proofs.Spqr.TopApiJoin (
  OptVnWordOwn optVnWord_to_pb recvV1Post recvV1PhysNeed recvV1SlotsNeed
)
open LibsignalBinary.Proofs.Spqr.TopApiV1Pure (
  recvV1Post_msgDeser_err recvV1Post_fromPb_not_panic recvV1Post_fromPb_err
  recvV1Post_statesRecv_not_panic recvV1Post_statesRecv_err recvV1Post_epoch_ne_zero
  recvV1Post_chainFrom_err recvV1Post_addEpoch_ok recvV1Post_recvKey_not_panic
  recvV1Post_recvKey_err recvV1Post_ok recvKey_ok_of_ofChainResult_ok
  vecBuf_to_uninit OptEpochResidualOwn optEpochSecretOwn_unpack optEpochResidual_repack_some
  optEpochResidual_drop_hs optEpochResidual_prep_dealloc
  pack_recvResult_ok_full
)
open LibsignalBinary.Proofs.Spqr.TopApiV1Reloc (
  messageOwnCt1AckByte_unpack_tag_tail39 messageOwn_to_uninit
  chainOwn_unpack_word0 statesOwn_unpack_word0
)
open LibsignalBinary.Proofs.Spqr.TopApiV1Helpers (
  OptVnHalfResidualOwn optVnWordOwn_split_ref optVnWordOwn_rejoin_ref
  optVnWordOwn_drop_lt1 optVnWordOwn_prep_dealloc
)
open LibsignalBinary.Proofs.Spqr.TopApiVDecBase (
  TopApiVDecEnv TopApiWP TopApiReaches
  topApiExt_memcpy topApiExt_chainRecvKey topApiExt_dropChain topApiExt_dealloc
  topApiExt_dropPbInner topApiExt_chainFrom topApiExt_chainIntoPb topApiExt_msgDeserialize
  topApiExt_statesFromPb topApiExt_chainAddEpoch topApiExt_dropStates topApiExt_encodeToVec
  topApiExt_dropPqState topApiExt_statesIntoPb topApiExt_statesRecv
  uninit_split uninit_merge uninit_split_off uninit_merge_off
)
open LibsignalBinary.Proofs.Spqr.TopApiVDecCleanup (
  PreResidualOwn forget_u64 pack_sret_err_16_8 pack_sret_err_8_8_8 spqrError_split_16_8
  cleanup_b38 cleanup_b83 cleanup_b84 cleanup_b91
)
open GeneratedLean.VDec.SpqrV5TopRecvDecomp (spqrTopRecv_l1 spqrTopRecv_l2)
open ProofLib.V4 (Val)
open ProofLib.Core.V5
open ProofLib.Arm64.V5

/-! ## 1. Pure Byte-Splitting, Relocation, & BitVec Helpers -/

private theorem forget_ptsTo {p : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (h : bs.length = n) : ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  subst h; exact ptsTo_uninit_of_full p bs

private theorem forget_q128 (p : BitVec 64) (w : BitVec 128) :
    ptsTo p .full (leBytes128 w) ⊢ |==> ptsToUninit p 16 :=
  forget_ptsTo (leBytes128_length w)

private theorem ptsTo_split_len (p : BitVec 64) (bs : List (BitVec 8)) (k m : Nat)
    (hlen : bs.length = k + m) (hbnd : k + m ≤ 2 ^ 64) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take k) ∗ ptsTo (p + BitVec.ofNat 64 k) .full (bs.drop k)) := by
  conv_lhs => rw [← List.take_append_drop k bs]
  have h1 : (bs.take k).length = k := by simp [hlen]
  have h2 : (bs.drop k).length = m := by simp [hlen]
  rw [ptsTo_append (by rw [h1, h2]; exact hbnd), h1]

private theorem ptsTo_as_q128 (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 16) :
    ptsTo p .full bs = ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) := by
  rw [leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]

private theorem ptsTo_as_u64 (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 8) :
    ptsTo p .full bs = ptsToU64 p .full (word64OfBytesLE bs 0) := by
  unfold ptsToU64
  rw [leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]

private theorem ptsTo_920_split (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 920) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE (bs.take 16) 0)) ∗
        ptsToU64 (p + 0x10#64) .full (word64OfBytesLE ((bs.drop 16).take 8) 0) ∗
        ptsTo (p + 0x18#64) .full (bs.drop 24)) := by
  rw [ptsTo_split_len p bs 16 904 h (by decide),
    ptsTo_split_len (p + BitVec.ofNat 64 16) (bs.drop 16) 8 896 (by simp [h]) (by decide),
    ptsTo_as_q128 p (bs.take 16) (by simp [h]),
    ptsTo_as_u64 (p + BitVec.ofNat 64 16) ((bs.drop 16).take 8) (by simp [h])]
  simp only [List.drop_drop, BitVec.add_assoc]
  rfl

private theorem ptsTo_80_split (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 80) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE (bs.take 16) 0)) ∗
        ptsToU64 (p + 0x10#64) .full (word64OfBytesLE ((bs.drop 16).take 8) 0) ∗
        ptsTo (p + 0x18#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 24).take 16) 0)) ∗
        ptsTo (p + 0x28#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 40).take 16) 0)) ∗
        ptsTo (p + 0x38#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 56).take 16) 0)) ∗
        ptsToU64 (p + 0x48#64) .full (word64OfBytesLE (bs.drop 72) 0)) := by
  rw [ptsTo_split_len p bs 16 64 h (by decide),
    ptsTo_split_len (p + 16#64) (bs.drop 16) 8 56 (by simp [h]) (by decide)]
  rw [show p + 16#64 + BitVec.ofNat 64 8 = p + 0x18#64 by rw [BitVec.add_assoc]; rfl]
  rw [ptsTo_split_len (p + 0x18#64) ((bs.drop 16).drop 8) 16 40 (by simp [h]) (by decide)]
  rw [show p + 0x18#64 + BitVec.ofNat 64 16 = p + 0x28#64 by rw [BitVec.add_assoc]; rfl]
  rw [ptsTo_split_len (p + 0x28#64) (((bs.drop 16).drop 8).drop 16) 16 24 (by simp [h]) (by decide)]
  rw [show p + 0x28#64 + BitVec.ofNat 64 16 = p + 0x38#64 by rw [BitVec.add_assoc]; rfl]
  rw [ptsTo_split_len (p + 0x38#64) ((((bs.drop 16).drop 8).drop 16).drop 16) 16 8 (by simp [h]) (by decide)]
  rw [show p + 0x38#64 + BitVec.ofNat 64 16 = p + 0x48#64 by rw [BitVec.add_assoc]; rfl]
  simp only [List.drop_drop]
  rw [ptsTo_as_q128 p (bs.take 16) (by simp [h]),
    ptsTo_as_u64 (p + 0x10#64) ((bs.drop 16).take 8) (by simp [h]),
    ptsTo_as_q128 (p + 0x18#64) ((bs.drop 24).take 16) (by simp [h]),
    ptsTo_as_q128 (p + 0x28#64) ((bs.drop 40).take 16) (by simp [h]),
    ptsTo_as_q128 (p + 0x38#64) ((bs.drop 56).take 16) (by simp [h]),
    ptsTo_as_u64 (p + 0x48#64) (bs.drop 72) (by simp [h])]

private theorem ptsTo_224_split14 (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 224) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (word128OfBytesLE (bs.take 16) 0)) ∗
        ptsTo (p + 0x10#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 16).take 16) 0)) ∗
        ptsTo (p + 0x20#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 32).take 16) 0)) ∗
        ptsTo (p + 0x30#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 48).take 16) 0)) ∗
        ptsTo (p + 0x40#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 64).take 16) 0)) ∗
        ptsTo (p + 0x50#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 80).take 16) 0)) ∗
        ptsTo (p + 0x60#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 96).take 16) 0)) ∗
        ptsTo (p + 0x70#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 112).take 16) 0)) ∗
        ptsTo (p + 0x80#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 128).take 16) 0)) ∗
        ptsTo (p + 0x90#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 144).take 16) 0)) ∗
        ptsTo (p + 0xa0#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 160).take 16) 0)) ∗
        ptsTo (p + 0xb0#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 176).take 16) 0)) ∗
        ptsTo (p + 0xc0#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 192).take 16) 0)) ∗
        ptsTo (p + 0xd0#64) .full (leBytes128 (word128OfBytesLE (bs.drop 208) 0))) := by
  have step : ∀ (q : BitVec 64) (l : List (BitVec 8)) (n : Nat), l.length = 16 + n → 16 + n ≤ 2 ^ 64 →
      ptsTo q .full l =
        (ptsTo q .full (leBytes128 (word128OfBytesLE (l.take 16) 0)) ∗
          ptsTo (q + 0x10#64) .full (l.drop 16)) := fun q l n hl hb => by
    rw [ptsTo_split_len q l 16 n hl hb, ptsTo_as_q128 q (l.take 16) (by simp [hl])]
  rw [step p bs 208 h (by decide)]
  rw [step (p + 0x10#64) (bs.drop 16) 192 (by simp [h]) (by decide), show p + 0x10#64 + 0x10#64 = p + 0x20#64 by rw [BitVec.add_assoc]; rfl]
  rw [step (p + 0x20#64) _ 176 (by simp [h]) (by decide), show p + 0x20#64 + 0x10#64 = p + 0x30#64 by rw [BitVec.add_assoc]; rfl]
  rw [step (p + 0x30#64) _ 160 (by simp [h]) (by decide), show p + 0x30#64 + 0x10#64 = p + 0x40#64 by rw [BitVec.add_assoc]; rfl]
  rw [step (p + 0x40#64) _ 144 (by simp [h]) (by decide), show p + 0x40#64 + 0x10#64 = p + 0x50#64 by rw [BitVec.add_assoc]; rfl]
  rw [step (p + 0x50#64) _ 128 (by simp [h]) (by decide), show p + 0x50#64 + 0x10#64 = p + 0x60#64 by rw [BitVec.add_assoc]; rfl]
  rw [step (p + 0x60#64) _ 112 (by simp [h]) (by decide), show p + 0x60#64 + 0x10#64 = p + 0x70#64 by rw [BitVec.add_assoc]; rfl]
  rw [step (p + 0x70#64) _ 96 (by simp [h]) (by decide), show p + 0x70#64 + 0x10#64 = p + 0x80#64 by rw [BitVec.add_assoc]; rfl]
  rw [step (p + 0x80#64) _ 80 (by simp [h]) (by decide), show p + 0x80#64 + 0x10#64 = p + 0x90#64 by rw [BitVec.add_assoc]; rfl]
  rw [step (p + 0x90#64) _ 64 (by simp [h]) (by decide), show p + 0x90#64 + 0x10#64 = p + 0xa0#64 by rw [BitVec.add_assoc]; rfl]
  rw [step (p + 0xa0#64) _ 48 (by simp [h]) (by decide), show p + 0xa0#64 + 0x10#64 = p + 0xb0#64 by rw [BitVec.add_assoc]; rfl]
  rw [step (p + 0xb0#64) _ 32 (by simp [h]) (by decide), show p + 0xb0#64 + 0x10#64 = p + 0xc0#64 by rw [BitVec.add_assoc]; rfl]
  rw [step (p + 0xc0#64) _ 16 (by simp [h]) (by decide), show p + 0xc0#64 + 0x10#64 = p + 0xd0#64 by rw [BitVec.add_assoc]; rfl]
  simp only [List.drop_drop]
  rw [ptsTo_as_q128 (p + 0xd0#64) (bs.drop 208) (by simp [h])]

private theorem ptsTo_224_split14_off (base : BitVec 64) (off : Nat) (bs : List (BitVec 8))
    (h : bs.length = 224) :
    ptsTo (base + BitVec.ofNat 64 off) .full bs =
      (ptsTo (base + BitVec.ofNat 64 off) .full (leBytes128 (word128OfBytesLE (bs.take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x10)) .full (leBytes128 (word128OfBytesLE ((bs.drop 16).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x20)) .full (leBytes128 (word128OfBytesLE ((bs.drop 32).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x30)) .full (leBytes128 (word128OfBytesLE ((bs.drop 48).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x40)) .full (leBytes128 (word128OfBytesLE ((bs.drop 64).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x50)) .full (leBytes128 (word128OfBytesLE ((bs.drop 80).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x60)) .full (leBytes128 (word128OfBytesLE ((bs.drop 96).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x70)) .full (leBytes128 (word128OfBytesLE ((bs.drop 112).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x80)) .full (leBytes128 (word128OfBytesLE ((bs.drop 128).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0x90)) .full (leBytes128 (word128OfBytesLE ((bs.drop 144).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0xa0)) .full (leBytes128 (word128OfBytesLE ((bs.drop 160).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0xb0)) .full (leBytes128 (word128OfBytesLE ((bs.drop 176).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0xc0)) .full (leBytes128 (word128OfBytesLE ((bs.drop 192).take 16) 0)) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 0xd0)) .full (leBytes128 (word128OfBytesLE (bs.drop 208) 0))) := by
  have ha : ∀ k : Nat, (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 k = base + BitVec.ofNat 64 (off + k) := fun k => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have h1 := ptsTo_224_split14 (base + BitVec.ofNat 64 off) bs h
  simpa only [ha] using h1

private theorem zext32_trunc32_of_bool01 {df : BitVec 64} (h : df = 0#64 ∨ df = 1#64) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 df) = df := by
  rcases h with rfl | rfl <;> decide

private theorem add_one_beq_zero_iff (w : BitVec 64) :
    (w + 1#64 == 0#64) = true ↔ w = vecNoneNicheWord := by
  dsimp only [vecNoneNicheWord]; bv_solve

private theorem dropFlag_valid (block : BitVec 64 → Nat → SepProp) (base df preVnWord : BitVec 64)
    (preVn : Option VersionNegotiationPB) (preV1 : V1State) :
    PreResidualOwn block base df preVnWord preVn preV1 ⊢
      ⌜df = 0#64 ∨ df = 1#64⌝ ∗ PreResidualOwn block base df preVnWord preVn preV1 := by
  by_cases h0 : df = 0#64
  · subst h0; exact pure_sepConj_intro_left (Or.inl rfl) Entails.rfl
  · unfold PreResidualOwn; simp only [h0, ↓reduceIte]
    refine pure_sepConj_elim_left fun h1 => ?_
    exact pure_sepConj_intro_left (Or.inr h1) (pure_sepConj_intro_left h1 Entails.rfl)

/-! ## 2. V1 Blocks (`B99..B100`, `B95..B98`, `B69..B70`, `B67..B68`, `B89..B90`, `B66`, `B65`, `B64+B105+B82`, `B63+B75`, `B62+B71`) -/

section V1Blocks

variable {F : ShaCompress} {K : MlKem}
  {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  {d : SpqrTopApiDeps F K onExit pl ctx m}

private theorem spqrTopRecv_l2_blk {bid : ProofLib.V4.BlockId} {b0 bOut : ProofLib.V4.V4Block}
    (hGet : spqrTopRecv_l1.blocks[bid]? = some b0)
    (hRaise : ProofLib.V4.L2.raiseBlock .erased ProofLib.V4.L2.L2Hints.default b0 = bOut) :
    spqrTopRecv_l2.blocks[bid]? = some bOut :=
  ProofLib.V4.L2.raiseFn_blocks_getElem?_eq_of_raiseBlock .erased spqrTopRecv_l1
    ProofLib.V4.L2.L2Hints.default bid (Or.inl rfl) hGet hRaise

omit [SepPersistent ctx] in
private theorem topApiWP_eq_enter (e : TopApiVDecEnv F K m d) {blkId : ProofLib.V4.BlockId}
    {blk : ProofLib.V4.V4Block} {args : List Val}
    (hBlk : spqrTopRecv_l2.blocks[blkId]? = some blk) :
    TopApiWP e blkId args =
      ProofLib.V4.wpOps (progArch ProofLib.Arm64.V4.arm64V4Arch .erased
        e.ctxBlock.prog e.ctxBlock.ext e.ctxBlock.cfg e.ctxBlock.onExit)
        .erased e.ctxBlock.ext e.ctxBlock.cfg e.ab e.ctxBlock.onExit blk.ops args.reverse
        (fun env' => ProofLib.V4.wpTerm (progArch ProofLib.Arm64.V4.arm64V4Arch .erased
          e.ctxBlock.prog e.ctxBlock.ext e.ctxBlock.cfg e.ctxBlock.onExit)
          .erased e.ctxBlock.ext blkId (TopApiWP e) e.retPost e.retPost blk.term env') := by
  refine Eq.trans (ProofLib.V4.wpBlockTerm_eq_step
    (progArch ProofLib.Arm64.V4.arm64V4Arch .erased
      e.ctxBlock.prog e.ctxBlock.ext e.ctxBlock.cfg e.ctxBlock.onExit)
    .erased e.ctxBlock.ext e.ctxBlock.cfg e.ctxBlock.fn e.ctxBlock.ab
    e.ctxBlock.post e.ctxBlock.tailPost e.ctxBlock.onExit blkId args) ?_
  dsimp only [ProofLib.V4.wpBlockStep, TopApiVDecEnv.ctxBlock]
  rw [hBlk]
  exact AtomSep.emp_sepConj _

private def opsAbsorbs (termOk : Bool) : List ProofLib.V4.Op → Bool
  | [] => termOk
  | .pure _ _ :: rest => opsAbsorbs termOk rest
  | .undef _ :: rest => opsAbsorbs termOk rest
  | .load _ _ :: _ | .store _ _ _ :: _ | .call _ _ _ :: _ => true
  | _ => false

omit [SepPersistent ctx] in
private theorem wpOps_bupd_of_opsAbsorbs (e : TopApiVDecEnv F K m d) {termOk : Bool}
    {k : List Val → SepProp} (hk : termOk = true → ∀ env, AtomSep.IPM.ElimBupd (k env)) :
    ∀ (ops : List ProofLib.V4.Op) (env : List Val), opsAbsorbs termOk ops = true →
      AtomSep.IPM.ElimBupd (ProofLib.V4.wpOps (progArch ProofLib.Arm64.V4.arm64V4Arch .erased
        e.ctxBlock.prog e.ctxBlock.ext e.ctxBlock.cfg e.ctxBlock.onExit)
        .erased e.ctxBlock.ext e.ctxBlock.cfg e.ab e.ctxBlock.onExit ops env k)
  | [], env, h => hk h env
  | .pure _ _ :: rest, env, h => by
      dsimp only [opsAbsorbs] at h
      exact @ProofLib.Arm64.V5.instElimBupdArm64WpOpsPure _ _ _ _ _ _ _ _ _ _
        (wpOps_bupd_of_opsAbsorbs e hk rest _ h)
  | .undef _ :: rest, env, h => by
      dsimp only [opsAbsorbs] at h
      have ih := wpOps_bupd_of_opsAbsorbs e hk rest
      dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpOp]
      exact @AtomSep.IPM.instElimBupdSepForall _ _ fun v =>
        @AtomSep.IPM.instElimBupdSepImpAtomSep _ _ (ih (v :: env) h)
  | .load _ _ :: _, _, _ => by infer_instance
  | .store _ _ _ :: _, _, _ => by infer_instance
  | .call _ _ _ :: _, _, _ => by infer_instance

omit [SepPersistent ctx] in
private theorem topApiWP_bupd_of_blk (e : TopApiVDecEnv F K m d) (bid : ProofLib.V4.BlockId)
    (args : List Val) {b0 : ProofLib.V4.V4Block}
    (hGet : spqrTopRecv_l1.blocks[bid]? = some b0)
    (hOps : opsAbsorbs false (ProofLib.V4.L2.raiseBlock .erased ProofLib.V4.L2.L2Hints.default b0).ops = true) :
    AtomSep.IPM.ElimBupd (TopApiWP e bid args) := by
  rw [topApiWP_eq_enter e (spqrTopRecv_l2_blk hGet rfl)]
  exact wpOps_bupd_of_opsAbsorbs e (fun h => Bool.noConfusion h) _ _ hOps

omit [SepPersistent ctx] in
private theorem topApiWP_bupd_of_term (e : TopApiVDecEnv F K m d) (bid : ProofLib.V4.BlockId)
    (args : List Val) {b0 : ProofLib.V4.V4Block} {t : ProofLib.V4.Term}
    (hGet : spqrTopRecv_l1.blocks[bid]? = some b0)
    (hOps : opsAbsorbs true (ProofLib.V4.L2.raiseBlock .erased ProofLib.V4.L2.L2Hints.default b0).ops = true)
    (hTerm : (ProofLib.V4.L2.raiseBlock .erased ProofLib.V4.L2.L2Hints.default b0).term = t)
    (hk : ∀ env, AtomSep.IPM.ElimBupd (ProofLib.V4.wpTerm (progArch ProofLib.Arm64.V4.arm64V4Arch .erased
        e.ctxBlock.prog e.ctxBlock.ext e.ctxBlock.cfg e.ctxBlock.onExit)
        .erased e.ctxBlock.ext bid (TopApiWP e) e.retPost e.retPost t env)) :
    AtomSep.IPM.ElimBupd (TopApiWP e bid args) := by
  rw [topApiWP_eq_enter e (spqrTopRecv_l2_blk hGet rfl)]
  rw [hTerm]
  exact wpOps_bupd_of_opsAbsorbs e (fun _ => hk) _ _ hOps

omit [SepPersistent ctx] in
private theorem topApiWP_bupd_51 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    AtomSep.IPM.ElimBupd (TopApiWP e 51 vs) :=
  topApiWP_bupd_of_term e 51 vs (t := .ret []) rfl rfl rfl fun _ => by
    dsimp only [ProofLib.V4.wpTerm, TopApiVDecEnv.retPost]
    infer_instance

omit [SepPersistent ctx] in
private theorem topApiWP_bupd_50 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    AtomSep.IPM.ElimBupd (TopApiWP e 50 vs) :=
  topApiWP_bupd_of_blk e 50 vs rfl rfl

omit [SepPersistent ctx] in
private theorem topApiWP_bupd_88 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    AtomSep.IPM.ElimBupd (TopApiWP e 88 vs) :=
  topApiWP_bupd_of_blk e 88 vs rfl rfl

omit [SepPersistent ctx] in
private theorem topApiWP_bupd_87 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    AtomSep.IPM.ElimBupd (TopApiWP e 87 vs) :=
  topApiWP_bupd_of_term e 87 vs (t := .condBr 0 50 [] 88 [2]) rfl rfl rfl fun env => by
    dsimp only [ProofLib.V4.wpTerm]
    refine Eq.mp (congrArg AtomSep.IPM.ElimBupd (AtomSep.emp_sepConj _).symm) ?_
    split
    · exact topApiWP_bupd_50 e _
    · exact topApiWP_bupd_88 e _

omit [SepPersistent ctx] in
private theorem topApiWP_bupd_39 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    AtomSep.IPM.ElimBupd (TopApiWP e 39 vs) :=
  topApiWP_bupd_of_term e 39 vs (t := .br 87 [0]) rfl rfl rfl fun _ => topApiWP_bupd_87 e _

omit [SepPersistent ctx] in
private theorem topApiWP_bupd_38 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    AtomSep.IPM.ElimBupd (TopApiWP e 38 vs) :=
  topApiWP_bupd_of_term e 38 vs (t := .condBr 0 51 [] 39 [4]) rfl rfl rfl fun env => by
    dsimp only [ProofLib.V4.wpTerm]
    refine Eq.mp (congrArg AtomSep.IPM.ElimBupd (AtomSep.emp_sepConj _).symm) ?_
    split
    · exact topApiWP_bupd_51 e _
    · exact topApiWP_bupd_39 e _

omit [SepPersistent ctx] in
private theorem topApiWP_bupd_94 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    AtomSep.IPM.ElimBupd (TopApiWP e 94 vs) :=
  topApiWP_bupd_of_term e 94 vs (t := .br 87 [0]) rfl rfl rfl fun _ => topApiWP_bupd_87 e _

omit [SepPersistent ctx] in
private theorem topApiWP_bupd_93 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    AtomSep.IPM.ElimBupd (TopApiWP e 93 vs) :=
  topApiWP_bupd_of_term e 93 vs (t := .condBr 0 51 [] 94 [5]) rfl rfl rfl fun env => by
    dsimp only [ProofLib.V4.wpTerm]
    refine Eq.mp (congrArg AtomSep.IPM.ElimBupd (AtomSep.emp_sepConj _).symm) ?_
    split
    · exact topApiWP_bupd_51 e _
    · exact topApiWP_bupd_94 e _

omit [SepPersistent ctx] in
private theorem topApiWP_bupd_92 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    AtomSep.IPM.ElimBupd (TopApiWP e 92 vs) :=
  topApiWP_bupd_of_blk e 92 vs rfl rfl

omit [SepPersistent ctx] in
private theorem topApiWP_bupd_91 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    AtomSep.IPM.ElimBupd (TopApiWP e 91 vs) :=
  topApiWP_bupd_of_term e 91 vs (t := .condBr 0 93 [3, 2] 92 [4, 3, 2]) rfl rfl rfl fun env => by
    dsimp only [ProofLib.V4.wpTerm]
    refine Eq.mp (congrArg AtomSep.IPM.ElimBupd (AtomSep.emp_sepConj _).symm) ?_
    split
    · exact topApiWP_bupd_93 e _
    · exact topApiWP_bupd_92 e _

omit [SepPersistent ctx] in
local instance instElimBupdTopApi38 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    AtomSep.IPM.ElimBupd (TopApiWP e 38 vs) := topApiWP_bupd_38 e vs

omit [SepPersistent ctx] in
local instance instElimBupdTopApi91 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    AtomSep.IPM.ElimBupd (TopApiWP e 91 vs) := topApiWP_bupd_91 e vs

omit [SepPersistent ctx] in
local instance instElimBupdTopApi83 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    AtomSep.IPM.ElimBupd (TopApiWP e 83 vs) := topApiWP_bupd_of_blk e 83 vs rfl rfl

omit [SepPersistent ctx] in
local instance instElimBupdTopApi84 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    AtomSep.IPM.ElimBupd (TopApiWP e 84 vs) := topApiWP_bupd_of_blk e 84 vs rfl rfl

omit [SepPersistent ctx] in
local instance instElimBupdTopApi99 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    AtomSep.IPM.ElimBupd (TopApiWP e 99 vs) := topApiWP_bupd_of_blk e 99 vs rfl rfl

omit [SepPersistent ctx] in
local instance instElimBupdTopApi69 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    AtomSep.IPM.ElimBupd (TopApiWP e 69 vs) := topApiWP_bupd_of_blk e 69 vs rfl rfl

omit [SepPersistent ctx] in
local instance instElimBupdTopApi67 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    AtomSep.IPM.ElimBupd (TopApiWP e 67 vs) := topApiWP_bupd_of_blk e 67 vs rfl rfl

omit [SepPersistent ctx] in
local instance instElimBupdTopApi89 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    AtomSep.IPM.ElimBupd (TopApiWP e 89 vs) := topApiWP_bupd_of_blk e 89 vs rfl rfl

omit [SepPersistent ctx] in
local instance instElimBupdTopApi66 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    AtomSep.IPM.ElimBupd (TopApiWP e 66 vs) := topApiWP_bupd_of_blk e 66 vs rfl rfl

omit [SepPersistent ctx] in
local instance instElimBupdTopApi65 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    AtomSep.IPM.ElimBupd (TopApiWP e 65 vs) := topApiWP_bupd_of_blk e 65 vs rfl rfl

omit [SepPersistent ctx] in
local instance instElimBupdTopApi64 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    AtomSep.IPM.ElimBupd (TopApiWP e 64 vs) := topApiWP_bupd_of_blk e 64 vs rfl rfl

omit [SepPersistent ctx] in
local instance instElimBupdTopApiWpOpsStore (e : TopApiVDecEnv F K m d)
    (w : ProofLib.V4.MemW) (addrVar valVar : ProofLib.V4.VarId)
    (rest : List ProofLib.V4.Op) (env : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimBupd (ProofLib.V4.wpOps (progArch ProofLib.Arm64.V4.arm64V4Arch .erased
      TopApiVDecBase.topApiProg (TopApiVDecBase.topApiExt F K pl m d) {} (fun o _ => onExit o))
      .erased (TopApiVDecBase.topApiExt F K pl m d) {} e.ab (fun o _ => onExit o)
      (.store w addrVar valVar :: rest) env k) :=
  ProofLib.Arm64.V5.instElimBupdArm64WpOpsStore _ _ _ _ _ _ _ _ _ _ _

omit [SepPersistent ctx] in
local instance instElimBupdTopApiWpOpsCall (e : TopApiVDecEnv F K m d)
    (sym cc : Nat) (argVars : List ProofLib.V4.VarId)
    (rest : List ProofLib.V4.Op) (env : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimBupd (ProofLib.V4.wpOps (progArch ProofLib.Arm64.V4.arm64V4Arch .erased
      TopApiVDecBase.topApiProg (TopApiVDecBase.topApiExt F K pl m d) {} (fun o _ => onExit o))
      .erased (TopApiVDecBase.topApiExt F K pl m d) {} e.ab (fun o _ => onExit o)
      (.call sym cc argVars :: rest) env k) :=
  ProofLib.Core.V5.instElimBupdWpOpsProgCall ProofLib.Arm64.V4.arm64V4Arch _ _ _ _ _ _ _ _ _ _ _

omit [SepPersistent ctx] in
local instance instElimBupdIte {c : Prop} [Decidable c] {A B : SepProp}
    [AtomSep.IPM.ElimBupd A] [AtomSep.IPM.ElimBupd B] :
    AtomSep.IPM.ElimBupd (if c then A else B) := by
  split <;> infer_instance

set_option maxRecDepth 2000 in
omit [SepPersistent ctx] in
local instance instElimBupdTopApi95 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    AtomSep.IPM.ElimBupd (TopApiWP e 95 vs) := topApiWP_bupd_of_blk e 95 vs rfl rfl

omit [SepPersistent ctx] in
local instance instElimBupdTopApi68 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    AtomSep.IPM.ElimBupd (TopApiWP e 68 vs) := topApiWP_bupd_of_blk e 68 vs rfl rfl

omit [SepPersistent ctx] in
local instance instElimBupdTopApi90 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    AtomSep.IPM.ElimBupd (TopApiWP e 90 vs) := topApiWP_bupd_of_blk e 90 vs rfl rfl

omit [SepPersistent ctx] in
local instance instElimBupdTopApi82 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    AtomSep.IPM.ElimBupd (TopApiWP e 82 vs) := topApiWP_bupd_of_blk e 82 vs rfl rfl

omit [SepPersistent ctx] in
local instance instElimBupdTopApi75 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    AtomSep.IPM.ElimBupd (TopApiWP e 75 vs) := topApiWP_bupd_of_blk e 75 vs rfl rfl

omit [SepPersistent ctx] in
local instance instElimBupdTopApi71 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    AtomSep.IPM.ElimBupd (TopApiWP e 71 vs) := topApiWP_bupd_of_blk e 71 vs rfl rfl

private def opsMaterializes : List ProofLib.V4.Op → Bool
  | .pure _ _ :: rest => opsMaterializes rest
  | .load _ _ :: _ | .call _ _ _ :: _ => true
  | _ => false

omit [SepPersistent ctx] in
private theorem wpOps_elimUninit_of_opsMaterializes (e : TopApiVDecEnv F K m d)
    {k : List Val → SepProp} :
    ∀ (ops : List ProofLib.V4.Op) (env : List Val), opsMaterializes ops = true →
      AtomSep.IPM.ElimUninit (ProofLib.V4.wpOps (progArch ProofLib.Arm64.V4.arm64V4Arch .erased
        e.ctxBlock.prog e.ctxBlock.ext e.ctxBlock.cfg e.ctxBlock.onExit)
        .erased e.ctxBlock.ext e.ctxBlock.cfg e.ab e.ctxBlock.onExit ops env k)
  | .pure _ _ :: rest, env, h => by
      dsimp only [opsMaterializes] at h
      exact ProofLib.Core.V5.instElimUninitWpOpsPure
        (hRest := wpOps_elimUninit_of_opsMaterializes e rest _ h)
  | .load _ _ :: _, _, _ => by infer_instance
  | .call _ _ _ :: _, _, _ => by infer_instance

omit [SepPersistent ctx] in
private theorem topApiWP_elimUninit_of_blk (e : TopApiVDecEnv F K m d) (bid : ProofLib.V4.BlockId)
    (args : List Val) {b0 : ProofLib.V4.V4Block}
    (hGet : spqrTopRecv_l1.blocks[bid]? = some b0)
    (hOps : opsMaterializes (ProofLib.V4.L2.raiseBlock .erased ProofLib.V4.L2.L2Hints.default b0).ops = true) :
    AtomSep.IPM.ElimUninit (TopApiWP e bid args) := by
  rw [topApiWP_eq_enter e (spqrTopRecv_l2_blk hGet rfl)]
  exact wpOps_elimUninit_of_opsMaterializes e _ _ hOps

omit [SepPersistent ctx] in
local instance instElimUninitTopApi99 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    AtomSep.IPM.ElimUninit (TopApiWP e 99 vs) := topApiWP_elimUninit_of_blk e 99 vs rfl rfl

omit [SepPersistent ctx] in
local instance instElimUninitTopApi84 (e : TopApiVDecEnv F K m d) (vs : List Val) :
    AtomSep.IPM.ElimUninit (TopApiWP e 84 vs) := topApiWP_elimUninit_of_blk e 84 vs rfl rfl

omit [SepPersistent ctx] in
private theorem topApi_ext_call_gpr0 {e : TopApiVDecEnv F K m d}
    {sym cc nArgs : Nat} {argVars : List ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp}
    {abi : AtomSep.AbiSpec} {xs : List (BitVec 64)} {P_pers P_frame : SepProp}
    (hNone : TopApiVDecBase.topApiProg.fns sym = none)
    (hExt : (TopApiVDecBase.topApiExt F K pl m d).calls sym cc (TopApiVDecBase.topApiV4GprSpec cc nArgs 0 abi))
    (hArgs : ProofLib.V4.envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = nArgs)
    (hCont : (abi.post (TopApiVDecBase.topApiRegsOf xs) (TopApiVDecBase.topApiRegsOf []) ∗ (P_pers ∗ P_frame)) ⊢
      ProofLib.V4.wpOps (progArch ProofLib.Arm64.V4.arm64V4Arch .erased
        TopApiVDecBase.topApiProg (TopApiVDecBase.topApiExt F K pl m d) {} (fun o _ => onExit o))
        .erased (TopApiVDecBase.topApiExt F K pl m d) {} e.ab (fun o _ => onExit o) rest env k) :
    (P_pers ∗ (P_frame ∗ abi.pre (TopApiVDecBase.topApiRegsOf xs))) ⊢
      ProofLib.V4.wpOps (progArch ProofLib.Arm64.V4.arm64V4Arch .erased
        TopApiVDecBase.topApiProg (TopApiVDecBase.topApiExt F K pl m d) {} (fun o _ => onExit o))
        .erased (TopApiVDecBase.topApiExt F K pl m d) {} e.ab (fun o _ => onExit o)
        (.call sym cc argVars :: rest) env k :=
  wpProgOps_call_ext_gpr0 hNone hExt hArgs hLen
    (by rw [AtomSep.sepConj_comm P_frame, ← AtomSep.sepConj_assoc, AtomSep.sepConj_comm P_pers, AtomSep.sepConj_assoc]; exact Entails.rfl)
    hCont

omit [SepPersistent ctx] in
private theorem topApi_ext_call_gpr1 {e : TopApiVDecEnv F K m d}
    {sym cc nArgs : Nat} {argVars : List ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp}
    {abi : AtomSep.AbiSpec} {xs : List (BitVec 64)} {P_pers P_frame : SepProp}
    (hNone : TopApiVDecBase.topApiProg.fns sym = none)
    (hExt : (TopApiVDecBase.topApiExt F K pl m d).calls sym cc (TopApiVDecBase.topApiV4GprSpec cc nArgs 1 abi))
    (hArgs : ProofLib.V4.envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = nArgs)
    (hCont : ∀ r0 : BitVec 64,
      (abi.post (TopApiVDecBase.topApiRegsOf xs) (TopApiVDecBase.topApiRegsOf [r0]) ∗ (P_pers ∗ P_frame)) ⊢
      ProofLib.V4.wpOps (progArch ProofLib.Arm64.V4.arm64V4Arch .erased
        TopApiVDecBase.topApiProg (TopApiVDecBase.topApiExt F K pl m d) {} (fun o _ => onExit o))
        .erased (TopApiVDecBase.topApiExt F K pl m d) {} e.ab (fun o _ => onExit o) rest (.int .w64 r0 :: env) k) :
    (P_pers ∗ (P_frame ∗ abi.pre (TopApiVDecBase.topApiRegsOf xs))) ⊢
      ProofLib.V4.wpOps (progArch ProofLib.Arm64.V4.arm64V4Arch .erased
        TopApiVDecBase.topApiProg (TopApiVDecBase.topApiExt F K pl m d) {} (fun o _ => onExit o))
        .erased (TopApiVDecBase.topApiExt F K pl m d) {} e.ab (fun o _ => onExit o)
        (.call sym cc argVars :: rest) env k :=
  wpProgOps_call_ext_gpr1 hNone hExt hArgs hLen
    (by rw [AtomSep.sepConj_comm P_frame, ← AtomSep.sepConj_assoc, AtomSep.sepConj_comm P_pers, AtomSep.sepConj_assoc]; exact Entails.rfl)
    hCont

/-- `B99..B100`: drop `PqRatchetStatePBOwn` at `ab 0 + 0x790`, optionally dealloc `curVn` at
`ab 0 + 0x160`, and finish via `B38`. -/
private theorem v1_b99 (e : TopApiVDecEnv F K m d)
    {curVnWord dropFlag preVnWord : BitVec 64}
    {curVn preVn : Option VersionNegotiationPB} {preV1 : V1State}
    {newStatePb : PqRatchetState} {pa sa : Nat}
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
        OptVnWordOwn m.Block (e.ab 0 + 0x160#64) curVnWord curVn ∗
        ptsToUninit (e.ab 0 + 0x190#64) 0x600 ∗
        PqRatchetStatePBOwn m.Block (e.ab 0 + 0x790#64) .full newStatePb ∗
        ptsToUninit (e.ab 0 + 0x8f0#64) 0xa30 ∗
        RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) ∗
        m.Heap pa sa) ⊢
      TopApiWP e 99 [.int .w64 curVnWord, .int .w64 preVnWord, .int .w64 dropFlag] := by
  prog_enter
  prog_steps_block
  prog_ext_call! (topApiExt_dropPqState (F := F) (K := K) (pl := pl) (m := m) (d := d)
    (e.ab 0 + 0x790#64) newStatePb pa sa) => _
  · exact ⟨rfl, e.ab0_off_bnd 0x790 0x160 (by decide)⟩
  ipm enter as [exists pa1, [pure hpa1, hU790, hHeap], hFrame, hPre, hCurVn, hU190, hU8f0, hRes]
  ipm have hU790' consuming [hU790, hU8f0] by uninit_merge_off (e.ab 0) 0x790 0x160 0xa30 (by decide)
  ipm have hU190' consuming [hU190, hU790'] by uninit_merge_off (e.ab 0) 0x190 0x600 0xb90 (by decide)
  v5_ipm_do prog_steps_block
  v5_ipm_do prog_branch
  · rename_i hlt
    ipm update hU160 consuming hCurVn by
      optVnWordOwn_drop_lt1 m.Block (e.ab 0 + 0x160#64) curVnWord curVn hlt
    ipm have hU160' consuming [hU160, hU190'] by uninit_merge_off (e.ab 0) 0x160 0x30 0x1190 (by decide)
    v5_ipm_apply (cleanup_b38 e (preVn := preVn) (preV1 := preV1) (pa := pa1) (sa := sa) (by omega) hsa)
  · rename_i hlt
    v5_ipm_do prog_enter
    ipm update exists cap, exists bp, [pure hprep, hCap, hBp, hU170, hBuf, hBlk] consuming hCurVn by
      optVnWordOwn_prep_dealloc m.Block (e.ab 0 + 0x160#64) curVnWord curVn (Bool.eq_false_iff.mpr hlt)
    rcases hprep with ⟨hvn, hpos, hlt63, hbp_nz⟩
    have ha168 : (e.ab 0 + 0x160#64) + 8#64 = e.ab 0 + 0x168#64 := by rw [BitVec.add_assoc]; rfl
    have ha170 : (e.ab 0 + 0x160#64) + 16#64 = e.ab 0 + 0x170#64 := by rw [BitVec.add_assoc]; rfl
    ipm have hBp' consuming hBp by (show ptsToU64 ((e.ab 0 + 0x160#64) + 8#64) .full bp = ptsToU64 (e.ab 0 + 0x168#64) .full bp by rw [ha168])
    ipm have hU170' consuming hU170 by (show ptsToUninit ((e.ab 0 + 0x160#64) + 16#64) 32 = ptsToUninit (e.ab 0 + 0x170#64) 32 by rw [ha170])
    subst hvn
    v5_ipm_do prog_steps_block
    v5_ipm_do (prog_ext_call! (topApiExt_dealloc (F := F) (K := K) (pl := pl) (m := m) (d := d)
      bp cap pa1 sa) => _)
    v5_ipm_do (dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, ProofLib.V4.envGet, List.getD])
    ipm update hU160a consuming hCap by forget_u64 (e.ab 0 + 0x160#64) (BitVec.ofNat 64 cap)
    ipm update hU168a consuming hBp' by forget_u64 (e.ab 0 + 0x168#64) bp
    ipm have hU168' consuming [hU168a, hU170'] by uninit_merge_off (e.ab 0) 0x168 8 32 (by decide)
    ipm have hU160' consuming [hU160a, hU168'] by uninit_merge_off (e.ab 0) 0x160 8 40 (by decide)
    ipm have hU160'' consuming [hU160', hU190'] by uninit_merge_off (e.ab 0) 0x160 0x30 0x1190 (by decide)
    v5_ipm_apply (cleanup_b38 e (preVn := preVn) (preV1 := preV1)
      (pa := pa1 + VerifiedLibraries.Mallocng.Pure.freePhysRefund cap) (sa := sa) (by omega) hsa)

set_option maxHeartbeats 400000 in
/-- `B95..B98`: serialize `States` + `Chain` -> `PqRatchetState::encode_to_vec`, write `Ok` result
to `sretPtr` (with optional empty-key buffer dealloc at `B98`), and hand off to `B99`. -/
private theorem v1_b95 (e : TopApiVDecEnv F K m d)
    {curVnWord dropFlag preVnWord keyCapW keyPtrW keyLenW : BitVec 64}
    {curVn preVn : Option VersionNegotiationPB} {preV1 : V1State}
    {st1 : States spqrPolyApi (spqrAuthApi F)} {ch2 : Chain} {rawKey : List (BitVec 8)}
    {keyCap : Nat} {pa sa : Nat}
    (hkeyCap : keyCapW = BitVec.ofNat 64 keyCap)
    (hkeyLen : keyLenW = BitVec.ofNat 64 rawKey.length)
    (hkey_le : rawKey.length ≤ keyCap)
    (hkey_lt : keyCap < 2 ^ 63)
    (hkey_nz : keyPtrW ≠ 0#64)
    (hkey_bnd : keyPtrW.toNat + keyCap ≤ 2 ^ 64)
    (hrecv : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = .ok {
      state := CryptoVerification.LibsignalSpqrV1.Proto.encodeState (pbToPqRatchetState {
        inner := some st1.into_pb
        versionNegotiation := none
        chain := some ch2.intoPb
      })
      key := if rawKey.isEmpty then none else some rawKey
    })
    (hpa_need : d.statesIntoPbPhys st1 + d.chainIntoPbPhys ch2 +
        d.encPhys (pbToPqRatchetState { inner := some st1.into_pb, versionNegotiation := none, chain := some ch2.intoPb }) ≤ pa)
    (hsa_need : d.statesIntoPbSlots st1 + d.chainIntoPbSlots ch2 +
        d.encSlots (pbToPqRatchetState { inner := some st1.into_pb, versionNegotiation := none, chain := some ch2.intoPb }) ≤ sa)
    (hpa_fin : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤
        pa - d.statesIntoPbPhys st1 - d.chainIntoPbPhys ch2 -
        d.encPhys (pbToPqRatchetState { inner := some st1.into_pb, versionNegotiation := none, chain := some ch2.intoPb }))
    (hsa_fin : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤
        sa - d.statesIntoPbSlots st1 - d.chainIntoPbSlots ch2 -
        d.encSlots (pbToPqRatchetState { inner := some st1.into_pb, versionNegotiation := none, chain := some ch2.intoPb }))
    (hpa_max : pa ≤ e.physAvail) :
    (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
        OptVnWordOwn m.Block (e.ab 0 + 0x160#64) curVnWord curVn ∗
        ptsToUninit (e.ab 0 + 0x190#64) 0x240 ∗
        StatesOwn m.Block (e.ab 0 + 0x3d0#64) .full st1 ∗
        ptsToUninit (e.ab 0 + 0x770#64) 0xb28 ∗
        ChainOwn m.Block (e.ab 0 + 0x1298#64) .full ch2 ∗
        ptsToUninit (e.ab 0 + 0x12f0#64) 0x30 ∗
        ptsToUninit e.sretPtr 0x30 ∗
        (if keyCap = 0 then emp
         else ptsTo keyPtrW .full rawKey ∗
           ptsToUninit (keyPtrW + BitVec.ofNat 64 rawKey.length) (keyCap - rawKey.length) ∗
           m.Block keyPtrW keyCap) ∗
        m.Heap pa sa) ⊢
      TopApiWP e 95 [.int .w64 e.sretPtr, .int .w64 (e.ab 0 + 4896#64), .int .w64 keyCapW,
        .int .w64 keyPtrW, .int .w64 curVnWord, .int .w64 keyLenW,
        .int .w64 (e.ab 0 + 0x790#64), .int .w64 preVnWord, .int .w64 dropFlag] := by
  obtain ⟨newPb, hnewPb⟩ : ∃ x : PqRatchetState, x = pbToPqRatchetState {
    inner := some st1.into_pb
    versionNegotiation := none
    chain := some ch2.intoPb
  } := ⟨_, rfl⟩
  prog_enter
  ipm enter as [hFrame, hPre, hCurVn, hU190, hSt, hU770, hCh, hU12f0, hSret, hKeyBuf, hHeap]
  ipm have [hU770a, hUb50a] consuming hU770 by uninit_split_off (e.ab 0) 0x770 0x3e0 0x748 (by decide)
  ipm have [hUb50, hUc30] consuming hUb50a by uninit_split_off (e.ab 0) 0xb50 0xe0 0x668 (by decide)
  v5_ipm_do prog_steps_block
  v5_ipm_do (prog_ext_call! (topApiExt_statesIntoPb (F := F) (K := K) (pl := pl) (m := m) (d := d)
    (e.ab 0 + 0x3d0#64) (e.ab 0 + 0xb50#64) st1 pa sa) => _)
  · exact ⟨rfl, rfl, e.ab0_off_bnd 0x3d0 0x3a0 (by decide), e.ab0_off_al8 0x3d0 (by decide) (by decide),
      e.ab0_off_bnd 0xb50 0xe0 (by decide), e.ab0_off_al8 0xb50 (by decide) (by decide), by omega, by omega⟩
  ipm have exists pa1, exists sa1, [pure hp1, hV1b50, hU3d0, hHeap1] from hyp H
  rcases hp1 with ⟨hpa1, hsa1⟩
  ipm have [hU770b, hU7c0a] consuming hU770a by uninit_split_off (e.ab 0) 0x770 0x50 0x390 (by decide)
  ipm have [hU7c0, hU810a] consuming hU7c0a by uninit_split_off (e.ab 0) 0x7c0 0x50 0x340 (by decide)
  v5_ipm_do prog_steps_block
  have hch_max : 112 * ch2.links.length ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ :=
    opt_req_le_max_of_phys_avail (pa := e.physAvail)
      (le_trans (d.chainIntoPb_phys_ge ch2) (by omega)) e.hmax
  v5_ipm_do (prog_ext_call! (topApiExt_chainIntoPb (F := F) (K := K) (pl := pl) (m := m) (d := d)
    (e.ab 0 + 0x1298#64) (e.ab 0 + 0x7c0#64) ch2 pa1 sa1) => _)
  · exact ⟨rfl, rfl, e.ab0_off_bnd 0x1298 0x58 (by decide), e.ab0_off_al8 0x1298 (by decide) (by decide),
      e.ab0_off_bnd 0x7c0 0x50 (by decide), e.ab0_off_al8 0x7c0 (by decide) (by decide),
      hch_max, by omega, by omega⟩
  ipm have exists pa2, exists sa2, [pure hp2, hChPb, hU1298, hHeap2] from hyp H
  rcases hp2 with ⟨hpa2, hsa2⟩
  -- Relocate `V1StatePBOwn` (`0xe0 = 224` B) from `0xb50..0xc30` to `0x810..0x8f0`
  ipm have exists v1Bs, exists H_v1, [pure hv1, hV1Bytes, hHv1] consuming hV1b50 by
    e.hrel.reloc_v1_pb st1.into_pb (e.ab 0 + 0xb50#64) (e.ab0_off_bnd 0xb50 0xe0 (by decide))
  rcases hv1 with ⟨hv1Len, hv1Repack⟩
  ipm have [hS0, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8, hS9, hS10, hS11, hS12, hS13] consuming hV1Bytes by
    ptsTo_224_split14_off (e.ab 0) 0xb50 v1Bs hv1Len
  ipm have [hU770c, hU790a] consuming hU770b by uninit_split_off (e.ab 0) 0x770 0x20 0x30 (by decide)
  ipm have [hU790, hU798] consuming hU790a by uninit_split_off (e.ab 0) 0x790 0x8 0x28 (by decide)
  ipm have [hU810, hU8f0] consuming hU810a by uninit_split_off (e.ab 0) 0x810 0xe0 0x260 (by decide)
  have split14_off : ∀ (base : BitVec 64) (off : Nat),
      ptsToUninit (base + BitVec.ofNat 64 off) 0xe0 ⊢
        ptsToUninit (base + BitVec.ofNat 64 off) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0x10)) 16 ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + 0x20)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0x30)) 16 ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + 0x40)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0x50)) 16 ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + 0x60)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0x70)) 16 ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + 0x80)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0x90)) 16 ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + 0xa0)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0xb0)) 16 ∗
        ptsToUninit (base + BitVec.ofNat 64 (off + 0xc0)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 0xd0)) 16 := fun base off => by
    have h1 := uninit_split_off base off 16 208 (by decide)
    have h2 := uninit_split_off base (off + 16) 16 192 (by decide)
    have h3 := uninit_split_off base (off + 32) 16 176 (by decide)
    have h4 := uninit_split_off base (off + 48) 16 160 (by decide)
    have h5 := uninit_split_off base (off + 64) 16 144 (by decide)
    have h6 := uninit_split_off base (off + 80) 16 128 (by decide)
    have h7 := uninit_split_off base (off + 96) 16 112 (by decide)
    have h8 := uninit_split_off base (off + 112) 16 96 (by decide)
    have h9 := uninit_split_off base (off + 128) 16 80 (by decide)
    have h10 := uninit_split_off base (off + 144) 16 64 (by decide)
    have h11 := uninit_split_off base (off + 160) 16 48 (by decide)
    have h12 := uninit_split_off base (off + 176) 16 32 (by decide)
    have h13 := uninit_split_off base (off + 192) 16 16 (by decide)
    refine Entails.trans h1 (sepConj_mono_right _ (Entails.trans h2 (sepConj_mono_right _
      (Entails.trans h3 (sepConj_mono_right _ (Entails.trans h4 (sepConj_mono_right _
      (Entails.trans h5 (sepConj_mono_right _ (Entails.trans h6 (sepConj_mono_right _
      (Entails.trans h7 (sepConj_mono_right _ (Entails.trans h8 (sepConj_mono_right _
      (Entails.trans h9 (sepConj_mono_right _ (Entails.trans h10 (sepConj_mono_right _
      (Entails.trans h11 (sepConj_mono_right _ (Entails.trans h12 (sepConj_mono_right _ h13)))))))))))))))))))))))
  ipm have [hD0, hD1, hD2, hD3, hD4, hD5, hD6, hD7, hD8, hD9, hD10, hD11, hD12, hD13] consuming hU810 by
    split14_off (e.ab 0) 0x810
  v5_ipm_do prog_steps_block
  -- Reassemble `V1StatePBOwn` at `0x810` and forget `0xb50..0xc30`
  have hrejoin_v1 :
      (ptsTo (e.ab 0 + 0x810#64) .full (leBytes128 (word128OfBytesLE (v1Bs.take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x820#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 16).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x830#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 32).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x840#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 48).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x850#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 64).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x860#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 80).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x870#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 96).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x880#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 112).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x890#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 128).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x8a0#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 144).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x8b0#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 160).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x8c0#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 176).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x8d0#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 192).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x8e0#64) .full (leBytes128 (word128OfBytesLE (v1Bs.drop 208) 0))) ⊢
      ptsTo (e.ab 0 + 0x810#64) .full v1Bs := by
    rw [ptsTo_224_split14_off (e.ab 0) 0x810 v1Bs hv1Len]; exact Entails.rfl
  have hforget_src :
      (ptsTo (e.ab 0 + 0xb50#64) .full (leBytes128 (word128OfBytesLE (v1Bs.take 16) 0)) ∗
        ptsTo (e.ab 0 + 0xb60#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 16).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0xb70#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 32).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0xb80#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 48).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0xb90#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 64).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0xba0#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 80).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0xbb0#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 96).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0xbc0#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 112).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0xbd0#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 128).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0xbe0#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 144).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0xbf0#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 160).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0xc00#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 176).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0xc10#64) .full (leBytes128 (word128OfBytesLE ((v1Bs.drop 192).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0xc20#64) .full (leBytes128 (word128OfBytesLE (v1Bs.drop 208) 0))) ⊢
      |==> ptsToUninit (e.ab 0 + 0xb50#64) 0xe0 := by
    rw [← ptsTo_224_split14_off (e.ab 0) 0xb50 v1Bs hv1Len]; exact forget_ptsTo hv1Len
  ipm have hV1_810 consuming [H1, H, H11111, H111111, H11, H1111, H111111111, H1111111111,
    H1111111, H11111111, H11111111111111, H1111111111111, H11111111111, H111111111111] by hrejoin_v1
  ipm update hUb50_new consuming [hS0, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8, hS9, hS10, hS11, hS12, hS13] by hforget_src
  ipm have hV1Pb consuming [hV1_810, hHv1] by hv1Repack (e.ab 0 + 0x810#64) (e.ab0_off_bnd 0x810 0xe0 (by decide))
  ipm update exists vnTail, [pure hvnTail, hVnTail] from hyp hU798
  have hpack_pq :
      (ptsToU64 (e.ab 0 + 0x790#64) .full 0xffffffffffffffff#64 ∗
        ptsTo (e.ab 0 + 0x798#64) .full vnTail ∗
        ChainPBOwn m.Block (e.ab 0 + 0x7c0#64) .full ch2.intoPb ∗
        V1StatePBOwn m.Block (e.ab 0 + 0x810#64) .full st1.into_pb) ⊢
      PqRatchetStatePBOwn m.Block (e.ab 0 + 0x790#64) .full newPb := by
    have hvnNone : (ptsToU64 (e.ab 0 + 0x790#64) .full 0xffffffffffffffff#64 ∗
        ptsTo (e.ab 0 + 0x798#64) .full vnTail) ⊢
        OptVersionNegotiationPBOwn m.Block (e.ab 0 + 0x790#64) .full none := by
      unfold OptVersionNegotiationPBOwn
      refine Entails.trans ?_ (sepExists_intro _ vnTail)
      refine pure_sepConj_intro_left ⟨e.ab0_off_bnd 0x790 0x30 (by decide), hvnTail⟩ ?_
      have ha798 : (e.ab 0 + 0x790#64) + 8#64 = e.ab 0 + 0x798#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha798]; exact Entails.rfl
    have hchSome : ChainPBOwn m.Block (e.ab 0 + 0x7c0#64) .full ch2.intoPb ⊢
        OptChainPBOwn m.Block (e.ab 0 + 0x7c0#64) .full (some ch2.intoPb) := Entails.rfl
    have hv1Some : V1StatePBOwn m.Block (e.ab 0 + 0x810#64) .full st1.into_pb ⊢
        OptPqRatchetInnerPBOwn m.Block (e.ab 0 + 0x810#64) .full (some (.v1 st1.into_pb)) := Entails.rfl
    unfold PqRatchetStatePBOwn
    rw [hnewPb]; dsimp only [pbToPqRatchetState]
    have ha7c0 : (e.ab 0 + 0x790#64) + 0x30#64 = e.ab 0 + 0x7c0#64 := by rw [BitVec.add_assoc]; rfl
    have ha810 : (e.ab 0 + 0x790#64) + 0x80#64 = e.ab 0 + 0x810#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha7c0, ha810]
    refine pure_sepConj_intro_left (e.ab0_off_bnd 0x790 0x160 (by decide)) ?_
    refine Entails.trans ?_ (sepConj_mono hvnNone (sepConj_mono hchSome hv1Some))
    sep_frame
  ipm have hPqPb consuming [H111, hVnTail, hChPb, hV1Pb] by hpack_pq
  ipm have [hUb50_18, hUb68] consuming hUb50_new by uninit_split_off (e.ab 0) 0xb50 0x18 0xc8 (by decide)
  have henc_lt : (CryptoVerification.LibsignalSpqrV1.Proto.encodeState newPb).length < 2 ^ 62 := by
    rw [hnewPb]; exact recv_encode_len_lt F K e.hstate_lt32 hrecv
  ipm have hEncPre consuming [hUb50_18, hPqPb, hHeap2] by
    (show (ptsToUninit (e.ab 0 + 0xb50#64) 24 ∗
        PqRatchetStatePBOwn m.Block (e.ab 0 + 0x790#64) .full newPb ∗ m.Heap pa2 sa2) ⊢
      (pqRatchetEncodeToVecSpec m.Heap m.Block (e.ab 0 + 0xb50#64) (e.ab 0 + 0x790#64) .full newPb
        pa2 sa2 (d.encPhys newPb) (d.encSlots newPb) d.encSN).pre
        (TopApiVDecBase.topApiRegsOf [e.ab 0 + 0xb50#64, e.ab 0 + 0x790#64]) by
      exact pure_sepConj_intro_left
        ⟨rfl, rfl, e.ab0_off_bnd 0xb50 24 (by decide), e.ab0_off_al8 0xb50 (by decide) (by decide),
          e.ab0_off_bnd 0x790 0x160 (by decide), e.ab0_off_al8 0x790 (by decide) (by decide),
          henc_lt, by rw [hnewPb]; omega, by rw [hnewPb]; omega⟩ Entails.rfl)
  ipm exit
  refine topApi_ext_call_gpr0 (e := e) (xs := [e.ab 0 + 0xb50#64, e.ab 0 + 0x790#64])
    rfl (topApiExt_encodeToVec (F := F) (K := K) (pl := pl) (m := m) (d := d)
      (e.ab 0 + 0xb50#64) (e.ab 0 + 0x790#64) .full newPb pa2 sa2) rfl rfl ?_
  ipm enter as [exists pa3, exists sa3, [pure hp3, hEncVec, hPqPb', hHeap3],
    [_, [[[[[[[[[[[[hFrame, hPre], hCurVn], hU190], hU12f0], hSret], hKeyBuf], hUc30], hU3d0], hU1298], hU770c], hU8f0], hUb68]]]
  rcases hp3 with ⟨hpa3, hsa3⟩
  rw [hnewPb] at hpa3 hsa3
  ipm have exists encCap, exists encPtr, [pure henc_p, hEncCap, hEncPtr, hEncLen, hEncBuf] consuming hEncVec by
    (show SpqrByteVecOwn m.Block (e.ab 0 + 0xb50#64) .full (CryptoVerification.LibsignalSpqrV1.Proto.encodeState newPb) ⊢
      ∃ₛ (encCap : Nat) (encPtr : BitVec 64),
        ⌜(e.ab 0 + 0xb50#64).toNat + 24 ≤ 2 ^ 64 ∧
          (CryptoVerification.LibsignalSpqrV1.Proto.encodeState newPb).length ≤ encCap ∧
          encCap < 2 ^ 63 ∧ encPtr ≠ 0#64 ∧ encPtr.toNat + encCap ≤ 2 ^ 64⌝ ∗
        ptsToU64 (e.ab 0 + 0xb50#64) .full (BitVec.ofNat 64 encCap) ∗
        ptsToU64 (e.ab 0 + 0xb58#64) .full encPtr ∗
        ptsToU64 (e.ab 0 + 0xb60#64) .full (BitVec.ofNat 64 (CryptoVerification.LibsignalSpqrV1.Proto.encodeState newPb).length) ∗
        (if encCap = 0 then emp
         else ptsTo encPtr .full (CryptoVerification.LibsignalSpqrV1.Proto.encodeState newPb) ∗
           ptsToUninit (encPtr + BitVec.ofNat 64 (CryptoVerification.LibsignalSpqrV1.Proto.encodeState newPb).length)
             (encCap - (CryptoVerification.LibsignalSpqrV1.Proto.encodeState newPb).length) ∗
           m.Block encPtr encCap) by
      unfold SpqrByteVecOwn; simp only [↓reduceIte, BitVec.add_assoc]; exact Entails.rfl)
  rcases henc_p with ⟨_, henc_le, henc_lt63, henc_nz, henc_bnd⟩
  obtain ⟨encW16, henc_w16⟩ : ∃ encW16 : BitVec 128,
      leBytes128 encW16 = leBytes64 (BitVec.ofNat 64 encCap) ++ leBytes64 encPtr :=
    ⟨word128OfBytesLE (leBytes64 (BitVec.ofNat 64 encCap) ++ leBytes64 encPtr) 0, by
      rw [leBytes128_word128OfBytesLE (by simp [leBytes64_length]), List.drop_zero,
        List.take_of_length_le (by simp [leBytes64_length])]⟩
  have henc_pair : ∀ (p : BitVec 64),
      (ptsToU64 p .full (BitVec.ofNat 64 encCap) ∗ ptsToU64 (p + 8#64) .full encPtr) =
      ptsTo p .full (leBytes128 encW16) := fun p => by
    unfold ptsToU64; rw [henc_w16, ptsTo_append (by simp [leBytes64_length]), leBytes64_length]
  ipm have hEncW16 consuming [hEncCap, hEncPtr] by
    (show (ptsToU64 (e.ab 0 + 0xb50#64) .full (BitVec.ofNat 64 encCap) ∗
        ptsToU64 (e.ab 0 + 0xb58#64) .full encPtr) = ptsTo (e.ab 0 + 0xb50#64) .full (leBytes128 encW16) by
      rw [← henc_pair (e.ab 0 + 0xb50#64)]; simp only [BitVec.add_assoc]; rfl)
  ipm have [hU12f0_10, hU1300a] consuming hU12f0 by uninit_split_off (e.ab 0) 0x12f0 0x10 0x20 (by decide)
  ipm have [hU1300_8, hU1308] consuming hU1300a by uninit_split_off (e.ab 0) 0x1300 0x8 0x18 (by decide)
  ipm have [hSret0, hSret10a] consuming hSret by uninit_split e.sretPtr 0x10 0x20 (by decide)
  ipm have [hSret10, hSret18] consuming hSret10a by uninit_split_off e.sretPtr 0x10 0x8 0x18 (by decide)
  v5_ipm_do prog_steps_block
  have hsret_vec :
      (ptsTo e.sretPtr .full (leBytes128 encW16) ∗
        ptsToU64 (e.sretPtr + 0x10#64) .full (BitVec.ofNat 64 (CryptoVerification.LibsignalSpqrV1.Proto.encodeState newPb).length) ∗
        (if encCap = 0 then emp
         else ptsTo encPtr .full (CryptoVerification.LibsignalSpqrV1.Proto.encodeState newPb) ∗
           ptsToUninit (encPtr + BitVec.ofNat 64 (CryptoVerification.LibsignalSpqrV1.Proto.encodeState newPb).length)
             (encCap - (CryptoVerification.LibsignalSpqrV1.Proto.encodeState newPb).length) ∗
           m.Block encPtr encCap)) ⊢
      SpqrByteVecOwn m.Block e.sretPtr .full (CryptoVerification.LibsignalSpqrV1.Proto.encodeState newPb) := by
    rw [← henc_pair e.sretPtr]
    unfold SpqrByteVecOwn
    refine Entails.trans ?_ (sepExists_intro _ encCap)
    refine Entails.trans ?_ (sepExists_intro _ encPtr)
    have hsret_bnd := e.hsret_bnd
    refine pure_sepConj_intro_left ⟨by omega, henc_le, henc_lt63, henc_nz, henc_bnd⟩ ?_
    simp only [↓reduceIte]; sep_frame
  subst hkeyCap hkeyLen
  v5_ipm_do (wp_erased_split hkey0)
  · -- `rawKey.length = 0` -> `B97`
    v5_ipm_do prog_enter
    ipm update hFb50 consuming hEncW16 by forget_q128 (e.ab 0 + 0xb50#64) encW16
    ipm update hFb60 consuming hEncLen by forget_u64 (e.ab 0 + 0xb60#64) (BitVec.ofNat 64 (CryptoVerification.LibsignalSpqrV1.Proto.encodeState newPb).length)
    ipm update hF12f0 consuming H20 by forget_q128 (e.ab 0 + 0x12f0#64) encW16
    ipm update hF1300 consuming H19 by forget_u64 (e.ab 0 + 0x1300#64) (BitVec.ofNat 64 (CryptoVerification.LibsignalSpqrV1.Proto.encodeState newPb).length)
    ipm have hM1300 consuming [hF1300, hU1308] by uninit_merge_off (e.ab 0) 0x1300 0x8 0x18 (by decide)
    ipm have hM12f0 consuming [hF12f0, hM1300] by uninit_merge_off (e.ab 0) 0x12f0 0x10 0x20 (by decide)
    ipm have hM1298 consuming [hU1298, hM12f0] by uninit_merge_off (e.ab 0) 0x1298 0x58 0x30 (by decide)
    ipm have hMb50a consuming [hFb50, hFb60] by uninit_merge_off (e.ab 0) 0xb50 0x10 0x8 (by decide)
    ipm have hMb50b consuming [hMb50a, hUb68] by uninit_merge_off (e.ab 0) 0xb50 0x18 0xc8 (by decide)
    ipm have hMb50c consuming [hMb50b, hUc30] by uninit_merge_off (e.ab 0) 0xb50 0xe0 0x668 (by decide)
    ipm have hMb50d consuming [hMb50c, hM1298] by uninit_merge_off (e.ab 0) 0xb50 0x748 0x88 (by decide)
    ipm have hM8f0 consuming [hU8f0, hMb50d] by uninit_merge_off (e.ab 0) 0x8f0 0x260 0x7d0 (by decide)
    ipm have hM3d0 consuming [hU3d0, hU770c] by uninit_merge_off (e.ab 0) 0x3d0 0x3a0 0x20 (by decide)
    ipm have hM190 consuming [hU190, hM3d0] by uninit_merge_off (e.ab 0) 0x190 0x240 0x3c0 (by decide)
    ipm have hSretVec consuming [H21, H, hEncBuf] by hsret_vec
    have hlen0 : rawKey.length = 0 := by
      have h1 : (BitVec.ofNat 64 rawKey.length).toNat = 0 := congrArg BitVec.toNat (beq_iff_eq.mp hkey0)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; exact h1
    have hnil : rawKey = [] := List.eq_nil_of_length_eq_zero hlen0
    subst hnil
    ipm have [hSret18_8, hSret20] consuming hSret18 by uninit_split_off e.sretPtr 0x18 0x8 0x10 (by decide)
    v5_ipm_do prog_steps_block
    v5_ipm_do (wp_erased_split hcap0)
    · ipm update exists optTail, [pure hoptTail, hOptTail] from hyp hSret20
      have hopt_none :
          (ptsToU64 (e.sretPtr + 0x18#64) .full 0xffffffffffffffff#64 ∗
            ptsTo (e.sretPtr + 0x20#64) .full optTail) ⊢
          SpqrOptByteVecOwn m.Block (e.sretPtr + 0x18#64) .full none := by
        unfold SpqrOptByteVecOwn
        refine Entails.trans ?_ (sepExists_intro _ optTail)
        have hsret18 : (e.sretPtr + 0x18#64).toNat + 24 ≤ 2 ^ 64 := by
          have := e.hsret_bnd; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
        refine pure_sepConj_intro_left ⟨hsret18, hoptTail⟩ ?_
        have ha20 : (e.sretPtr + 0x18#64) + 8#64 = e.sretPtr + 0x20#64 := by rw [BitVec.add_assoc]; rfl
        rw [ha20]; exact Entails.rfl
      ipm have hOptNone consuming [H, hOptTail] by hopt_none
      ipm have hResOk consuming [hSretVec, hOptNone] by pack_recvResult_ok_full m.Block e.sretPtr
        (CryptoVerification.LibsignalSpqrV1.Proto.encodeState newPb) none e.hsret_bnd
      have hrecv' : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs =
          .ok { state := CryptoVerification.LibsignalSpqrV1.Proto.encodeState newPb, key := none } := by
        simpa [hnewPb] using hrecv
      have hc0 : keyCap = 0 := by
        have h1 : (BitVec.ofNat 64 keyCap).toNat = 0 := congrArg BitVec.toNat (beq_iff_eq.mp hcap0)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; exact h1
      subst hc0
      ipm have _ consuming hKeyBuf by (show (if (0 : Nat) = 0 then emp else _) ⊢ emp by simp; exact Entails.rfl)
      ipm have hResOk' consuming hResOk by
        (show RecvResultOwn m.Block e.sretPtr .full _ ⊢
          RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) by
          rw [hrecv']; exact Entails.rfl)
      v5_ipm_apply (v1_b99 e (curVn := curVn) (preVn := preVn) (preV1 := preV1)
        (newStatePb := newPb) (pa := pa3) (sa := sa3) (by omega) (by omega))
    · v5_ipm_do prog_enter
      v5_ipm_do prog_steps_block
      ipm update exists optTail, [pure hoptTail, hOptTail] from hyp hSret20
      have hopt_none :
          (ptsToU64 (e.sretPtr + 0x18#64) .full 0xffffffffffffffff#64 ∗
            ptsTo (e.sretPtr + 0x20#64) .full optTail) ⊢
          SpqrOptByteVecOwn m.Block (e.sretPtr + 0x18#64) .full none := by
        unfold SpqrOptByteVecOwn
        refine Entails.trans ?_ (sepExists_intro _ optTail)
        have hsret18 : (e.sretPtr + 0x18#64).toNat + 24 ≤ 2 ^ 64 := by
          have := e.hsret_bnd; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
        refine pure_sepConj_intro_left ⟨hsret18, hoptTail⟩ ?_
        have ha20 : (e.sretPtr + 0x18#64) + 8#64 = e.sretPtr + 0x20#64 := by rw [BitVec.add_assoc]; rfl
        rw [ha20]; exact Entails.rfl
      ipm have hOptNone consuming [H, hOptTail] by hopt_none
      ipm have hResOk consuming [hSretVec, hOptNone] by pack_recvResult_ok_full m.Block e.sretPtr
        (CryptoVerification.LibsignalSpqrV1.Proto.encodeState newPb) none e.hsret_bnd
      have hrecv' : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs =
          .ok { state := CryptoVerification.LibsignalSpqrV1.Proto.encodeState newPb, key := none } := by
        simpa [hnewPb] using hrecv
      have hc_ne : keyCap ≠ 0 := fun h => by subst h; simp at hcap0
      ipm have [hKeyUninit, hKeyBlk] consuming hKeyBuf by
        (show (if keyCap = 0 then emp
            else ptsTo keyPtrW .full ([] : List (BitVec 8)) ∗
              ptsToUninit (keyPtrW + BitVec.ofNat 64 ([] : List (BitVec 8)).length)
                (keyCap - ([] : List (BitVec 8)).length) ∗
              m.Block keyPtrW keyCap) ⊢ ptsToUninit keyPtrW keyCap ∗ m.Block keyPtrW keyCap by
          simp only [hc_ne, ↓reduceIte, AtomSep.ptsTo_nil, List.length_nil, BitVec.add_zero, Nat.sub_zero]
          sep_frame)
      v5_ipm_do (prog_ext_call! (topApiExt_dealloc (F := F) (K := K) (pl := pl) (m := m) (d := d)
        keyPtrW keyCap pa3 sa3) => _)
      v5_ipm_do (dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, ProofLib.V4.envGet, List.getD])
      ipm have hResOk' consuming hResOk by
        (show RecvResultOwn m.Block e.sretPtr .full _ ⊢
          RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) by
          rw [hrecv']; exact Entails.rfl)
      v5_ipm_apply (v1_b99 e (curVn := curVn) (preVn := preVn) (preV1 := preV1)
        (newStatePb := newPb) (pa := pa3 + VerifiedLibraries.Mallocng.Pure.freePhysRefund keyCap) (sa := sa3)
        (by omega) (by omega))
  · -- `rawKey.length ≠ 0` -> `B96`
    v5_ipm_do prog_enter
    ipm update hFb50 consuming hEncW16 by forget_q128 (e.ab 0 + 0xb50#64) encW16
    ipm update hFb60 consuming hEncLen by forget_u64 (e.ab 0 + 0xb60#64) (BitVec.ofNat 64 (CryptoVerification.LibsignalSpqrV1.Proto.encodeState newPb).length)
    ipm update hF12f0 consuming H20 by forget_q128 (e.ab 0 + 0x12f0#64) encW16
    ipm update hF1300 consuming H19 by forget_u64 (e.ab 0 + 0x1300#64) (BitVec.ofNat 64 (CryptoVerification.LibsignalSpqrV1.Proto.encodeState newPb).length)
    ipm have hM1300 consuming [hF1300, hU1308] by uninit_merge_off (e.ab 0) 0x1300 0x8 0x18 (by decide)
    ipm have hM12f0 consuming [hF12f0, hM1300] by uninit_merge_off (e.ab 0) 0x12f0 0x10 0x20 (by decide)
    ipm have hM1298 consuming [hU1298, hM12f0] by uninit_merge_off (e.ab 0) 0x1298 0x58 0x30 (by decide)
    ipm have hMb50a consuming [hFb50, hFb60] by uninit_merge_off (e.ab 0) 0xb50 0x10 0x8 (by decide)
    ipm have hMb50b consuming [hMb50a, hUb68] by uninit_merge_off (e.ab 0) 0xb50 0x18 0xc8 (by decide)
    ipm have hMb50c consuming [hMb50b, hUc30] by uninit_merge_off (e.ab 0) 0xb50 0xe0 0x668 (by decide)
    ipm have hMb50d consuming [hMb50c, hM1298] by uninit_merge_off (e.ab 0) 0xb50 0x748 0x88 (by decide)
    ipm have hM8f0 consuming [hU8f0, hMb50d] by uninit_merge_off (e.ab 0) 0x8f0 0x260 0x7d0 (by decide)
    ipm have hM3d0 consuming [hU3d0, hU770c] by uninit_merge_off (e.ab 0) 0x3d0 0x3a0 0x20 (by decide)
    ipm have hM190 consuming [hU190, hM3d0] by uninit_merge_off (e.ab 0) 0x190 0x240 0x3c0 (by decide)
    ipm have hSretVec consuming [H21, H, hEncBuf] by hsret_vec
    have hlen_ne : rawKey.length ≠ 0 := fun h => by rw [h] at hkey0; simp at hkey0
    have hisEmpty : rawKey.isEmpty = false := by
      cases rawKey with
      | nil => exact absurd rfl hlen_ne
      | cons _ _ => rfl
    ipm have [hSret18_8, hSret20a] consuming hSret18 by uninit_split_off e.sretPtr 0x18 0x8 0x10 (by decide)
    ipm have [hSret20_8, hSret28_8] consuming hSret20a by uninit_split_off e.sretPtr 0x20 0x8 0x8 (by decide)
    v5_ipm_do prog_steps_block
    have hopt_some :
        (ptsToU64 (e.sretPtr + 0x18#64) .full (BitVec.ofNat 64 keyCap) ∗
          ptsToU64 (e.sretPtr + 0x20#64) .full keyPtrW ∗
          ptsToU64 (e.sretPtr + 0x28#64) .full (BitVec.ofNat 64 rawKey.length) ∗
          (if keyCap = 0 then emp
           else ptsTo keyPtrW .full rawKey ∗
             ptsToUninit (keyPtrW + BitVec.ofNat 64 rawKey.length) (keyCap - rawKey.length) ∗
             m.Block keyPtrW keyCap)) ⊢
        SpqrOptByteVecOwn m.Block (e.sretPtr + 0x18#64) .full (some rawKey) := by
      unfold SpqrOptByteVecOwn SpqrByteVecOwn
      refine Entails.trans ?_ (sepExists_intro _ keyCap)
      refine Entails.trans ?_ (sepExists_intro _ keyPtrW)
      have hsret18 : (e.sretPtr + 0x18#64).toNat + 24 ≤ 2 ^ 64 := by
        have := e.hsret_bnd; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      refine pure_sepConj_intro_left ⟨hsret18, hkey_le, hkey_lt, hkey_nz, hkey_bnd⟩ ?_
      have ha20 : (e.sretPtr + 0x18#64) + 8#64 = e.sretPtr + 0x20#64 := by rw [BitVec.add_assoc]; rfl
      have ha28 : (e.sretPtr + 0x18#64) + 16#64 = e.sretPtr + 0x28#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha20, ha28]; simp only [↓reduceIte]; sep_frame
    ipm have hOptSome consuming [H11, H1, H, hKeyBuf] by hopt_some
    ipm have hResOk consuming [hSretVec, hOptSome] by pack_recvResult_ok_full m.Block e.sretPtr
      (CryptoVerification.LibsignalSpqrV1.Proto.encodeState newPb) (some rawKey) e.hsret_bnd
    have hrecv' : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs =
        .ok { state := CryptoVerification.LibsignalSpqrV1.Proto.encodeState newPb, key := some rawKey } := by
      simpa [hnewPb, hisEmpty] using hrecv
    ipm have hResOk' consuming hResOk by
      (show RecvResultOwn m.Block e.sretPtr .full _ ⊢
        RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) by
        rw [hrecv']; exact Entails.rfl)
    v5_ipm_apply (v1_b99 e (curVn := curVn) (preVn := preVn) (preV1 := preV1)
      (newStatePb := newPb) (pa := pa3) (sa := sa3) (by omega) (by omega))

/-- `B69..B70`: `Chain::recv_key`, returning error via `B70 -> B91` or continuing on `Ok` to `B95`. -/
private theorem v1_b69 (e : TopApiVDecEnv F K m d)
    {mp : MsgPreamble} {statePb : PqRatchetStatePB V1State} {pb : V1State}
    {sckaMsg : Message spqrPolyApi} {st0 : States spqrPolyApi (spqrAuthApi F)}
    {rOut : V1Recv spqrPolyApi (spqrAuthApi F)} {ch0 ch1 : Chain}
    {curVnWord dropFlag preVnWord : BitVec 64}
    {curVn preVn : Option VersionNegotiationPB} {preV1 : V1State} {pa sa : Nat}
    (hrecv_eq : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = recvV1Post F K mp statePb)
    (hinner : statePb.inner = some pb)
    (hdes : Message.deserialize spqrPolyApi mp.epoch mp.remaining = .ok sckaMsg)
    (hfp : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok st0)
    (hsr : st0.recv K sckaMsg = .ok rOut)
    (hep : mp.epoch ≠ 0#64)
    (hcf : chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation = .ok ch0)
    (hch1 : (match rOut.key with
      | some es => ch0.addEpoch (spqrHkdfWith F) es
      | none => .ok ch0) = .ok ch1)
    (hdf : dropFlag = 0#64 ∨ dropFlag = 1#64)
    (hpa_rk : d.chainRecvKeyPhys ch1 (mp.epoch - 1#64) mp.index ≤ pa)
    (hsa_rk : d.chainRecvKeySlots ch1 (mp.epoch - 1#64) mp.index ≤ sa)
    (hpa_err : ∀ err, SpqrApiResult.ofChainResult (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) = .error (.err err) →
      e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa - d.chainRecvKeyPhys ch1 (mp.epoch - 1#64) mp.index)
    (hsa_err : ∀ err, SpqrApiResult.ofChainResult (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) = .error (.err err) →
      e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa - d.chainRecvKeySlots ch1 (mp.epoch - 1#64) mp.index)
    (hpa_ok : ∀ ch2 rawKey, SpqrApiResult.ofChainResult (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) = .ok (ch2, rawKey) →
      let newPb := pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb }
      d.statesIntoPbPhys rOut.state + d.chainIntoPbPhys ch2 + d.encPhys newPb ≤
        pa - d.chainRecvKeyPhys ch1 (mp.epoch - 1#64) mp.index ∧
      e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤
        (pa - d.chainRecvKeyPhys ch1 (mp.epoch - 1#64) mp.index) - d.statesIntoPbPhys rOut.state - d.chainIntoPbPhys ch2 - d.encPhys newPb)
    (hsa_ok : ∀ ch2 rawKey, SpqrApiResult.ofChainResult (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) = .ok (ch2, rawKey) →
      let newPb := pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb }
      d.statesIntoPbSlots rOut.state + d.chainIntoPbSlots ch2 + d.encSlots newPb ≤
        sa - d.chainRecvKeySlots ch1 (mp.epoch - 1#64) mp.index ∧
      e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤
        (sa - d.chainRecvKeySlots ch1 (mp.epoch - 1#64) mp.index) - d.statesIntoPbSlots rOut.state - d.chainIntoPbSlots ch2 - d.encSlots newPb)
    (hpa_le : pa ≤ e.physAvail) :
    (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
        OptVnWordOwn m.Block (e.ab 0 + 0x160#64) curVnWord curVn ∗
        ptsToUninit (e.ab 0 + 0x190#64) 0x240 ∗
        StatesOwn m.Block (e.ab 0 + 0x3d0#64) .full rOut.state ∗
        ptsToUninit (e.ab 0 + 0x770#64) 0xb28 ∗
        ChainOwn m.Block (e.ab 0 + 0x1298#64) .full ch1 ∗
        ptsToUninit (e.ab 0 + 0x12f0#64) 0x30 ∗
        ptsToUninit e.sretPtr 0x30 ∗
        m.Heap pa sa) ⊢
      TopApiWP e 69 [.int .w64 e.sretPtr, .int .w64 (e.ab 0 + 4896#64),
        .int .w64 (BitVec.zeroExtend 64 mp.index), .int .w64 (mp.epoch - 1#64),
        .int .w64 curVnWord, .int .w64 preVnWord, .int .w64 dropFlag] := by
  have hnp_v1 : !(recvV1Post F K mp statePb).isPanic = true := by rw [← hrecv_eq]; exact e.hno_panic
  have hnp_rk := recvV1Post_recvKey_not_panic F K hnp_v1 hinner hdes hfp hsr hep hcf hch1
  prog_enter
  ipm enter as [hFrame, hPre, hCurVn, hU190, hSt, hU770, hCh, hU12f0, hSret, hHeap]
  ipm have [hU770a, hU790a] consuming hU770 by uninit_split_off (e.ab 0) 0x770 0x20 0xb08 (by decide)
  ipm have [hU790, hU7b0] consuming hU790a by uninit_split_off (e.ab 0) 0x790 0x20 0xae8 (by decide)
  v5_ipm_do prog_steps_block
  v5_ipm_do (prog_ext_call! (topApiExt_chainRecvKey (F := F) (K := K) (pl := pl) (m := m) (d := d)
    (e.ab 0 + 0x790#64) (e.ab 0 + 0x1298#64) ch1 (mp.epoch - 1#64) mp.index pa sa) => _)
  · exact ⟨rfl, rfl, rfl, by dsimp only [TopApiVDecBase.topApiRegsOf]; bv_solve,
      e.ab0_off_nz 0x790 (by decide), e.ab0_off_al8 0x790 (by decide) (by decide), e.ab0_off_bnd 0x790 0x20 (by decide),
      e.ab0_off_nz 0x1298 (by decide), e.ab0_off_al8 0x1298 (by decide) (by decide), e.ab0_off_bnd 0x1298 0x58 (by decide),
      hnp_rk, hpa_rk, hsa_rk⟩
  ipm have exists pa1, exists sa1, [pure hp1, hRkPost, hHeap1] from hyp H
  rcases hp1 with ⟨hpa1, hsa1⟩
  cases hrk : SpqrApiResult.ofChainResult (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
  | error e1 =>
    cases e1 with
    | panic p => rw [hrk] at hnp_rk; exact Bool.noConfusion hnp_rk
    | err err =>
      ipm have exists chErr, [hChErr, hTag1, hErrOwn] consuming hRkPost by
        (show ChainRecvKeyPostOwn m.Block (e.ab 0 + 0x790#64) (e.ab 0 + 0x1298#64) (.error (.err err)) ⊢
          ∃ₛ chErr : Chain, ChainOwn m.Block (e.ab 0 + 0x1298#64) .full chErr ∗
            ptsToU64 (e.ab 0 + 0x790#64) .full 1#64 ∗ SpqrErrorOwn (e.ab 0 + 0x798#64) .full err by
          dsimp only [ChainRecvKeyPostOwn, ByteVecResultOwn]
          have ha798 : (e.ab 0 + 0x790#64) + 8#64 = e.ab 0 + 0x798#64 := by rw [BitVec.add_assoc]; rfl
          rw [ha798]
          exact AtomSep.sepExists_elim fun chErr =>
            Entails.trans (by sep_frame) (AtomSep.sepExists_intro _ chErr))
      ipm have exists errBs, exists H_err, [pure herr_p, hErrPts, hHerr] consuming hErrOwn by
        e.hrel.reloc_err err (e.ab 0 + 0x798#64) (e.ab0_off_bnd 0x798 24 (by decide))
      rcases herr_p with ⟨herrLen, herrRepack⟩
      ipm have [hE0, hE1, hE2] consuming hErrPts by
        (show ptsTo (e.ab 0 + 0x798#64) .full errBs ⊢
          ptsToU64 (e.ab 0 + 0x798#64) .full (word64OfBytesLE (errBs.take 8) 0) ∗
          ptsToU64 (e.ab 0 + 0x7a0#64) .full (word64OfBytesLE ((errBs.drop 8).take 8) 0) ∗
          ptsToU64 (e.ab 0 + 0x7a8#64) .full (word64OfBytesLE (errBs.drop 16) 0) by
          rw [ptsTo_split_len (e.ab 0 + 0x798#64) errBs 8 16 herrLen (by decide),
            ptsTo_split_len (e.ab 0 + 0x798#64 + BitVec.ofNat 64 8) (errBs.drop 8) 8 8 (by simp [herrLen]) (by decide)]
          rw [show e.ab 0 + 0x798#64 + BitVec.ofNat 64 8 = e.ab 0 + 0x7a0#64 by rw [BitVec.add_assoc]; rfl,
            show e.ab 0 + 0x7a0#64 + BitVec.ofNat 64 8 = e.ab 0 + 0x7a8#64 by rw [BitVec.add_assoc]; rfl]
          simp only [List.drop_drop]
          rw [ptsTo_as_u64 (e.ab 0 + 0x798#64) (errBs.take 8) (by simp [herrLen]),
            ptsTo_as_u64 (e.ab 0 + 0x7a0#64) ((errBs.drop 8).take 8) (by simp [herrLen]),
            ptsTo_as_u64 (e.ab 0 + 0x7a8#64) (errBs.drop 16) (by simp [herrLen])]
          exact Entails.rfl)
      v5_ipm_do prog_steps_block
      -- `prog_steps_block` evaluates `1#64 != 1#64 = false` and enters `B70` directly
      v5_ipm_do prog_enter
      ipm have [hSret0, hSret10a] consuming hSret by uninit_split e.sretPtr 0x10 0x20 (by decide)
      ipm have [hSret0_8, hSret8_8] consuming hSret0 by uninit_split e.sretPtr 0x8 0x8 (by decide)
      ipm have [hSret10, hSret20] consuming hSret10a by uninit_split_off e.sretPtr 0x10 0x10 0x10 (by decide)
      ipm have [hSret10_8, hSret18_8] consuming hSret10 by uninit_split_off e.sretPtr 0x10 0x8 0x8 (by decide)
      v5_ipm_do prog_steps_block
      -- Materialize `e.sretPtr + 0x20` while goal is `wpOps (.call ...)` (`ElimUninit`)
      ipm update exists resTail, [pure hresTail, hResTail] from hyp hSret20
      -- Forget `0x790..0x7b0`
      ipm update hF0 consuming hTag1 by forget_u64 (e.ab 0 + 0x790#64) 1#64
      ipm update hF1 consuming hE0 by forget_u64 (e.ab 0 + 0x798#64) (word64OfBytesLE (errBs.take 8) 0)
      ipm update hF2 consuming hE1 by forget_u64 (e.ab 0 + 0x7a0#64) (word64OfBytesLE ((errBs.drop 8).take 8) 0)
      ipm update hF3 consuming hE2 by forget_u64 (e.ab 0 + 0x7a8#64) (word64OfBytesLE (errBs.drop 16) 0)
      ipm have hUa0 consuming [hF2, hF3] by uninit_merge_off (e.ab 0) 0x7a0 8 8 (by decide)
      ipm have hU98 consuming [hF1, hUa0] by uninit_merge_off (e.ab 0) 0x798 8 16 (by decide)
      ipm have hU90 consuming [hF0, hU98] by uninit_merge_off (e.ab 0) 0x790 8 24 (by decide)
      ipm have hU90_b consuming [hU90, hU7b0] by uninit_merge_off (e.ab 0) 0x790 0x20 0xae8 (by decide)
      ipm have hU770_b28 consuming [hU770a, hU90_b] by uninit_merge_off (e.ab 0) 0x770 0x20 0xb08 (by decide)
      -- `drop_glue<Chain>` at `0x1298` and `drop_glue<States>` at `0x3d0`
      v5_ipm_do (prog_ext_call! (topApiExt_dropChain (F := F) (K := K) (pl := pl) (m := m) (d := d)
        (e.ab 0 + 0x1298#64) chErr pa1 sa1) => _)
      · exact ⟨rfl, e.ab0_off_bnd 0x1298 88 (by decide)⟩
      ipm have exists pa2, [pure hpa2, hU1298, hHeap2] from hyp H
      v5_ipm_do prog_steps_block
      v5_ipm_do (prog_ext_call! (topApiExt_dropStates (F := F) (K := K) (pl := pl) (m := m) (d := d)
        (e.ab 0 + 0x3d0#64) rOut.state pa2 sa1) => _)
      · exact ⟨rfl, e.ab0_off_bnd 0x3d0 0x3a0 (by decide)⟩
      ipm have exists pa3, [pure hpa3, hU3d0, hHeap3] from hyp H
      v5_ipm_do (dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm,
        ProofLib.V4.envGetList, ProofLib.V4.envGet, List.getD])
      -- Merge `0x190..0x1320`
      ipm have hU1298_88 consuming [hU1298, hU12f0] by uninit_merge_off (e.ab 0) 0x1298 0x58 0x30 (by decide)
      ipm have hU770_bb0 consuming [hU770_b28, hU1298_88] by uninit_merge_off (e.ab 0) 0x770 0xb28 0x88 (by decide)
      ipm have hU3d0_f50 consuming [hU3d0, hU770_bb0] by uninit_merge_off (e.ab 0) 0x3d0 0x3a0 0xbb0 (by decide)
      ipm have hU190_all consuming [hU190, hU3d0_f50] by uninit_merge_off (e.ab 0) 0x190 0x240 0xf50 (by decide)
      have herr_pack : ∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
          (ptsTo dst .full (leBytes64 (word64OfBytesLE (errBs.take 8) 0) ++
            leBytes64 (word64OfBytesLE ((errBs.drop 8).take 8) 0) ++
            leBytes64 (word64OfBytesLE (errBs.drop 16) 0)) ∗ H_err) ⊢ SpqrErrorOwn dst .full err := by
        intro dst hdst
        rw [leBytes64_word64OfBytesLE (by simp [herrLen]),
          leBytes64_word64OfBytesLE (by simp [herrLen]),
          leBytes64_word64OfBytesLE (by simp [herrLen])]
        simp only [List.drop_zero,
          List.take_of_length_le (show (errBs.take 8).length ≤ 8 by simp [herrLen]),
          List.take_of_length_le (show ((errBs.drop 8).take 8).length ≤ 8 by simp [herrLen]),
          List.take_of_length_le (show (errBs.drop 16).length ≤ 8 by simp [herrLen])]
        have hcat : errBs.take 8 ++ (errBs.drop 8).take 8 ++ errBs.drop 16 = errBs := by
          have h1 : (errBs.drop 8).take 8 ++ errBs.drop 16 = errBs.drop 8 := by
            simpa [List.drop_drop] using List.take_append_drop 8 (errBs.drop 8)
          rw [List.append_assoc, h1, List.take_append_drop]
        rw [hcat]; exact herrRepack dst hdst
      have hrecv_err := recvV1Post_recvKey_err F K hinner hdes hfp hsr hep hcf hch1 hrk
      rw [← hrecv_eq] at hrecv_err
      ipm have hSretErr consuming [H1, H, H111, H11, hResTail, hHerr] by
        (show (ptsToU64 e.sretPtr .full 0xffffffffffffffff#64 ∗
            ptsToU64 (e.sretPtr + 8#64) .full (word64OfBytesLE (errBs.take 8) 0) ∗
            ptsToU64 (e.sretPtr + 0x10#64) .full (word64OfBytesLE ((errBs.drop 8).take 8) 0) ∗
            ptsToU64 (e.sretPtr + 0x18#64) .full (word64OfBytesLE (errBs.drop 16) 0) ∗
            ptsTo (e.sretPtr + 0x20#64) .full resTail ∗ H_err) ⊢
          RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) by
          rw [hrecv_err]
          exact pack_sret_err_8_8_8 m.Block e.sretPtr err _ _ _ resTail H_err e.hsret_bnd hresTail herr_pack)
      have hpa_e := hpa_err err hrk
      have hsa_e := hsa_err err hrk
      have hdrop_eq : BitVec.zeroExtend 64 (BitVec.truncate 32 dropFlag) = dropFlag :=
        zext32_trunc32_of_bool01 hdf
      v5_ipm_do (rw [hdrop_eq])
      v5_ipm_apply (cleanup_b91 e (curVn := curVn) (preVn := preVn) (preV1 := preV1)
        (pa := pa3) (sa := sa1) (by omega) (by omega))
  | ok p =>
    rcases p with ⟨ch2, rawKey⟩
    ipm have [hBvRes, hCh2] consuming hRkPost by
      (show ChainRecvKeyPostOwn m.Block (e.ab 0 + 0x790#64) (e.ab 0 + 0x1298#64) (.ok (ch2, rawKey)) ⊢
        ByteVecResultOwn m.Block (e.ab 0 + 0x790#64) .full (.ok rawKey) ∗
        ChainOwn m.Block (e.ab 0 + 0x1298#64) .full ch2 from Entails.rfl)
    ipm have [pure _, hTag0, hKVec] consuming hBvRes by
      (show ByteVecResultOwn m.Block (e.ab 0 + 0x790#64) .full (.ok rawKey) ⊢
        ⌜(e.ab 0 + 0x790#64).toNat + 32 ≤ 2 ^ 64⌝ ∗
        ptsToU64 (e.ab 0 + 0x790#64) .full 0#64 ∗
        SpqrByteVecOwn m.Block (e.ab 0 + 0x798#64) .full rawKey by
        dsimp only [ByteVecResultOwn]
        have ha798 : (e.ab 0 + 0x790#64) + 8#64 = e.ab 0 + 0x798#64 := by rw [BitVec.add_assoc]; rfl
        rw [ha798]; exact Entails.rfl)
    ipm have exists keyCap, exists keyPtr, [pure hkp, hKCap, hKPtr, hKLen, hKBuf] consuming hKVec by
      (show SpqrByteVecOwn m.Block (e.ab 0 + 0x798#64) .full rawKey ⊢
        ∃ₛ (keyCap : Nat) (keyPtr : BitVec 64),
          ⌜(e.ab 0 + 0x798#64).toNat + 24 ≤ 2 ^ 64 ∧ rawKey.length ≤ keyCap ∧
            keyCap < 2 ^ 63 ∧ keyPtr ≠ 0#64 ∧ keyPtr.toNat + keyCap ≤ 2 ^ 64⌝ ∗
          ptsToU64 (e.ab 0 + 0x798#64) .full (BitVec.ofNat 64 keyCap) ∗
          ptsToU64 (e.ab 0 + 0x7a0#64) .full keyPtr ∗
          ptsToU64 (e.ab 0 + 0x7a8#64) .full (BitVec.ofNat 64 rawKey.length) ∗
          (if keyCap = 0 then emp
           else ptsTo keyPtr .full rawKey ∗
             ptsToUninit (keyPtr + BitVec.ofNat 64 rawKey.length) (keyCap - rawKey.length) ∗
             m.Block keyPtr keyCap) by
        dsimp only [SpqrByteVecOwn]
        have ha7a0 : e.ab 0 + 0x798#64 + 8#64 = e.ab 0 + 0x7a0#64 := by rw [BitVec.add_assoc]; rfl
        have ha7a8 : e.ab 0 + 0x798#64 + 16#64 = e.ab 0 + 0x7a8#64 := by rw [BitVec.add_assoc]; rfl
        rw [ha7a0, ha7a8]; simp only [↓reduceIte]; exact Entails.rfl)
    rcases hkp with ⟨_, hkey_le, hkey_lt, hkey_nz, hkey_bnd⟩
    v5_ipm_do prog_steps_block
    -- `prog_steps_block` evaluates `0#64 != 1#64 = true` and branches to `B95` directly
    ipm update hF0 consuming hTag0 by forget_u64 (e.ab 0 + 0x790#64) 0#64
    ipm update hF1 consuming hKCap by forget_u64 (e.ab 0 + 0x798#64) (BitVec.ofNat 64 keyCap)
    ipm update hF2 consuming hKPtr by forget_u64 (e.ab 0 + 0x7a0#64) keyPtr
    ipm update hF3 consuming hKLen by forget_u64 (e.ab 0 + 0x7a8#64) (BitVec.ofNat 64 rawKey.length)
    ipm have hUa0 consuming [hF2, hF3] by uninit_merge_off (e.ab 0) 0x7a0 8 8 (by decide)
    ipm have hU98 consuming [hF1, hUa0] by uninit_merge_off (e.ab 0) 0x798 8 16 (by decide)
    ipm have hU90 consuming [hF0, hU98] by uninit_merge_off (e.ab 0) 0x790 8 24 (by decide)
    ipm have hU90_b consuming [hU90, hU7b0] by uninit_merge_off (e.ab 0) 0x790 0x20 0xae8 (by decide)
    ipm have hU770_b28 consuming [hU770a, hU90_b] by uninit_merge_off (e.ab 0) 0x770 0x20 0xb08 (by decide)
    have hrecv_ok := recvV1Post_ok F K hinner hdes hfp hsr hep hcf hch1 hrk
    rw [← hrecv_eq] at hrecv_ok
    obtain ⟨hpa_need, hpa_fin⟩ := hpa_ok ch2 rawKey hrk
    obtain ⟨hsa_need, hsa_fin⟩ := hsa_ok ch2 rawKey hrk
    ipm have hHeap1' consuming hHeap1 by m.Heap_mono hpa1 hsa1
    have hdrop_eq : BitVec.zeroExtend 64 (BitVec.truncate 32 dropFlag) = dropFlag :=
      zext32_trunc32_of_bool01 hdf
    v5_ipm_do (rw [hdrop_eq])
    v5_ipm_apply (v1_b95 e (curVn := curVn) (preVn := preVn) (preV1 := preV1)
      (st1 := rOut.state) (ch2 := ch2) (rawKey := rawKey) (keyCap := keyCap)
      rfl rfl hkey_le hkey_lt hkey_nz hkey_bnd hrecv_ok
      (by omega) (by omega) (by omega) (by omega) (by omega))

/-- `B67..B68`: reassemble `ChainOwn` at `ab 0 + 0x1298`, optionally invoke `Chain::add_epoch`
(`B68`), and continue at `B69`. -/
private theorem v1_b67 (e : TopApiVDecEnv F K m d)
    {mp : MsgPreamble} {statePb : PqRatchetStatePB V1State} {pb : V1State}
    {sckaMsg : Message spqrPolyApi} {st0 : States spqrPolyApi (spqrAuthApi F)}
    {rOut : V1Recv spqrPolyApi (spqrAuthApi F)} {ch0 : Chain}
    {esW0 esW1 curVnWord dropFlag preVnWord chW0 : BitVec 64} {esQ2 : BitVec 128}
    {chBs : List (BitVec 8)} {H_ch : SepProp}
    {curVn preVn : Option VersionNegotiationPB} {preV1 : V1State} {pa sa : Nat}
    (hrecv_eq : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = recvV1Post F K mp statePb)
    (hinner : statePb.inner = some pb)
    (hdes : Message.deserialize spqrPolyApi mp.epoch mp.remaining = .ok sckaMsg)
    (hfp : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok st0)
    (hsr : st0.recv K sckaMsg = .ok rOut)
    (hep : mp.epoch ≠ 0#64)
    (hcf : chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation = .ok ch0)
    (hes_tag : esW0 = vecNoneNicheWord ↔ rOut.key = none)
    (hch_len : chBs.length = 80)
    (hch_repack : ∀ dst : BitVec 64, dst.toNat + 0x58 ≤ 2 ^ 64 →
      (ptsToU64 dst .full chW0 ∗ ptsTo (dst + 8#64) .full chBs ∗ H_ch) ⊢ ChainOwn m.Block dst .full ch0)
    (hdf : dropFlag = 0#64 ∨ dropFlag = 1#64)
    (hpa_after : (match rOut.key with
      | some es => d.chainAddEpochPhys ch0 es +
          (match ch0.addEpoch (spqrHkdfWith F) es with
           | .ok ch1 => d.chainRecvKeyPhys ch1 (mp.epoch - 1#64) mp.index +
               (match SpqrApiResult.ofChainResult (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
                | .ok (ch2, _) => d.statesIntoPbPhys rOut.state + d.chainIntoPbPhys ch2 +
                    d.encPhys (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
                | .error _ => 0)
           | .error _ => 0)
      | none => d.chainRecvKeyPhys ch0 (mp.epoch - 1#64) mp.index +
          (match SpqrApiResult.ofChainResult (ch0.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
           | .ok (ch2, _) => d.statesIntoPbPhys rOut.state + d.chainIntoPbPhys ch2 +
               d.encPhys (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
           | .error _ => 0)) ≤ pa)
    (hsa_after : (match rOut.key with
      | some es => d.chainAddEpochSlots ch0 es +
          (match ch0.addEpoch (spqrHkdfWith F) es with
           | .ok ch1 => d.chainRecvKeySlots ch1 (mp.epoch - 1#64) mp.index +
               (match SpqrApiResult.ofChainResult (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
                | .ok (ch2, _) => d.statesIntoPbSlots rOut.state + d.chainIntoPbSlots ch2 +
                    d.encSlots (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
                | .error _ => 0)
           | .error _ => 0)
      | none => d.chainRecvKeySlots ch0 (mp.epoch - 1#64) mp.index +
          (match SpqrApiResult.ofChainResult (ch0.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
           | .ok (ch2, _) => d.statesIntoPbSlots rOut.state + d.chainIntoPbSlots ch2 +
               d.encSlots (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
           | .error _ => 0)) ≤ sa)
    (hpa_fin : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤
      pa - (match rOut.key with
        | some es => d.chainAddEpochPhys ch0 es +
            (match ch0.addEpoch (spqrHkdfWith F) es with
             | .ok ch1 => d.chainRecvKeyPhys ch1 (mp.epoch - 1#64) mp.index +
                 (match SpqrApiResult.ofChainResult (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
                  | .ok (ch2, _) => d.statesIntoPbPhys rOut.state + d.chainIntoPbPhys ch2 +
                      d.encPhys (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
                  | .error _ => 0)
             | .error _ => 0)
        | none => d.chainRecvKeyPhys ch0 (mp.epoch - 1#64) mp.index +
            (match SpqrApiResult.ofChainResult (ch0.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
             | .ok (ch2, _) => d.statesIntoPbPhys rOut.state + d.chainIntoPbPhys ch2 +
                 d.encPhys (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
             | .error _ => 0)))
    (hsa_fin : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤
      sa - (match rOut.key with
        | some es => d.chainAddEpochSlots ch0 es +
            (match ch0.addEpoch (spqrHkdfWith F) es with
             | .ok ch1 => d.chainRecvKeySlots ch1 (mp.epoch - 1#64) mp.index +
                 (match SpqrApiResult.ofChainResult (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
                  | .ok (ch2, _) => d.statesIntoPbSlots rOut.state + d.chainIntoPbSlots ch2 +
                      d.encSlots (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
                  | .error _ => 0)
             | .error _ => 0)
        | none => d.chainRecvKeySlots ch0 (mp.epoch - 1#64) mp.index +
            (match SpqrApiResult.ofChainResult (ch0.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
             | .ok (ch2, _) => d.statesIntoPbSlots rOut.state + d.chainIntoPbSlots ch2 +
                 d.encSlots (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
             | .error _ => 0)))
    (hpa_le : pa ≤ e.physAvail) :
    (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
        OptVnWordOwn m.Block (e.ab 0 + 0x160#64) curVnWord curVn ∗
        ptsToUninit (e.ab 0 + 0x190#64) 0x230 ∗
        ptsTo (e.ab 0 + 0x3c0#64) .full (leBytes128 esQ2) ∗
        StatesOwn m.Block (e.ab 0 + 0x3d0#64) .full rOut.state ∗
        ptsToUninit (e.ab 0 + 0x770#64) 0x40 ∗
        ptsTo (e.ab 0 + 0x7b0#64) .full (leBytes128 (word128OfBytesLE ((chBs.drop 24).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x7c0#64) .full (leBytes128 (word128OfBytesLE ((chBs.drop 40).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x7d0#64) .full (leBytes128 (word128OfBytesLE ((chBs.drop 56).take 16) 0)) ∗
        ptsToU64 (e.ab 0 + 0x7e0#64) .full (word64OfBytesLE (chBs.drop 72) 0) ∗
        ptsToUninit (e.ab 0 + 0x7e8#64) 0x368 ∗
        ptsTo (e.ab 0 + 0xb50#64) .full (leBytes128 (word128OfBytesLE (chBs.take 16) 0)) ∗
        ptsToU64 (e.ab 0 + 0xb60#64) .full (word64OfBytesLE ((chBs.drop 16).take 8) 0) ∗
        ptsToUninit (e.ab 0 + 0xb68#64) 0x7b8 ∗
        H_ch ∗ OptEpochResidualOwn m.Block esW0 esW1 esQ2 rOut.key ∗
        ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa sa) ⊢
      TopApiWP e 67 [.int .w64 chW0, .int .w64 e.sretPtr, .int .w64 (e.ab 0 + 4896#64),
        .int .w64 (BitVec.zeroExtend 64 mp.index), .int .w64 mp.epoch, .int .w64 curVnWord,
        .int .w64 esW0, .int .w64 esW1, .int .w64 preVnWord,
        .int .w64 (e.ab 0 + 0xef8#64), .int .w64 dropFlag] := by
  prog_enter
  ipm enter as [hFrame, hPre, hCurVn, hU190, hEsQ2, hSt, hU770, hC7b0, hC7c0, hC7d0, hC7e0,
    hU7e8, hCb50, hCb60, hUb68, hHch, hOptEs, hSret, hHeap]
  -- Split `0xb68..0x1320` (`0x7b8`) to expose `0x1298..0x12f0` (`0x58` B for `ChainOwn`)
  ipm have [hUb68_730, hU1298a] consuming hUb68 by uninit_split_off (e.ab 0) 0xb68 0x730 0x88 (by decide)
  ipm have [hU1298_8, hU12a0a] consuming hU1298a by uninit_split_off (e.ab 0) 0x1298 0x8 0x80 (by decide)
  ipm have [hU12a0_10, hU12b0a] consuming hU12a0a by uninit_split_off (e.ab 0) 0x12a0 0x10 0x70 (by decide)
  ipm have [hU12b0_8, hU12b8a] consuming hU12b0a by uninit_split_off (e.ab 0) 0x12b0 0x8 0x68 (by decide)
  ipm have [hU12b8_10, hU12c8a] consuming hU12b8a by uninit_split_off (e.ab 0) 0x12b8 0x10 0x58 (by decide)
  ipm have [hU12c8_10, hU12d8a] consuming hU12c8a by uninit_split_off (e.ab 0) 0x12c8 0x10 0x48 (by decide)
  ipm have [hU12d8_10, hU12e8a] consuming hU12d8a by uninit_split_off (e.ab 0) 0x12d8 0x10 0x38 (by decide)
  ipm have [hU12e8_8, hU12f0] consuming hU12e8a by uninit_split_off (e.ab 0) 0x12e8 0x8 0x30 (by decide)
  v5_ipm_do prog_steps_block
  -- Reassemble `ChainOwn` at `0x1298` and forget dead `0x7b0..0x7e8`, `0xb50..0xb68` before branching
  have hch_pack :
      (ptsToU64 (e.ab 0 + 0x1298#64) .full chW0 ∗
        ptsTo (e.ab 0 + 0x12a0#64) .full (leBytes128 (word128OfBytesLE (chBs.take 16) 0)) ∗
        ptsToU64 (e.ab 0 + 0x12b0#64) .full (word64OfBytesLE ((chBs.drop 16).take 8) 0) ∗
        ptsTo (e.ab 0 + 0x12b8#64) .full (leBytes128 (word128OfBytesLE ((chBs.drop 24).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x12c8#64) .full (leBytes128 (word128OfBytesLE ((chBs.drop 40).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x12d8#64) .full (leBytes128 (word128OfBytesLE ((chBs.drop 56).take 16) 0)) ∗
        ptsToU64 (e.ab 0 + 0x12e8#64) .full (word64OfBytesLE (chBs.drop 72) 0) ∗ H_ch) ⊢
      ChainOwn m.Block (e.ab 0 + 0x1298#64) .full ch0 := by
    have hs := ptsTo_80_split (e.ab 0 + 0x12a0#64) chBs hch_len
    simp only [BitVec.add_assoc] at hs
    have hjoin :
        (ptsTo (e.ab 0 + 0x12a0#64) .full (leBytes128 (word128OfBytesLE (chBs.take 16) 0)) ∗
          ptsToU64 (e.ab 0 + 0x12b0#64) .full (word64OfBytesLE ((chBs.drop 16).take 8) 0) ∗
          ptsTo (e.ab 0 + 0x12b8#64) .full (leBytes128 (word128OfBytesLE ((chBs.drop 24).take 16) 0)) ∗
          ptsTo (e.ab 0 + 0x12c8#64) .full (leBytes128 (word128OfBytesLE ((chBs.drop 40).take 16) 0)) ∗
          ptsTo (e.ab 0 + 0x12d8#64) .full (leBytes128 (word128OfBytesLE ((chBs.drop 56).take 16) 0)) ∗
          ptsToU64 (e.ab 0 + 0x12e8#64) .full (word64OfBytesLE (chBs.drop 72) 0)) ⊢
        ptsTo ((e.ab 0 + 0x1298#64) + 8#64) .full chBs := by
      have ha1 : (e.ab 0 + 0x1298#64) + 8#64 = e.ab 0 + 0x12a0#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha1, hs]; exact Entails.rfl
    refine Entails.trans ?_ (hch_repack (e.ab 0 + 0x1298#64) (e.ab0_off_bnd 0x1298 0x58 (by decide)))
    refine sepConj_mono_right _ (Entails.trans ?_ (sepConj_mono_left _ hjoin))
    sep_frame
  ipm have hCh1298 consuming [H, H11, H1, H111111, H11111, H1111, H111, hHch] by hch_pack
  ipm update hF7b0 consuming hC7b0 by forget_q128 (e.ab 0 + 0x7b0#64) (word128OfBytesLE ((chBs.drop 24).take 16) 0)
  ipm update hF7c0 consuming hC7c0 by forget_q128 (e.ab 0 + 0x7c0#64) (word128OfBytesLE ((chBs.drop 40).take 16) 0)
  ipm update hF7d0 consuming hC7d0 by forget_q128 (e.ab 0 + 0x7d0#64) (word128OfBytesLE ((chBs.drop 56).take 16) 0)
  ipm update hF7e0 consuming hC7e0 by forget_u64 (e.ab 0 + 0x7e0#64) (word64OfBytesLE (chBs.drop 72) 0)
  ipm update hFb50 consuming hCb50 by forget_q128 (e.ab 0 + 0xb50#64) (word128OfBytesLE (chBs.take 16) 0)
  ipm update hFb60 consuming hCb60 by forget_u64 (e.ab 0 + 0xb60#64) (word64OfBytesLE ((chBs.drop 16).take 8) 0)
  ipm have hU7d0 consuming [hF7d0, hF7e0] by uninit_merge_off (e.ab 0) 0x7d0 0x10 0x8 (by decide)
  ipm have hU7c0 consuming [hF7c0, hU7d0] by uninit_merge_off (e.ab 0) 0x7c0 0x10 0x18 (by decide)
  ipm have hU7b0 consuming [hF7b0, hU7c0] by uninit_merge_off (e.ab 0) 0x7b0 0x10 0x28 (by decide)
  ipm have hU7b0_b50 consuming [hU7b0, hU7e8] by uninit_merge_off (e.ab 0) 0x7b0 0x38 0x368 (by decide)
  ipm have hU770_b50 consuming [hU770, hU7b0_b50] by uninit_merge_off (e.ab 0) 0x770 0x40 0x3a0 (by decide)
  ipm have hUb50_18 consuming [hFb50, hFb60] by uninit_merge_off (e.ab 0) 0xb50 0x10 0x8 (by decide)
  ipm have hUb50_748 consuming [hUb50_18, hUb68_730] by uninit_merge_off (e.ab 0) 0xb50 0x18 0x730 (by decide)
  ipm have hU770_b28 consuming [hU770_b50, hUb50_748] by uninit_merge_off (e.ab 0) 0x770 0x3e0 0x748 (by decide)
  -- Branch on `esW0 + 1 == 0` (`EQ` -> `rOut.key = none`, `NE` -> `rOut.key = some es`)
  v5_ipm_do (wp_erased_split hbr)
  · have hnone : rOut.key = none := hes_tag.mp ((add_one_beq_zero_iff esW0).mp hbr)
    rw [hnone] at hpa_after hsa_after hpa_fin hsa_fin
    dsimp only at hpa_after hsa_after hpa_fin hsa_fin
    ipm have [pure _] consuming hOptEs by
      (show OptEpochResidualOwn m.Block esW0 esW1 esQ2 rOut.key ⊢ ⌜esW0 = vecNoneNicheWord⌝ by
        rw [hnone]; exact Entails.rfl)
    ipm update hF3c0 consuming hEsQ2 by forget_q128 (e.ab 0 + 0x3c0#64) esQ2
    ipm have hU190_240 consuming [hU190, hF3c0] by uninit_merge_off (e.ab 0) 0x190 0x230 0x10 (by decide)
    v5_ipm_apply (v1_b69 e (curVn := curVn) (preVn := preVn) (preV1 := preV1)
      (pa := pa) (sa := sa)
      hrecv_eq hinner hdes hfp hsr hep hcf (by rw [hnone]) hdf
      (by omega) (by omega)
      (fun err hrk => by rw [hrk] at hpa_fin; simp only [Nat.add_zero] at hpa_fin; omega)
      (fun err hrk => by rw [hrk] at hsa_fin; simp only [Nat.add_zero] at hsa_fin; omega)
      (fun ch2 rk hrk => by rw [hrk] at hpa_after hpa_fin; simp only [Nat.add_assoc] at hpa_after hpa_fin ⊢; exact ⟨by omega, by omega⟩)
      (fun ch2 rk hrk => by rw [hrk] at hsa_after hsa_fin; simp only [Nat.add_assoc] at hsa_after hsa_fin ⊢; exact ⟨by omega, by omega⟩)
      hpa_le)
  · have hne : esW0 ≠ vecNoneNicheWord := fun h => by
      have h1 := (add_one_beq_zero_iff esW0).mpr h; rw [h1] at hbr; cases hbr
    cases hkey : rOut.key with
    | none => exact absurd (hes_tag.mpr hkey) hne
    | some es =>
      have hnp_v1 : !(recvV1Post F K mp statePb).isPanic = true := by rw [← hrecv_eq]; exact e.hno_panic
      obtain ⟨ch1, hadd⟩ := recvV1Post_addEpoch_ok F K hnp_v1 hinner hdes hfp hsr hep hcf hkey
      rw [hkey] at hpa_after hsa_after hpa_fin hsa_fin
      simp only at hpa_after hsa_after hpa_fin hsa_fin
      rw [hadd] at hpa_after hsa_after hpa_fin hsa_fin
      simp only [Nat.add_assoc] at hpa_after hsa_after hpa_fin hsa_fin
      v5_ipm_do prog_enter
      ipm have [hU770a, hU790a] consuming hU770_b28 by uninit_split_off (e.ab 0) 0x770 0x20 0xb08 (by decide)
      ipm have [hU790_8, hU798a] consuming hU790a by uninit_split_off (e.ab 0) 0x790 0x8 0xb00 (by decide)
      ipm have [hU798_8, hU7a0a] consuming hU798a by uninit_split_off (e.ab 0) 0x798 0x8 0xaf8 (by decide)
      ipm have [hU7a0_10, hU7b0] consuming hU7a0a by uninit_split_off (e.ab 0) 0x7a0 0x10 0xae8 (by decide)
      v5_ipm_do prog_steps_block
      ipm have hEs790 consuming [H11, H1, H, hOptEs] by
        (show (ptsToU64 (e.ab 0 + 0x790#64) .full esW0 ∗
            ptsToU64 (e.ab 0 + 0x798#64) .full esW1 ∗
            ptsTo (e.ab 0 + 0x7a0#64) .full (leBytes128 esQ2) ∗
            OptEpochResidualOwn m.Block esW0 esW1 esQ2 (some es)) ⊢
          EpochSecretOwn m.Block (e.ab 0 + 0x790#64) .full es by
          have ha798 : (e.ab 0 + 0x790#64) + 8#64 = e.ab 0 + 0x798#64 := by rw [BitVec.add_assoc]; rfl
          have ha7a0 : (e.ab 0 + 0x790#64) + 16#64 = e.ab 0 + 0x7a0#64 := by rw [BitVec.add_assoc]; rfl
          rw [← ha798, ← ha7a0]
          exact optEpochResidual_repack_some m.Block (e.ab 0 + 0x790#64) esW0 esW1 esQ2 es
            (e.ab0_off_bnd 0x790 0x20 (by decide)))
      v5_ipm_do (prog_ext_call! (topApiExt_chainAddEpoch (F := F) (K := K) (pl := pl) (m := m) (d := d)
        (e.ab 0 + 0x1298#64) (e.ab 0 + 0x790#64) ch0 ch1 es pa sa) => r0)
      · exact ⟨rfl, rfl,
          e.ab0_off_nz 0x1298 (by decide), e.ab0_off_al8 0x1298 (by decide) (by decide), e.ab0_off_bnd 0x1298 0x58 (by decide),
          e.ab0_off_nz 0x790 (by decide), e.ab0_off_al8 0x790 (by decide) (by decide), e.ab0_off_bnd 0x790 0x20 (by decide),
          hadd, by omega, by omega⟩
      ipm have exists pa1, exists sa1, [pure hp1, hCh1, hU790_20, hHeap1] from hyp H
      rcases hp1 with ⟨hpa1, hsa1⟩
      v5_ipm_do (dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm,
        ProofLib.V4.envGetList, ProofLib.V4.envGet, List.getD])
      ipm update hF3c0 consuming hEsQ2 by forget_q128 (e.ab 0 + 0x3c0#64) esQ2
      ipm have hU190_240 consuming [hU190, hF3c0] by uninit_merge_off (e.ab 0) 0x190 0x230 0x10 (by decide)
      ipm have hU790_b08 consuming [hU790_20, hU7b0] by uninit_merge_off (e.ab 0) 0x790 0x20 0xae8 (by decide)
      ipm have hU770_all consuming [hU770a, hU790_b08] by uninit_merge_off (e.ab 0) 0x770 0x20 0xb08 (by decide)
      ipm have hHeap1' consuming hHeap1 by m.Heap_mono hpa1 hsa1
      v5_ipm_apply (v1_b69 e (curVn := curVn) (preVn := preVn) (preV1 := preV1)
        (pa := pa - d.chainAddEpochPhys ch0 es) (sa := sa - d.chainAddEpochSlots ch0 es)
        hrecv_eq hinner hdes hfp hsr hep hcf (by rw [hkey]; exact hadd) hdf
        (by omega) (by omega)
        (fun err hrk => by rw [hrk] at hpa_fin; simp only [Nat.add_zero] at hpa_fin; omega)
        (fun err hrk => by rw [hrk] at hsa_fin; simp only [Nat.add_zero] at hsa_fin; omega)
        (fun ch2 rk hrk => by rw [hrk] at hpa_after hpa_fin; simp only [Nat.add_assoc] at hpa_after hpa_fin ⊢; exact ⟨by omega, by omega⟩)
        (fun ch2 rk hrk => by rw [hrk] at hsa_after hsa_fin; simp only [Nat.add_assoc] at hsa_after hsa_fin ⊢; exact ⟨by omega, by omega⟩)
        (by omega))

/-- `B89..B90`: `chain_from` error handler: write error at `sretPtr`, drop `StatesOwn`, optionally
dealloc `OptEpochSecret` at `B90`, and finish via `B91`. -/
private theorem v1_b89 (e : TopApiVDecEnv F K m d)
    {esW0 esW1 curVnWord dropFlag preVnWord : BitVec 64} {esQ2 : BitVec 128}
    {errW16 : BitVec 128} {errW8 : BitVec 64} {H_err : SepProp}
    {st1 : States spqrPolyApi (spqrAuthApi F)} {optEs : Option EpochSecret} {err : Error}
    {curVn preVn : Option VersionNegotiationPB} {preV1 : V1State} {pa sa : Nat}
    (hrecv : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = .error (.err err))
    (hpack : ∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsTo dst .full (leBytes128 errW16 ++ leBytes64 errW8) ∗ H_err) ⊢ SpqrErrorOwn dst .full err)
    (hdf : dropFlag = 0#64 ∨ dropFlag = 1#64)
    (hpa : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa)
    (hsa : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa) :
    (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
        OptVnWordOwn m.Block (e.ab 0 + 0x160#64) curVnWord curVn ∗
        ptsToUninit (e.ab 0 + 0x190#64) 0x240 ∗
        StatesOwn m.Block (e.ab 0 + 0x3d0#64) .full st1 ∗
        ptsToUninit (e.ab 0 + 0x770#64) 0x3e0 ∗
        ptsTo (e.ab 0 + 0xb50#64) .full (leBytes128 errW16) ∗
        ptsToU64 (e.ab 0 + 0xb60#64) .full errW8 ∗
        ptsToUninit (e.ab 0 + 0xb68#64) 0x7b8 ∗
        H_err ∗ OptEpochResidualOwn m.Block esW0 esW1 esQ2 optEs ∗
        ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa sa) ⊢
      TopApiWP e 89 [.int .w64 e.sretPtr, .int .w64 curVnWord, .int .w64 esW0,
        .int .w64 esW1, .int .w64 preVnWord, .int .w64 dropFlag] := by
  prog_enter
  ipm enter as [hFrame, hPre, hCurVn, hU190, hSt, hU770, hErr16, hErr8, hUb68,
    hHerr, hOptEs, hSret, hHeap]
  ipm have [hSret0, hSret8a] consuming hSret by uninit_split e.sretPtr 0x8 0x28 (by decide)
  ipm have [hSret8, hSret18a] consuming hSret8a by uninit_split_off e.sretPtr 0x8 0x10 0x18 (by decide)
  ipm have [hSret18, hSret20] consuming hSret18a by uninit_split_off e.sretPtr 0x18 0x8 0x10 (by decide)
  v5_ipm_do prog_steps_block
  -- Materialize `e.sretPtr + 0x20` and forget dead `0xb50..0xb68` while goal is `wpOps (.call ...)` (`ElimUninit`/`ElimBupd`)
  ipm update exists resTail, [pure hresTail, hResTail] from hyp hSret20
  ipm update hFb50 consuming hErr16 by forget_q128 (e.ab 0 + 0xb50#64) errW16
  ipm update hFb60 consuming hErr8 by forget_u64 (e.ab 0 + 0xb60#64) errW8
  ipm have hUb50_18 consuming [hFb50, hFb60] by uninit_merge_off (e.ab 0) 0xb50 0x10 0x8 (by decide)
  ipm have hUb50_7d0 consuming [hUb50_18, hUb68] by uninit_merge_off (e.ab 0) 0xb50 0x18 0x7b8 (by decide)
  ipm have hU770_bb0 consuming [hU770, hUb50_7d0] by uninit_merge_off (e.ab 0) 0x770 0x3e0 0x7d0 (by decide)
  ipm have hSretErr consuming [H11, H1, H, hResTail, hHerr] by
    (show (ptsToU64 e.sretPtr .full 0xffffffffffffffff#64 ∗
        ptsTo (e.sretPtr + 8#64) .full (leBytes128 errW16) ∗
        ptsToU64 (e.sretPtr + 0x18#64) .full errW8 ∗
        ptsTo (e.sretPtr + 0x20#64) .full resTail ∗ H_err) ⊢
      RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) by
      rw [hrecv]
      exact pack_sret_err_16_8 m.Block e.sretPtr err errW16 errW8 resTail H_err e.hsret_bnd hresTail hpack)
  v5_ipm_do (prog_ext_call! (topApiExt_dropStates (F := F) (K := K) (pl := pl) (m := m) (d := d)
    (e.ab 0 + 0x3d0#64) st1 pa sa) => _)
  · exact ⟨rfl, e.ab0_off_bnd 0x3d0 0x3a0 (by decide)⟩
  ipm have exists pa1, [pure hpa1, hU3d0, hHeap1] from hyp H
  ipm have hU3d0_f50 consuming [hU3d0, hU770_bb0] by uninit_merge_off (e.ab 0) 0x3d0 0x3a0 0xbb0 (by decide)
  ipm have hU190_all consuming [hU190, hU3d0_f50] by uninit_merge_off (e.ab 0) 0x190 0x240 0xf50 (by decide)
  v5_ipm_do prog_steps_block
  have hdrop_eq : BitVec.zeroExtend 64 (BitVec.truncate 32 dropFlag) = dropFlag :=
    zext32_trunc32_of_bool01 hdf
  v5_ipm_do (rw [hdrop_eq])
  v5_ipm_do (wp_erased_split hcs)
  · have hhs : 2 ^ 64 ≤ (esW0 - 1#64).toNat + 2 := by
      simpa [ProofLib.V4.evalOvfPred, BitVec.uaddOverflow, ProofLib.V4.W.bits] using hcs
    ipm have _ consuming hOptEs by optEpochResidual_drop_hs m.Block esW0 esW1 esQ2 optEs hhs
    v5_ipm_apply (cleanup_b91 e (curVn := curVn) (preVn := preVn) (preV1 := preV1)
      (pa := pa1) (sa := sa) (by omega) hsa)
  · have hlt : (esW0 - 1#64).toNat + 2 < 2 ^ 64 := by
      have h1 : ¬ (2 ^ 64 ≤ (esW0 - 1#64).toNat + 2) := by
        simpa [ProofLib.V4.evalOvfPred, BitVec.uaddOverflow, ProofLib.V4.W.bits] using hcs
      omega
    ipm update exists cap, [pure hcap_p, hBlk] consuming hOptEs by
      optEpochResidual_prep_dealloc m.Block esW0 esW1 esQ2 optEs hlt
    rcases hcap_p with ⟨hcap_eq, _, hcap_lt, hbp_nz⟩
    subst hcap_eq
    v5_ipm_do prog_enter
    v5_ipm_do prog_steps_block
    v5_ipm_do (prog_ext_call! (topApiExt_dealloc (F := F) (K := K) (pl := pl) (m := m) (d := d)
      esW1 cap pa1 sa) => _)
    v5_ipm_do (dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm,
      ProofLib.V4.envGetList, ProofLib.V4.envGet, List.getD])
    v5_ipm_apply (cleanup_b91 e (curVn := curVn) (preVn := preVn) (preV1 := preV1)
      (pa := pa1 + VerifiedLibraries.Mallocng.Pure.freePhysRefund cap) (sa := sa) (by omega) hsa)

/-- `B66`: invoke `chain_from` borrowing `curVn` via `OptVnRefOwn`, branching to `B89` (err)
or `B67` (ok). -/
private theorem v1_b66 (e : TopApiVDecEnv F K m d)
    {mp : MsgPreamble} {statePb : PqRatchetStatePB V1State} {pb : V1State}
    {sckaMsg : Message spqrPolyApi} {st0 : States spqrPolyApi (spqrAuthApi F)}
    {rOut : V1Recv spqrPolyApi (spqrAuthApi F)}
    {esW0 esW1 curVnWord dropFlag preVnWord : BitVec 64} {esQ2 : BitVec 128}
    {preVn : Option VersionNegotiationPB} {preV1 : V1State} {pa sa : Nat}
    (hrecv_eq : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = recvV1Post F K mp statePb)
    (hinner : statePb.inner = some pb)
    (hdes : Message.deserialize spqrPolyApi mp.epoch mp.remaining = .ok sckaMsg)
    (hfp : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok st0)
    (hsr : st0.recv K sckaMsg = .ok rOut)
    (hep : mp.epoch ≠ 0#64)
    (hes_tag : esW0 = vecNoneNicheWord ↔ rOut.key = none)
    (hdf : dropFlag = 0#64 ∨ dropFlag = 1#64)
    (hpa_cf : d.chainFromPhys statePb.chain statePb.versionNegotiation ≤ pa)
    (hsa_cf : d.chainFromSlots statePb.chain statePb.versionNegotiation ≤ sa)
    (hpa_err : ∀ err, chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation = .error err →
      e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa - d.chainFromPhys statePb.chain statePb.versionNegotiation)
    (hsa_err : ∀ err, chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation = .error err →
      e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa - d.chainFromSlots statePb.chain statePb.versionNegotiation)
    (hpa_ok : ∀ ch0, chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation = .ok ch0 →
      let remP := match rOut.key with
        | some es => d.chainAddEpochPhys ch0 es +
            (match ch0.addEpoch (spqrHkdfWith F) es with
             | .ok ch1 => d.chainRecvKeyPhys ch1 (mp.epoch - 1#64) mp.index +
                 (match SpqrApiResult.ofChainResult (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
                  | .ok (ch2, _) => d.statesIntoPbPhys rOut.state + d.chainIntoPbPhys ch2 +
                      d.encPhys (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
                  | .error _ => 0)
             | .error _ => 0)
        | none => d.chainRecvKeyPhys ch0 (mp.epoch - 1#64) mp.index +
            (match SpqrApiResult.ofChainResult (ch0.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
             | .ok (ch2, _) => d.statesIntoPbPhys rOut.state + d.chainIntoPbPhys ch2 +
                 d.encPhys (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
             | .error _ => 0)
      remP ≤ pa - d.chainFromPhys statePb.chain statePb.versionNegotiation ∧
      e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤
        (pa - d.chainFromPhys statePb.chain statePb.versionNegotiation) - remP)
    (hsa_ok : ∀ ch0, chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation = .ok ch0 →
      let remS := match rOut.key with
        | some es => d.chainAddEpochSlots ch0 es +
            (match ch0.addEpoch (spqrHkdfWith F) es with
             | .ok ch1 => d.chainRecvKeySlots ch1 (mp.epoch - 1#64) mp.index +
                 (match SpqrApiResult.ofChainResult (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
                  | .ok (ch2, _) => d.statesIntoPbSlots rOut.state + d.chainIntoPbSlots ch2 +
                      d.encSlots (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
                  | .error _ => 0)
             | .error _ => 0)
        | none => d.chainRecvKeySlots ch0 (mp.epoch - 1#64) mp.index +
            (match SpqrApiResult.ofChainResult (ch0.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
             | .ok (ch2, _) => d.statesIntoPbSlots rOut.state + d.chainIntoPbSlots ch2 +
                 d.encSlots (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
             | .error _ => 0)
      remS ≤ sa - d.chainFromSlots statePb.chain statePb.versionNegotiation ∧
      e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤
        (sa - d.chainFromSlots statePb.chain statePb.versionNegotiation) - remS)
    (hpa_le : pa ≤ e.physAvail) :
    (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
        OptVnWordOwn m.Block (e.ab 0 + 0x160#64) curVnWord statePb.versionNegotiation ∗
        OptChainPBOwn m.Block (e.ab 0 + 0x190#64) .full statePb.chain ∗
        ptsToUninit (e.ab 0 + 0x1e0#64) 0x1e0 ∗
        ptsTo (e.ab 0 + 0x3c0#64) .full (leBytes128 esQ2) ∗
        StatesOwn m.Block (e.ab 0 + 0x3d0#64) .full rOut.state ∗
        ptsToUninit (e.ab 0 + 0x770#64) 0xbb0 ∗
        OptEpochResidualOwn m.Block esW0 esW1 esQ2 rOut.key ∗
        ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa sa) ⊢
      TopApiWP e 66 [.int .w64 e.sretPtr, .int .w64 (e.ab 0 + 4896#64),
        .int .w64 (BitVec.zeroExtend 64 mp.index), .int .w64 mp.epoch,
        .int .w64 esW0, .int .w64 esW1, .int .w64 preVnWord,
        .int .w64 (e.ab 0 + 0xef8#64), .int .w64 (e.ab 0 + 0x790#64),
        .int .w64 dropFlag] := by
  prog_enter
  ipm enter as [hFrame, hPre, hCurVn, hOptCh, hU1e0, hEsQ2, hSt, hU770, hOptEs, hSret, hHeap]
  -- Split `curVn` at `0x160` to read `curVnWord` and pass `OptVnRefOwn` to `chain_from`
  ipm have exists optVnPtr, [pure hvn_p, hVnHalf, hVnWand] consuming hCurVn by
    optVnWordOwn_split_ref m.Block (e.ab 0 + 0x160#64) curVnWord statePb.versionNegotiation
      (e.ab0_off_nz 0x160 (by decide)) (e.ab0_off_al8 0x160 (by decide) (by decide))
  rcases hvn_p with ⟨_, hvn_ptr⟩
  v5_ipm_do prog_steps_block
  ipm have [hVnRef, hVnRes] consuming [hVnHalf, hVnWand] by
    AtomSep.sepImp_mp_symm (ptsToU64 (e.ab 0 + 0x160#64) (.own AtomSep.Qp.half) curVnWord)
      (OptVnRefOwn m.Block optVnPtr (.own AtomSep.Qp.half) statePb.versionNegotiation ∗
        OptVnHalfResidualOwn m.Block (e.ab 0 + 0x160#64) curVnWord statePb.versionNegotiation)
  have hcsel_vn : (if (curVnWord + 1#64 == 0#64) = true
      then 0#64 else e.ab 0 + 0x160#64) = optVnPtr := by
    rw [hvn_ptr]
    by_cases h : curVnWord = vecNoneNicheWord
    · simp only [h, ↓reduceIte]; rfl
    · have hf : (curVnWord + 1#64 == 0#64) = false := by
        cases hb : (curVnWord + 1#64 == 0#64)
        · rfl
        · exact absurd ((add_one_beq_zero_iff curVnWord).mp hb) h
      simp only [hf, h, ↓reduceIte]; rfl
  ipm have [hU770a, hU790a] consuming hU770 by uninit_split_off (e.ab 0) 0x770 0x20 0xb90 (by decide)
  ipm have [hU790, hU7e8] consuming hU790a by uninit_split_off (e.ab 0) 0x790 0x58 0xb38 (by decide)
  v5_ipm_do (prog_ext_call! (topApiExt_chainFrom (F := F) (K := K) (pl := pl) (m := m) (d := d)
    (e.ab 0 + 0x790#64) (e.ab 0 + 0x190#64) optVnPtr (.own AtomSep.Qp.half)
    statePb.chain statePb.versionNegotiation pa sa) => _)
  · exact ⟨rfl, rfl, hcsel_vn,
      e.ab0_off_nz 0x790 (by decide), e.ab0_off_al8 0x790 (by decide) (by decide), e.ab0_off_bnd 0x790 0x58 (by decide),
      e.ab0_off_nz 0x190 (by decide), e.ab0_off_al8 0x190 (by decide) (by decide), e.ab0_off_bnd 0x190 0x50 (by decide),
      hpa_cf, hsa_cf⟩
  ipm have exists pa1, exists sa1, [pure hp1, hCfRes, hU190_50, hVnRef', hHeap1] from hyp H
  rcases hp1 with ⟨hpa1, hsa1⟩
  ipm have hCurVn' consuming [hVnRef', hVnRes] by
    optVnWordOwn_rejoin_ref m.Block (e.ab 0 + 0x160#64) optVnPtr curVnWord
      statePb.versionNegotiation hvn_ptr
  ipm have hU190_230 consuming [hU190_50, hU1e0] by uninit_merge_off (e.ab 0) 0x190 0x50 0x1e0 (by decide)
  ipm have [hU7e8_368, hUb50a] consuming hU7e8 by uninit_split_off (e.ab 0) 0x7e8 0x368 0x7d0 (by decide)
  ipm have [hUb50_10, hUb60a] consuming hUb50a by uninit_split_off (e.ab 0) 0xb50 0x10 0x7c0 (by decide)
  ipm have [hUb60_8, hUb68] consuming hUb60a by uninit_split_off (e.ab 0) 0xb60 0x8 0x7b8 (by decide)
  cases hcf : chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation with
  | error err =>
    ipm have exists tail56, [pure htail_p, hTagNiche, hErr798, hTail56] consuming hCfRes by
      (show ChainResultOwn m.Block (e.ab 0 + 0x790#64) .full (.error err) ⊢
        ∃ₛ tail56 : List (BitVec 8),
          ⌜(e.ab 0 + 0x790#64).toNat + 0x58 ≤ 2 ^ 64 ∧ tail56.length = 56⌝ ∗
          ptsToU64 (e.ab 0 + 0x790#64) .full vecNoneNicheWord ∗
          SpqrErrorOwn (e.ab 0 + 0x798#64) .full err ∗
          ptsTo (e.ab 0 + 0x7b0#64) .full tail56 by
        dsimp only [ChainResultOwn]
        have ha798 : (e.ab 0 + 0x790#64) + 8#64 = e.ab 0 + 0x798#64 := by rw [BitVec.add_assoc]; rfl
        have ha7b0 : (e.ab 0 + 0x790#64) + 32#64 = e.ab 0 + 0x7b0#64 := by rw [BitVec.add_assoc]; rfl
        rw [ha798, ha7b0]; exact Entails.rfl)
    rcases htail_p with ⟨_, htail56⟩
    ipm have exists w16, exists w8, exists H_err, [pure hpack, hW16, hW8, hHerr] consuming hErr798 by
      (show SpqrErrorOwn (e.ab 0 + 0x798#64) .full err ⊢
        ∃ₛ (w16 : BitVec 128) (w8 : BitVec 64) (H_err : SepProp),
          ⌜∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
            (ptsTo dst .full (leBytes128 w16 ++ leBytes64 w8) ∗ H_err) ⊢ SpqrErrorOwn dst .full err⌝ ∗
          ptsTo (e.ab 0 + 0x798#64) .full (leBytes128 w16) ∗
          ptsToU64 (e.ab 0 + 0x7a8#64) .full w8 ∗ H_err by
        have ha7a8 : (e.ab 0 + 0x798#64) + 16#64 = e.ab 0 + 0x7a8#64 := by rw [BitVec.add_assoc]; rfl
        rw [← ha7a8]
        exact spqrError_split_16_8 e.hrel.reloc_err (e.ab 0 + 0x798#64) err (e.ab0_off_bnd 0x798 24 (by decide)))
    v5_ipm_do prog_steps_block
    v5_ipm_do (wp_erased_split hbr)
    · ipm update hF790 consuming hTagNiche by forget_u64 (e.ab 0 + 0x790#64) vecNoneNicheWord
      ipm update hF798 consuming hW16 by forget_q128 (e.ab 0 + 0x798#64) w16
      ipm update hF7a8 consuming hW8 by forget_u64 (e.ab 0 + 0x7a8#64) w8
      ipm update hF7b0 consuming hTail56 by forget_ptsTo htail56
      ipm update hF3c0 consuming hEsQ2 by forget_q128 (e.ab 0 + 0x3c0#64) esQ2
      ipm have hU190_240 consuming [hU190_230, hF3c0] by uninit_merge_off (e.ab 0) 0x190 0x230 0x10 (by decide)
      ipm have hU7a8 consuming [hF7a8, hF7b0] by uninit_merge_off (e.ab 0) 0x7a8 8 56 (by decide)
      ipm have hU798 consuming [hF798, hU7a8] by uninit_merge_off (e.ab 0) 0x798 16 64 (by decide)
      ipm have hU790_58 consuming [hF790, hU798] by uninit_merge_off (e.ab 0) 0x790 8 80 (by decide)
      ipm have hU790_3c0 consuming [hU790_58, hU7e8_368] by uninit_merge_off (e.ab 0) 0x790 0x58 0x368 (by decide)
      ipm have hU770_3e0 consuming [hU770a, hU790_3c0] by uninit_merge_off (e.ab 0) 0x770 0x20 0x3c0 (by decide)
      have hrecv_err := recvV1Post_chainFrom_err F K hinner hdes hfp hsr hep hcf
      rw [← hrecv_eq] at hrecv_err
      have hpa_e := hpa_err err hcf
      have hsa_e := hsa_err err hcf
      ipm have hErr8 consuming H by
        (show ptsTo (e.ab 0 + 0xb60#64) .full (leBytes64 w8) ⊢ ptsToU64 (e.ab 0 + 0xb60#64) .full w8 from Entails.rfl)
      v5_ipm_apply (v1_b89 e (curVn := statePb.versionNegotiation) (preVn := preVn) (preV1 := preV1)
        (st1 := rOut.state) (optEs := rOut.key) (err := err) (esQ2 := esQ2)
        (pa := pa1) (sa := sa1) hrecv_err hpack hdf (by omega) (by omega))
    · exfalso; simp [vecNoneNicheWord] at hbr
  | ok ch0 =>
    ipm have exists chW0, exists chBs, exists H_ch, [pure hch_p, hChW0, hChBs, hHch] consuming hCfRes by
      (show ChainResultOwn m.Block (e.ab 0 + 0x790#64) .full (.ok ch0) ⊢
        ∃ₛ (chW0 : BitVec 64) (chBs : List (BitVec 8)) (H_ch : SepProp),
          ⌜(e.ab 0 + 0x790#64).toNat + 0x58 ≤ 2 ^ 64 ∧ chW0 ≠ vecNoneNicheWord ∧ chBs.length = 80 ∧
            ∀ dst : BitVec 64, dst.toNat + 0x58 ≤ 2 ^ 64 →
              (ptsToU64 dst .full chW0 ∗ ptsTo (dst + 8#64) .full chBs ∗ H_ch) ⊢ ChainOwn m.Block dst .full ch0⌝ ∗
          ptsToU64 (e.ab 0 + 0x790#64) .full chW0 ∗ ptsTo (e.ab 0 + 0x798#64) .full chBs ∗ H_ch by
        dsimp only [ChainResultOwn]
        have ha798 : (e.ab 0 + 0x790#64) + 8#64 = e.ab 0 + 0x798#64 := by rw [BitVec.add_assoc]; rfl
        rw [← ha798]
        exact chainOwn_unpack_word0 m.Block (e.ab 0 + 0x790#64) ch0)
    rcases hch_p with ⟨_, hch_ne, hch_len, hch_repack⟩
    ipm have [hC798, hC7a8, hC7b0, hC7c0, hC7d0, hC7e0] consuming hChBs by
      (show ptsTo (e.ab 0 + 0x798#64) .full chBs ⊢
        ptsTo (e.ab 0 + 0x798#64) .full (leBytes128 (word128OfBytesLE (chBs.take 16) 0)) ∗
        ptsToU64 (e.ab 0 + 0x7a8#64) .full (word64OfBytesLE ((chBs.drop 16).take 8) 0) ∗
        ptsTo (e.ab 0 + 0x7b0#64) .full (leBytes128 (word128OfBytesLE ((chBs.drop 24).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x7c0#64) .full (leBytes128 (word128OfBytesLE ((chBs.drop 40).take 16) 0)) ∗
        ptsTo (e.ab 0 + 0x7d0#64) .full (leBytes128 (word128OfBytesLE ((chBs.drop 56).take 16) 0)) ∗
        ptsToU64 (e.ab 0 + 0x7e0#64) .full (word64OfBytesLE (chBs.drop 72) 0) by
        have hs := ptsTo_80_split (e.ab 0 + 0x798#64) chBs hch_len
        simp only [BitVec.add_assoc] at hs
        rw [hs]; exact Entails.rfl)
    v5_ipm_do prog_steps_block
    v5_ipm_do (wp_erased_split hbr)
    · exact absurd ((add_one_beq_zero_iff chW0).mp hbr) hch_ne
    · ipm update hF790 consuming hChW0 by forget_u64 (e.ab 0 + 0x790#64) chW0
      ipm update hF798 consuming hC798 by forget_q128 (e.ab 0 + 0x798#64) (word128OfBytesLE (chBs.take 16) 0)
      ipm update hF7a8 consuming hC7a8 by forget_u64 (e.ab 0 + 0x7a8#64) (word64OfBytesLE ((chBs.drop 16).take 8) 0)
      ipm have hU798 consuming [hF798, hF7a8] by uninit_merge_off (e.ab 0) 0x798 0x10 0x8 (by decide)
      ipm have hU790 consuming [hF790, hU798] by uninit_merge_off (e.ab 0) 0x790 0x8 0x18 (by decide)
      ipm have hU770_40 consuming [hU770a, hU790] by uninit_merge_off (e.ab 0) 0x770 0x20 0x20 (by decide)
      ipm have hHeap1' consuming hHeap1 by m.Heap_mono hpa1 hsa1
      ipm have hCb60 consuming H by
        (show ptsTo (e.ab 0 + 0xb60#64) .full (leBytes64 (word64OfBytesLE ((chBs.drop 16).take 8) 0)) ⊢
          ptsToU64 (e.ab 0 + 0xb60#64) .full (word64OfBytesLE ((chBs.drop 16).take 8) 0) from Entails.rfl)
      obtain ⟨hpa_rem, hpa_fin⟩ := hpa_ok ch0 hcf
      obtain ⟨hsa_rem, hsa_fin⟩ := hsa_ok ch0 hcf
      v5_ipm_apply (v1_b67 e (curVn := statePb.versionNegotiation) (preVn := preVn) (preV1 := preV1)
        (esQ2 := esQ2) (pa := pa - d.chainFromPhys statePb.chain statePb.versionNegotiation)
        (sa := sa - d.chainFromSlots statePb.chain statePb.versionNegotiation)
        hrecv_eq hinner hdes hfp hsr hep hcf hes_tag hch_len hch_repack hdf
        (by omega) (by omega) (by omega) (by omega) (by omega))

private theorem val_eq_int64_of_ty {v : Val} (h : v.ty = .int .w64) :
    ∃ x : BitVec 64, v = .int .w64 x := by
  cases v with
  | int w x => cases w <;> simp_all [Val.ty]
  | v128 _ => simp [Val.ty] at h
  | bool _ => simp [Val.ty] at h

omit [SepPersistent ctx] in
private theorem wpOps_prog_undef {e : TopApiVDecEnv F K m d} {ty : ProofLib.V4.Ty}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (h : ∀ v : Val, v.ty = ty → P ⊢ ProofLib.V4.wpOps (progArch ProofLib.Arm64.V4.arm64V4Arch .erased
      TopApiVDecBase.topApiProg (TopApiVDecBase.topApiExt F K pl m d) {} (fun o _ => onExit o))
      .erased (TopApiVDecBase.topApiExt F K pl m d) {} e.ab (fun o _ => onExit o) rest (v :: env) k) :
    P ⊢ ProofLib.V4.wpOps (progArch ProofLib.Arm64.V4.arm64V4Arch .erased
      TopApiVDecBase.topApiProg (TopApiVDecBase.topApiExt F K pl m d) {} (fun o _ => onExit o))
      .erased (TopApiVDecBase.topApiExt F K pl m d) {} e.ab (fun o _ => onExit o) (.undef ty :: rest) env k := by
  dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpOp]
  exact AtomSep.sepForall_intro fun v => AtomSep.sepImp_intro
    (AtomSep.pure_sepConj_elim_right fun hv => h v hv)

/-- `B65`: `memcpy` 896B, reassemble `StatesOwn` at `ab 0 + 0x3d0`, unpack `OptEpochSecretOwn` at
`ab 0 + 0xb30`, check `epoch ≠ 0`, and jump to `B66`. -/
private theorem v1_b65 (e : TopApiVDecEnv F K m d)
    {mp : MsgPreamble} {statePb : PqRatchetStatePB V1State} {pb : V1State}
    {sckaMsg : Message spqrPolyApi} {st0 : States spqrPolyApi (spqrAuthApi F)}
    {rOut : V1Recv spqrPolyApi (spqrAuthApi F)}
    {stW0 dropFlag preVnWord curVnWord : BitVec 64} {stBs : List (BitVec 8)} {H_st : SepProp}
    {preVn : Option VersionNegotiationPB} {preV1 : V1State} {pa sa : Nat}
    (hrecv_eq : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = recvV1Post F K mp statePb)
    (hinner : statePb.inner = some pb)
    (hdes : Message.deserialize spqrPolyApi mp.epoch mp.remaining = .ok sckaMsg)
    (hfp : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok st0)
    (hsr : st0.recv K sckaMsg = .ok rOut)
    (hst_len : stBs.length = 920)
    (hst_repack : ∀ dst : BitVec 64, dst.toNat + 0x3a0 ≤ 2 ^ 64 →
      (ptsToU64 dst .full stW0 ∗ ptsTo (dst + 8#64) .full stBs ∗ H_st) ⊢ StatesOwn m.Block dst .full rOut.state)
    (hdf : dropFlag = 0#64 ∨ dropFlag = 1#64)
    (hpa_rem : d.chainFromPhys statePb.chain statePb.versionNegotiation +
      (match chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation with
       | .ok ch0 => match rOut.key with
         | some es => d.chainAddEpochPhys ch0 es +
             (match ch0.addEpoch (spqrHkdfWith F) es with
              | .ok ch1 => d.chainRecvKeyPhys ch1 (mp.epoch - 1#64) mp.index +
                  (match SpqrApiResult.ofChainResult (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
                   | .ok (ch2, _) => d.statesIntoPbPhys rOut.state + d.chainIntoPbPhys ch2 +
                       d.encPhys (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
                   | .error _ => 0)
              | .error _ => 0)
         | none => d.chainRecvKeyPhys ch0 (mp.epoch - 1#64) mp.index +
             (match SpqrApiResult.ofChainResult (ch0.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
              | .ok (ch2, _) => d.statesIntoPbPhys rOut.state + d.chainIntoPbPhys ch2 +
                  d.encPhys (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
              | .error _ => 0)
       | .error _ => 0) ≤ pa)
    (hsa_rem : d.chainFromSlots statePb.chain statePb.versionNegotiation +
      (match chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation with
       | .ok ch0 => match rOut.key with
         | some es => d.chainAddEpochSlots ch0 es +
             (match ch0.addEpoch (spqrHkdfWith F) es with
              | .ok ch1 => d.chainRecvKeySlots ch1 (mp.epoch - 1#64) mp.index +
                  (match SpqrApiResult.ofChainResult (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
                   | .ok (ch2, _) => d.statesIntoPbSlots rOut.state + d.chainIntoPbSlots ch2 +
                       d.encSlots (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
                   | .error _ => 0)
              | .error _ => 0)
         | none => d.chainRecvKeySlots ch0 (mp.epoch - 1#64) mp.index +
             (match SpqrApiResult.ofChainResult (ch0.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
              | .ok (ch2, _) => d.statesIntoPbSlots rOut.state + d.chainIntoPbSlots ch2 +
                  d.encSlots (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
              | .error _ => 0)
       | .error _ => 0) ≤ sa)
    (hpa_fin : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤
      pa - (d.chainFromPhys statePb.chain statePb.versionNegotiation +
        (match chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation with
         | .ok ch0 => match rOut.key with
           | some es => d.chainAddEpochPhys ch0 es +
               (match ch0.addEpoch (spqrHkdfWith F) es with
                | .ok ch1 => d.chainRecvKeyPhys ch1 (mp.epoch - 1#64) mp.index +
                    (match SpqrApiResult.ofChainResult (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
                     | .ok (ch2, _) => d.statesIntoPbPhys rOut.state + d.chainIntoPbPhys ch2 +
                         d.encPhys (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
                     | .error _ => 0)
                | .error _ => 0)
           | none => d.chainRecvKeyPhys ch0 (mp.epoch - 1#64) mp.index +
               (match SpqrApiResult.ofChainResult (ch0.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
                | .ok (ch2, _) => d.statesIntoPbPhys rOut.state + d.chainIntoPbPhys ch2 +
                    d.encPhys (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
                | .error _ => 0)
         | .error _ => 0)))
    (hsa_fin : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤
      sa - (d.chainFromSlots statePb.chain statePb.versionNegotiation +
        (match chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation with
         | .ok ch0 => match rOut.key with
           | some es => d.chainAddEpochSlots ch0 es +
               (match ch0.addEpoch (spqrHkdfWith F) es with
                | .ok ch1 => d.chainRecvKeySlots ch1 (mp.epoch - 1#64) mp.index +
                    (match SpqrApiResult.ofChainResult (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
                     | .ok (ch2, _) => d.statesIntoPbSlots rOut.state + d.chainIntoPbSlots ch2 +
                         d.encSlots (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
                     | .error _ => 0)
                | .error _ => 0)
           | none => d.chainRecvKeySlots ch0 (mp.epoch - 1#64) mp.index +
               (match SpqrApiResult.ofChainResult (ch0.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
                | .ok (ch2, _) => d.statesIntoPbSlots rOut.state + d.chainIntoPbSlots ch2 +
                    d.encSlots (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
                | .error _ => 0)
         | .error _ => 0)))
    (hpa_le : pa ≤ e.physAvail) :
    (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
        OptVnWordOwn m.Block (e.ab 0 + 0x160#64) curVnWord statePb.versionNegotiation ∗
        OptChainPBOwn m.Block (e.ab 0 + 0x190#64) .full statePb.chain ∗
        ptsToUninit (e.ab 0 + 0x1e0#64) 0x590 ∗
        ptsTo (e.ab 0 + 0x770#64) .full (leBytes128 (word128OfBytesLE (stBs.take 16) 0)) ∗
        ptsToU64 (e.ab 0 + 0x780#64) .full (word64OfBytesLE ((stBs.drop 16).take 8) 0) ∗
        ptsToUninit (e.ab 0 + 0x788#64) 0x28 ∗
        ptsTo (e.ab 0 + 0x7b0#64) .full (stBs.drop 24) ∗
        OptEpochSecretOwn m.Block (e.ab 0 + 0xb30#64) .full rOut.key ∗
        ptsToUninit (e.ab 0 + 0xb50#64) 0x7d0 ∗
        H_st ∗ ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa sa) ⊢
      TopApiWP e 65 [.int .w64 e.sretPtr, .int .w64 (e.ab 0 + 4896#64),
        .int .w64 (BitVec.zeroExtend 64 mp.index), .int .w64 mp.epoch,
        .int .w64 stW0, .int .w64 (e.ab 0 + 0x790#64), .int .w64 preVnWord,
        .int .w64 (e.ab 0 + 0xef8#64), .int .w64 (e.ab 0 + 0x790#64),
        .int .w64 dropFlag] := by
  have hnp_v1 : !(recvV1Post F K mp statePb).isPanic = true := by rw [← hrecv_eq]; exact e.hno_panic
  have hep := recvV1Post_epoch_ne_zero F K hnp_v1 hinner hdes hfp hsr
  prog_enter
  ipm enter as [hFrame, hPre, hCurVn, hOptCh, hU1e0, hSt770, hSt780, hU788, hSt7b0, hOptEs,
    hUb50, hHst, hSret, hHeap]
  -- Split `0x1e0..0x770` (`0x590`) for `0x3c0` (`16`), `0x3d0` (`8`), `0x3d8` (`16`), `0x3e8` (`8`), `0x3f0` (`896`)
  ipm have [hU1e0_1e0, hU3c0a] consuming hU1e0 by uninit_split_off (e.ab 0) 0x1e0 0x1e0 0x3b0 (by decide)
  ipm have [hU3c0_10, hU3d0a] consuming hU3c0a by uninit_split_off (e.ab 0) 0x3c0 0x10 0x3a0 (by decide)
  ipm have [hU3d0_8, hU3d8a] consuming hU3d0a by uninit_split_off (e.ab 0) 0x3d0 0x8 0x398 (by decide)
  ipm have [hU3d8_10, hU3e8a] consuming hU3d8a by uninit_split_off (e.ab 0) 0x3d8 0x10 0x388 (by decide)
  ipm have [hU3e8_8, hU3f0_380] consuming hU3e8a by uninit_split_off (e.ab 0) 0x3e8 0x8 0x380 (by decide)
  v5_ipm_do prog_steps_block
  ipm have hMcPre consuming [hU3f0_380, hSt7b0] by
    (show (ptsToUninit (e.ab 0 + BitVec.ofNat 64 (0x3e8 + 0x8)) 0x380 ∗
        ptsTo (e.ab 0 + 0x7b0#64) .full (stBs.drop 24)) ⊢
      (memcpyUninitSpec .full (stBs.drop 24)).pre
        (TopApiVDecBase.topApiRegsOf [e.ab 0 + 0x3f0#64, e.ab 0 + 0x7b0#64, 0x380#64]) by
      dsimp only [memcpyUninitSpec, TopApiVDecBase.topApiRegsOf]
      rw [show (stBs.drop 24).length = 0x380 by simp [hst_len]]
      exact pure_sepConj_intro_left
        ⟨rfl, e.ab0_off_bnd 0x3f0 0x380 (by decide), e.ab0_off_bnd 0x7b0 0x380 (by decide)⟩
        Entails.rfl)
  ipm exit
  refine topApi_ext_call_gpr1 (e := e) (xs := [e.ab 0 + 0x3f0#64, e.ab 0 + 0x7b0#64, 0x380#64])
    rfl (topApiExt_memcpy (F := F) (K := K) (pl := pl) (m := m) (d := d) .full (stBs.drop 24)) rfl rfl fun _ => ?_
  ipm enter as [hMcPost,
    [_, [[[[[[[[[[[[[[[[hFrame, hPre], hCurVn], hOptCh], hSt770], hSt780], hU788], hOptEs], hUb50], hHst], hSret], hHeap], hU1e0_1e0], hU3c0_10], hU3d0_8], hU3d8_10], hU3e8_8]]]
  ipm have [hDst3f0, hSrc7b0] consuming hMcPost by
    (show (memcpyUninitSpec .full (stBs.drop 24)).post
        (TopApiVDecBase.topApiRegsOf [e.ab 0 + 0x3f0#64, e.ab 0 + 0x7b0#64, 0x380#64])
        (TopApiVDecBase.topApiRegsOf [_]) ⊢
      ptsTo (e.ab 0 + 0x3f0#64) .full (stBs.drop 24) ∗
      ptsTo (e.ab 0 + 0x7b0#64) .full (stBs.drop 24) by
      dsimp only [memcpyUninitSpec, TopApiVDecBase.topApiRegsOf, List.getD]; sep_frame)
  -- Unpack `OptEpochSecretOwn` at `0xb30`
  ipm have exists esW0, exists esW1, exists esQ2, [pure hes_tag, hEsW0, hEsW1, hEsQ2, hOptEsRes] consuming hOptEs by
    (show OptEpochSecretOwn m.Block (e.ab 0 + 0xb30#64) .full rOut.key ⊢
      ∃ₛ (esW0 esW1 : BitVec 64) (esQ2 : BitVec 128),
        ⌜esW0 = vecNoneNicheWord ↔ rOut.key = none⌝ ∗
        ptsToU64 (e.ab 0 + 0xb30#64) .full esW0 ∗
        ptsToU64 (e.ab 0 + 0xb38#64) .full esW1 ∗
        ptsTo (e.ab 0 + 0xb40#64) .full (leBytes128 esQ2) ∗
        OptEpochResidualOwn m.Block esW0 esW1 esQ2 rOut.key by
      have ha1 : (e.ab 0 + 0xb30#64) + 8#64 = e.ab 0 + 0xb38#64 := by rw [BitVec.add_assoc]; rfl
      have ha2 : (e.ab 0 + 0xb30#64) + 16#64 = e.ab 0 + 0xb40#64 := by rw [BitVec.add_assoc]; rfl
      rw [← ha1, ← ha2]
      exact optEpochSecretOwn_unpack m.Block (e.ab 0 + 0xb30#64) rOut.key)
  v5_ipm_do prog_steps_block
  v5_ipm_do (wp_erased_split h0)
  · exact absurd (beq_iff_eq.mp h0) hep
  · -- Reassemble `StatesOwn` at `0x3d0`
    have hst_pack :
        (ptsToU64 (e.ab 0 + 0x3d0#64) .full stW0 ∗
          ptsTo (e.ab 0 + 0x3d8#64) .full (leBytes128 (word128OfBytesLE (stBs.take 16) 0)) ∗
          ptsToU64 (e.ab 0 + 0x3e8#64) .full (word64OfBytesLE ((stBs.drop 16).take 8) 0) ∗
          ptsTo (e.ab 0 + 0x3f0#64) .full (stBs.drop 24) ∗ H_st) ⊢
        StatesOwn m.Block (e.ab 0 + 0x3d0#64) .full rOut.state := by
      have hs := ptsTo_920_split (e.ab 0 + 0x3d8#64) stBs hst_len
      simp only [BitVec.add_assoc] at hs
      have ha1 : (e.ab 0 + 0x3d0#64) + 8#64 = e.ab 0 + 0x3d8#64 := by rw [BitVec.add_assoc]; rfl
      refine Entails.trans ?_ (hst_repack (e.ab 0 + 0x3d0#64) (e.ab0_off_bnd 0x3d0 0x3a0 (by decide)))
      rw [ha1, hs]; sep_frame
    ipm have hSt3d0 consuming [H, H20, H21, hDst3f0, hHst] by hst_pack
    -- Forget dead `0x770..0xb50` and merge `0x770..0x1320` (`0xbb0`)
    ipm update hF770 consuming hSt770 by forget_q128 (e.ab 0 + 0x770#64) (word128OfBytesLE (stBs.take 16) 0)
    ipm update hF780 consuming hSt780 by forget_u64 (e.ab 0 + 0x780#64) (word64OfBytesLE ((stBs.drop 16).take 8) 0)
    ipm update hF7b0 consuming hSrc7b0 by forget_ptsTo (show (stBs.drop 24).length = 896 by simp [hst_len])
    ipm update hFb30 consuming hEsW0 by forget_u64 (e.ab 0 + 0xb30#64) esW0
    ipm update hFb38 consuming hEsW1 by forget_u64 (e.ab 0 + 0xb38#64) esW1
    ipm update hFb40 consuming hEsQ2 by forget_q128 (e.ab 0 + 0xb40#64) esQ2
    ipm have hUb38 consuming [hFb38, hFb40] by uninit_merge_off (e.ab 0) 0xb38 0x8 0x10 (by decide)
    ipm have hUb30_20 consuming [hFb30, hUb38] by uninit_merge_off (e.ab 0) 0xb30 0x8 0x18 (by decide)
    ipm have hUb30_7f0 consuming [hUb30_20, hUb50] by uninit_merge_off (e.ab 0) 0xb30 0x20 0x7d0 (by decide)
    ipm have hU7b0_b70 consuming [hF7b0, hUb30_7f0] by uninit_merge_off (e.ab 0) 0x7b0 0x380 0x7f0 (by decide)
    ipm have hU788_b98 consuming [hU788, hU7b0_b70] by uninit_merge_off (e.ab 0) 0x788 0x28 0xb70 (by decide)
    ipm have hU780_ba0 consuming [hF780, hU788_b98] by uninit_merge_off (e.ab 0) 0x780 0x8 0xb98 (by decide)
    ipm have hU770_bb0 consuming [hF770, hU780_ba0] by uninit_merge_off (e.ab 0) 0x770 0x10 0xba0 (by decide)
    v5_ipm_apply (v1_b66 e (curVnWord := curVnWord) (preVn := preVn) (preV1 := preV1)
      (esQ2 := esQ2) (pa := pa) (sa := sa)
      hrecv_eq hinner hdes hfp hsr hep hes_tag hdf
      (by omega) (by omega)
      (fun err hcf => by rw [hcf] at hpa_fin; dsimp only at hpa_fin; omega)
      (fun err hcf => by rw [hcf] at hsa_fin; dsimp only at hsa_fin; omega)
      (fun ch0 hcf => by rw [hcf] at hpa_rem hpa_fin; dsimp only at hpa_rem hpa_fin; exact ⟨by omega, by omega⟩)
      (fun ch0 hcf => by rw [hcf] at hsa_rem hsa_fin; dsimp only at hsa_rem hsa_fin; exact ⟨by omega, by omega⟩)
      hpa_le)

/-- `B64 -> B105` + `B82`: `memcpy` 896B, reassemble `StatesOwn` at `ab 0 + 0xef8`, invoke
`States::recv`, branch to `B82 -> B83` (err) or `B65` (ok). -/
private theorem v1_b64 (e : TopApiVDecEnv F K m d)
    {mp : MsgPreamble} {statePb : PqRatchetStatePB V1State} {pb : V1State}
    {sckaMsg : Message spqrPolyApi} {st0 : States spqrPolyApi (spqrAuthApi F)}
    {stW0 dropFlag preVnWord curVnWord : BitVec 64} {stBs : List (BitVec 8)} {H_st : SepProp}
    {preVn : Option VersionNegotiationPB} {preV1 : V1State} {pa sa : Nat}
    (hrecv_eq : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = recvV1Post F K mp statePb)
    (hinner : statePb.inner = some pb)
    (hdes : Message.deserialize spqrPolyApi mp.epoch mp.remaining = .ok sckaMsg)
    (hfp : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok st0)
    (hwf : StatesWf st0)
    (hst_len : stBs.length = 920)
    (hst_repack : ∀ dst : BitVec 64, dst.toNat + 0x3a0 ≤ 2 ^ 64 →
      (ptsToU64 dst .full stW0 ∗ ptsTo (dst + 8#64) .full stBs ∗ H_st) ⊢ StatesOwn m.Block dst .full st0)
    (hdf : dropFlag = 0#64 ∨ dropFlag = 1#64)
    (hpa_sr : d.statesRecvPhys st0 sckaMsg ≤ pa)
    (hsa_sr : d.statesRecvSlots st0 sckaMsg ≤ sa)
    (hpa_err : ∀ err, st0.recv K sckaMsg = .error (.err err) →
      e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa - d.statesRecvPhys st0 sckaMsg)
    (hsa_err : ∀ err, st0.recv K sckaMsg = .error (.err err) →
      e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa - d.statesRecvSlots st0 sckaMsg)
    (hpa_ok : ∀ rOut, st0.recv K sckaMsg = .ok rOut →
      let remP := d.chainFromPhys statePb.chain statePb.versionNegotiation +
        (match chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation with
         | .ok ch0 => match rOut.key with
           | some es => d.chainAddEpochPhys ch0 es +
               (match ch0.addEpoch (spqrHkdfWith F) es with
                | .ok ch1 => d.chainRecvKeyPhys ch1 (mp.epoch - 1#64) mp.index +
                    (match SpqrApiResult.ofChainResult (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
                     | .ok (ch2, _) => d.statesIntoPbPhys rOut.state + d.chainIntoPbPhys ch2 +
                         d.encPhys (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
                     | .error _ => 0)
                | .error _ => 0)
           | none => d.chainRecvKeyPhys ch0 (mp.epoch - 1#64) mp.index +
               (match SpqrApiResult.ofChainResult (ch0.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
                | .ok (ch2, _) => d.statesIntoPbPhys rOut.state + d.chainIntoPbPhys ch2 +
                    d.encPhys (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
                | .error _ => 0)
         | .error _ => 0)
      remP ≤ pa - d.statesRecvPhys st0 sckaMsg ∧
      e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ (pa - d.statesRecvPhys st0 sckaMsg) - remP)
    (hsa_ok : ∀ rOut, st0.recv K sckaMsg = .ok rOut →
      let remS := d.chainFromSlots statePb.chain statePb.versionNegotiation +
        (match chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation with
         | .ok ch0 => match rOut.key with
           | some es => d.chainAddEpochSlots ch0 es +
               (match ch0.addEpoch (spqrHkdfWith F) es with
                | .ok ch1 => d.chainRecvKeySlots ch1 (mp.epoch - 1#64) mp.index +
                    (match SpqrApiResult.ofChainResult (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
                     | .ok (ch2, _) => d.statesIntoPbSlots rOut.state + d.chainIntoPbSlots ch2 +
                         d.encSlots (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
                     | .error _ => 0)
                | .error _ => 0)
           | none => d.chainRecvKeySlots ch0 (mp.epoch - 1#64) mp.index +
               (match SpqrApiResult.ofChainResult (ch0.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
                | .ok (ch2, _) => d.statesIntoPbSlots rOut.state + d.chainIntoPbSlots ch2 +
                    d.encSlots (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
                | .error _ => 0)
         | .error _ => 0)
      remS ≤ sa - d.statesRecvSlots st0 sckaMsg ∧
      e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ (sa - d.statesRecvSlots st0 sckaMsg) - remS)
    (hpa_le : pa ≤ e.physAvail) :
    (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
        OptVnWordOwn m.Block (e.ab 0 + 0x160#64) curVnWord statePb.versionNegotiation ∗
        OptChainPBOwn m.Block (e.ab 0 + 0x190#64) .full statePb.chain ∗
        ptsToUninit (e.ab 0 + 0x1e0#64) 0x190 ∗
        MessageOwnCt1AckByte (e.ab 0 + 0x370#64) .full sckaMsg ∗
        ptsToUninit (e.ab 0 + 0x3a0#64) 0x7d0 ∗
        ptsTo (e.ab 0 + 0xb70#64) .full (stBs.drop 24) ∗
        ptsToUninit (e.ab 0 + 0xef0#64) 0x400 ∗
        ptsTo (e.ab 0 + 0x12f0#64) .full (leBytes128 (word128OfBytesLE (stBs.take 16) 0)) ∗
        ptsToU64 (e.ab 0 + 0x1300#64) .full (word64OfBytesLE ((stBs.drop 16).take 8) 0) ∗
        ptsToUninit (e.ab 0 + 0x1308#64) 0x18 ∗
        H_st ∗ ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa sa) ⊢
      TopApiWP e 64 [.int .w64 e.sretPtr, .int .w64 (e.ab 0 + 4896#64),
        .int .w64 (BitVec.zeroExtend 64 mp.index), .int .w64 mp.epoch,
        .int .w64 stW0, .int .w64 (e.ab 0 + 0xb50#64), .int .w64 preVnWord,
        .int .w64 dropFlag, .int .w64 (e.ab 0 + 0x790#64)] := by
  have hnp_sr : (!(st0.recv K sckaMsg).isPanic) = true := by
    have hnp_v1 : (!(recvV1Post F K mp statePb).isPanic) = true := by
      rw [← hrecv_eq]; exact e.hno_panic
    exact recvV1Post_statesRecv_not_panic F K hnp_v1 hinner hdes hfp
  prog_enter
  ipm enter as [hFrame, hPre, hCurVn, hOptCh, hU1e0, hMsg, hU3a0, hStb70, hUef0,
    hSt12f0, hSt1300, hU1308, hHst, hSret, hHeap]
  -- Split `0xef0..0x12f0` (`0x400`) to expose `0xef8..0x1298` (`0x3a0` B for `StatesOwn`)
  ipm have [hUef0_8, hUef8a] consuming hUef0 by uninit_split_off (e.ab 0) 0xef0 0x8 0x3f8 (by decide)
  ipm have [hUef8_8, hUf00a] consuming hUef8a by uninit_split_off (e.ab 0) 0xef8 0x8 0x3f0 (by decide)
  ipm have [hUf00_10, hUf10a] consuming hUf00a by uninit_split_off (e.ab 0) 0xf00 0x10 0x3e0 (by decide)
  ipm have [hUf10_8, hUf18a] consuming hUf10a by uninit_split_off (e.ab 0) 0xf10 0x8 0x3d8 (by decide)
  ipm have [hUf18_380, hU1298_58] consuming hUf18a by uninit_split_off (e.ab 0) 0xf18 0x380 0x58 (by decide)
  v5_ipm_do prog_steps_block
  ipm have hMcPre consuming [hUf18_380, hStb70] by
    (show (ptsToUninit (e.ab 0 + 0xf18#64) 0x380 ∗
        ptsTo (e.ab 0 + 0xb70#64) .full (stBs.drop 24)) ⊢
      (memcpyUninitSpec .full (stBs.drop 24)).pre
        (TopApiVDecBase.topApiRegsOf [e.ab 0 + 0xf18#64, e.ab 0 + 0xb70#64, 0x380#64]) by
      dsimp only [memcpyUninitSpec, TopApiVDecBase.topApiRegsOf]
      rw [show (stBs.drop 24).length = 0x380 by simp [hst_len]]
      exact pure_sepConj_intro_left
        ⟨rfl, e.ab0_off_bnd 0xf18 0x380 (by decide), e.ab0_off_bnd 0xb70 0x380 (by decide)⟩
        Entails.rfl)
  ipm exit
  refine topApi_ext_call_gpr1 (e := e) (xs := [e.ab 0 + 0xf18#64, e.ab 0 + 0xb70#64, 0x380#64])
    rfl (topApiExt_memcpy (F := F) (K := K) (pl := pl) (m := m) (d := d) .full (stBs.drop 24)) rfl rfl fun _ => ?_
  ipm enter as [hMcPost,
    [_, [[[[[[[[[[[[[[[[[hFrame, hPre], hCurVn], hOptCh], hU1e0], hMsg], hU3a0], hSt12f0], hSt1300], hU1308], hHst], hSret], hHeap], hUef0_8], hUef8_8], hUf00_10], hUf10_8], hU1298_58]]]
  ipm have [hDstf18, hSrcb70] consuming hMcPost by
    (show (memcpyUninitSpec .full (stBs.drop 24)).post
        (TopApiVDecBase.topApiRegsOf [e.ab 0 + 0xf18#64, e.ab 0 + 0xb70#64, 0x380#64])
        (TopApiVDecBase.topApiRegsOf [_]) ⊢
      ptsTo (e.ab 0 + 0xf18#64) .full (stBs.drop 24) ∗
      ptsTo (e.ab 0 + 0xb70#64) .full (stBs.drop 24) by
      dsimp only [memcpyUninitSpec, TopApiVDecBase.topApiRegsOf, List.getD]; sep_frame)
  -- `prog_steps_block` steps `br 105`, enters `B105`, steps `3 undef`s and `0xef8..0xf18` stores up to `States::recv`
  v5_ipm_do prog_steps_block
  -- Reassemble `StatesOwn` at `0xef8`
  have hst_pack :
      (ptsToU64 (e.ab 0 + 0xef8#64) .full stW0 ∗
        ptsTo (e.ab 0 + 0xf00#64) .full (leBytes128 (word128OfBytesLE (stBs.take 16) 0)) ∗
        ptsToU64 (e.ab 0 + 0xf10#64) .full (word64OfBytesLE ((stBs.drop 16).take 8) 0) ∗
        ptsTo (e.ab 0 + 0xf18#64) .full (stBs.drop 24) ∗ H_st) ⊢
      StatesOwn m.Block (e.ab 0 + 0xef8#64) .full st0 := by
    have hs := ptsTo_920_split (e.ab 0 + 0xf00#64) stBs hst_len
    simp only [BitVec.add_assoc] at hs
    have ha1 : (e.ab 0 + 0xef8#64) + 8#64 = e.ab 0 + 0xf00#64 := by rw [BitVec.add_assoc]; rfl
    refine Entails.trans ?_ (hst_repack (e.ab 0 + 0xef8#64) (e.ab0_off_bnd 0xef8 0x3a0 (by decide)))
    rw [ha1, hs]; sep_frame
  ipm have hStef8 consuming [H11, H1, H, hDstf18, hHst] by hst_pack
  -- Forget dead `0xb70..0xef0` and `0x12f0..0x1308`
  ipm update hFb70 consuming hSrcb70 by forget_ptsTo (show (stBs.drop 24).length = 896 by simp [hst_len])
  ipm update hF12f0 consuming hSt12f0 by forget_q128 (e.ab 0 + 0x12f0#64) (word128OfBytesLE (stBs.take 16) 0)
  ipm update hF1300 consuming hSt1300 by forget_u64 (e.ab 0 + 0x1300#64) (word64OfBytesLE ((stBs.drop 16).take 8) 0)
  -- Split `0x3a0..0xb70` (`0x7d0`) to expose `0x770` (`16`), `0x780` (`8`), `0x790` (`0x3c0` for `States::recv`)
  ipm have [hU3a0_3d0, hU770a] consuming hU3a0 by uninit_split_off (e.ab 0) 0x3a0 0x3d0 0x400 (by decide)
  ipm have [hU770_10, hU780a] consuming hU770a by uninit_split_off (e.ab 0) 0x770 0x10 0x3f0 (by decide)
  ipm have [hU780_8, hU788a] consuming hU780a by uninit_split_off (e.ab 0) 0x780 0x8 0x3e8 (by decide)
  ipm have [hU788_8, hU790a] consuming hU788a by uninit_split_off (e.ab 0) 0x788 0x8 0x3e0 (by decide)
  ipm have [hU790_3c0, hUb50_20] consuming hU790a by uninit_split_off (e.ab 0) 0x790 0x3c0 0x20 (by decide)
  v5_ipm_do (prog_ext_call! (topApiExt_statesRecv (F := F) (K := K) (pl := pl) (m := m) (d := d)
    (e.ab 0 + 0x790#64) (e.ab 0 + 0xef8#64) (e.ab 0 + 0x370#64) .full st0 sckaMsg pa sa hwf) => _)
  · exact ⟨rfl, rfl, rfl,
      e.ab0_off_nz 0x790 (by decide), e.ab0_off_al8 0x790 (by decide) (by decide), e.ab0_off_bnd 0x790 0x3c0 (by decide),
      e.ab0_off_nz 0xef8 (by decide), e.ab0_off_al8 0xef8 (by decide) (by decide), e.ab0_off_bnd 0xef8 0x3a0 (by decide),
      e.ab0_off_nz 0x370 (by decide), e.ab0_off_al8 0x370 (by decide) (by decide), e.ab0_off_bnd 0x370 0x30 (by decide),
      hnp_sr, hpa_sr, hsa_sr⟩
  ipm have exists pa1, exists sa1, [pure hp1, hSrRes, hUef8_3a0, hMsg', hHeap1, _] from hyp H
  rcases hp1 with ⟨hpa1, hsa1⟩
  -- Forget `MessageOwn` at `0x370`, merge `0x1e0..0x770` (`0x590`) and `0xb50..0x1320` (`0x7d0`)
  ipm update hU370_30 consuming hMsg' by messageOwn_to_uninit (e.ab 0 + 0x370#64) sckaMsg
  ipm have hU370_400 consuming [hU370_30, hU3a0_3d0] by uninit_merge_off (e.ab 0) 0x370 0x30 0x3d0 (by decide)
  ipm have hU1e0_590 consuming [hU1e0, hU370_400] by uninit_merge_off (e.ab 0) 0x1e0 0x190 0x400 (by decide)
  ipm have hU1300_20 consuming [hF1300, hU1308] by uninit_merge_off (e.ab 0) 0x1300 0x8 0x18 (by decide)
  ipm have hU12f0_30 consuming [hF12f0, hU1300_20] by uninit_merge_off (e.ab 0) 0x12f0 0x10 0x20 (by decide)
  ipm have hU1298_88 consuming [hU1298_58, hU12f0_30] by uninit_merge_off (e.ab 0) 0x1298 0x58 0x30 (by decide)
  ipm have hUef8_428 consuming [hUef8_3a0, hU1298_88] by uninit_merge_off (e.ab 0) 0xef8 0x3a0 0x88 (by decide)
  ipm have hUef0_430 consuming [hUef0_8, hUef8_428] by uninit_merge_off (e.ab 0) 0xef0 0x8 0x428 (by decide)
  ipm have hUb70_7b0 consuming [hFb70, hUef0_430] by uninit_merge_off (e.ab 0) 0xb70 0x380 0x430 (by decide)
  ipm have hUb50_7d0 consuming [hUb50_20, hUb70_7b0] by uninit_merge_off (e.ab 0) 0xb50 0x20 0x7b0 (by decide)
  cases hsr : st0.recv K sckaMsg with
  | error e1 =>
    cases e1 with
    | panic p => rw [hsr] at hnp_sr; exact Bool.noConfusion hnp_sr
    | err err =>
      ipm have exists tail928, [pure htail_p, hTagNiche, hErr798, hTail928] consuming hSrRes by
        (show StatesRecvResultOwn m.Block (e.ab 0 + 0x790#64) .full (.error (.err err)) ⊢
          ∃ₛ tail928 : List (BitVec 8),
            ⌜(e.ab 0 + 0x790#64).toNat + 0x3c0 ≤ 2 ^ 64 ∧ tail928.length = 928⌝ ∗
            ptsToU64 (e.ab 0 + 0x790#64) .full vecNoneNicheWord ∗
            SpqrErrorOwn (e.ab 0 + 0x798#64) .full err ∗
            ptsTo (e.ab 0 + 0x7b0#64) .full tail928 by
          dsimp only [StatesRecvResultOwn]
          have ha798 : (e.ab 0 + 0x790#64) + 8#64 = e.ab 0 + 0x798#64 := by rw [BitVec.add_assoc]; rfl
          have ha7b0 : (e.ab 0 + 0x790#64) + 32#64 = e.ab 0 + 0x7b0#64 := by rw [BitVec.add_assoc]; rfl
          rw [ha798, ha7b0]; exact Entails.rfl)
      rcases htail_p with ⟨_, htail928⟩
      ipm have exists w16, exists w8, exists H_err, [pure hpack, hW16, hW8, hHerr] consuming hErr798 by
        (show SpqrErrorOwn (e.ab 0 + 0x798#64) .full err ⊢
          ∃ₛ (w16 : BitVec 128) (w8 : BitVec 64) (H_err : SepProp),
            ⌜∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
              (ptsTo dst .full (leBytes128 w16 ++ leBytes64 w8) ∗ H_err) ⊢ SpqrErrorOwn dst .full err⌝ ∗
            ptsTo (e.ab 0 + 0x798#64) .full (leBytes128 w16) ∗
            ptsToU64 (e.ab 0 + 0x7a8#64) .full w8 ∗ H_err by
          have ha7a8 : (e.ab 0 + 0x798#64) + 16#64 = e.ab 0 + 0x7a8#64 := by rw [BitVec.add_assoc]; rfl
          rw [← ha7a8]
          exact spqrError_split_16_8 e.hrel.reloc_err (e.ab 0 + 0x798#64) err (e.ab0_off_bnd 0x798 24 (by decide)))
      v5_ipm_do prog_steps_block
      v5_ipm_do (wp_erased_split hbr)
      · -- `B82` -> `cleanup_b83`
        ipm have hSpill770 consuming H15 by Entails.rfl
        ipm have hSpill780 consuming H by Entails.rfl
        v5_ipm_do prog_enter
        ipm have [hSret0, hSret8] consuming hSret by uninit_split e.sretPtr 0x8 0x28 (by decide)
        v5_ipm_do prog_steps_block
        -- Forget `0x770..0xb50` and merge `0x1e0..0x1320` (`0x1140`)
        ipm update hF770 consuming hSpill770 by forget_q128 (e.ab 0 + 0x770#64) w16
        ipm update hF780 consuming hSpill780 by forget_u64 (e.ab 0 + 0x780#64) w8
        ipm update hF790 consuming hTagNiche by forget_u64 (e.ab 0 + 0x790#64) vecNoneNicheWord
        ipm update hF798 consuming hW16 by forget_q128 (e.ab 0 + 0x798#64) w16
        ipm update hF7a8 consuming hW8 by forget_u64 (e.ab 0 + 0x7a8#64) w8
        ipm update hF7b0 consuming hTail928 by forget_ptsTo htail928
        ipm have hU7a8 consuming [hF7a8, hF7b0] by uninit_merge_off (e.ab 0) 0x7a8 8 928 (by decide)
        ipm have hU798 consuming [hF798, hU7a8] by uninit_merge_off (e.ab 0) 0x798 16 936 (by decide)
        ipm have hU790 consuming [hF790, hU798] by uninit_merge_off (e.ab 0) 0x790 8 952 (by decide)
        ipm have hU788_a consuming [hU788_8, hU790] by uninit_merge_off (e.ab 0) 0x788 8 960 (by decide)
        ipm have hU780_a consuming [hF780, hU788_a] by uninit_merge_off (e.ab 0) 0x780 8 968 (by decide)
        ipm have hU770_3e0 consuming [hF770, hU780_a] by uninit_merge_off (e.ab 0) 0x770 16 976 (by decide)
        ipm have hU770_bb0 consuming [hU770_3e0, hUb50_7d0] by uninit_merge_off (e.ab 0) 0x770 0x3e0 0x7d0 (by decide)
        ipm have hU1e0_all consuming [hU1e0_590, hU770_bb0] by uninit_merge_off (e.ab 0) 0x1e0 0x590 0xbb0 (by decide)
        have hrecv_err := recvV1Post_statesRecv_err F K hinner hdes hfp hsr
        rw [← hrecv_eq] at hrecv_err
        have hpa_e := hpa_err err hsr
        have hsa_e := hsa_err err hsr
        have hdrop_eq : BitVec.zeroExtend 64 (BitVec.truncate 32 dropFlag) = dropFlag :=
          zext32_trunc32_of_bool01 hdf
        v5_ipm_do (rw [hdrop_eq])
        v5_ipm_apply (cleanup_b83 e (curVnWord := curVnWord) (curVn := statePb.versionNegotiation)
          (curCh := statePb.chain) (preVn := preVn) (preV1 := preV1) (pa := pa1) (sa := sa1)
          hrecv_err hpack (by omega) (by omega))
      · exfalso; simp [vecNoneNicheWord] at hbr
  | ok rOut =>
    ipm have [hSt790, hOptEsb30] consuming hSrRes by
      (show StatesRecvResultOwn m.Block (e.ab 0 + 0x790#64) .full (.ok rOut) ⊢
        StatesOwn m.Block (e.ab 0 + 0x790#64) .full rOut.state ∗
        OptEpochSecretOwn m.Block (e.ab 0 + 0xb30#64) .full rOut.key by
        dsimp only [StatesRecvResultOwn]
        have hab30 : (e.ab 0 + 0x790#64) + 0x3a0#64 = e.ab 0 + 0xb30#64 := by rw [BitVec.add_assoc]; rfl
        rw [hab30]; exact Entails.rfl)
    ipm have exists stW1, exists stBs1, exists H_st1, [pure hst1_p, hStW1, hStBs1, hHst1] consuming hSt790 by
      (show StatesOwn m.Block (e.ab 0 + 0x790#64) .full rOut.state ⊢
        ∃ₛ (stW1 : BitVec 64) (stBs1 : List (BitVec 8)) (H_st1 : SepProp),
          ⌜(e.ab 0 + 0x790#64).toNat + 0x3a0 ≤ 2 ^ 64 ∧ stW1 ≠ vecNoneNicheWord ∧ stBs1.length = 920 ∧
            ∀ dst : BitVec 64, dst.toNat + 0x3a0 ≤ 2 ^ 64 →
              (ptsToU64 dst .full stW1 ∗ ptsTo (dst + 8#64) .full stBs1 ∗ H_st1) ⊢ StatesOwn m.Block dst .full rOut.state⌝ ∗
          ptsToU64 (e.ab 0 + 0x790#64) .full stW1 ∗ ptsTo (e.ab 0 + 0x798#64) .full stBs1 ∗ H_st1 by
        have ha798 : (e.ab 0 + 0x790#64) + 8#64 = e.ab 0 + 0x798#64 := by rw [BitVec.add_assoc]; rfl
        rw [← ha798]
        exact statesOwn_unpack_word0 m.Block (e.ab 0 + 0x790#64) rOut.state)
    rcases hst1_p with ⟨_, hst1_ne, hst1_len, hst1_repack⟩
    ipm have [hS798, hS7a8, hS7b0] consuming hStBs1 by
      (show ptsTo (e.ab 0 + 0x798#64) .full stBs1 ⊢
        ptsTo (e.ab 0 + 0x798#64) .full (leBytes128 (word128OfBytesLE (stBs1.take 16) 0)) ∗
        ptsToU64 (e.ab 0 + 0x7a8#64) .full (word64OfBytesLE ((stBs1.drop 16).take 8) 0) ∗
        ptsTo (e.ab 0 + 0x7b0#64) .full (stBs1.drop 24) by
        have hs := ptsTo_920_split (e.ab 0 + 0x798#64) stBs1 hst1_len
        simp only [BitVec.add_assoc] at hs
        rw [hs]; exact Entails.rfl)
    v5_ipm_do prog_steps_block
    v5_ipm_do (wp_erased_split hbr)
    · exact absurd ((add_one_beq_zero_iff stW1).mp hbr) hst1_ne
    · -- Forget `0x790..0x7b0` and merge `0x788..0x7b0` (`0x28`)
      ipm update hF790 consuming hStW1 by forget_u64 (e.ab 0 + 0x790#64) stW1
      ipm update hF798 consuming hS798 by forget_q128 (e.ab 0 + 0x798#64) (word128OfBytesLE (stBs1.take 16) 0)
      ipm update hF7a8 consuming hS7a8 by forget_u64 (e.ab 0 + 0x7a8#64) (word64OfBytesLE ((stBs1.drop 16).take 8) 0)
      ipm have hU798 consuming [hF798, hF7a8] by uninit_merge_off (e.ab 0) 0x798 0x10 0x8 (by decide)
      ipm have hU790 consuming [hF790, hU798] by uninit_merge_off (e.ab 0) 0x790 0x8 0x18 (by decide)
      ipm have hU788_28 consuming [hU788_8, hU790] by uninit_merge_off (e.ab 0) 0x788 0x8 0x20 (by decide)
      ipm have hHeap1' consuming hHeap1 by m.Heap_mono hpa1 hsa1
      ipm have hSt780' consuming H by
        (show ptsTo (e.ab 0 + 0x780#64) .full (leBytes64 (word64OfBytesLE ((stBs1.drop 16).take 8) 0)) ⊢
          ptsToU64 (e.ab 0 + 0x780#64) .full (word64OfBytesLE ((stBs1.drop 16).take 8) 0) from Entails.rfl)
      obtain ⟨hpa_rem, hpa_fin⟩ := hpa_ok rOut hsr
      obtain ⟨hsa_rem, hsa_fin⟩ := hsa_ok rOut hsr
      have hdrop_eq : BitVec.zeroExtend 64 (BitVec.truncate 32 dropFlag) = dropFlag :=
        zext32_trunc32_of_bool01 hdf
      v5_ipm_do (rw [hdrop_eq])
      v5_ipm_apply (v1_b65 e (curVnWord := curVnWord) (preVn := preVn) (preV1 := preV1)
        (pa := pa - d.statesRecvPhys st0 sckaMsg) (sa := sa - d.statesRecvSlots st0 sckaMsg)
        hrecv_eq hinner hdes hfp hsr hst1_len hst1_repack hdf
        (by omega) (by omega) (by omega) (by omega) (by omega))

/-- `B63` + `B75`: relocate `MessageOwnCt1AckByte` from `ab 0 + 0x790` to `ab 0 + 0x370`, invoke
`States::from_pb`, branch to `B75 -> B83` (err) or `B64` (ok). -/
private theorem v1_b63_blk (e : TopApiVDecEnv F K m d)
    {mp : MsgPreamble} {statePb : PqRatchetStatePB V1State} {pb : V1State}
    {sckaMsg : Message spqrPolyApi}
    {tag : BitVec 8} {tail39 : List (BitVec 8)}
    {r1 dropFlag preVnWord curVnWord : BitVec 64}
    {preVn : Option VersionNegotiationPB} {preV1 : V1State} {pa sa : Nat}
    (hrecv_eq : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = recvV1Post F K mp statePb)
    (hinner : statePb.inner = some pb)
    (hdes : Message.deserialize spqrPolyApi mp.epoch mp.remaining = .ok sckaMsg)
    (htail39 : tail39.length = 39)
    (hmsg_repack : ∀ dst : BitVec 64, dst.toNat + 0x30 ≤ 2 ^ 64 →
      (ptsToU64 dst .full sckaMsg.epoch ∗ ptsToU8 (dst + 8#64) .full tag ∗
        ptsTo (dst + 9#64) .full tail39) ⊢ MessageOwnCt1AckByte dst .full sckaMsg)
    (hdf : dropFlag = 0#64 ∨ dropFlag = 1#64)
    (hpa_fp : d.statesFromPbPhys pb ≤ pa)
    (hsa_fp : d.statesFromPbSlots pb ≤ sa)
    (hpa_err : ∀ err, States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err) →
      e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa - d.statesFromPbPhys pb)
    (hsa_err : ∀ err, States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err err) →
      e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa - d.statesFromPbSlots pb)
    (hpa_ok : ∀ st0, States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok st0 →
      let remP := d.statesRecvPhys st0 sckaMsg +
        (match st0.recv K sckaMsg with
         | .ok rOut => d.chainFromPhys statePb.chain statePb.versionNegotiation +
             (match chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation with
              | .ok ch0 => match rOut.key with
                | some es => d.chainAddEpochPhys ch0 es +
                    (match ch0.addEpoch (spqrHkdfWith F) es with
                     | .ok ch1 => d.chainRecvKeyPhys ch1 (mp.epoch - 1#64) mp.index +
                         (match SpqrApiResult.ofChainResult (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
                          | .ok (ch2, _) => d.statesIntoPbPhys rOut.state + d.chainIntoPbPhys ch2 +
                              d.encPhys (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
                          | .error _ => 0)
                     | .error _ => 0)
                | none => d.chainRecvKeyPhys ch0 (mp.epoch - 1#64) mp.index +
                    (match SpqrApiResult.ofChainResult (ch0.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
                     | .ok (ch2, _) => d.statesIntoPbPhys rOut.state + d.chainIntoPbPhys ch2 +
                         d.encPhys (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
                     | .error _ => 0)
              | .error _ => 0)
         | .error _ => 0)
      remP ≤ pa - d.statesFromPbPhys pb ∧
      e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ (pa - d.statesFromPbPhys pb) - remP)
    (hsa_ok : ∀ st0, States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok st0 →
      let remS := d.statesRecvSlots st0 sckaMsg +
        (match st0.recv K sckaMsg with
         | .ok rOut => d.chainFromSlots statePb.chain statePb.versionNegotiation +
             (match chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation with
              | .ok ch0 => match rOut.key with
                | some es => d.chainAddEpochSlots ch0 es +
                    (match ch0.addEpoch (spqrHkdfWith F) es with
                     | .ok ch1 => d.chainRecvKeySlots ch1 (mp.epoch - 1#64) mp.index +
                         (match SpqrApiResult.ofChainResult (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
                          | .ok (ch2, _) => d.statesIntoPbSlots rOut.state + d.chainIntoPbSlots ch2 +
                              d.encSlots (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
                          | .error _ => 0)
                     | .error _ => 0)
                | none => d.chainRecvKeySlots ch0 (mp.epoch - 1#64) mp.index +
                    (match SpqrApiResult.ofChainResult (ch0.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
                     | .ok (ch2, _) => d.statesIntoPbSlots rOut.state + d.chainIntoPbSlots ch2 +
                         d.encSlots (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
                     | .error _ => 0)
              | .error _ => 0)
         | .error _ => 0)
      remS ≤ sa - d.statesFromPbSlots pb ∧
      e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ (sa - d.statesFromPbSlots pb) - remS)
    (hpa_le : pa ≤ e.physAvail) :
    (e.frame ∗ PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
        OptVnWordOwn m.Block (e.ab 0 + 0x160#64) curVnWord statePb.versionNegotiation ∗
        OptChainPBOwn m.Block (e.ab 0 + 0x190#64) .full statePb.chain ∗
        V1StatePBOwn m.Block (e.ab 0 + 0x1e0#64) .full pb ∗
        ptsToUninit (e.ab 0 + 0x2c0#64) 0x4d0 ∗
        ptsToU64 (e.ab 0 + 0x790#64) .full sckaMsg.epoch ∗
        ptsToU8 (e.ab 0 + 0x798#64) .full tag ∗
        ptsTo (e.ab 0 + 0x799#64) .full tail39 ∗
        ptsToUninit (e.ab 0 + 0x7c0#64) 0xb60 ∗
        ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa sa) ⊢
      TopApiWP e 63 [.int .w64 (BitVec.zeroExtend 64 tag), .int .w64 r1, .int .w64 e.sretPtr,
        .int .w64 (e.ab 0 + 4896#64), .int .w64 (BitVec.zeroExtend 64 mp.index),
        .int .w64 mp.epoch, .int .w64 (e.ab 0 + 0x160#64), .int .w64 preVnWord,
        .int .w64 dropFlag, .int .w64 (e.ab 0 + 0x790#64)] := by
  have hnp_v1 : !(recvV1Post F K mp statePb).isPanic = true := by rw [← hrecv_eq]; exact e.hno_panic
  have hnp_fp := recvV1Post_fromPb_not_panic F K hnp_v1 hinner hdes
  -- Decompose 39-byte `tail39` into opaque `t0 (15) ++ b15 (1) ++ t1 (15) ++ t2 (8)`
  obtain ⟨t0, ht0_def⟩ : ∃ x, x = tail39.take 15 := ⟨_, rfl⟩
  obtain ⟨b15, hb15_def⟩ : ∃ x, x = (tail39.drop 15).take 1 := ⟨_, rfl⟩
  obtain ⟨t1, ht1_def⟩ : ∃ x, x = (tail39.drop 16).take 15 := ⟨_, rfl⟩
  obtain ⟨t2, ht2_def⟩ : ∃ x, x = tail39.drop 31 := ⟨_, rfl⟩
  have ht0 : t0.length = 15 := by rw [ht0_def]; simp [htail39]
  have hb15 : b15.length = 1 := by rw [hb15_def]; simp [htail39]
  have ht1 : t1.length = 15 := by rw [ht1_def]; simp [htail39]
  have ht2 : t2.length = 8 := by rw [ht2_def]; simp [htail39]
  have htail_eq : tail39 = t0 ++ b15 ++ t1 ++ t2 := by
    rw [ht0_def, hb15_def, ht1_def, ht2_def]
    have h1 : (tail39.drop 16).take 15 ++ tail39.drop 31 = tail39.drop 16 := by
      have := List.take_append_drop 15 (tail39.drop 16); simp only [List.drop_drop] at this; exact this
    have h2 : (tail39.drop 15).take 1 ++ tail39.drop 16 = tail39.drop 15 := by
      have := List.take_append_drop 1 (tail39.drop 15); simp only [List.drop_drop] at this; exact this
    rw [List.append_assoc, List.append_assoc, h1, h2, List.take_append_drop]
  obtain ⟨w10, hw10_def⟩ : ∃ x, x = word128OfBytesLE (b15 ++ t1) 0 := ⟨_, rfl⟩
  obtain ⟨w14, hw14_def⟩ : ∃ x, x = word128OfBytesLE (t0 ++ b15) 0 := ⟨_, rfl⟩
  obtain ⟨w22, hw22_def⟩ : ∃ x, x = word64OfBytesLE t2 0 := ⟨_, rfl⟩
  have hw10 : leBytes128 w10 = b15 ++ t1 := by
    rw [hw10_def, leBytes128_word128OfBytesLE (by simp [hb15, ht1]), List.drop_zero,
      List.take_of_length_le (by simp [hb15, ht1])]
  have hw14 : leBytes128 w14 = t0 ++ b15 := by
    rw [hw14_def, leBytes128_word128OfBytesLE (by simp [ht0, hb15]), List.drop_zero,
      List.take_of_length_le (by simp [ht0, hb15])]
  have hw22 : leBytes64 w22 = t2 := by
    rw [hw22_def, leBytes64_word64OfBytesLE (by omega), List.drop_zero,
      List.take_of_length_le (by omega)]
  prog_enter
  refine wpOps_prog_undef (e := e) fun u0 hu0 => wpOps_prog_undef (e := e) fun u1 hu1 =>
    wpOps_prog_undef (e := e) fun u2 hu2 => wpOps_prog_undef (e := e) fun u3 hu3 =>
    wpOps_prog_undef (e := e) fun u4 hu4 => wpOps_prog_undef (e := e) fun _ _ =>
    wpOps_prog_undef (e := e) fun _ _ => wpOps_prog_undef (e := e) fun _ _ => ?_
  obtain ⟨_, rfl⟩ := val_eq_int64_of_ty hu0
  obtain ⟨_, rfl⟩ := val_eq_int64_of_ty hu1
  obtain ⟨_, rfl⟩ := val_eq_int64_of_ty hu2
  obtain ⟨_, rfl⟩ := val_eq_int64_of_ty hu3
  obtain ⟨_, rfl⟩ := val_eq_int64_of_ty hu4
  ipm enter as [hFrame, hPre, hCurVn, hOptCh, hV1Pb, hU2c0, hMsgEp, hMsgTag, hTail39,
    hU7c0, hSret, hHeap]
  -- Split `0x2c0..0x790` (`0x4d0`) for dst `0x370..0x3a0` and temp spill `0x3a0..0x3bf`
  ipm have [hU2c0_b0, hU370a] consuming hU2c0 by uninit_split_off (e.ab 0) 0x2c0 0xb0 0x420 (by decide)
  ipm have [hU370_8, hU378a] consuming hU370a by uninit_split_off (e.ab 0) 0x370 0x8 0x418 (by decide)
  ipm have [hU378_1, hU379a] consuming hU378a by uninit_split_off (e.ab 0) 0x378 0x1 0x417 (by decide)
  ipm have [hU379_10, hU389a] consuming hU379a by uninit_split_off (e.ab 0) 0x379 0x10 0x407 (by decide)
  ipm have [hU389_f, hU398a] consuming hU389a by uninit_split_off (e.ab 0) 0x389 0xf 0x3f8 (by decide)
  ipm have [hU398_8, hU3a0a] consuming hU398a by uninit_split_off (e.ab 0) 0x398 0x8 0x3f0 (by decide)
  ipm have [hU3a0_f, hU3afa] consuming hU3a0a by uninit_split_off (e.ab 0) 0x3a0 0xf 0x3e1 (by decide)
  ipm have [hU3af_10, hU3bf] consuming hU3afa by uninit_split_off (e.ab 0) 0x3af 0x10 0x3d1 (by decide)
  -- Expose `0x7a8` (`b15 ++ t1`) for first `load.w128`
  ipm have [hSrc799_t0, hSrc7a8_w10, hSrc7b8_w22] consuming hTail39 by
    (show ptsTo (e.ab 0 + 0x799#64) .full tail39 ⊢
      ptsTo (e.ab 0 + 0x799#64) .full t0 ∗
      ptsTo (e.ab 0 + 0x7a8#64) .full (leBytes128 w10) ∗
      ptsToU64 (e.ab 0 + 0x7b8#64) .full w22 by
      rw [htail_eq, show t0 ++ b15 ++ t1 ++ t2 = t0 ++ ((b15 ++ t1) ++ t2) by simp [List.append_assoc],
        ptsTo_append (by simp [ht0, hb15, ht1, ht2]),
        ptsTo_append (by simp [hb15, ht1, ht2]),
        ht0, show (b15 ++ t1).length = 16 by simp [hb15, ht1],
        ← hw10, ← hw22]
      unfold ptsToU64; simp only [BitVec.add_assoc]; exact Entails.rfl)
  -- Step `const 0x18`, `add`, `load.w128(0x7a8)` (`w10`)
  v5_ipm_do (prog_steps_block 2)
  -- Reassociate `0x799..0x7b8` to expose `0x799` (`w14`)
  ipm have [hSrc799_w14, hSrc7a9_t1] consuming [hSrc799_t0, hSrc7a8_w10] by
    (show (ptsTo (e.ab 0 + 0x799#64) .full t0 ∗ ptsTo (e.ab 0 + 0x7a8#64) .full (leBytes128 w10)) ⊢
      ptsTo (e.ab 0 + 0x799#64) .full (leBytes128 w14) ∗ ptsTo (e.ab 0 + 0x7a9#64) .full t1 by
      rw [hw10, hw14, ptsTo_append (by simp [hb15, ht1]), ptsTo_append (by simp [ht0, hb15]), ht0, hb15]
      simp only [BitVec.add_assoc, sepConj_assoc]; exact Entails.rfl)
  -- Step `load.w128(0x799)`, `store.w8(0x378)`, `load.w64(0x7b8)`, `store.w128(0x3af, w10)`, `load.w64(0x790)` + allocas up to `store.w128(0x3a0)`
  v5_ipm_do (prog_steps_block 11)
  ipm have h378_tag consuming H1 by
    (show ptsTo (e.ab 0 + 0x378#64) .full [tag] ⊢ ptsToU8 (e.ab 0 + 0x378#64) .full tag from Entails.rfl)
  -- Prepare overlapping `store.w128(0x3a0, w14)` over `0x3a0..0x3af` (15B uninit) + `0x3af` (1B of `w10`)
  ipm have [h3af_b15, h3b0_t1] consuming H by
    (show ptsTo (e.ab 0 + 0x3af#64) .full (leBytes128 w10) ⊢
      ptsTo (e.ab 0 + 0x3af#64) .full b15 ∗ ptsTo (e.ab 0 + 0x3b0#64) .full t1 by
      rw [hw10, ptsTo_append (by simp [hb15, ht1]), hb15]
      rw [show e.ab 0 + 0x3af#64 + BitVec.ofNat 64 1 = e.ab 0 + 0x3b0#64 by rw [BitVec.add_assoc]; rfl]
      exact Entails.rfl)
  ipm update hU3af_1 consuming h3af_b15 by forget_ptsTo hb15
  ipm have hU3a0_10 consuming [hU3a0_f, hU3af_1] by uninit_merge_off (e.ab 0) 0x3a0 0xf 0x1 (by decide)
  -- Step `store.w128(0x3a0, w14)` and `load.w128(0x3a0)` (`w14`)
  v5_ipm_do (prog_steps_block 3)
  -- Reassociate `0x3a0..0x3bf` (`w14` + `t1`) to expose `0x3af` (`w10`)
  ipm have [h3a0_t0, h3af_w10] consuming [H, h3b0_t1] by
    (show (ptsTo (e.ab 0 + 0x3a0#64) .full (leBytes128 w14) ∗ ptsTo (e.ab 0 + 0x3b0#64) .full t1) ⊢
      ptsTo (e.ab 0 + 0x3a0#64) .full t0 ∗ ptsTo (e.ab 0 + 0x3af#64) .full (leBytes128 w10) by
      rw [hw14, hw10, ptsTo_append (by simp [ht0, hb15]), ptsTo_append (by simp [hb15, ht1]), ht0, hb15]
      simp only [BitVec.add_assoc, sepConj_assoc]; exact Entails.rfl)
  -- Step `load.w128(0x3af)` (`w10`), `store.w64(0x398, w22)`, `store.w64(0x370, epoch)`, `store.w128(0x379, w14)` + pure addr up to `store.w128(0x388)`
  v5_ipm_do (prog_steps_block 9)
  -- Prepare overlapping `store.w128(0x388, w10)` over `0x388` (byte 15 of `w14`) + `0x389..0x398` (15B uninit)
  ipm have [h379_t0, h388_b15] consuming H by
    (show ptsTo (e.ab 0 + 0x379#64) .full (leBytes128 w14) ⊢
      ptsTo (e.ab 0 + 0x379#64) .full t0 ∗ ptsTo (e.ab 0 + 0x388#64) .full b15 by
      rw [hw14, ptsTo_append (by simp [ht0, hb15]), ht0]
      rw [show e.ab 0 + 0x379#64 + BitVec.ofNat 64 15 = e.ab 0 + 0x388#64 by rw [BitVec.add_assoc]; rfl]
      exact Entails.rfl)
  ipm update hU388_1 consuming h388_b15 by forget_ptsTo hb15
  ipm have hU388_10 consuming [hU388_1, hU389_f] by uninit_merge_off (e.ab 0) 0x388 0x1 0xf (by decide)
  -- Step `store.w128(0x388, w10)` up to `call sym=16 cc=9` (`States::from_pb`)
  v5_ipm_do prog_steps_block
  -- Pack `MessageOwnCt1AckByte` at `0x370`
  have hmsg_pack :
      (ptsToU64 (e.ab 0 + 0x370#64) .full sckaMsg.epoch ∗
        ptsToU8 (e.ab 0 + 0x378#64) .full tag ∗
        ptsTo (e.ab 0 + 0x379#64) .full t0 ∗
        ptsTo (e.ab 0 + 0x388#64) .full (leBytes128 w10) ∗
        ptsToU64 (e.ab 0 + 0x398#64) .full w22) ⊢
      MessageOwnCt1AckByte (e.ab 0 + 0x370#64) .full sckaMsg := by
    have hjoin :
        (ptsTo (e.ab 0 + 0x379#64) .full t0 ∗ ptsTo (e.ab 0 + 0x388#64) .full (leBytes128 w10) ∗
          ptsToU64 (e.ab 0 + 0x398#64) .full w22) =
        ptsTo ((e.ab 0 + 0x370#64) + 9#64) .full tail39 := by
      have ha1 : (e.ab 0 + 0x370#64) + 9#64 = e.ab 0 + 0x379#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha1, htail_eq, show t0 ++ b15 ++ t1 ++ t2 = t0 ++ ((b15 ++ t1) ++ t2) by simp [List.append_assoc],
        ptsTo_append (by simp [ht0, hb15, ht1, ht2]),
        ptsTo_append (by simp [hb15, ht1, ht2]),
        ht0, show (b15 ++ t1).length = 16 by simp [hb15, ht1], ← hw10, ← hw22]
      unfold ptsToU64; simp only [BitVec.add_assoc]; rfl
    have ha378 : (e.ab 0 + 0x370#64) + 8#64 = e.ab 0 + 0x378#64 := by rw [BitVec.add_assoc]; rfl
    refine Entails.trans ?_ (hmsg_repack (e.ab 0 + 0x370#64) (e.ab0_off_bnd 0x370 0x30 (by decide)))
    rw [ha378, ← hjoin]; sep_frame
  ipm have hMsg370 consuming [H1, h378_tag, h379_t0, H, H11] by hmsg_pack
  -- Forget dead `0x3a0..0x3bf` and `0x790..0x7c0`, merge `0x3a0..0x1320` (`0xf80`) and split `0xb50` (`0x3a0`) for `States::from_pb`
  ipm update hF3a0 consuming h3a0_t0 by forget_ptsTo ht0 (p := e.ab 0 + 0x3a0#64)
  ipm update hF3af consuming h3af_w10 by forget_q128 (e.ab 0 + 0x3af#64) w10
  ipm update hF790 consuming hMsgEp by forget_u64 (e.ab 0 + 0x790#64) sckaMsg.epoch
  ipm update hF798 consuming hMsgTag by forget_ptsTo (show ([tag] : List (BitVec 8)).length = 1 from rfl) (p := e.ab 0 + 0x798#64)
  ipm update hF799 consuming hSrc799_w14 by forget_q128 (e.ab 0 + 0x799#64) w14
  ipm update hF7a9 consuming hSrc7a9_t1 by forget_ptsTo ht1 (p := e.ab 0 + 0x7a9#64)
  ipm update hF7b8 consuming hSrc7b8_w22 by forget_u64 (e.ab 0 + 0x7b8#64) w22
  ipm have hU3af_3e1 consuming [hF3af, hU3bf] by uninit_merge_off (e.ab 0) 0x3af 0x10 0x3d1 (by decide)
  ipm have hU3a0_3f0 consuming [hF3a0, hU3af_3e1] by uninit_merge_off (e.ab 0) 0x3a0 0xf 0x3e1 (by decide)
  ipm have hU7a9_17 consuming [hF7a9, hF7b8] by uninit_merge_off (e.ab 0) 0x7a9 0xf 0x8 (by decide)
  ipm have hU799_27 consuming [hF799, hU7a9_17] by uninit_merge_off (e.ab 0) 0x799 0x10 0x17 (by decide)
  ipm have hU798_28 consuming [hF798, hU799_27] by uninit_merge_off (e.ab 0) 0x798 0x1 0x27 (by decide)
  ipm have hU790_30 consuming [hF790, hU798_28] by uninit_merge_off (e.ab 0) 0x790 0x8 0x28 (by decide)
  ipm have hU790_b90 consuming [hU790_30, hU7c0] by uninit_merge_off (e.ab 0) 0x790 0x30 0xb60 (by decide)
  ipm have hU3a0_f80 consuming [hU3a0_3f0, hU790_b90] by uninit_merge_off (e.ab 0) 0x3a0 0x3f0 0xb90 (by decide)
  ipm have [hU3a0_7b0, hUb50a] consuming hU3a0_f80 by uninit_split_off (e.ab 0) 0x3a0 0x7b0 0x7d0 (by decide)
  ipm have [hUb50_3a0, hUef0_430] consuming hUb50a by uninit_split_off (e.ab 0) 0xb50 0x3a0 0x430 (by decide)
  -- `States::from_pb(sret=0xb50, pb=0x1e0)`
  v5_ipm_do (prog_ext_call! (topApiExt_statesFromPb (F := F) (K := K) (pl := pl) (m := m) (d := d)
    (e.ab 0 + 0x1e0#64) (e.ab 0 + 0xb50#64) pb pa sa) => _)
  · exact ⟨rfl, rfl, e.ab0_off_bnd 0x1e0 0xe0 (by decide), e.ab0_off_al8 0x1e0 (by decide) (by decide),
      e.ab0_off_bnd 0xb50 0x3a0 (by decide), e.ab0_off_al8 0xb50 (by decide) (by decide), hpa_fp, hsa_fp⟩
  ipm have exists pa1, exists sa1, [pure hp1, hFpRes, hU1e0_e0, hHeap1] from hyp H
  rcases hp1 with ⟨hpa1, hsa1⟩
  ipm have hU1e0_190 consuming [hU1e0_e0, hU2c0_b0] by uninit_merge_off (e.ab 0) 0x1e0 0xe0 0xb0 (by decide)
  -- Expose `0x12f0` (`16`) and `0x1300` (`8`) for spill
  ipm have [hUef0_400, hU12f0a] consuming hUef0_430 by uninit_split_off (e.ab 0) 0xef0 0x400 0x30 (by decide)
  ipm have [hU12f0_10, hU1300a] consuming hU12f0a by uninit_split_off (e.ab 0) 0x12f0 0x10 0x20 (by decide)
  ipm have [hU1300_8, hU1308_18] consuming hU1300a by uninit_split_off (e.ab 0) 0x1300 0x8 0x18 (by decide)
  cases hfp : States.from_pb spqrPolyApi (spqrAuthApi F) pb with
  | error e1 =>
    cases e1 with
    | panic p => rw [hfp] at hnp_fp; exact Bool.noConfusion hnp_fp
    | err err =>
      ipm have exists tail896, [pure htail_p, hTagNiche, hErrb58, hTail896] consuming hFpRes by
        (show StatesResultOwn m.Block (e.ab 0 + 0xb50#64) .full (.error (.err err)) ⊢
          ∃ₛ tail896 : List (BitVec 8),
            ⌜(e.ab 0 + 0xb50#64).toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail896.length = 896⌝ ∗
            ptsToU64 (e.ab 0 + 0xb50#64) .full vecNoneNicheWord ∗
            SpqrErrorOwn (e.ab 0 + 0xb58#64) .full err ∗
            ptsTo (e.ab 0 + 0xb70#64) .full tail896 by
          dsimp only [StatesResultOwn]
          have hab58 : (e.ab 0 + 0xb50#64) + 8#64 = e.ab 0 + 0xb58#64 := by rw [BitVec.add_assoc]; rfl
          have hab70 : (e.ab 0 + 0xb50#64) + 32#64 = e.ab 0 + 0xb70#64 := by rw [BitVec.add_assoc]; rfl
          rw [hab58, hab70]; exact Entails.rfl)
      rcases htail_p with ⟨_, htail896⟩
      ipm have exists w16, exists w8, exists H_err, [pure hpack, hW16, hW8, hHerr] consuming hErrb58 by
        (show SpqrErrorOwn (e.ab 0 + 0xb58#64) .full err ⊢
          ∃ₛ (w16 : BitVec 128) (w8 : BitVec 64) (H_err : SepProp),
            ⌜∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
              (ptsTo dst .full (leBytes128 w16 ++ leBytes64 w8) ∗ H_err) ⊢ SpqrErrorOwn dst .full err⌝ ∗
            ptsTo (e.ab 0 + 0xb58#64) .full (leBytes128 w16) ∗
            ptsToU64 (e.ab 0 + 0xb68#64) .full w8 ∗ H_err by
          have hab68 : (e.ab 0 + 0xb58#64) + 16#64 = e.ab 0 + 0xb68#64 := by rw [BitVec.add_assoc]; rfl
          rw [← hab68]
          exact spqrError_split_16_8 e.hrel.reloc_err (e.ab 0 + 0xb58#64) err (e.ab0_off_bnd 0xb58 24 (by decide)))
      v5_ipm_do prog_steps_block
      v5_ipm_do (wp_erased_split hbr)
      · -- `B75` -> `cleanup_b83`
        ipm have hSpill12f0 consuming H17 by Entails.rfl
        ipm have hSpill1300 consuming H by Entails.rfl
        v5_ipm_do prog_enter
        ipm have [hSret0, hSret8] consuming hSret by uninit_split e.sretPtr 0x8 0x28 (by decide)
        v5_ipm_do prog_steps_block
        -- Forget `MessageOwnCt1AckByte` at `0x370`, `0xb50..0xef0`, `0x12f0..0x1308`, merge `0x1e0..0x1320`
        ipm have exists t_, exists tl39_, [pure hmt, hMEp, hMTag, hMTl] consuming hMsg370 by
          (show MessageOwnCt1AckByte (e.ab 0 + 0x370#64) .full sckaMsg ⊢
            ∃ₛ (t_ : BitVec 8) (tl39_ : List (BitVec 8)),
              ⌜(e.ab 0 + 0x370#64).toNat + 0x30 ≤ 2 ^ 64 ∧ t_ ≠ 0xff#8 ∧ tl39_.length = 39 ∧
                ∀ dst : BitVec 64, dst.toNat + 0x30 ≤ 2 ^ 64 →
                  (ptsToU64 dst .full sckaMsg.epoch ∗ ptsToU8 (dst + 8#64) .full t_ ∗
                    ptsTo (dst + 9#64) .full tl39_) ⊢ MessageOwnCt1AckByte dst .full sckaMsg⌝ ∗
              ptsToU64 (e.ab 0 + 0x370#64) .full sckaMsg.epoch ∗
              ptsToU8 (e.ab 0 + 0x378#64) .full t_ ∗
              ptsTo (e.ab 0 + 0x379#64) .full tl39_ by
            have ha378 : (e.ab 0 + 0x370#64) + 8#64 = e.ab 0 + 0x378#64 := by rw [BitVec.add_assoc]; rfl
            have ha379 : (e.ab 0 + 0x370#64) + 9#64 = e.ab 0 + 0x379#64 := by rw [BitVec.add_assoc]; rfl
            rw [← ha378, ← ha379]
            exact messageOwnCt1AckByte_unpack_tag_tail39 (e.ab 0 + 0x370#64) sckaMsg)
        rcases hmt with ⟨_, _, htl39_, _⟩
        ipm update hF370 consuming hMEp by forget_u64 (e.ab 0 + 0x370#64) sckaMsg.epoch
        ipm update hF378 consuming hMTag by forget_ptsTo (show ([t_] : List (BitVec 8)).length = 1 from rfl) (p := e.ab 0 + 0x378#64)
        ipm update hF379 consuming hMTl by forget_ptsTo htl39_ (p := e.ab 0 + 0x379#64)
        ipm have hU378_28 consuming [hF378, hF379] by uninit_merge_off (e.ab 0) 0x378 1 39 (by decide)
        ipm have hU370_30 consuming [hF370, hU378_28] by uninit_merge_off (e.ab 0) 0x370 8 40 (by decide)
        ipm update hFb50 consuming hTagNiche by forget_u64 (e.ab 0 + 0xb50#64) vecNoneNicheWord
        ipm update hFb58 consuming hW16 by forget_q128 (e.ab 0 + 0xb58#64) w16
        ipm update hFb68 consuming hW8 by forget_u64 (e.ab 0 + 0xb68#64) w8
        ipm update hFb70 consuming hTail896 by forget_ptsTo htail896
        ipm update hF12f0 consuming hSpill12f0 by forget_q128 (e.ab 0 + 0x12f0#64) w16
        ipm update hF1300 consuming hSpill1300 by forget_u64 (e.ab 0 + 0x1300#64) w8
        ipm have hU1300_20 consuming [hF1300, hU1308_18] by uninit_merge_off (e.ab 0) 0x1300 0x8 0x18 (by decide)
        ipm have hU12f0_30 consuming [hF12f0, hU1300_20] by uninit_merge_off (e.ab 0) 0x12f0 0x10 0x20 (by decide)
        ipm have hUef0_430' consuming [hUef0_400, hU12f0_30] by uninit_merge_off (e.ab 0) 0xef0 0x400 0x30 (by decide)
        ipm have hUb68 consuming [hFb68, hFb70] by uninit_merge_off (e.ab 0) 0xb68 8 896 (by decide)
        ipm have hUb58 consuming [hFb58, hUb68] by uninit_merge_off (e.ab 0) 0xb58 16 904 (by decide)
        ipm have hUb50_3a0' consuming [hFb50, hUb58] by uninit_merge_off (e.ab 0) 0xb50 8 920 (by decide)
        ipm have hUb50_7d0 consuming [hUb50_3a0', hUef0_430'] by uninit_merge_off (e.ab 0) 0xb50 0x3a0 0x430 (by decide)
        ipm have hU3a0_f80' consuming [hU3a0_7b0, hUb50_7d0] by uninit_merge_off (e.ab 0) 0x3a0 0x7b0 0x7d0 (by decide)
        ipm have hU370_fb0 consuming [hU370_30, hU3a0_f80'] by uninit_merge_off (e.ab 0) 0x370 0x30 0xf80 (by decide)
        ipm have hU1e0_all consuming [hU1e0_190, hU370_fb0] by uninit_merge_off (e.ab 0) 0x1e0 0x190 0xfb0 (by decide)
        have hrecv_err := recvV1Post_fromPb_err F K hinner hdes hfp
        rw [← hrecv_eq] at hrecv_err
        have hpa_e := hpa_err err hfp
        have hsa_e := hsa_err err hfp
        v5_ipm_apply (cleanup_b83 e (curVnWord := curVnWord) (curVn := statePb.versionNegotiation)
          (curCh := statePb.chain) (preVn := preVn) (preV1 := preV1) (pa := pa1) (sa := sa1)
          hrecv_err hpack (by omega) (by omega))
      · exfalso; simp [vecNoneNicheWord] at hbr
  | ok st0 =>
    have hwf : StatesWf st0 := states_from_pb_wf hfp
    ipm have exists stW0, exists stBs, exists H_st, [pure hst_p, hStW0, hStBs, hHst] consuming hFpRes by
      (show StatesResultOwn m.Block (e.ab 0 + 0xb50#64) .full (.ok st0) ⊢
        ∃ₛ (stW0 : BitVec 64) (stBs : List (BitVec 8)) (H_st : SepProp),
          ⌜(e.ab 0 + 0xb50#64).toNat + 0x3a0 ≤ 2 ^ 64 ∧ stW0 ≠ vecNoneNicheWord ∧ stBs.length = 920 ∧
            ∀ dst : BitVec 64, dst.toNat + 0x3a0 ≤ 2 ^ 64 →
              (ptsToU64 dst .full stW0 ∗ ptsTo (dst + 8#64) .full stBs ∗ H_st) ⊢ StatesOwn m.Block dst .full st0⌝ ∗
          ptsToU64 (e.ab 0 + 0xb50#64) .full stW0 ∗ ptsTo (e.ab 0 + 0xb58#64) .full stBs ∗ H_st by
        dsimp only [StatesResultOwn]
        have hab58 : (e.ab 0 + 0xb50#64) + 8#64 = e.ab 0 + 0xb58#64 := by rw [BitVec.add_assoc]; rfl
        rw [← hab58]
        exact statesOwn_unpack_word0 m.Block (e.ab 0 + 0xb50#64) st0)
    rcases hst_p with ⟨_, hst_ne, hst_len, hst_repack⟩
    ipm have [hSb58, hSb68, hSb70] consuming hStBs by
      (show ptsTo (e.ab 0 + 0xb58#64) .full stBs ⊢
        ptsTo (e.ab 0 + 0xb58#64) .full (leBytes128 (word128OfBytesLE (stBs.take 16) 0)) ∗
        ptsToU64 (e.ab 0 + 0xb68#64) .full (word64OfBytesLE ((stBs.drop 16).take 8) 0) ∗
        ptsTo (e.ab 0 + 0xb70#64) .full (stBs.drop 24) by
        have hs := ptsTo_920_split (e.ab 0 + 0xb58#64) stBs hst_len
        simp only [BitVec.add_assoc] at hs
        rw [hs]; exact Entails.rfl)
    v5_ipm_do prog_steps_block
    v5_ipm_do (wp_erased_split hbr)
    · exact absurd ((add_one_beq_zero_iff stW0).mp hbr) hst_ne
    · -- Forget `0xb50..0xb70` and merge `0x3a0..0xb70` (`0x7d0`)
      ipm update hFb50 consuming hStW0 by forget_u64 (e.ab 0 + 0xb50#64) stW0
      ipm update hFb58 consuming hSb58 by forget_q128 (e.ab 0 + 0xb58#64) (word128OfBytesLE (stBs.take 16) 0)
      ipm update hFb68 consuming hSb68 by forget_u64 (e.ab 0 + 0xb68#64) (word64OfBytesLE ((stBs.drop 16).take 8) 0)
      ipm have hUb58 consuming [hFb58, hFb68] by uninit_merge_off (e.ab 0) 0xb58 0x10 0x8 (by decide)
      ipm have hUb50 consuming [hFb50, hUb58] by uninit_merge_off (e.ab 0) 0xb50 0x8 0x18 (by decide)
      ipm have hU3a0_7d0 consuming [hU3a0_7b0, hUb50] by uninit_merge_off (e.ab 0) 0x3a0 0x7b0 0x20 (by decide)
      ipm have hHeap1' consuming hHeap1 by m.Heap_mono hpa1 hsa1
      ipm have hSt1300' consuming H by
        (show ptsTo (e.ab 0 + 0x1300#64) .full (leBytes64 (word64OfBytesLE ((stBs.drop 16).take 8) 0)) ⊢
          ptsToU64 (e.ab 0 + 0x1300#64) .full (word64OfBytesLE ((stBs.drop 16).take 8) 0) from Entails.rfl)
      obtain ⟨hpa_rem, hpa_fin⟩ := hpa_ok st0 hfp
      obtain ⟨hsa_rem, hsa_fin⟩ := hsa_ok st0 hfp
      v5_ipm_apply (v1_b64 e (curVnWord := curVnWord) (preVn := preVn) (preV1 := preV1)
        (pa := pa - d.statesFromPbPhys pb) (sa := sa - d.statesFromPbSlots pb)
        hrecv_eq hinner hdes hfp hwf hst_len hst_repack hdf
        (by omega) (by omega)
        (fun err hsr => by rw [hsr] at hpa_fin; simp only [Nat.add_zero] at hpa_fin; omega)
        (fun err hsr => by rw [hsr] at hsa_fin; simp only [Nat.add_zero] at hsa_fin; omega)
        (fun rOut hsr => by rw [hsr] at hpa_rem hpa_fin; simp only [Nat.add_assoc] at hpa_rem hpa_fin ⊢; exact ⟨by omega, by omega⟩)
        (fun rOut hsr => by rw [hsr] at hsa_rem hsa_fin; simp only [Nat.add_assoc] at hsa_rem hsa_fin ⊢; exact ⟨by omega, by omega⟩)
        (by omega))

/-- **Public V1 entry (`B62` + `B71`, corresponding to V1 `B63` + `B72`)**: deserializes
`mp.remaining` via `Message::deserialize`, repacks `e.frame`, drops `curV1` and returns error via
`B71 -> B84` on error, or continues to `B63..B100` on `.ok sckaMsg`. -/
public theorem v1_b62 (e : TopApiVDecEnv F K m d)
    {mp : MsgPreamble} {statePb : PqRatchetStatePB V1State} {pb : V1State}
    {remPtr curVnWord dropFlag preVnWord : BitVec 64}
    {preVn : Option VersionNegotiationPB} {preV1 : V1State}
    {frameRest : SepProp} {pa sa : Nat}
    (hrecv_eq : recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs = recvV1Post F K mp statePb)
    (hinner : statePb.inner = some pb)
    (hrem_lt : mp.remaining.length < 2 ^ 63)
    (hrem_ne : mp.remaining ≠ [] → remPtr ≠ 0#64 ∧ remPtr.toNat + mp.remaining.length ≤ 2 ^ 64)
    (hrepack_frame : (ptsTo remPtr e.dqMsg mp.remaining ∗ frameRest) ⊢ e.frame)
    (hpa_v1 : recvV1PhysNeed d mp statePb ≤ pa)
    (hsa_v1 : recvV1SlotsNeed d mp statePb ≤ sa)
    (hpa_fin : e.physAvail - recvPhysNeed d e.stateBs e.msgBs ≤ pa - recvV1PhysNeed d mp statePb)
    (hsa_fin : e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs ≤ sa - recvV1SlotsNeed d mp statePb)
    (hpa_le : pa ≤ e.physAvail) :
    (frameRest ∗ ptsTo remPtr e.dqMsg mp.remaining ∗
        PreResidualOwn m.Block (e.ab 0) dropFlag preVnWord preVn preV1 ∗
        OptVnWordOwn m.Block (e.ab 0 + 0x160#64) curVnWord statePb.versionNegotiation ∗
        OptChainPBOwn m.Block (e.ab 0 + 0x190#64) .full statePb.chain ∗
        V1StatePBOwn m.Block (e.ab 0 + 0x1e0#64) .full pb ∗
        ptsToUninit (e.ab 0 + 0x2c0#64) 0x1060 ∗
        ptsToUninit e.sretPtr 0x30 ∗ m.Heap pa sa) ⊢
      TopApiWP e 62 [.int .w64 e.sretPtr, .int .w64 (e.ab 0 + 4896#64),
        .int .w64 (BitVec.zeroExtend 64 mp.index), .int .w64 mp.epoch,
        .int .w64 (BitVec.ofNat 64 mp.remaining.length), .int .w64 remPtr,
        .int .w64 preVnWord, .int .w64 dropFlag, .int .w64 (e.ab 0 + 0x790#64)] := by
  -- Unfold `recvV1PhysNeed` / `recvV1SlotsNeed` at `statePb.inner = some pb`
  dsimp only [recvV1PhysNeed, recvV1SlotsNeed, recvV1CoreCost, spqrDeps] at hpa_v1 hsa_v1 hpa_fin hsa_fin
  rw [hinner] at hpa_v1 hsa_v1 hpa_fin hsa_fin
  dsimp only at hpa_v1 hsa_v1 hpa_fin hsa_fin
  prog_enter
  ipm enter as [hFrameRest, hRem, hPre, hCurVn, hOptCh, hV1Pb, hU2c0, hSret, hHeap]
  ipm have [pure hdf, hPre'] consuming hPre by dropFlag_valid m.Block (e.ab 0) dropFlag preVnWord preVn preV1
  ipm have [hU2c0_4d0, hU790a] consuming hU2c0 by uninit_split_off (e.ab 0) 0x2c0 0x4d0 0xb90 (by decide)
  ipm have [hU790_30, hU7c0_b60] consuming hU790a by uninit_split_off (e.ab 0) 0x790 0x30 0xb60 (by decide)
  v5_ipm_do prog_steps_block
  v5_ipm_do (prog_ext_call! (topApiExt_msgDeserialize (F := F) (K := K) (pl := pl) (m := m) (d := d)
    (e.ab 0 + 0x790#64) remPtr e.dqMsg mp.epoch mp.remaining pa sa) => (r0, r1))
  · exact ⟨rfl, rfl, rfl, rfl,
      e.ab0_off_nz 0x790 (by decide), e.ab0_off_al8 0x790 (by decide) (by decide), e.ab0_off_bnd 0x790 0x30 (by decide),
      hrem_lt, hrem_ne, by omega, by omega⟩
  ipm have exists pa1, exists sa1, [pure hp1, hDesRes, hRem', hHeap1] from hyp H
  rcases hp1 with ⟨hpa1, hsa1⟩
  -- Immediately repack `e.frame`!
  ipm have hFrame consuming [hRem', hFrameRest] by hrepack_frame
  cases hdes : Message.deserialize spqrPolyApi mp.epoch mp.remaining with
  | error err =>
    rw [hdes] at hpa_v1 hsa_v1 hpa_fin hsa_fin
    dsimp only at hpa_v1 hsa_v1 hpa_fin hsa_fin
    ipm have exists head8, exists pad7, exists tail8, [pure hdes_p, hHead8, hTagFF, hPad7, hErr7a0, hTail8] consuming hDesRes by
      (show MessageDeserializeOutOwnCt1AckByte (e.ab 0 + 0x790#64) .full (.error err) ⊢
        ∃ₛ (head8 pad7 tail8 : List (BitVec 8)),
          ⌜(e.ab 0 + 0x790#64).toNat + 0x30 ≤ 2 ^ 64 ∧ head8.length = 8 ∧ pad7.length = 7 ∧ tail8.length = 8⌝ ∗
          ptsTo (e.ab 0 + 0x790#64) .full head8 ∗
          ptsToU8 (e.ab 0 + 0x798#64) .full 0xff#8 ∗
          ptsTo (e.ab 0 + 0x799#64) .full pad7 ∗
          SpqrErrorOwn (e.ab 0 + 0x7a0#64) .full err ∗
          ptsTo (e.ab 0 + 0x7b8#64) .full tail8 by
        dsimp only [MessageDeserializeOutOwnCt1AckByte]
        have ha798 : (e.ab 0 + 0x790#64) + 8#64 = e.ab 0 + 0x798#64 := by rw [BitVec.add_assoc]; rfl
        have ha799 : (e.ab 0 + 0x790#64) + 9#64 = e.ab 0 + 0x799#64 := by rw [BitVec.add_assoc]; rfl
        have ha7a0 : (e.ab 0 + 0x790#64) + 0x10#64 = e.ab 0 + 0x7a0#64 := by rw [BitVec.add_assoc]; rfl
        have ha7b8 : (e.ab 0 + 0x790#64) + 0x28#64 = e.ab 0 + 0x7b8#64 := by rw [BitVec.add_assoc]; rfl
        rw [ha798, ha799, ha7a0, ha7b8]; exact Entails.rfl)
    rcases hdes_p with ⟨_, hhead8, hpad7, htail8⟩
    ipm have exists w16, exists w8, exists H_err, [pure hpack, hW16, hW8, hHerr] consuming hErr7a0 by
      (show SpqrErrorOwn (e.ab 0 + 0x7a0#64) .full err ⊢
        ∃ₛ (w16 : BitVec 128) (w8 : BitVec 64) (H_err : SepProp),
          ⌜∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
            (ptsTo dst .full (leBytes128 w16 ++ leBytes64 w8) ∗ H_err) ⊢ SpqrErrorOwn dst .full err⌝ ∗
          ptsTo (e.ab 0 + 0x7a0#64) .full (leBytes128 w16) ∗
          ptsToU64 (e.ab 0 + 0x7b0#64) .full w8 ∗ H_err by
        have ha7b0 : (e.ab 0 + 0x7a0#64) + 16#64 = e.ab 0 + 0x7b0#64 := by rw [BitVec.add_assoc]; rfl
        rw [← ha7b0]
        exact spqrError_split_16_8 e.hrel.reloc_err (e.ab 0 + 0x7a0#64) err (e.ab0_off_bnd 0x7a0 24 (by decide)))
    v5_ipm_do prog_steps_block
    -- `prog_steps_block` evaluates `zext32 0xff#8 == 0xff#32 = true` and branches to `B71` directly
    v5_ipm_do prog_enter
    ipm have [hU2c0_e7, hU3a7a] consuming hU2c0_4d0 by uninit_split_off (e.ab 0) 0x2c0 0xe7 0x3e9 (by decide)
    ipm have [hU3a7_10, hU3b7a] consuming hU3a7a by uninit_split_off (e.ab 0) 0x3a7 0x10 0x3d9 (by decide)
    ipm have [hU3b7_8, hU3bf_3d1] consuming hU3b7a by uninit_split_off (e.ab 0) 0x3b7 0x8 0x3d1 (by decide)
    ipm have [hSret0, hSret8a] consuming hSret by uninit_split e.sretPtr 0x8 0x28 (by decide)
    ipm have [hSret8, hSret18a] consuming hSret8a by uninit_split_off e.sretPtr 0x8 0x10 0x18 (by decide)
    ipm have [hSret18, hSret20] consuming hSret18a by uninit_split_off e.sretPtr 0x18 0x8 0x10 (by decide)
    v5_ipm_do prog_steps_block
    -- Materialize `e.sretPtr + 0x20` and forget dead slots while goal is `wpOps (.call ...)`
    ipm update exists resTail, [pure hresTail, hResTail] from hyp hSret20
    ipm update hF3a7 consuming H11 by forget_q128 (e.ab 0 + 0x3a7#64) w16
    ipm update hF3b7 consuming H1111 by forget_u64 (e.ab 0 + 0x3b7#64) w8
    ipm update hF790 consuming hHead8 by forget_ptsTo hhead8 (p := e.ab 0 + 0x790#64)
    ipm update hF798 consuming hTagFF by forget_ptsTo (show ([0xff#8] : List (BitVec 8)).length = 1 from rfl) (p := e.ab 0 + 0x798#64)
    ipm update hF799 consuming hPad7 by forget_ptsTo hpad7 (p := e.ab 0 + 0x799#64)
    ipm update hF7a0 consuming hW16 by forget_q128 (e.ab 0 + 0x7a0#64) w16
    ipm update hF7b0 consuming hW8 by forget_u64 (e.ab 0 + 0x7b0#64) w8
    ipm update hF7b8 consuming hTail8 by forget_ptsTo htail8 (p := e.ab 0 + 0x7b8#64)
    ipm have hU3b7_3d9 consuming [hF3b7, hU3bf_3d1] by uninit_merge_off (e.ab 0) 0x3b7 0x8 0x3d1 (by decide)
    ipm have hU3a7_3e9 consuming [hF3a7, hU3b7_3d9] by uninit_merge_off (e.ab 0) 0x3a7 0x10 0x3d9 (by decide)
    ipm have hU2c0_4d0' consuming [hU2c0_e7, hU3a7_3e9] by uninit_merge_off (e.ab 0) 0x2c0 0xe7 0x3e9 (by decide)
    ipm have hU7b0_10 consuming [hF7b0, hF7b8] by uninit_merge_off (e.ab 0) 0x7b0 0x8 0x8 (by decide)
    ipm have hU7a0_20 consuming [hF7a0, hU7b0_10] by uninit_merge_off (e.ab 0) 0x7a0 0x10 0x10 (by decide)
    ipm have hU799_27 consuming [hF799, hU7a0_20] by uninit_merge_off (e.ab 0) 0x799 0x7 0x20 (by decide)
    ipm have hU798_28 consuming [hF798, hU799_27] by uninit_merge_off (e.ab 0) 0x798 0x1 0x27 (by decide)
    ipm have hU790_30' consuming [hF790, hU798_28] by uninit_merge_off (e.ab 0) 0x790 0x8 0x28 (by decide)
    ipm have hU790_b90 consuming [hU790_30', hU7c0_b60] by uninit_merge_off (e.ab 0) 0x790 0x30 0xb60 (by decide)
    ipm have hU2c0_1060 consuming [hU2c0_4d0', hU790_b90] by uninit_merge_off (e.ab 0) 0x2c0 0x4d0 0xb90 (by decide)
    have hrecv_err := recvV1Post_msgDeser_err F K hinner hdes
    rw [← hrecv_eq] at hrecv_err
    ipm have hSretErr consuming [H, H1, H111, hResTail, hHerr] by
      (show (ptsToU64 e.sretPtr .full 0xffffffffffffffff#64 ∗
          ptsTo (e.sretPtr + 8#64) .full (leBytes128 w16) ∗
          ptsToU64 (e.sretPtr + 0x18#64) .full w8 ∗
          ptsTo (e.sretPtr + 0x20#64) .full resTail ∗ H_err) ⊢
        RecvResultOwn m.Block e.sretPtr .full (recv (spqrDeps F K) (spqrHkdfWith F) e.stateBs e.msgBs) by
        rw [hrecv_err]
        exact pack_sret_err_16_8 m.Block e.sretPtr err w16 w8 resTail H_err e.hsret_bnd hresTail hpack)
    v5_ipm_do (prog_ext_call! (topApiExt_dropPbInner (F := F) (K := K) (pl := pl) (m := m) (d := d)
      (e.ab 0 + 0x1e0#64) pb pa1 sa1) => _)
    · exact ⟨rfl, e.ab0_off_bnd 0x1e0 0xe0 (by decide)⟩
    ipm have exists pa2, [pure hpa2, hU1e0_e0, hHeap2] from hyp H
    v5_ipm_do (dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm,
      ProofLib.V4.envGetList, ProofLib.V4.envGet, List.getD])
    ipm have hU1e0_all consuming [hU1e0_e0, hU2c0_1060] by uninit_merge_off (e.ab 0) 0x1e0 0xe0 0x1060 (by decide)
    v5_ipm_apply (cleanup_b84 e (curVnWord := curVnWord) (curVn := statePb.versionNegotiation)
      (curCh := statePb.chain) (preVn := preVn) (preV1 := preV1) (pa := pa2) (sa := sa1) (by omega) (by omega))
  | ok sckaMsg =>
    rw [hdes] at hpa_v1 hsa_v1 hpa_fin hsa_fin
    dsimp only at hpa_v1 hsa_v1 hpa_fin hsa_fin
    ipm have exists tag, exists tail39, [pure hmsg_p, hMsgEp, hMsgTag, hTail39] consuming hDesRes by
      (show MessageDeserializeOutOwnCt1AckByte (e.ab 0 + 0x790#64) .full (.ok sckaMsg) ⊢
        ∃ₛ (tag : BitVec 8) (tail39 : List (BitVec 8)),
          ⌜(e.ab 0 + 0x790#64).toNat + 0x30 ≤ 2 ^ 64 ∧ tag ≠ 0xff#8 ∧ tail39.length = 39 ∧
            ∀ dst : BitVec 64, dst.toNat + 0x30 ≤ 2 ^ 64 →
              (ptsToU64 dst .full sckaMsg.epoch ∗ ptsToU8 (dst + 8#64) .full tag ∗
                ptsTo (dst + 9#64) .full tail39) ⊢ MessageOwnCt1AckByte dst .full sckaMsg⌝ ∗
          ptsToU64 (e.ab 0 + 0x790#64) .full sckaMsg.epoch ∗
          ptsToU8 (e.ab 0 + 0x798#64) .full tag ∗
          ptsTo (e.ab 0 + 0x799#64) .full tail39 by
        dsimp only [MessageDeserializeOutOwnCt1AckByte]
        have ha798 : (e.ab 0 + 0x790#64) + 8#64 = e.ab 0 + 0x798#64 := by rw [BitVec.add_assoc]; rfl
        have ha799 : (e.ab 0 + 0x790#64) + 9#64 = e.ab 0 + 0x799#64 := by rw [BitVec.add_assoc]; rfl
        rw [← ha798, ← ha799]
        exact messageOwnCt1AckByte_unpack_tag_tail39 (e.ab 0 + 0x790#64) sckaMsg)
    rcases hmsg_p with ⟨_, htag_ne, htail39, hmsg_repack⟩
    v5_ipm_do prog_steps_block
    v5_ipm_do (wp_erased_split hbr)
    · exfalso
      have htag_eq : tag = 0xff#8 := by bv_solve
      exact htag_ne htag_eq
    · have hnp_v1 : !(recvV1Post F K mp statePb).isPanic = true := by rw [← hrecv_eq]; exact e.hno_panic
      have hpa_fp : d.statesFromPbPhys pb ≤ pa - d.msgDeserPhys mp.epoch mp.remaining := by
        have hle := Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) hpa_v1; omega
      have hsa_fp : d.statesFromPbSlots pb ≤ sa - d.msgDeserSlots mp.epoch mp.remaining := by
        have hle := Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) hsa_v1; omega
      have hstep_cost : ∀ (st0 : States spqrPolyApi (spqrAuthApi F)),
          States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok st0 →
          ∀ (pa0 minRem cDes cFP : Nat)
            (fSR : States spqrPolyApi (spqrAuthApi F) → Message spqrPolyApi → Nat)
            (fCF : Option ChainPB → Option VersionNegotiationPB → Nat)
            (fAE : Chain → EpochSecret → Nat)
            (fRK : Chain → Epoch → BitVec 32 → Nat)
            (fSI : States spqrPolyApi (spqrAuthApi F) → Nat)
            (fCI : Chain → Nat)
            (fE : PqRatchetState → Nat),
          let core := cDes + (cFP + (fSR st0 sckaMsg +
            match st0.recv K sckaMsg with
            | .error _ => 0
            | .ok rOut =>
              if mp.epoch == 0#64 then 0
              else fCF statePb.chain statePb.versionNegotiation +
                match chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation with
                | .error _ => 0
                | .ok ch0 =>
                  (match rOut.key with | none => 0 | some es => fAE ch0 es) +
                  match (match rOut.key with | none => Except.ok ch0 | some es => ch0.addEpoch (spqrHkdfWith F) es) with
                  | .error _ => 0
                  | .ok ch1 =>
                    fRK ch1 (mp.epoch - 1#64) mp.index +
                    match ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index with
                    | .error _ => 0
                    | .ok (ch2, _) => fSI rOut.state + fCI ch2 +
                        fE (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })))
          core ≤ pa0 → minRem ≤ pa0 - core →
          let rem := fSR st0 sckaMsg +
            match st0.recv K sckaMsg with
            | .ok rOut => fCF statePb.chain statePb.versionNegotiation +
                match chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation with
                | .ok ch0 =>
                  match rOut.key with
                  | some es => fAE ch0 es +
                      match ch0.addEpoch (spqrHkdfWith F) es with
                      | .ok ch1 => fRK ch1 (mp.epoch - 1#64) mp.index +
                          match SpqrApiResult.ofChainResult (ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
                          | .ok (ch2, _) => fSI rOut.state + fCI ch2 +
                              fE (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
                          | .error _ => 0
                      | .error _ => 0
                  | none => fRK ch0 (mp.epoch - 1#64) mp.index +
                      match SpqrApiResult.ofChainResult (ch0.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index) with
                      | .ok (ch2, _) => fSI rOut.state + fCI ch2 +
                          fE (pbToPqRatchetState { inner := some rOut.state.into_pb, versionNegotiation := none, chain := some ch2.intoPb })
                      | .error _ => 0
                | .error _ => 0
            | .error _ => 0
          rem ≤ pa0 - cDes - cFP ∧ minRem ≤ pa0 - cDes - cFP - rem := by
        intro st0 hfp pa0 minRem cDes cFP fSR fCF fAE fRK fSI fCI fE core hle hfin rem
        have hcore_eq : core = cDes + (cFP + rem) := by
          dsimp only [core, rem]
          congr 2
          cases hsr : st0.recv K sckaMsg with
          | error _ => rfl
          | ok rOut =>
            have hep := recvV1Post_epoch_ne_zero F K hnp_v1 hinner hdes hfp hsr
            have hep_f : (mp.epoch == 0#64) = false := beq_false_of_ne hep
            simp only [hep_f, Bool.false_eq_true, ↓reduceIte]
            congr 1
            cases chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation with
            | error _ => rfl
            | ok ch0 =>
              dsimp only
              cases rOut.key with
              | none =>
                simp only [Nat.zero_add]
                congr 1
                cases ch0.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index with
                | ok p => rcases p with ⟨ch2, rk⟩; rfl
                | error e1 => cases e1 <;> rfl
              | some es =>
                dsimp only; congr 1
                cases ch0.addEpoch (spqrHkdfWith F) es with
                | error _ => rfl
                | ok ch1 =>
                  dsimp only; congr 1
                  cases ch1.recvKey (spqrHkdfWith F) (mp.epoch - 1#64) mp.index with
                  | ok p => rcases p with ⟨ch2, rk⟩; rfl
                  | error e1 => cases e1 <;> rfl
        rw [hcore_eq] at hle hfin
        exact ⟨by omega, by omega⟩
      ipm have hHeap1' consuming hHeap1 by m.Heap_mono hpa1 hsa1
      v5_ipm_apply (v1_b63_blk e (curVnWord := curVnWord) (preVn := preVn) (preV1 := preV1)
        (pa := pa - d.msgDeserPhys mp.epoch mp.remaining) (sa := sa - d.msgDeserSlots mp.epoch mp.remaining)
        hrecv_eq hinner hdes htail39 hmsg_repack hdf hpa_fp hsa_fp
        (fun err hfp => by rw [hfp] at hpa_fin; simp only [Nat.add_zero] at hpa_fin; omega)
        (fun err hfp => by rw [hfp] at hsa_fin; simp only [Nat.add_zero] at hsa_fin; omega)
        (fun st0 hfp => by
          rw [hfp] at hpa_v1 hpa_fin; dsimp only at hpa_v1 hpa_fin
          exact hstep_cost st0 hfp pa (e.physAvail - recvPhysNeed d e.stateBs e.msgBs)
            (d.msgDeserPhys mp.epoch mp.remaining) (d.statesFromPbPhys pb)
            d.statesRecvPhys d.chainFromPhys d.chainAddEpochPhys d.chainRecvKeyPhys
            d.statesIntoPbPhys d.chainIntoPbPhys d.encPhys hpa_v1 hpa_fin)
        (fun st0 hfp => by
          rw [hfp] at hsa_v1 hsa_fin; dsimp only at hsa_v1 hsa_fin
          exact hstep_cost st0 hfp sa (e.slotsAvail - recvSlotsNeed d e.stateBs e.msgBs)
            (d.msgDeserSlots mp.epoch mp.remaining) (d.statesFromPbSlots pb)
            d.statesRecvSlots d.chainFromSlots d.chainAddEpochSlots d.chainRecvKeySlots
            d.statesIntoPbSlots d.chainIntoPbSlots d.encSlots hsa_v1 hsa_fin)
        (by omega))

end V1Blocks

end LibsignalBinary.Proofs.Spqr.TopApiVDecV1
