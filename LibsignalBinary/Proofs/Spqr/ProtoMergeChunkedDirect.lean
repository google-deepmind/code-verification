/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.SpqrV1.Prost.MessageMerge.Append -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.Prost -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergePolyEnc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergePolyDec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeUnchunked -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoProtoChunkedEngine -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import ProofLib.IPM
import LibsignalBinary.Proofs.Spqr.ProtoMergeLoop
import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedCSBase
import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit
import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Chunked
import LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs
import GeneratedLean.VDec.SpqrMergeChCt1RecvDecomp
import GeneratedLean.VDec.SpqrMergeChEkSentCt1RecvDecomp
import GeneratedLean.VDec.SpqrMergeChCt1AckDecomp
import GeneratedLean.VDec.SpqrMergeChCt1SampDecomp

/-!
# SPQR v1.6.0 Direct-Subcall `chunked::*` `prost::encoding::message::merge` V2 Proofs (`ProtoMergeChunkedDirect`)

Unified `.linear`/`.canon` `0-sorry` ProofLib V2 (`wpBlock` + `IPM` + `ABI.V2`) `AbiCallOk`
contracts (`depth = 99`, `maxStack = 3`, `deps.stackNeedU 2 5600`) for all four Archetype-I
`v1_state::chunked::*` merge atoms:
- `mergeChunkedCt1ReceivedAtom` (`merge_chunked_ct1_received_unified_atom_ok`)
- `mergeChunkedEkSentCt1ReceivedAtom` (`merge_chunked_ek_sent_ct1_received_unified_atom_ok`)
- `mergeChunkedCt1AcknowledgedAtom` (`merge_chunked_ct1_acknowledged_unified_atom_ok`)
- `mergeChunkedCt1SampledAtom` (`merge_chunked_ct1_sampled_unified_atom_ok`)
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedDirect

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac Entails emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsTo_uninit_of_full length_leBytes64 AbiCallOk)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ABI.V2 (CallSig)
open VDec.IR (AllocaId Val)
open VDec.V2 (wpBlock CallCfg)
open CryptoVerification.LibsignalSpqrV1 (PolynomialEncoder PolynomialDecoder V1State
  pbToProtoPolyEncoder pbToProtoPolyDecoder)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr RECURSION_LIMIT
  decodeVarint decodeKey skipField mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (mergeLoopBin
  protoPrefixStep_chunked_ct1Received_mergeField
  protoPrefixStep_chunked_ekSentCt1Received_mergeField
  protoPrefixStep_chunked_ct1Acknowledged_mergeField
  protoPrefixStep_chunked_ct1Sampled_mergeField)
open LibsignalBinary.Generated.Spqr (
  cst8_off48Atom cst16_off0Atom cst16_off20Atom cst16_off50Atom cst16_off60Atom)
open LibsignalBinary.Proofs.Wire.Prost (ProstStackEntry)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrNestedByteVecOwn
  ProtoPolyEncoderOwn ProtoPolyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  PolynomialEncoderPBOwn OptPolyEncoderPBOwn PolynomialDecoderPBOwn OptPolyDecoderPBOwn
  UnchunkedEkSentCt1ReceivedPBOwn OptUnchunkedEkSentCt1ReceivedPBOwn
  UnchunkedCt1SentPBOwn OptUnchunkedCt1SentPBOwn
  ChunkedCt1ReceivedPBOwn ChunkedEkSentCt1ReceivedPBOwn
  ChunkedCt1AcknowledgedPBOwn ChunkedCt1SampledPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn ProstDecodeErrOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (
  decodeVarintAtom skipFieldAtom
  mergeAuthenticatorAtom mergePolyEncoderAtom mergePolyDecoderAtom
  mergeUnchunkedEkSentCt1ReceivedAtom mergeUnchunkedCt1SentAtom
  mergeChunkedCt1ReceivedAtom mergeChunkedEkSentCt1ReceivedAtom
  mergeChunkedCt1AcknowledgedAtom mergeChunkedCt1SampledAtom
  prostErrStepPhys prostErrStepSlots ProstSubCursorOwn
  decodeVarint_suffix mergeMessage_suffix prostDecodeErrOwn_mono mergeSlotsNeed)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (AtomNoVeneers)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLoop (mergeOptMessage_err mergeOptMessage_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch (authenticatorCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyEnc (polyEncoderCallOffs
  polyEnc_mergeMessage_pts_polys_le merge_polynomial_encoder_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyDec (polyDecoderCallOffs
  polyDec_mergeMessage_pts_le merge_polynomial_decoder_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeUnchunked (
  merge_unchunked_ek_sent_ct1_received_unified_atom_ok
  merge_unchunked_ct1_sent_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedCSBase (
  cst16NicheBytes leBytes128_cst16NicheBytes sub_msg_err_rem
  spqrByteVecOwn_open spqrByteVecOwn_close SpqrByteVecCapRest
  spqrNestedByteVecOwn_open spqrNestedByteVecOwn_close SpqrNestedByteVecCapRest
  cst16Word ro_cst16_ptsTo add_flags_niche_eq bv64_add_nat_add niche_prefix_to_uninit_v2
  join_pair64_at optPolyEnc_none_to_uninit_off polyEncFlexOwn_of_v2_stps_off
  optPolyDec_none_to_uninit_off polyDecFlexOwn_of_v2_stps_off
  polyEncPBOwn_open_cap polyDecPBOwn_open_cap)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (optEncMax optDecMax)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeMsgCanon
  msgPhysNeedU msgSlotsNeedU LoopBudgetU loopU_step_not_canon loopU_err_of_field
  PolyEncFlexOwn PolyDecFlexOwn UcEkSentCt1RecvFlexOwn UcCt1SentFlexOwn
  prostMessageMergeUnifiedSpec SpqrProtoCodecDepsU
  err_from_uninit_u_ok err_push_wrap_u_ok sub_decode_varint_u_ok
  sub_skip_field_u_ok sub_message_merge_u_ok)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (
  stackNeedU_varint_le stackNeedU_sub_le loopBudgetU_varint_le entry_dv_ok_or_lin
  polyEncStepCanon polyDecStepCanon ucEkSentCt1RecvStepCanon ucCt1SentStepCanon
  chunkedCRStepCanon chunkedESCRStepCanon chunkedCAStepCanon chunkedCSStepCanon)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit (sub_msg_need_le_u sub_msg_ok_loopU)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Chunked (
  polyEncFlexOwn_default_of_stps polyDecFlexOwn_default_of_stps
  ucEkSentCt1RecvFlexOwn_default_of_stps ucCt1SentFlexOwn_default_of_stps)
open LibsignalBinary.Proofs.Spqr.AutoProtoChunkedEngine (
  unchunkedEkSentCt1ReceivedCallOffs unchunkedCt1SentCallOffs
  chunkedCt1ReceivedCallOffs chunkedEkSentCt1ReceivedCallOffs
  chunkedCt1AcknowledgedCallOffs chunkedCt1SampledCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs (
  add_bnd_v2 checkCall_ofFn_c fnSpecAt_atom_add_zero fnSpecAt_errFromUninit fnSpecAt_errPushWrap
  fnSpecAt_subDecodeVarint fnSpecAt_subMessageMerge fnSpecAt_subSkipField
  liftFn_prostMerge_abiCallOk pmPost pm_errKind_tail_ok pm_err_ptr_ne_zero pm_ret_err pm_ret_ok
  pm_tag_eq pm_tag_ne pm_tag_trunc32_zext64 prostErrFromUninitV2Spec prostErrPushWrapV2Spec
  ptsToU64_to_raw ptsTo_16_to_uninit raw_to_ptsToU64 subDecodeVarintV2Spec subMessageMergeV2Spec
  subSkipFieldV2Spec uninit_rejoin_at uninit_split_8 uninit_split_at)
open GeneratedLean.VDec.SpqrMergeChCt1RecvDecomp (
  spqrMergeChCt1RecvHints spqrMergeChCt1RecvIR spqrMergeChCt1RecvMachCFG spqrMergeChCt1Recv_decompiled)
open GeneratedLean.VDec.SpqrMergeChEkSentCt1RecvDecomp (
  spqrMergeChEkSentCt1RecvHints spqrMergeChEkSentCt1RecvIR spqrMergeChEkSentCt1RecvMachCFG spqrMergeChEkSentCt1Recv_decompiled)
open GeneratedLean.VDec.SpqrMergeChCt1AckDecomp (
  spqrMergeChCt1AckHints spqrMergeChCt1AckIR spqrMergeChCt1AckMachCFG spqrMergeChCt1Ack_decompiled)
open GeneratedLean.VDec.SpqrMergeChCt1SampDecomp (
  spqrMergeChCt1SampHints spqrMergeChCt1SampIR spqrMergeChCt1SampMachCFG spqrMergeChCt1Samp_decompiled)

/-! ## 1. Direct-Subcall Niche-Init & Opaque-Rest Cap Helpers -/

private theorem optUcEkSentCt1Recv_none_to_uninit_v2 (ptr : BitVec 64)
    (tail : List (BitVec 8)) (htail : tail.length = 96) :
    (ptsTo ptr .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (ptr + 8#64) .full tail) ⊢
      |==> (ptsToUninit ptr 16 ∗ ptsToUninit (ptr + 0x10#64) 16 ∗
        ptsToUninit (ptr + 0x20#64) 8 ∗
        ptsToUninit (ptr + 0x28#64) 16 ∗ ptsTo (ptr + 0x38#64) .full ((tail.drop 48).take 40) ∗
        ptsToUninit (ptr + 0x60#64) 8) := by
  have hu := niche_prefix_to_uninit_v2 ptr tail 48 96 htail (by decide) (by decide)
  have h56 : ptsToUninit ptr 56 =
      (ptsToUninit ptr 16 ∗ ptsToUninit (ptr + 0x10#64) 16 ∗
        ptsToUninit (ptr + 0x20#64) 8 ∗ ptsToUninit (ptr + 0x28#64) 16) := by
    rw [uninit_split_at ptr 40 16 (by decide), uninit_split_at ptr 32 8 (by decide),
        uninit_split_at ptr 16 16 (by decide)]
    simp only [AtomSep.sepConj_assoc]
  have hdr48 : (tail.drop 48).length = 48 := by simp [htail]
  have ht40_len : ((tail.drop 48).take 40).length = 40 := by simp [hdr48]
  have ht8_len : ((tail.drop 48).drop 40).length = 8 := by simp [htail]
  have hsp48 := ptsTo_append (addr := ptr + 0x38#64) (dq := .full)
    (bs1 := (tail.drop 48).take 40) (bs2 := (tail.drop 48).drop 40) (by rw [ht40_len, ht8_len]; decide)
  rw [List.take_append_drop, ht40_len,
      show (ptr + 0x38#64) + 40#64 = ptr + 0x60#64 by rw [BitVec.add_assoc]; rfl] at hsp48
  have hu8 := ptsTo_uninit_of_full (ptr + 0x60#64) ((tail.drop 48).drop 40)
  rw [ht8_len] at hu8
  change (ptsTo ptr .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (ptr + 8#64) .full tail) ⊢
    |==> (ptsToUninit ptr 56 ∗ ptsTo (ptr + 0x38#64) .full (tail.drop 48)) at hu
  rw [h56, hsp48] at hu; simp only [AtomSep.sepConj_assoc] at hu
  iStart as [h0 ht]; iMod (hu) with [h0 ht] as [u0 [u10 [u20 [u28 [ht40 ht8]]]]]
  iMod (hu8) with [ht8] as u60; iFrame

private theorem ucEkSentCt1RecvFlexOwn_of_v2_stps (fresh : Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (tail40 : List (BitVec 8))
    (hb : ptr.toNat + 0x68 ≤ 2 ^ 64) (ht40 : tail40.length = 40) :
    (ptsTo ptr .full (leBytes64 0#64) ∗ ptsTo (ptr + 8#64) .full (leBytes64 1#64) ∗
     ptsTo (ptr + 0x10#64) .full (leBytes64 0#64) ∗ ptsTo (ptr + 0x18#64) .full (leBytes64 0#64) ∗
     ptsTo (ptr + 0x20#64) .full (leBytes64 1#64) ∗
     ptsTo (ptr + 0x28#64) .full (leBytes128 (word128OfBytesLE (leBytes128 cst16Word) 0)) ∗
     ptsTo (ptr + 0x38#64) .full tail40 ∗
     ptsTo (ptr + 0x60#64) .full (leBytes64 0#64)) ⊢
      UcEkSentCt1RecvFlexOwn (fresh, fresh) block ptr default := by
  have hdef := ucEkSentCt1RecvFlexOwn_default_of_stps fresh block ptr tail40 hb ht40
  have hcst : leBytes128 (word128OfBytesLE (leBytes128 cst16Word) 0) = cst16NicheBytes := by
    rw [AtomSep.word128OfBytesLE_leBytes128]; exact leBytes128_cst16NicheBytes
  rw [← hcst] at hdef
  iStart as [a0 a1 a2 a3 a4 a5 a6 a7]
  iDestruct (join_pair64_at rfl 0#64 1#64) with [a0 a1] as p0
  iDestruct (join_pair64_at (by rw [BitVec.add_assoc]; rfl : (ptr + 0x10#64) + 8#64 = ptr + 0x18#64) 0#64 0#64) with [a2 a3] as p10
  iDestruct (raw_to_ptsToU64 (ptr + 0x20#64) 1#64) with [a4] as u20
  iDestruct (raw_to_ptsToU64 (ptr + 0x60#64) 0#64) with [a7] as u60
  iApply (hdef); iFrame

private theorem optUcCt1Sent_none_to_uninit_v2 (ptr : BitVec 64)
    (tail : List (BitVec 8)) (htail : tail.length = 120) :
    (ptsTo ptr .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (ptr + 8#64) .full tail) ⊢
      |==> (ptsToUninit ptr 16 ∗ ptsToUninit (ptr + 0x10#64) 16 ∗
        ptsToUninit (ptr + 0x20#64) 16 ∗ ptsToUninit (ptr + 0x30#64) 16 ∗
        ptsToUninit (ptr + 0x40#64) 16 ∗
        ptsTo (ptr + 0x50#64) .full ((tail.drop 72).take 40) ∗ ptsToUninit (ptr + 0x78#64) 8) := by
  have hu := niche_prefix_to_uninit_v2 ptr tail 72 120 htail (by decide) (by decide)
  have h80 : ptsToUninit ptr 80 =
      (ptsToUninit ptr 16 ∗ ptsToUninit (ptr + 0x10#64) 16 ∗
        ptsToUninit (ptr + 0x20#64) 16 ∗ ptsToUninit (ptr + 0x30#64) 16 ∗
        ptsToUninit (ptr + 0x40#64) 16) := by
    rw [uninit_split_at ptr 64 16 (by decide), uninit_split_at ptr 48 16 (by decide),
        uninit_split_at ptr 32 16 (by decide), uninit_split_at ptr 16 16 (by decide)]
    simp only [AtomSep.sepConj_assoc]
  have hdr48 : (tail.drop 72).length = 48 := by simp [htail]
  have ht40_len : ((tail.drop 72).take 40).length = 40 := by simp [hdr48]
  have ht8_len : ((tail.drop 72).drop 40).length = 8 := by simp [htail]
  have hsp48 := ptsTo_append (addr := ptr + 0x50#64) (dq := .full)
    (bs1 := (tail.drop 72).take 40) (bs2 := (tail.drop 72).drop 40) (by rw [ht40_len, ht8_len]; decide)
  rw [List.take_append_drop, ht40_len,
      show (ptr + 0x50#64) + 40#64 = ptr + 0x78#64 by rw [BitVec.add_assoc]; rfl] at hsp48
  have hu8 := ptsTo_uninit_of_full (ptr + 0x78#64) ((tail.drop 72).drop 40)
  rw [ht8_len] at hu8
  change (ptsTo ptr .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (ptr + 8#64) .full tail) ⊢
    |==> (ptsToUninit ptr 80 ∗ ptsTo (ptr + 0x50#64) .full (tail.drop 72)) at hu
  rw [h80, hsp48] at hu; simp only [AtomSep.sepConj_assoc] at hu
  iStart as [h0 ht]; iMod (hu) with [h0 ht] as [u0 [u10 [u20 [u30 [u40 [ht40 ht8]]]]]]
  iMod (hu8) with [ht8] as u78; iFrame

private theorem ucCt1SentFlexOwn_of_v2_stps (fresh : Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (tail40 : List (BitVec 8))
    (hb : ptr.toNat + 0x80 ≤ 2 ^ 64) (ht40 : tail40.length = 40) :
    (ptsTo ptr .full (leBytes64 0#64) ∗ ptsTo (ptr + 8#64) .full (leBytes64 1#64) ∗
     ptsTo (ptr + 0x10#64) .full (leBytes64 0#64) ∗ ptsTo (ptr + 0x18#64) .full (leBytes64 0#64) ∗
     ptsTo (ptr + 0x20#64) .full (leBytes64 1#64) ∗ ptsTo (ptr + 0x28#64) .full (leBytes64 0#64) ∗
     ptsTo (ptr + 0x30#64) .full (leBytes64 0#64) ∗ ptsTo (ptr + 0x38#64) .full (leBytes64 1#64) ∗
     ptsTo (ptr + 0x40#64) .full (leBytes128 (word128OfBytesLE (leBytes128 cst16Word) 0)) ∗
     ptsTo (ptr + 0x50#64) .full tail40 ∗
     ptsTo (ptr + 0x78#64) .full (leBytes64 0#64)) ⊢
      UcCt1SentFlexOwn (fresh, fresh, fresh) block ptr default := by
  have hdef := ucCt1SentFlexOwn_default_of_stps fresh block ptr tail40 hb ht40
  have hcst : leBytes128 (word128OfBytesLE (leBytes128 cst16Word) 0) = cst16NicheBytes := by
    rw [AtomSep.word128OfBytesLE_leBytes128]; exact leBytes128_cst16NicheBytes
  rw [← hcst] at hdef
  iStart as [a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10]
  iDestruct (join_pair64_at rfl 0#64 1#64) with [a0 a1] as p0
  iDestruct (join_pair64_at (by rw [BitVec.add_assoc]; rfl : (ptr + 0x10#64) + 8#64 = ptr + 0x18#64) 0#64 0#64) with [a2 a3] as p10
  iDestruct (join_pair64_at (by rw [BitVec.add_assoc]; rfl : (ptr + 0x20#64) + 8#64 = ptr + 0x28#64) 1#64 0#64) with [a4 a5] as p20
  iDestruct (join_pair64_at (by rw [BitVec.add_assoc]; rfl : (ptr + 0x30#64) + 8#64 = ptr + 0x38#64) 0#64 1#64) with [a6 a7] as p30
  iDestruct (raw_to_ptsToU64 (ptr + 0x78#64) 0#64) with [a10] as u78
  iApply (hdef); iFrame

private theorem ucEkSentCt1RecvPBOwn_open_cap (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (u : V1State.Unchunked.EkSentCt1Received) :
    UnchunkedEkSentCt1ReceivedPBOwn block p .full u ⊢
      ∃ₛ cap : Nat, ∃ₛ R : SepProp,
        ⌜cap < 2 ^ 63 ∧ ((ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ R) ⊢
          UcEkSentCt1RecvFlexOwn (BudgetMode.linear == BudgetMode.canon, BudgetMode.linear == BudgetMode.canon) block p u)⌝ ∗
        ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ R := by
  iStart as h
  unfold UnchunkedEkSentCt1ReceivedPBOwn
  iDestruct h as ⟨%hb, hdk, hct1, hauth, hep⟩
  iDestruct (spqrByteVecOwn_open block p u.dk) with [hdk] as ⟨%cap, %bptr, %hcap, hcap_u, hrest⟩
  iDestruct (ptsToU64_to_raw p (BitVec.ofNat 64 cap)) with [hcap_u] as hcap_r
  iExists cap
  iExists (SpqrByteVecCapRest block p u.dk cap bptr ∗
    Defs.SpqrByteVecOwn block (p + 0x18#64) .full u.ct1 ∗
    ProtoPBDefs.OptProtoAuthenticatorOwn block (p + 0x30#64) .full u.auth ∗
    ptsToU64 (p + 0x60#64) .full u.epoch)
  iSplit
  · exact ⟨hcap, by
      iStart as [hc [hr [h1 [h2 h3]]]]
      iDestruct (raw_to_ptsToU64 p (BitVec.ofNat 64 cap)) with [hc] as hcu
      iDestruct (spqrByteVecOwn_close block p u.dk cap bptr hcap) with [hcu hr] as hdk'
      unfold UcEkSentCt1RecvFlexOwn
      simp only [AutoArm64W1S3Base.MaybeZeroCapByteVecOwn,
        show (BudgetMode.linear == BudgetMode.canon) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      iSplit; · exact hb
      · iFrame⟩
  · iFrame

private theorem ucCt1SentPBOwn_open_cap (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (u : V1State.Unchunked.Ct1Sent) :
    UnchunkedCt1SentPBOwn block p .full u ⊢
      ∃ₛ cap : Nat, ∃ₛ R : SepProp,
        ⌜cap < 2 ^ 63 ∧ ((ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ R) ⊢
          UcCt1SentFlexOwn (BudgetMode.linear == BudgetMode.canon, BudgetMode.linear == BudgetMode.canon, BudgetMode.linear == BudgetMode.canon) block p u)⌝ ∗
        ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ R := by
  iStart as h
  unfold UnchunkedCt1SentPBOwn
  iDestruct h as ⟨%hb, hhdr, hes, hct1, hauth, hep⟩
  iDestruct (spqrByteVecOwn_open block p u.hdr) with [hhdr] as ⟨%cap, %bptr, %hcap, hcap_u, hrest⟩
  iDestruct (ptsToU64_to_raw p (BitVec.ofNat 64 cap)) with [hcap_u] as hcap_r
  iExists cap
  iExists (SpqrByteVecCapRest block p u.hdr cap bptr ∗
    Defs.SpqrByteVecOwn block (p + 0x18#64) .full u.es ∗
    Defs.SpqrByteVecOwn block (p + 0x30#64) .full u.ct1 ∗
    ProtoPBDefs.OptProtoAuthenticatorOwn block (p + 0x48#64) .full u.auth ∗
    ptsToU64 (p + 0x78#64) .full u.epoch)
  iSplit
  · exact ⟨hcap, by
      iStart as [hc [hr [h1 [h2 [h3 h4]]]]]
      iDestruct (raw_to_ptsToU64 p (BitVec.ofNat 64 cap)) with [hc] as hcu
      iDestruct (spqrByteVecOwn_close block p u.hdr cap bptr hcap) with [hcu hr] as hhdr'
      unfold UcCt1SentFlexOwn
      simp only [AutoArm64W1S3Base.MaybeZeroCapByteVecOwn,
        show (BudgetMode.linear == BudgetMode.canon) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      iSplit; · exact hb
      · iFrame⟩
  · iFrame

/-! ## 2. V2 Direct-Subcall Macros (`def_v2_direct_core`, `def_v2_direct_uc_arm`, `def_v2_direct_poly_arm`) -/

local macro "def_v2_direct_core"
    cfgName:ident mcsName:ident wpName:ident ihName:ident
    err6Name:ident err6CstName:ident okRetName:ident err5Name:ident err5CstName:ident errPushName:ident skipName:ident loopName:ident entryName:ident
    machCFG:ident hints:ident ir:ident decomp:ident
    atom:ident callOffs:ident cst16Atom:ident cst16Sym:num
    M:term:max Own:ident mf:term:max sc:term:max hprefix:ident vecLen:term:max
    okBid:num pushBid:num isCS:num : command => do
  let b14Args ← if isCS.getNat == 1 then
    `(term| [.i64 (BitVec.zeroExtend 64 (keyVal.truncate 32 >>> 3)),
             .i64 msgPtr, .i64 bufPtrPtr, .i64 (keyVal &&& 7#64), .i64 1#64, .i64 8#64,
             .i64 slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat))])
  else
    `(term| [.i64 (BitVec.zeroExtend 64 (keyVal.truncate 32 >>> 3)),
             .i64 msgPtr, .i64 bufPtrPtr, .i64 (keyVal &&& 7#64), .i64 1#64, .i64 slicePtr,
             .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 8#64])
  `(
    private abbrev $cfgName (pl : LinkPlacement) (mcs : Nat) : CallCfg :=
      CallCfg.ofFn pl $machCFG $hints mcs .sysv

    private abbrev $mcsName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx : SepProp} {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block) : Nat :=
      deps.stackNeedU 2 5600 - ($hints).layout.frameSize

    private abbrev $wpName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx : SepProp} {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
        (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp)
        (wt : WireType) (bid : Nat) (args : List Val) : SepProp :=
      wpBlock onExit ($cfgName pl ($mcsName deps)) $ir ab
        (pmPost $Own $mf heap block wt 99 3 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
          (msgPhysNeedU mode $mf $sc deps.stepPhys deps.errPhys 3 wt () msg bs 99)
          (msgSlotsNeedU mode $mf $sc deps.stepSlots deps.errSlots 3 wt () msg bs 99) ab 64)
        bid args tailPost

    private abbrev $ihName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx : SepProp} {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs rest0 : List (BitVec 8)) (len : BitVec 64)
        (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp)
        (cur : List (BitVec 8)) : Prop :=
      ∀ (nextM : $M) (nextCur : List (BitVec 8)) (nextP nextS : Nat),
        nextCur.length < cur.length → nextCur.length ≤ rest0.length →
        $vecLen nextM + nextCur.length ≤ deps.maxVecCap →
        mergeLoopBin $mf (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 98 =
          mergeLoopBin $mf (nextCur.length - (rest0.length - len.toNat)) nextM nextCur (rest0.length - len.toNat) 98 →
        LoopBudgetU mode $mf $sc deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots
          3 physAvail slotsAvail () msg bs 99 () nextM nextCur (rest0.length - len.toNat) 98 nextP nextS →
        (ctx ∗ ptsTo (ab 0) .full (leBytes128 cst16Word) ∗ ptsToUninit (ab 0 + 16#64) 48 ∗
          $Own block msgPtr .full nextM ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs nextCur ∗ ptsTo dataPtr dq bs ∗ heap nextP nextS) ⊢
        $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
          .lengthDelimited 9 [.i64 slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)),
            .i64 bufPtrPtr, .i64 msgPtr, .i64 1#64, .i64 8#64]

    private theorem $err6Name {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
        {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
        (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}
        (hlin : mode = .linear) (wt : WireType) (mErr : $M)
        (boxPtr : BitVec 64) (k : Nat) (hk : k ≤ 3) (pa' sa' : Nat) (e : DecodeErr)
        (hmm : mergeMessage $mf wt msg bs 99 = .error e)
        (hpa' : physAvail - msgPhysNeedU mode $mf $sc deps.stepPhys deps.errPhys 3 wt () msg bs 99 ≤ pa')
        (hsa' : slotsAvail - msgSlotsNeedU mode $mf $sc deps.stepSlots deps.errSlots 3 wt () msg bs 99 ≤ sa') :
        (ctx ∗ ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 48 ∗ $Own block msgPtr .full mErr ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
          ProstDecodeErrOwn block boxPtr k ∗ heap pa' sa') ⊢
        $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
          wt 6 [.i64 boxPtr] := by
      subst hlin; iStart as [#hctx ha16 ha48 hm hb hs hd herr hh]
      iDestruct (uninit_rejoin_at (ab 0) 16 48 (by decide)) with [ha16 ha48] as ha64
      iDestruct (prostDecodeErrOwn_mono block boxPtr hk) with [herr] as herr3
      wp_steps; wp_ret; iApply (pm_ret_err (pa := pa') (sa := sa') mErr hmm hpa' hsa'); iFrame

    private theorem $err6CstName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
        {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
        (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}
        (hlin : mode = .linear) (wt : WireType) (mErr : $M)
        (boxPtr : BitVec 64) (k : Nat) (hk : k ≤ 3) (pa' sa' : Nat) (e : DecodeErr)
        (hmm : mergeMessage $mf wt msg bs 99 = .error e)
        (hpa' : physAvail - msgPhysNeedU mode $mf $sc deps.stepPhys deps.errPhys 3 wt () msg bs 99 ≤ pa')
        (hsa' : slotsAvail - msgSlotsNeedU mode $mf $sc deps.stepSlots deps.errSlots 3 wt () msg bs 99 ≤ sa') :
        (ctx ∗ ptsTo (ab 0) .full (leBytes128 cst16Word) ∗ ptsToUninit (ab 0 + 16#64) 48 ∗ $Own block msgPtr .full mErr ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
          ProstDecodeErrOwn block boxPtr k ∗ heap pa' sa') ⊢
        $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
          wt 6 [.i64 boxPtr] := by
      iStart as [#hctx hcst ha48 hm hb hs hd herr hh]
      iMod (ptsTo_16_to_uninit (ab 0) cst16Word) with [hcst] as ha16
      iApply ($err6Name deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
        hlin wt mErr boxPtr k hk pa' sa' e hmm hpa' hsa'); iFrame

    private theorem $okRetName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
        {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
        (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}
        (msg' : $M) (cur : List (BitVec 8)) (curPhys curSlots : Nat)
        (hmm : mergeMessage $mf .lengthDelimited msg bs 99 = .ok (msg', cur))
        (hpa' : physAvail - msgPhysNeedU mode $mf $sc deps.stepPhys deps.errPhys 3 .lengthDelimited () msg bs 99 ≤ curPhys)
        (hsa' : slotsAvail - msgSlotsNeedU mode $mf $sc deps.stepSlots deps.errSlots 3 .lengthDelimited () msg bs 99 ≤ curSlots) :
        (ctx ∗ ptsTo (ab 0) .full (leBytes128 cst16Word) ∗ ptsToUninit (ab 0 + 16#64) 48 ∗ $Own block msgPtr .full msg' ∗
          ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) cur ∗
          ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
        $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
          .lengthDelimited $okBid [] := by
      iStart as [#hctx hcst ha48 hm hbuf hd hh]
      iMod (ptsTo_16_to_uninit (ab 0) cst16Word) with [hcst] as ha16
      iDestruct (uninit_rejoin_at (ab 0) 16 48 (by decide)) with [ha16 ha48] as ha64
      wp_steps; wp_jump; wp_steps; wp_ret
      iApply (pm_ret_ok (pa := curPhys) (sa := curSlots) hmm hpa' hsa'); iFrame

    private theorem $err5Name {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
        {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
        (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}
        (hlin : mode = .linear) (wt : WireType) (mErr : $M)
        (k : Nat) (hk : k < 11) (tailBs : List (BitVec 8)) (ht : tailBs.length ≤ 40)
        (pa sa : Nat) (e : DecodeErr) (hab0 : (ab 0).toNat + 64 ≤ 2 ^ 64)
        (hmm : mergeMessage $mf wt msg bs 99 = .error e)
        (hp_e : deps.errPhys ≤ pa) (hs_e : deps.errSlots ≤ sa)
        (hpa' : physAvail - msgPhysNeedU mode $mf $sc deps.stepPhys deps.errPhys 3 wt () msg bs 99 ≤ pa - deps.errPhys)
        (hsa' : slotsAvail - msgSlotsNeedU mode $mf $sc deps.stepSlots deps.errSlots 3 wt () msg bs 99 ≤ sa - deps.errSlots) :
        (ctx ∗ ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
          ptsTo (ab 0 + 16#64 + 8#64) .full tailBs ∗
          ptsToUninit (ab 0 + 16#64 + BitVec.ofNat 64 (8 + tailBs.length)) (40 - tailBs.length) ∗
          $Own block msgPtr .full mErr ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
        $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
          wt 5 [.i64 (0x8000000000000000#64 + BitVec.ofNat 64 k)] := by
      subst hlin; have hstk := deps.baseCalleeStack_bounds
      have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
      have hab16 : (ab 0 + 16#64).toNat + 48 ≤ 2 ^ 64 := add_bnd_v2 (off := 16) (sz := 48) hab0
      have hchk : ($cfgName pl ($mcsName deps)).checkCall (some 1) 1 1 (CallSig.c 1 1 (32 + deps.allocStack) .sysv) false 0 0 = true :=
        checkCall_ofFn_c pl $machCFG $hints ($mcsName deps) 1 1 1 (32 + deps.allocStack) (hstk := by
          dsimp only [$mcsName:term, $hints:term, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
      let init := leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) ++ tailBs
      have hkt := pm_errKind_tail_ok k hk tailBs ht
      have hspec := fnSpecAt_errFromUninit (err_from_uninit_u_ok deps rfl (ab 0 + 16#64) init 0 pa sa)
      rw [show pl.symAddr Defs.extProstDecodeErrorFromSym = ($cfgName pl ($mcsName deps)).symAddr 1 from rfl] at hspec
      iStart as [#hctx ha16 h8 htail hrem hm hb hs hd hh]
      pm_norm_err_addrs; wp_steps
      pm_do_errFrom hctx, hspec, (prostErrFromUninitV2Spec heap block (ab 0 + 16#64) init 0 pa sa deps.allocStack),
        (ab 0 + 16#64), (0x8000000000000000#64 + BitVec.ofNat 64 k), tailBs, ht,
        [h8 htail hrem hh], ⟨rfl, hab16, hkt.1, hkt.2.1, hkt.2.2, by omega, by omega⟩ => retF ha48' herr hh'
      wp_jump
      iApply ($err6Name deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
        rfl wt mErr retF 0 (by decide) (pa - prostErrStepPhys) (sa - prostErrStepSlots) e hmm (by omega) (by omega))
      iFrame

    private theorem $err5CstName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
        {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
        (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}
        (hlin : mode = .linear) (wt : WireType) (mErr : $M)
        (k : Nat) (hk : k < 11) (tailBs : List (BitVec 8)) (ht : tailBs.length ≤ 40)
        (pa sa : Nat) (e : DecodeErr) (hab0 : (ab 0).toNat + 64 ≤ 2 ^ 64)
        (hmm : mergeMessage $mf wt msg bs 99 = .error e)
        (hp_e : deps.errPhys ≤ pa) (hs_e : deps.errSlots ≤ sa)
        (hpa' : physAvail - msgPhysNeedU mode $mf $sc deps.stepPhys deps.errPhys 3 wt () msg bs 99 ≤ pa - deps.errPhys)
        (hsa' : slotsAvail - msgSlotsNeedU mode $mf $sc deps.stepSlots deps.errSlots 3 wt () msg bs 99 ≤ sa - deps.errSlots) :
        (ctx ∗ ptsTo (ab 0) .full (leBytes128 cst16Word) ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
          ptsTo (ab 0 + 16#64 + 8#64) .full tailBs ∗
          ptsToUninit (ab 0 + 16#64 + BitVec.ofNat 64 (8 + tailBs.length)) (40 - tailBs.length) ∗
          $Own block msgPtr .full mErr ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
        $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
          wt 5 [.i64 (0x8000000000000000#64 + BitVec.ofNat 64 k)] := by
      iStart as [#hctx hcst h8 htail hrem hm hb hs hd hh]
      iMod (ptsTo_16_to_uninit (ab 0) cst16Word) with [hcst] as ha16
      iApply ($err5Name deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
        hlin wt mErr k hk tailBs ht pa sa e hab0 hmm hp_e hs_e hpa' hsa'); iFrame

    private theorem $errPushName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
        {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
        (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}
        (hlin : mode = .linear) (wt : WireType) (mErr : $M)
        (boxPtr msgStr msgLen fldStr fldLen : BitVec 64) (k : Nat) (hk : k + 1 ≤ 3)
        (pa sa : Nat) (e : DecodeErr)
        (hmm : mergeMessage $mf wt msg bs 99 = .error e)
        (hp_s : prostErrStepPhys ≤ pa) (hs_s : prostErrStepSlots ≤ sa)
        (hpa' : physAvail - msgPhysNeedU mode $mf $sc deps.stepPhys deps.errPhys 3 wt () msg bs 99 ≤ pa - prostErrStepPhys)
        (hsa' : slotsAvail - msgSlotsNeedU mode $mf $sc deps.stepSlots deps.errSlots 3 wt () msg bs 99 ≤ sa - prostErrStepSlots) :
        (ctx ∗ ptsTo (ab 0) .full (leBytes128 cst16Word) ∗ ptsTo (ab 0 + 16#64) .full (leBytes64 boxPtr) ∗
          ptsToUninit (ab 0 + 16#64 + 8#64) 40 ∗ $Own block msgPtr .full mErr ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
          ProstDecodeErrOwn block boxPtr k ∗ heap pa sa) ⊢
        $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
          wt $pushBid [.i64 msgStr, .i64 msgLen, .i64 fldStr, .i64 fldLen] := by
      subst hlin; have hstk := deps.baseCalleeStack_bounds
      have hchk : ($cfgName pl ($mcsName deps)).checkCall (some 0) 5 0 (CallSig.c 5 0 (176 + Nat.max deps.allocStack deps.reallocStack) .sysv) false 0 0 = true :=
        checkCall_ofFn_c pl $machCFG $hints ($mcsName deps) 0 5 0 (176 + Nat.max deps.allocStack deps.reallocStack) (hstk := by
          dsimp only [$mcsName:term, $hints:term, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
      let entry : ProstStackEntry := ⟨msgStr, msgLen, fldStr, fldLen⟩
      have hspec := fnSpecAt_errPushWrap (err_push_wrap_u_ok deps rfl (ab 0 + 16#64) boxPtr entry k pa sa)
      rw [show pl.symAddr Defs.extProstDecodeErrorPushSym = ($cfgName pl ($mcsName deps)).symAddr 0 from rfl] at hspec
      iStart as [#hctx hcst hbox ha40 hm hb hs hd herr hh]
      iMod (ptsTo_16_to_uninit (ab 0) cst16Word) with [hcst] as ha16
      pm_do_errPush hctx, hspec,
        (prostErrPushWrapV2Spec heap block (ab 0 + 16#64) boxPtr entry k pa sa deps.allocStack deps.reallocStack),
        (ab 0 + 16#64), boxPtr, [hbox ha40 herr hh], ⟨rfl, rfl, rfl, rfl, rfl, by omega, hp_s, hs_s⟩ => pa' sa' hpe ha48 herr' hh'
      wp_jump
      iApply ($err6Name deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
        rfl wt mErr boxPtr (k + 1) hk pa' sa' e hmm (by omega) (by omega))
      iFrame

    private theorem $skipName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
        {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs rest0 : List (BitVec 8)) (len : BitVec 64)
        (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}
        (hbs_max : bs.length ≤ deps.maxWireLen)
        (hdv0 : decodeVarint bs = .ok (len, rest0)) (hr0_le : rest0.length ≤ bs.length) (hlen_le : len.toNat ≤ rest0.length)
        (curM : $M) (cur rest : List (BitVec 8)) (keyVal : BitVec 64) (wt_f : WireType) (curPhys curSlots : Nat)
        (hcur_le : cur.length ≤ rest0.length) (hvec_cur : $vecLen curM + cur.length ≤ deps.maxVecCap)
        (hgt : rest0.length - len.toNat < cur.length) (hlt_dv : rest.length < cur.length)
        (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
        (hnot_can : $sc () curM (keyVal.truncate 32 >>> 3) wt_f rest = none)
        (hmf_skip : $mf curM (keyVal.truncate 32 >>> 3) wt_f rest 98 =
          (skipField wt_f (keyVal.truncate 32 >>> 3) rest 98 >>= fun rest' => .ok (curM, rest')))
        (hdk : decodeKey cur = .ok ((keyVal.truncate 32 >>> 3, wt_f), rest))
        (hloop_eq : mergeLoopBin $mf (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 98 =
          mergeLoopBin $mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 98)
        (hb : LoopBudgetU mode $mf $sc deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots
          3 physAvail slotsAvail () msg bs 99 () curM cur (rest0.length - len.toNat) 98 curPhys curSlots)
        (hih : $ihName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab tailPost cur) :
        (ctx ∗ ptsTo (ab 0) .full (leBytes128 cst16Word) ∗ ptsToUninit (ab 0 + 16#64) 48 ∗
          $Own block msgPtr .full curM ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
        $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
          .lengthDelimited 8 [.i64 bufPtrPtr, .i64 (keyVal &&& 7#64),
            .i64 (BitVec.zeroExtend 64 (keyVal.truncate 32 >>> 3)), .i64 slicePtr,
            .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 msgPtr, .i64 1#64, .i64 8#64] := by
      have hlin := loopU_step_not_canon hgt hdk hnot_can hb
      subst hlin; have ⟨hc_p, hc_s⟩ := AutoArm64W1S3Base.loopBudgetU_has_step_lin hgt rfl hb
      have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
      have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds; have hstk := deps.baseCalleeStack_bounds
      have hchk_sk : ($cfgName pl ($mcsName deps)).checkCall (some 2) 4 1 (CallSig.c 4 1 deps.skipStack .sysv) false 0 0 = true :=
        checkCall_ofFn_c pl $machCFG $hints ($mcsName deps) 2 4 1 deps.skipStack (hstk := by
          dsimp only [$mcsName:term, $hints:term, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
      have hspec_sk := fnSpecAt_atom_add_zero (fnSpecAt_subSkipField
        (sub_skip_field_u_ok deps rfl wt_f (keyVal.truncate 32 >>> 3) 98 bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots (by omega)))
      rw [show pl.atomAddr skipFieldAtom.id + 0#64 = ($cfgName pl ($mcsName deps)).symAddr 2 from rfl] at hspec_sk
      iStart as [#hctx hcst ha48 hmsg hcur hdata hh]
      pm_skip_arm_ne hctx, hspec_sk,
        (subSkipFieldV2Spec heap block wt_f (keyVal.truncate 32 >>> 3) 98 bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots deps.skipPhys deps.skipSlots deps.skipStack),
        [hmsg hcur hdata hh], ⟨hwt_tr8.symm, pm_tag_trunc32_zext64 _, rfl, rfl, by omega, by omega, by omega⟩,
        (), curM, $hprefix, hdv0, hlen_le, hgt, hdk, hloop_eq, hb,
        flexToOwn := Entails.rfl,
        stepErr := (fun esk hsk => by rw [hmf_skip, hsk]; rfl),
        stepOk := (fun rest' hsk => by rw [hmf_skip, hsk]; rfl),
        errRet := (fun hlin bp pa sa e hmm hpa hsa =>
          $err6CstName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
            hlin .lengthDelimited curM bp 1 (by decide) pa sa e hmm hpa hsa)
        => rest' hlt_sk hloop' hb'
      iApply (hih curM rest' curPhys curSlots (by omega) (by omega) (by omega) hloop' hb'); iFrame

    private theorem $loopName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
        {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs rest0 : List (BitVec 8)) (len : BitVec 64)
        (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}
        (hab0 : (ab 0).toNat + 64 ≤ 2 ^ 64) (hbs_max : bs.length ≤ deps.maxWireLen)
        (hdv0 : decodeVarint bs = .ok (len, rest0)) (hr0_sub : rest0 = bs.drop (bs.length - rest0.length))
        (hr0_le : rest0.length ≤ bs.length) (hlen_le : len.toNat ≤ rest0.length)
        (hdisp : ∀ (curM : $M) (cur rest : List (BitVec 8)) (keyVal : BitVec 64) (wt_f : WireType) (curPhys curSlots : Nat),
            cur.length ≤ rest0.length → $vecLen curM + cur.length ≤ deps.maxVecCap →
            rest0.length - len.toNat < cur.length → rest.length < cur.length →
            wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8 →
            decodeKey cur = .ok ((keyVal.truncate 32 >>> 3, wt_f), rest) →
            mergeLoopBin $mf (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 98 =
              mergeLoopBin $mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 98 →
            LoopBudgetU mode $mf $sc deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots
              3 physAvail slotsAvail () msg bs 99 () curM cur (rest0.length - len.toNat) 98 curPhys curSlots →
            $ihName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab tailPost cur →
            (ctx ∗ ptsTo (ab 0) .full (leBytes128 cst16Word) ∗ ptsToUninit (ab 0 + 16#64) 48 ∗
              $Own block msgPtr .full curM ∗
              ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
            $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
              .lengthDelimited 14 $b14Args) :
        ∀ (fuel : Nat) (curM : $M) (cur : List (BitVec 8)) (curPhys curSlots : Nat),
          cur.length ≤ fuel → cur.length ≤ rest0.length → $vecLen curM + cur.length ≤ deps.maxVecCap →
          mergeLoopBin $mf (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 98 =
            mergeLoopBin $mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 98 →
          LoopBudgetU mode $mf $sc deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots
            3 physAvail slotsAvail () msg bs 99 () curM cur (rest0.length - len.toNat) 98 curPhys curSlots →
          (ctx ∗ ptsTo (ab 0) .full (leBytes128 cst16Word) ∗ ptsToUninit (ab 0 + 16#64) 48 ∗
            $Own block msgPtr .full curM ∗
            ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
          $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
            .lengthDelimited 9 [.i64 slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)),
              .i64 bufPtrPtr, .i64 msgPtr, .i64 1#64, .i64 8#64] := by
      have hmax_lt := deps.h_maxWireLen_lt; have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
      have hstk := deps.baseCalleeStack_bounds
      have hchk_dv : ($cfgName pl ($mcsName deps)).checkCall (some 3) 1 2 (CallSig.c 1 2 deps.varintStack .sysv) false 0 0 = true :=
        checkCall_ofFn_c pl $machCFG $hints ($mcsName deps) 3 1 2 deps.varintStack
          (hstk := stackNeedU_varint_le deps 2 5600 128 (by decide) (by decide))
      intro fuel
      refine Nat.strongRecOn fuel fun fuel ih curM cur curPhys curSlots hfuel hcur_le hvec_cur hloop_eq hb => ?_
      have hcur_lt64 : cur.length < 2 ^ 64 := by omega
      have hlim_lt64 : rest0.length - len.toNat < 2 ^ 64 := by omega
      have hdv_b := fun (hgt : rest0.length - len.toNat < cur.length) => loopBudgetU_varint_le deps hgt hb
      have hih_next : $ihName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab tailPost cur :=
        fun nm nc np ns hlt hle => ih nc.length (by omega) nm nc np ns (Nat.le_refl _) hle
      iStart as [#hctx hcst ha48 hmsg hcur hdata hh]
      pm_loop_key_cascade bufPtrPtr, slicePtr, dataPtr, bs, rest0, len, cur, (ab 0 + 16#64),
        [hctx ha48 hmsg hcur hdata hh], $hprefix, hdv0, hr0_sub, hr0_le, hlen_le,
        hcur_lt64, hlim_lt64, hloop_eq, hb,
        (by
          have h := fnSpecAt_atom_add_zero (fnSpecAt_subDecodeVarint
            (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs cur curPhys curSlots (by omega)
              (AutoArm64W1S3Base.loopBudgetU_decode_varint_ok_or_lin ‹rest0.length - len.toNat < cur.length› hb)))
          rw [show pl.atomAddr decodeVarintAtom.id + 0#64 = ($cfgName pl ($mcsName deps)).symAddr 3 from rfl] at h; exact h),
        (subDecodeVarintV2Spec heap block bufPtrPtr slicePtr dataPtr dq bs cur curPhys curSlots deps.varintPhys deps.varintSlots deps.varintStack),
        (hdv_b ‹_›).1, (hdv_b ‹_›).2,
        flexToOwn := Entails.rfl,
        okRet := (fun hmm hpa hsa =>
          $okRetName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab curM cur curPhys curSlots hmm hpa hsa),
        errRet := (fun hlin bp pa sa e hmm hpa hsa =>
          $err6CstName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
            hlin .lengthDelimited curM bp 1 (by decide) pa sa e hmm hpa hsa),
        errStore := (fun hlin k hk tbs ht e hmm hp hs hpa hsa =>
          $err5CstName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
            hlin .lengthDelimited curM k hk tbs ht curPhys curSlots e hab0 hmm hp hs hpa hsa)
        => keyVal rest wt_f tag hgt hlt_dv hwt_lt hwt_tr8 hdk
      iApply (hdisp curM cur rest keyVal wt_f curPhys curSlots
        hcur_le hvec_cur hgt hlt_dv hwt_tr8 hdk hloop_eq hb hih_next); iFrame

    private theorem $entryName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
        {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (wt : WireType)
        (hbs_max : bs.length ≤ deps.maxWireLen)
        (hvec_max : $vecLen msg + bs.length ≤ deps.maxVecCap)
        (hcan : mode = .canon → (mergeMsgCanon $mf $sc wt () msg bs 99).isSome = true)
        (hcode : ctx ⊢ CodeAtomLoaded $atom pl)
        (h_ro_cst16 : ctx ⊢ RODataAtomLoaded $cst16Atom pl)
        (hven : AtomNoVeneers pl ($atom).id $callOffs)
        (hdisp : ∀ (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp)
          (rest0 : List (BitVec 8)) (len : BitVec 64),
          (ab 0).toNat + 64 ≤ 2 ^ 64 → decodeVarint bs = .ok (len, rest0) →
          rest0.length ≤ bs.length → len.toNat ≤ rest0.length →
          ∀ (curM : $M) (cur rest : List (BitVec 8)) (keyVal : BitVec 64) (wt_f : WireType) (curPhys curSlots : Nat),
            cur.length ≤ rest0.length → $vecLen curM + cur.length ≤ deps.maxVecCap →
            rest0.length - len.toNat < cur.length → rest.length < cur.length →
            wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8 →
            decodeKey cur = .ok ((keyVal.truncate 32 >>> 3, wt_f), rest) →
            mergeLoopBin $mf (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 98 =
              mergeLoopBin $mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 98 →
            LoopBudgetU mode $mf $sc deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots
              3 physAvail slotsAvail () msg bs 99 () curM cur (rest0.length - len.toNat) 98 curPhys curSlots →
            $ihName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab tailPost cur →
            (ctx ∗ ptsTo (ab 0) .full (leBytes128 cst16Word) ∗ ptsToUninit (ab 0 + 16#64) 48 ∗
              $Own block msgPtr .full curM ∗
              ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
            $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
              .lengthDelimited 14 $b14Args) :
        AbiCallOk onExit (pl.atomAddr ($atom).id) ctx
          (prostMessageMergeUnifiedSpec $Own $Own $mf
            heap block wt 99 3 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
            (msgPhysNeedU mode $mf $sc deps.stepPhys deps.errPhys 3 wt () msg bs 99)
            (msgSlotsNeedU mode $mf $sc deps.stepSlots deps.errSlots 3 wt () msg bs 99)
            (deps.stackNeedU 2 5600)) := by
      have hmax_lt := deps.h_maxWireLen_lt; have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
      have hstk := deps.baseCalleeStack_bounds
      have hframe : ($hints).layout.frameSize < deps.stackNeedU 2 5600 := by
        cases mode <;> dsimp only [$hints:term, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed] <;> omega
      have hchkShape : VDec.V2.checkFnCallSpecShape $machCFG $hints $ir
          (CallSig.c 3 1 0 .sysv).argLocs (CallSig.c 3 1 0 .sysv).retLocs = true := by
        dsimp only [CallSig.c]; decide
      refine liftFn_prostMerge_abiCallOk $atom $machCFG $hints $ir $callOffs 64
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (hcode := hcode) (hven_no := hven) (hdec := $decomp) (hframe := hframe)
        (hchkShape := hchkShape) (hbody := ?_)
      intro ab wtVal tailPost hab0 hwt_tr _hdep hbs_lt62 hphys hslots
      have hchk_dv : ($cfgName pl ($mcsName deps)).checkCall (some 3) 1 2 (CallSig.c 1 2 deps.varintStack .sysv) false 0 0 = true :=
        checkCall_ofFn_c pl $machCFG $hints ($mcsName deps) 3 1 2 deps.varintStack
          (hstk := stackNeedU_varint_le deps 2 5600 128 (by decide) (by decide))
      iStart as [#hctx ha64 hmsg hbuf hdata hh]
      iDestruct (Entails.of_eq (uninit_split_at (ab 0) 16 48 (by decide))) with [ha64] as [ha16 ha48]
      pm_entry_styleA $mf, msg, 99, 98,
        bufPtrPtr, slicePtr, dataPtr, bs, wt, wtVal, hwt_tr, (ab 0 + 16#64),
        [hctx ha48 hmsg hbuf hdata hh], $hprefix, hcan, hphys, hslots, deps,
        (by
          have h := fnSpecAt_atom_add_zero (fnSpecAt_subDecodeVarint
            (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs bs physAvail slotsAvail hbs_max (entry_dv_ok_or_lin hcan)))
          rw [show pl.atomAddr decodeVarintAtom.id + 0#64 = ($cfgName pl ($mcsName deps)).symAddr 3 from rfl] at h; exact h),
        (subDecodeVarintV2Spec heap block bufPtrPtr slicePtr dataPtr dq bs bs physAvail slotsAvail deps.varintPhys deps.varintSlots deps.varintStack),
        flexToOwn := Entails.rfl,
        errRet := (fun hlin bp pa sa e hmm hpa hsa =>
          $err6Name deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
            hlin .lengthDelimited msg bp 1 (by decide) pa sa e hmm hpa hsa),
        errStore := (fun hlin wt' k hk tbs ht e hmm hp hs hpa hsa =>
          $err5Name deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
            hlin wt' msg k hk tbs ht physAvail slotsAvail e hab0 hmm hp hs hpa hsa)
        => len rest0 hdv0 hlt0 hr0_sub hr0_lt64 hlen_le hb0 hcur
      have hro_ent := Entails.trans h_ro_cst16 (ro_cst16_ptsTo $cst16Atom pl)
      rw [show pl.atomAddr ($cst16Atom).id + 0#64 = ($cfgName pl ($mcsName deps)).symAddr $cst16Sym from rfl] at hro_ent
      dsimp only [$cfgName:term, CallCfg.ofFn, VDec.V2.symAddrOfSigs] at hro_ent
      iDestruct (hro_ent) with [#hctx] as #hro
      wp_steps; wp_jump
      iDestruct (Entails.of_eq (by rw [AtomSep.word128OfBytesLE_leBytes128] :
        ptsTo (ab 0) .full (leBytes128 (word128OfBytesLE (leBytes128 cst16Word) 0)) =
        ptsTo (ab 0) .full (leBytes128 cst16Word))) with [ha16] as hcst
      iClear hro
      iApply ($loopName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab
        hab0 hbs_max hdv0 hr0_sub (Nat.le_of_lt hlt0) hlen_le
        (hdisp ab tailPost rest0 len hab0 hdv0 (Nat.le_of_lt hlt0) hlen_le)
        rest0.length msg rest0 physAvail slotsAvail (Nat.le_refl _) (Nat.le_refl _) (by omega) rfl hb0); iFrame
  )

local macro "def_v2_direct_uc_arm"
    armName:ident cfgName:ident mcsName:ident wpName:ident ihName:ident errPushName:ident
    machCFG:ident hints:ident M:term:max Own:ident mf:term:max sc:term:max hprefix:ident vecLen:term:max
    ucKind:num ucSym:num entryBid:num callBid:num restFn:term:max : command => do
  let isA := ucKind.getNat == 0
  let ucAtom ← if isA then `(ident| mergeUnchunkedEkSentCt1ReceivedAtom) else `(ident| mergeUnchunkedCt1SentAtom)
  let ucOffs ← if isA then `(ident| unchunkedEkSentCt1ReceivedCallOffs) else `(ident| unchunkedCt1SentCallOffs)
  let ucTy ← if isA then `(term| V1State.Unchunked.EkSentCt1Received) else `(term| V1State.Unchunked.Ct1Sent)
  let ucMf ← if isA then `(term| V1State.Unchunked.EkSentCt1Received.mergeField) else `(term| V1State.Unchunked.Ct1Sent.mergeField)
  let ucSc ← if isA then `(ident| ucEkSentCt1RecvStepCanon) else `(ident| ucCt1SentStepCanon)
  let ucFrCanon ← if isA then `(term| (mode == .canon, mode == .canon)) else `(term| (mode == .canon, mode == .canon, mode == .canon))
  let ucFrTrue ← if isA then `(term| (true, true)) else `(term| (true, true, true))
  let ucFlex ← if isA then `(ident| UcEkSentCt1RecvFlexOwn) else `(ident| UcCt1SentFlexOwn)
  let ucPb ← if isA then `(ident| UnchunkedEkSentCt1ReceivedPBOwn) else `(ident| UnchunkedCt1SentPBOwn)
  let ucOpt ← if isA then `(ident| OptUnchunkedEkSentCt1ReceivedPBOwn) else `(ident| OptUnchunkedCt1SentPBOwn)
  let ucMerge ← if isA then `(ident| merge_unchunked_ek_sent_ct1_received_unified_atom_ok) else `(ident| merge_unchunked_ct1_sent_unified_atom_ok)
  let ucNone ← if isA then `(ident| optUcEkSentCt1Recv_none_to_uninit_v2) else `(ident| optUcCt1Sent_none_to_uninit_v2)
  let ucDef ← if isA then `(ident| ucEkSentCt1RecvFlexOwn_of_v2_stps) else `(ident| ucCt1SentFlexOwn_of_v2_stps)
  let ucOpen ← if isA then `(ident| ucEkSentCt1RecvPBOwn_open_cap) else `(ident| ucCt1SentPBOwn_open_cap)
  let ucDrop ← if isA then `(term| 48) else `(term| 72)
  let u0c := Lean.mkIdent `u0_clean
  let u10c := Lean.mkIdent `u10_clean
  let u20c := Lean.mkIdent `u20_clean
  let u30c := Lean.mkIdent `u30_clean
  let destructNoneTac ← if isA then
    `(tactic| iMod ($ucNone msgPtr tail ht_p.2) with [hniche htail] as [$u0c:ident [$u10c:ident [u20 [u28 [ht40 u60]]]]])
  else
    `(tactic| iMod ($ucNone msgPtr tail ht_p.2) with [hniche htail] as [$u0c:ident [$u10c:ident [$u20c:ident [$u30c:ident [u40 [ht40 u78]]]]]])
  `(
    private theorem $armName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
        {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs rest0 : List (BitVec 8)) (len : BitVec 64)
        (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}
        (hbs_max : bs.length ≤ deps.maxWireLen)
        (hcode_uc : ctx ⊢ CodeAtomLoaded $ucAtom pl) (hcode_auth : ctx ⊢ CodeAtomLoaded mergeAuthenticatorAtom pl)
        (h_ro_cst8_48 : ctx ⊢ RODataAtomLoaded cst8_off48Atom pl)
        (hven_uc : AtomNoVeneers pl ($ucAtom).id $ucOffs) (hven_auth : AtomNoVeneers pl mergeAuthenticatorAtom.id authenticatorCallOffs)
        (hdv0 : decodeVarint bs = .ok (len, rest0)) (hr0_le : rest0.length ≤ bs.length) (hlen_le : len.toNat ≤ rest0.length)
        (curM : $M) (cur rest : List (BitVec 8)) (keyVal : BitVec 64) (wt_f : WireType) (curPhys curSlots : Nat)
        (hcur_le : cur.length ≤ rest0.length) (hvec_cur : $vecLen curM + cur.length ≤ deps.maxVecCap)
        (hgt : rest0.length - len.toNat < cur.length) (hlt_dv : rest.length < cur.length)
        (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
        (hdk : decodeKey cur = .ok ((1#32, wt_f), rest))
        (hloop_eq : mergeLoopBin $mf (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 98 =
          mergeLoopBin $mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 98)
        (hb : LoopBudgetU mode $mf $sc deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots
          3 physAvail slotsAvail () msg bs 99 () curM cur (rest0.length - len.toNat) 98 curPhys curSlots)
        (hih : $ihName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab tailPost cur) :
        (ctx ∗ ptsTo (ab 0) .full (leBytes128 cst16Word) ∗ ptsToUninit (ab 0 + 16#64) 48 ∗
          $Own block msgPtr .full curM ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
        $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
          .lengthDelimited $entryBid [.i64 msgPtr, .i64 bufPtrPtr, .i64 (keyVal &&& 7#64), .i64 1#64,
            .i64 slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 8#64] := by
      have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
      have hmax_lt := deps.h_maxWireLen_lt; have hstk := deps.baseCalleeStack_bounds
      have hchk_uc : ($cfgName pl ($mcsName deps)).checkCall (some $ucSym) 3 1 (CallSig.c 3 1 (deps.stackNeedU 1 5472) .sysv) false 0 0 = true :=
        checkCall_ofFn_c pl $machCFG $hints ($mcsName deps) $ucSym 3 1 (deps.stackNeedU 1 5472)
          (hstk := stackNeedU_sub_le deps 1 2 5472 5600 128 (by decide) (by decide) (by decide))
      have hcall : ∀ (uInit : $ucTy) (FieldRest : SepProp),
          uInit = curM.uc.getD default → (mode = .canon → curM.uc = none) →
          (∀ u' : $ucTy, ($ucPb block msgPtr .full u' ∗ FieldRest) ⊢ $Own block msgPtr .full { curM with uc := some u' }) →
          (ctx ∗ ptsTo (ab 0) .full (leBytes128 cst16Word) ∗ ptsToUninit (ab 0 + 16#64) 48 ∗
            $ucFlex $ucFrCanon block msgPtr uInit ∗ FieldRest ∗
            ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
          $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
            .lengthDelimited $callBid [.i64 msgPtr, .i64 bufPtrPtr, .i64 (keyVal &&& 7#64),
              .i64 slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 1#64, .i64 8#64] := by
        intro uInit FieldRest hu_init hu_can hpack
        have herr_imp : ∀ e, mergeMessage $ucMf wt_f uInit rest 98 = .error e → $mf curM 1#32 wt_f rest 98 = .error e := by
          intro e he; subst hu_init; simp [$mf:term, mergeOptMessage_err he, Bind.bind, Except.bind]
        have hok_imp : ∀ u' rest', mergeMessage $ucMf wt_f uInit rest 98 = .ok (u', rest') →
            $mf curM 1#32 wt_f rest 98 = .ok ({ curM with uc := some u' }, rest') := by
          intro u' rest' hok; subst hu_init; simp [$mf:term, mergeOptMessage_ok hok, Bind.bind, Except.bind]
        have ⟨hsub_p, hsub_s, hsub_can, hcan_eq⟩ := sub_msg_need_le_u
          (subSc := $ucSc) (subF0 := $ucFrCanon) (nextF := ()) (by decide : 2 ≤ 3) hgt hlt_dv hdk
          herr_imp (fun u' rest' hok => ⟨{ curM with uc := some u' }, hok_imp u' rest' hok⟩)
          (fun hcan f' p s hsc => by
            have hnone := hu_can hcan; have hinit_eq : uInit = default := by rw [hu_init, hnone]; rfl
            subst hcan; subst hinit_eq
            rcases hmc : mergeMsgCanon $ucMf $ucSc wt_f $ucFrTrue default rest 98 with _ | ⟨rf, p0, s0⟩
            · simp [$sc:term, hnone, hmc] at hsc
            · simp [$sc:term, hnone, hmc] at hsc; rcases hsc with ⟨hp0, hs0⟩; cases f'; subst hp0 hs0; exact ⟨rfl, rf, by simpa only [beq_self_eq_true] using hmc⟩) hb
        have hspec_u := fnSpecAt_atom_add_zero (fnSpecAt_subMessageMerge
          (sub_message_merge_u_ok ($ucMerge deps msgPtr bufPtrPtr slicePtr
            (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) dq $ucFrCanon uInit rest
            curPhys curSlots wt_f (by omega) hsub_can hcode_uc hcode_auth h_ro_cst8_48 hven_uc hven_auth)))
        rw [show pl.atomAddr ($ucAtom).id + 0#64 = ($cfgName pl ($mcsName deps)).symAddr $ucSym from rfl] at hspec_u
        iStart as [#hctx hcst ha48 huc hrest hcur hdata hh]
        pm_call_submsg hctx, hspec_u,
          (subMessageMergeV2Spec (fun b p _ u => $ucFlex $ucFrCanon b p u) $ucPb $ucMf
            heap block wt_f 98 2 msgPtr bufPtrPtr slicePtr dataPtr dq uInit bs rest curPhys curSlots
            (msgPhysNeedU mode $ucMf $ucSc deps.stepPhys deps.errPhys 2 wt_f $ucFrCanon uInit rest 98)
            (msgSlotsNeedU mode $ucMf $ucSc deps.stepSlots deps.errSlots 2 wt_f $ucFrCanon uInit rest 98)
            (deps.stackNeedU 1 5472)),
          [huc hcur hdata hh], ⟨hwt_tr8.symm, rfl, rfl, by decide, by omega, hsub_p, hsub_s⟩ => retU hpostU
        rcases hsub : mergeMessage $ucMf wt_f uInit rest 98 with esub | ⟨u', rest'⟩
        · dsimp only; iDestruct hpostU as ⟨%mErrU, %pa', %sa', %hpe, huc', hb', hs', hd', herr, hh'⟩
          iDestruct (pm_err_ptr_ne_zero (block := block) (errPtr := retU) (k := 2)) with [herr] as [%hne0 herr]
          obtain ⟨hlin, e, hmm, _, _⟩ := loopU_err_of_field $hprefix hdv0 hlen_le hgt hdk (herr_imp esub hsub) hloop_eq hb
          subst hlin; obtain ⟨hbp, hbs⟩ := hb
          dsimp only [msgPhysNeedU, msgSlotsNeedU, mergeSlotsNeed] at hpe
          have ⟨hep_rem, hpa_rem⟩ := sub_msg_err_rem (by decide : 2 < 3) hgt hdk hsub (herr_imp esub hsub) hpe.1 hbp
          have ⟨hes_rem, hsa_rem⟩ := sub_msg_err_rem (by decide : 2 < 3) hgt hdk hsub (herr_imp esub hsub) hpe.2 hbs
          wp_steps; wp_branch hnz
          · iDestruct (hpack mErrU) with [huc' hrest] as hm_err
            iDestruct (Entails.of_eq (uninit_split_8 (ab 0 + 16#64) 48 (by decide) (by decide))) with [ha48] as [ha8 ha40]
            pm_norm_err_addrs; wp_steps; wp_jump
            iApply ($errPushName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
              rfl .lengthDelimited { curM with uc := some mErrU } retU _ _ _ _ 2 (by decide) pa' sa' e hmm
              (by omega) (by omega)
              (by dsimp only [msgPhysNeedU] at hpa_rem ⊢; omega)
              (by dsimp only [msgSlotsNeedU, mergeSlotsNeed] at hsa_rem ⊢; omega))
            pm_norm_err_addrs; iFrame
          · exfalso; exact hne0 (by simpa using hnz)
        · dsimp only; iDestruct hpostU as ⟨%pa', %sa', %hpe, huc', hcur', hd', hh'⟩
          have ⟨hlt_s, _⟩ := mergeMessage_suffix hsub
          have ⟨hloop', hb'⟩ := sub_msg_ok_loopU $hprefix hgt hlt_dv hdk hsub (hok_imp u' rest' hsub) hcan_eq hpe.2.1 hpe.2.2 hloop_eq hb
          wp_steps; wp_branch hnz
          · exfalso; simp [hpe.1] at hnz
          · wp_steps; wp_jump
            iDestruct (hpack u') with [huc' hrest] as hm'
            iApply (hih { curM with uc := some u' } rest' pa' sa' (by omega) (by omega) (by dsimp only at hvec_cur ⊢; omega) hloop' hb'); iFrame
      iStart as [#hctx hcst ha48 hm hcur hdata hh]
      unfold $Own; iDestruct hm as ⟨%hb_m, huc_v, hrest⟩
      rcases hopt : curM.uc with _ | u0
      · dsimp only [$ucOpt:term]; iDestruct huc_v as ⟨%tail, %ht_p, hniche, htail⟩
        iDestruct (ptsToU64_to_raw msgPtr vecNoneNicheWord) with [hniche] as hniche
        wp_steps; wp_branch hne
        · exfalso; simp [vecNoneNicheWord, ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry] at hne
        · $destructNoneTac:tactic
          wp_steps; wp_jump
          iApply (hcall default ($restFn block msgPtr curM) (by rw [hopt]; rfl) (fun _ => hopt)
            (fun u' => by iStart as [hu hr]; unfold $Own $ucOpt; iSplit; · exact hb_m
                          · iFrame))
          iFrame
          iApply ($ucDef (mode == .canon) block msgPtr ((tail.drop $ucDrop).take 40) ht_p.1 (by simp [ht_p.2]))
          iFrame
      · have hlin := loopU_step_not_canon hgt hdk (by simp [$sc:term, hopt]) hb
        subst hlin; dsimp only [$ucOpt:term]
        iDestruct ($ucOpen block msgPtr u0) with [huc_v] as ⟨%cap, %R, %hcap_r, hcap_r, hR⟩
        wp_steps; wp_branch hne
        · iDestruct (hcap_r.2) with [hcap_r hR] as huc_fl
          iApply (hcall u0 ($restFn block msgPtr curM) (by rw [hopt]; rfl) (fun h => nomatch h)
            (fun u' => by iStart as [hu hr]; unfold $Own $ucOpt; iSplit; · exact hb_m
                          · iFrame))
          iFrame
        · exfalso; rw [add_flags_niche_eq cap hcap_r.1] at hne; cases hne
  )

local macro "def_v2_direct_poly_arm"
    armName:ident cfgName:ident mcsName:ident wpName:ident ihName:ident errPushName:ident
    machCFG:ident hints:ident M:term:max Own:ident mf:term:max sc:term:max hprefix:ident vecLen:term:max
    isEnc:num fldPos:num tagBV:term:max fieldOff:num subSym:num entryBid:num callBid:num
    getFld:term:max setFld:term:max restFn:term:max : command => do
  let enc := isEnc.getNat == 1
  let fpos := fldPos.getNat
  let subAtom ← if enc then `(ident| mergePolyEncoderAtom) else `(ident| mergePolyDecoderAtom)
  let subOffs ← if enc then `(ident| polyEncoderCallOffs) else `(ident| polyDecoderCallOffs)
  let subTy ← if enc then `(term| PolynomialEncoder) else `(term| PolynomialDecoder)
  let subMf ← if enc then `(term| PolynomialEncoder.mergeField) else `(term| PolynomialDecoder.mergeField)
  let subSc ← if enc then `(ident| polyEncStepCanon) else `(ident| polyDecStepCanon)
  let subFlex ← if enc then `(ident| PolyEncFlexOwn) else `(ident| PolyDecFlexOwn)
  let subPb ← if enc then `(ident| PolynomialEncoderPBOwn) else `(ident| PolynomialDecoderPBOwn)
  let subOpt ← if enc then `(ident| OptPolyEncoderPBOwn) else `(ident| OptPolyDecoderPBOwn)
  let subMerge ← if enc then `(ident| merge_polynomial_encoder_unified_atom_ok) else `(ident| merge_polynomial_decoder_unified_atom_ok)
  let subNone ← if enc then `(ident| optPolyEnc_none_to_uninit_off) else `(ident| optPolyDec_none_to_uninit_off)
  let subDef ← if enc then `(ident| polyEncFlexOwn_of_v2_stps_off) else `(ident| polyDecFlexOwn_of_v2_stps_off)
  let subOpen ← if enc then `(ident| polyEncPBOwn_open_cap) else `(ident| polyDecPBOwn_open_cap)
  let u0c := Lean.mkIdent `u0_clean
  let u10c := Lean.mkIdent `u10_clean
  let u20c := Lean.mkIdent `u20_clean
  let destructNoneTac ← if enc then
    `(tactic| iMod ($subNone msgPtr $fieldOff tail ht_p.2) with [hniche htail] as [$u0c:ident [$u10c:ident [$u20c:ident [u30 hpad]]]])
  else
    `(tactic| iMod ($subNone msgPtr $fieldOff tail ht_p.2) with [hniche htail] as [$u0c:ident [$u10c:ident [u20 hpad]]])
  let optMax ← if enc then `(ident| optEncMax) else `(ident| optDecMax)
  let defZeroTac ← if enc then
    `(tactic| (have : (default : PolynomialEncoder).pts.length = 0 := rfl; have : (default : PolynomialEncoder).polys.length = 0 := rfl))
  else
    `(tactic| (have : (default : PolynomialDecoder).pts.length = 0 := rfl))
  let mkLenLeTerm ← `(term| by
    cases hof : $getFld curM with
    | none => have : subInit = default := by rw [hsub_init, hof]; rfl
              subst this; change 0 + rest.length ≤ deps.maxVecCap; dsimp only at hvec_cur; omega
    | some v => have : subInit = v := by rw [hsub_init, hof]; rfl
                subst this; dsimp only at hof hvec_cur; rw [hof] at hvec_cur
                dsimp only [$optMax:term] at hvec_cur
                try simp only [Nat.max_def, max_def] at hvec_cur
                try split_ifs at hvec_cur
                all_goals omega)
  let subCallTerm ← if enc then
    `(term| $subMerge deps (msgPtr + BitVec.ofNat 64 $fieldOff) bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) dq subInit rest curPhys curSlots wt_f
        (by omega) ($mkLenLeTerm) ($mkLenLeTerm) hgrow_min hsub_can hcode_sub hven_sub)
  else
    `(term| $subMerge deps (msgPtr + BitVec.ofNat 64 $fieldOff) bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) dq subInit rest curPhys curSlots wt_f
        (by omega) ($mkLenLeTerm) hgrow_min hsub_can hcode_sub hven_sub)
  let vecStepTac ← if enc then `(tactic| have ⟨h1, h2⟩ := polyEnc_mergeMessage_pts_polys_le hsub)
                   else `(tactic| have h1 := polyDec_mergeMessage_pts_le hsub)
  let vecOkTac ← `(tactic| (
    $vecStepTac:tactic
    cases hof : $getFld curM with
    | none => have h0d : subInit = default := by rw [hsub_init, hof]; rfl
              subst h0d; $defZeroTac:tactic
              dsimp only at hof hvec_cur ⊢; rw [hof] at hvec_cur
              dsimp only [$optMax:term] at hvec_cur ⊢
              try simp only [Nat.max_def, max_def] at hvec_cur ⊢
              try split_ifs at hvec_cur ⊢
              all_goals omega
    | some v => have hve : subInit = v := by rw [hsub_init, hof]; rfl
                subst hve; dsimp only at hof hvec_cur ⊢; rw [hof] at hvec_cur
                dsimp only [$optMax:term] at hvec_cur ⊢
                try simp only [Nat.max_def, max_def] at hvec_cur ⊢
                try split_ifs at hvec_cur ⊢
                all_goals omega))
  let padDrop ← if enc then `(term| 44) else `(term| 25)
  let splitNoneTac ← if fpos == 0 then
    `(tactic| iDestruct hrest as [hrest_other [⟨%tail, %ht_p, hniche, htail⟩]])
  else if fpos == 1 then
    `(tactic| (iDestruct hrest as [hf0 [hsub_n hf2]]; iDestruct hsub_n as ⟨%tail, %ht_p, hniche, htail⟩))
  else
    `(tactic| (iDestruct hrest as [hf0 [hf1 hsub_n]]; iDestruct hsub_n as ⟨%tail, %ht_p, hniche, htail⟩))
  let splitSomeTac ← if fpos == 0 then
    `(tactic| iDestruct hrest as [hrest_other hsub_v])
  else if fpos == 1 then
    `(tactic| iDestruct hrest as [hf0 [hsub_v hf2]])
  else
    `(tactic| iDestruct hrest as [hf0 [hf1 hsub_v]])
  let packFieldTac ← if fpos == 0 then
    `(tactic| (dsimp only; iStart as [hs hr]; unfold $Own $subOpt; iSplit; · exact hb_m
               · iFrame))
  else
    `(tactic| (dsimp only; iStart as [hs [hr1 hr2]]; unfold $Own $subOpt; iSplit; · exact hb_m
               · iFrame))
  `(
    private theorem $armName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
        {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs rest0 : List (BitVec 8)) (len : BitVec 64)
        (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}
        (hbs_max : bs.length ≤ deps.maxWireLen)
        (hgrow_min : mode = .linear → 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots)
        (hcode_sub : ctx ⊢ CodeAtomLoaded $subAtom pl)
        (hven_sub : AtomNoVeneers pl ($subAtom).id $subOffs)
        (hdv0 : decodeVarint bs = .ok (len, rest0)) (hr0_le : rest0.length ≤ bs.length) (hlen_le : len.toNat ≤ rest0.length)
        (curM : $M) (cur rest : List (BitVec 8)) (keyVal : BitVec 64) (wt_f : WireType) (curPhys curSlots : Nat)
        (hcur_le : cur.length ≤ rest0.length) (hvec_cur : $vecLen curM + cur.length ≤ deps.maxVecCap)
        (hgt : rest0.length - len.toNat < cur.length) (hlt_dv : rest.length < cur.length)
        (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
        (hdk : decodeKey cur = .ok (($tagBV, wt_f), rest))
        (hloop_eq : mergeLoopBin $mf (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 98 =
          mergeLoopBin $mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 98)
        (hb : LoopBudgetU mode $mf $sc deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots
          3 physAvail slotsAvail () msg bs 99 () curM cur (rest0.length - len.toNat) 98 curPhys curSlots)
        (hih : $ihName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab tailPost cur) :
        (ctx ∗ ptsTo (ab 0) .full (leBytes128 cst16Word) ∗ ptsToUninit (ab 0 + 16#64) 48 ∗
          $Own block msgPtr .full curM ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
        $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
          .lengthDelimited $entryBid [.i64 msgPtr, .i64 bufPtrPtr, .i64 (keyVal &&& 7#64), .i64 8#64,
            .i64 slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 1#64] := by
      have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
      have hmax_lt := deps.h_maxWireLen_lt; have hstk := deps.baseCalleeStack_bounds
      have hchk_sub : ($cfgName pl ($mcsName deps)).checkCall (some $subSym) 3 1 (CallSig.c 3 1 (deps.stackNeedU 0 5424) .sysv) false 0 0 = true :=
        checkCall_ofFn_c pl $machCFG $hints ($mcsName deps) $subSym 3 1 (deps.stackNeedU 0 5424)
          (hstk := stackNeedU_sub_le deps 0 2 5424 5600 128 (by decide) (by decide) (by decide))
      have hcall : ∀ (subInit : $subTy) (FieldRest : SepProp),
          subInit = ($getFld curM).getD default → (mode = .canon → $getFld curM = none) →
          (∀ s' : $subTy, ($subPb block (msgPtr + BitVec.ofNat 64 $fieldOff) .full s' ∗ FieldRest) ⊢
            $Own block msgPtr .full ($setFld curM (some s'))) →
          (ctx ∗ ptsTo (ab 0) .full (leBytes128 cst16Word) ∗ ptsToUninit (ab 0 + 16#64) 48 ∗
            $subFlex (mode == .canon) block (msgPtr + BitVec.ofNat 64 $fieldOff) subInit ∗ FieldRest ∗
            ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
          $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
            .lengthDelimited $callBid [.i64 msgPtr, .i64 bufPtrPtr, .i64 (keyVal &&& 7#64),
              .i64 slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 1#64, .i64 8#64] := by
        intro subInit FieldRest hsub_init hsub_can0 hpack
        have herr_imp : ∀ e, mergeMessage $subMf wt_f subInit rest 98 = .error e → $mf curM $tagBV wt_f rest 98 = .error e := by
          intro e he; subst hsub_init; simp [$mf:term, mergeOptMessage_err he, Bind.bind, Except.bind]
        have hok_imp : ∀ s' rest', mergeMessage $subMf wt_f subInit rest 98 = .ok (s', rest') →
            $mf curM $tagBV wt_f rest 98 = .ok ($setFld curM (some s'), rest') := by
          intro s' rest' hok; subst hsub_init; simp [$mf:term, mergeOptMessage_ok hok, Bind.bind, Except.bind]
        have ⟨hsub_p, hsub_s, hsub_can, hcan_eq⟩ := sub_msg_need_le_u
          (subSc := $subSc) (subF0 := ()) (nextF := ()) (by decide : 1 ≤ 3) hgt hlt_dv hdk
          herr_imp (fun s' rest' hok => ⟨$setFld curM (some s'), hok_imp s' rest' hok⟩)
          (fun hcan f' p s hsc => by
            have hnone := hsub_can0 hcan; have hinit_eq : subInit = default := by rw [hsub_init, hnone]; rfl
            subst hcan; subst hinit_eq; dsimp only at hnone
            rcases hmc : mergeMsgCanon $subMf $subSc wt_f () default rest 98 with _ | ⟨rf, p0, s0⟩
            · simp [$sc:term, hnone, hmc] at hsc
            · simp [$sc:term, hnone, hmc] at hsc; rcases hsc with ⟨hp0, hs0⟩; cases f'; subst hp0 hs0; exact ⟨rfl, rf, rfl⟩) hb
        have hspec_s := fnSpecAt_atom_add_zero (fnSpecAt_subMessageMerge (sub_message_merge_u_ok ($subCallTerm)))
        rw [show pl.atomAddr ($subAtom).id + 0#64 = ($cfgName pl ($mcsName deps)).symAddr $subSym from rfl] at hspec_s
        iStart as [#hctx hcst ha48 hsub_o hrest hcur hdata hh]
        pm_call_submsg hctx, hspec_s,
          (subMessageMergeV2Spec (fun b p _ u => $subFlex (mode == .canon) b p u) $subPb $subMf
            heap block wt_f 98 1 (msgPtr + BitVec.ofNat 64 $fieldOff) bufPtrPtr slicePtr dataPtr dq subInit bs rest curPhys curSlots
            (msgPhysNeedU mode $subMf $subSc deps.stepPhys deps.errPhys 1 wt_f () subInit rest 98)
            (msgSlotsNeedU mode $subMf $subSc deps.stepSlots deps.errSlots 1 wt_f () subInit rest 98)
            (deps.stackNeedU 0 5424)),
          [hsub_o hcur hdata hh], ⟨hwt_tr8.symm, rfl, rfl, by decide, by omega, hsub_p, hsub_s⟩ => retS hpostS
        rcases hsub : mergeMessage $subMf wt_f subInit rest 98 with esub | ⟨s', rest'⟩
        · dsimp only; iDestruct hpostS as ⟨%mErrS, %pa', %sa', %hpe, hsub', hb', hs', hd', herr, hh'⟩
          iDestruct (pm_err_ptr_ne_zero (block := block) (errPtr := retS) (k := 1)) with [herr] as [%hne0 herr]
          obtain ⟨hlin, e, hmm, _, _⟩ := loopU_err_of_field $hprefix hdv0 hlen_le hgt hdk (herr_imp esub hsub) hloop_eq hb
          subst hlin; obtain ⟨hbp, hbs⟩ := hb
          dsimp only [msgPhysNeedU, msgSlotsNeedU, mergeSlotsNeed] at hpe
          have ⟨hep_rem, hpa_rem⟩ := sub_msg_err_rem (by decide : 1 < 3) hgt hdk hsub (herr_imp esub hsub) hpe.1 hbp
          have ⟨hes_rem, hsa_rem⟩ := sub_msg_err_rem (by decide : 1 < 3) hgt hdk hsub (herr_imp esub hsub) hpe.2 hbs
          wp_steps; wp_branch hnz
          · iDestruct (hpack mErrS) with [hsub' hrest] as hm_err
            iDestruct (Entails.of_eq (uninit_split_8 (ab 0 + 16#64) 48 (by decide) (by decide))) with [ha48] as [ha8 ha40]
            pm_norm_err_addrs; wp_steps; wp_jump
            iApply ($errPushName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
              rfl .lengthDelimited ($setFld curM (some mErrS)) retS _ _ _ _ 1 (by decide) pa' sa' e hmm
              (by omega) (by omega)
              (by dsimp only [msgPhysNeedU] at hpa_rem ⊢; omega)
              (by dsimp only [msgSlotsNeedU, mergeSlotsNeed] at hsa_rem ⊢; omega))
            pm_norm_err_addrs; iFrame
          · exfalso; exact hne0 (by simpa using hnz)
        · dsimp only; iDestruct hpostS as ⟨%pa', %sa', %hpe, hsub', hcur', hd', hh'⟩
          have ⟨hlt_s, _⟩ := mergeMessage_suffix hsub
          have hvec' : $vecLen ($setFld curM (some s')) + rest'.length ≤ deps.maxVecCap := by skip; $vecOkTac
          have ⟨hloop', hb'⟩ := sub_msg_ok_loopU $hprefix hgt hlt_dv hdk hsub (hok_imp s' rest' hsub) hcan_eq hpe.2.1 hpe.2.2 hloop_eq hb
          wp_steps; wp_branch hnz
          · exfalso; simp [hpe.1] at hnz
          · wp_steps; wp_jump
            iDestruct (hpack s') with [hsub' hrest] as hm'
            iApply (hih ($setFld curM (some s')) rest' pa' sa' (by omega) (by omega) hvec' hloop' hb'); iFrame
      iStart as [#hctx hcst ha48 hm hcur hdata hh]
      unfold $Own; iDestruct hm as ⟨%hb_m, hrest⟩
      rcases hopt : $getFld curM with _ | v0
      · dsimp only at hopt; rw [hopt]; dsimp only [$subOpt:term]
        $splitNoneTac:tactic
        iDestruct (ptsToU64_to_raw (msgPtr + BitVec.ofNat 64 $fieldOff) vecNoneNicheWord) with [hniche] as hniche
        wp_steps; wp_branch hne
        · exfalso; simp [vecNoneNicheWord, ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry] at hne
        · $destructNoneTac:tactic
          wp_steps; wp_jump
          iApply (hcall default ($restFn block msgPtr curM) (by dsimp only; rw [hopt]; rfl) (fun _ => by dsimp only; exact hopt)
            (fun s' => by $packFieldTac:tactic))
          dsimp only; iFrame
          iApply ($subDef (mode == .canon) block msgPtr $fieldOff (tail.drop $padDrop) ht_p.1 (by simp [ht_p.2]))
          iFrame
      · dsimp only at hopt
        have hlin := loopU_step_not_canon hgt hdk (by simp [$sc:term, hopt]) hb
        subst hlin; rw [hopt]; dsimp only [$subOpt:term]
        $splitSomeTac:tactic
        iDestruct ($subOpen block (msgPtr + BitVec.ofNat 64 $fieldOff) v0) with [hsub_v] as ⟨%cap, %R, %hcap_r, hcap_r, hR⟩
        wp_steps; wp_branch hne
        · iDestruct (hcap_r.2) with [hcap_r hR] as hsub_fl
          iApply (hcall v0 ($restFn block msgPtr curM) (by dsimp only; rw [hopt]; rfl) (fun h => nomatch h)
            (fun s' => by $packFieldTac:tactic))
          iFrame
        · exfalso; rw [add_flags_niche_eq cap hcap_r.1] at hne; cases hne
  )

/-! ## 3. `Chunked.Ct1Received` (`CR`) -/

def_v2_direct_core crCfg crMcs CrWp CrIH cr_err6 cr_err6_cst cr_ok cr_err5 cr_err5_cst cr_err32 cr_skip cr_loop cr_entry
  spqrMergeChCt1RecvMachCFG spqrMergeChCt1RecvHints spqrMergeChCt1RecvIR spqrMergeChCt1Recv_decompiled
  mergeChunkedCt1ReceivedAtom chunkedCt1ReceivedCallOffs cst16_off20Atom 6
  V1State.Chunked.Ct1Received ChunkedCt1ReceivedPBOwn V1State.Chunked.Ct1Received.mergeField
  chunkedCRStepCanon protoPrefixStep_chunked_ct1Received_mergeField (fun m => optEncMax m.sendingEk) 25 32 0

def_v2_direct_uc_arm cr_tag1 crCfg crMcs CrWp CrIH cr_err32
  spqrMergeChCt1RecvMachCFG spqrMergeChCt1RecvHints
  V1State.Chunked.Ct1Received ChunkedCt1ReceivedPBOwn V1State.Chunked.Ct1Received.mergeField
  chunkedCRStepCanon protoPrefixStep_chunked_ct1Received_mergeField (fun m => optEncMax m.sendingEk) 0 5 20 22
  (fun b p (m : V1State.Chunked.Ct1Received) => OptPolyEncoderPBOwn b (p + 0x68#64) .full m.sendingEk)

def_v2_direct_poly_arm cr_tag2 crCfg crMcs CrWp CrIH cr_err32
  spqrMergeChCt1RecvMachCFG spqrMergeChCt1RecvHints
  V1State.Chunked.Ct1Received ChunkedCt1ReceivedPBOwn V1State.Chunked.Ct1Received.mergeField
  chunkedCRStepCanon protoPrefixStep_chunked_ct1Received_mergeField (fun m => optEncMax m.sendingEk)
  1 0 2#32 0x68 4 16 18
  (fun m : V1State.Chunked.Ct1Received => m.sendingEk) (fun (m : V1State.Chunked.Ct1Received) v => { m with sendingEk := v })
  (fun b p (m : V1State.Chunked.Ct1Received) => OptUnchunkedEkSentCt1ReceivedPBOwn b p .full m.uc)

local macro "def_v2_direct_top"
    topName:ident entryName:ident tag1Name:ident tag2Name:ident skipName:ident
    atom:ident callOffs:ident ucAtom:ident ucOffs:ident
    polyAtom:ident polyOffs:ident roAtom:ident
    M:term:max Own:ident mf:term:max sc:ident vecExpr:term:max tag2BV:term:max : command => do
  `(
    theorem $topName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
        {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (wt : WireType)
        (hbs_max : bs.length ≤ deps.maxWireLen)
        (hvec_max : $vecExpr msg + bs.length ≤ deps.maxVecCap)
        (hgrow_min : mode = .linear → 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots)
        (hcan : mode = .canon → (mergeMsgCanon $mf $sc wt () msg bs 99).isSome = true)
        (hcode : ctx ⊢ CodeAtomLoaded $atom pl)
        (hcode_uc : ctx ⊢ CodeAtomLoaded $ucAtom pl)
        (hcode_sub : ctx ⊢ CodeAtomLoaded $polyAtom pl)
        (hcode_auth : ctx ⊢ CodeAtomLoaded mergeAuthenticatorAtom pl)
        (h_ro_cst16 : ctx ⊢ RODataAtomLoaded $roAtom pl)
        (h_ro_cst8_48 : ctx ⊢ RODataAtomLoaded cst8_off48Atom pl)
        (hven : AtomNoVeneers pl ($atom).id $callOffs)
        (hven_uc : AtomNoVeneers pl ($ucAtom).id $ucOffs)
        (hven_sub : AtomNoVeneers pl ($polyAtom).id $polyOffs)
        (hven_auth : AtomNoVeneers pl mergeAuthenticatorAtom.id authenticatorCallOffs) :
        AbiCallOk onExit (pl.atomAddr ($atom).id) ctx
          (prostMessageMergeUnifiedSpec $Own $Own $mf
            heap block wt 99 3 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
            (msgPhysNeedU mode $mf $sc deps.stepPhys deps.errPhys 3 wt () msg bs 99)
            (msgSlotsNeedU mode $mf $sc deps.stepSlots deps.errSlots 3 wt () msg bs 99)
            (deps.stackNeedU 2 5600)) := by
      refine $entryName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail wt hbs_max hvec_max hcan hcode h_ro_cst16 hven ?_
      intro ab tailPost rest0 len _hab0 hdv0 hr0_le hlen_le curM cur rest keyVal wt_f curPhys curSlots
        hcur_le hvec_cur hgt hlt_dv hwt_tr8 hdk hloop_eq hb hih
      iStart as [#hctx hcst ha48 hm hcur hdata hh]
      wp_steps; wp_branch ht1
      · have ht1_eq : keyVal.truncate 32 >>> 3 = 1#32 := pm_tag_eq (by simpa using ht1)
        iApply ($tag1Name deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab
          hbs_max hcode_uc hcode_auth h_ro_cst8_48 hven_uc hven_auth hdv0 hr0_le hlen_le curM cur rest keyVal wt_f curPhys curSlots
          hcur_le hvec_cur hgt hlt_dv hwt_tr8 (by rwa [← ht1_eq]) hloop_eq hb hih); iFrame
      · have ht1_ne : keyVal.truncate 32 >>> 3 ≠ 1#32 := pm_tag_ne (by simpa using ht1)
        wp_steps; wp_branch ht2
        · have ht2_ne : keyVal.truncate 32 >>> 3 ≠ $tag2BV := pm_tag_ne (by simpa using ht2)
          iApply ($skipName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab
            hbs_max hdv0 hr0_le hlen_le curM cur rest keyVal wt_f curPhys curSlots hcur_le hvec_cur hgt hlt_dv hwt_tr8
            (by simp [$sc:term, beq_iff_eq, ht1_ne, ht2_ne])
            (by simp [$mf:term, beq_iff_eq, ht1_ne, ht2_ne]) hdk hloop_eq hb hih); iFrame
        · have ht2_eq : keyVal.truncate 32 >>> 3 = $tag2BV := pm_tag_eq (by simpa using ht2)
          iApply ($tag2Name deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab
            hbs_max hgrow_min hcode_sub hven_sub hdv0 hr0_le hlen_le curM cur rest keyVal wt_f curPhys curSlots
            hcur_le hvec_cur hgt hlt_dv hwt_tr8 (by rwa [← ht2_eq]) hloop_eq hb hih); iFrame
  )

def_v2_direct_top merge_chunked_ct1_received_unified_atom_ok cr_entry cr_tag1 cr_tag2 cr_skip
  mergeChunkedCt1ReceivedAtom chunkedCt1ReceivedCallOffs
  mergeUnchunkedEkSentCt1ReceivedAtom unchunkedEkSentCt1ReceivedCallOffs
  mergePolyEncoderAtom polyEncoderCallOffs cst16_off20Atom
  V1State.Chunked.Ct1Received ChunkedCt1ReceivedPBOwn V1State.Chunked.Ct1Received.mergeField
  chunkedCRStepCanon (fun m => optEncMax m.sendingEk) 2#32

/-! ## 4. `Chunked.EkSentCt1Received` (`ESCR`) -/

def_v2_direct_core escrCfg escrMcs EscrWp EscrIH escr_err6 escr_err6_cst escr_ok escr_err5 escr_err5_cst escr_err32 escr_skip escr_loop escr_entry
  spqrMergeChEkSentCt1RecvMachCFG spqrMergeChEkSentCt1RecvHints spqrMergeChEkSentCt1RecvIR spqrMergeChEkSentCt1Recv_decompiled
  mergeChunkedEkSentCt1ReceivedAtom chunkedEkSentCt1ReceivedCallOffs cst16_off60Atom 6
  V1State.Chunked.EkSentCt1Received ChunkedEkSentCt1ReceivedPBOwn V1State.Chunked.EkSentCt1Received.mergeField
  chunkedESCRStepCanon protoPrefixStep_chunked_ekSentCt1Received_mergeField (fun m => optDecMax m.receivingCt2) 25 32 0

def_v2_direct_uc_arm escr_tag1 escrCfg escrMcs EscrWp EscrIH escr_err32
  spqrMergeChEkSentCt1RecvMachCFG spqrMergeChEkSentCt1RecvHints
  V1State.Chunked.EkSentCt1Received ChunkedEkSentCt1ReceivedPBOwn V1State.Chunked.EkSentCt1Received.mergeField
  chunkedESCRStepCanon protoPrefixStep_chunked_ekSentCt1Received_mergeField (fun m => optDecMax m.receivingCt2) 0 5 20 22
  (fun b p (m : V1State.Chunked.EkSentCt1Received) => OptPolyDecoderPBOwn b (p + 0x68#64) .full m.receivingCt2)

def_v2_direct_poly_arm escr_tag3 escrCfg escrMcs EscrWp EscrIH escr_err32
  spqrMergeChEkSentCt1RecvMachCFG spqrMergeChEkSentCt1RecvHints
  V1State.Chunked.EkSentCt1Received ChunkedEkSentCt1ReceivedPBOwn V1State.Chunked.EkSentCt1Received.mergeField
  chunkedESCRStepCanon protoPrefixStep_chunked_ekSentCt1Received_mergeField (fun m => optDecMax m.receivingCt2)
  0 0 3#32 0x68 4 16 18
  (fun m : V1State.Chunked.EkSentCt1Received => m.receivingCt2) (fun (m : V1State.Chunked.EkSentCt1Received) v => { m with receivingCt2 := v })
  (fun b p (m : V1State.Chunked.EkSentCt1Received) => OptUnchunkedEkSentCt1ReceivedPBOwn b p .full m.uc)

def_v2_direct_top merge_chunked_ek_sent_ct1_received_unified_atom_ok escr_entry escr_tag1 escr_tag3 escr_skip
  mergeChunkedEkSentCt1ReceivedAtom chunkedEkSentCt1ReceivedCallOffs
  mergeUnchunkedEkSentCt1ReceivedAtom unchunkedEkSentCt1ReceivedCallOffs
  mergePolyDecoderAtom polyDecoderCallOffs cst16_off60Atom
  V1State.Chunked.EkSentCt1Received ChunkedEkSentCt1ReceivedPBOwn V1State.Chunked.EkSentCt1Received.mergeField
  chunkedESCRStepCanon (fun m => optDecMax m.receivingCt2) 3#32

/-! ## 5. `Chunked.Ct1Acknowledged` (`CA`) -/

def_v2_direct_core caCfg caMcs CaWp CaIH ca_err6 ca_err6_cst ca_ok ca_err5 ca_err5_cst ca_err32 ca_skip ca_loop ca_entry
  spqrMergeChCt1AckMachCFG spqrMergeChCt1AckHints spqrMergeChCt1AckIR spqrMergeChCt1Ack_decompiled
  mergeChunkedCt1AcknowledgedAtom chunkedCt1AcknowledgedCallOffs cst16_off50Atom 6
  V1State.Chunked.Ct1Acknowledged ChunkedCt1AcknowledgedPBOwn V1State.Chunked.Ct1Acknowledged.mergeField
  chunkedCAStepCanon protoPrefixStep_chunked_ct1Acknowledged_mergeField (fun m => optDecMax m.receivingEk) 25 32 0

def_v2_direct_uc_arm ca_tag1 caCfg caMcs CaWp CaIH ca_err32
  spqrMergeChCt1AckMachCFG spqrMergeChCt1AckHints
  V1State.Chunked.Ct1Acknowledged ChunkedCt1AcknowledgedPBOwn V1State.Chunked.Ct1Acknowledged.mergeField
  chunkedCAStepCanon protoPrefixStep_chunked_ct1Acknowledged_mergeField (fun m => optDecMax m.receivingEk) 1 5 20 22
  (fun b p (m : V1State.Chunked.Ct1Acknowledged) => OptPolyDecoderPBOwn b (p + 0x80#64) .full m.receivingEk)

def_v2_direct_poly_arm ca_tag2 caCfg caMcs CaWp CaIH ca_err32
  spqrMergeChCt1AckMachCFG spqrMergeChCt1AckHints
  V1State.Chunked.Ct1Acknowledged ChunkedCt1AcknowledgedPBOwn V1State.Chunked.Ct1Acknowledged.mergeField
  chunkedCAStepCanon protoPrefixStep_chunked_ct1Acknowledged_mergeField (fun m => optDecMax m.receivingEk)
  0 0 2#32 0x80 4 16 18
  (fun m : V1State.Chunked.Ct1Acknowledged => m.receivingEk) (fun (m : V1State.Chunked.Ct1Acknowledged) v => { m with receivingEk := v })
  (fun b p (m : V1State.Chunked.Ct1Acknowledged) => OptUnchunkedCt1SentPBOwn b p .full m.uc)

def_v2_direct_top merge_chunked_ct1_acknowledged_unified_atom_ok ca_entry ca_tag1 ca_tag2 ca_skip
  mergeChunkedCt1AcknowledgedAtom chunkedCt1AcknowledgedCallOffs
  mergeUnchunkedCt1SentAtom unchunkedCt1SentCallOffs
  mergePolyDecoderAtom polyDecoderCallOffs cst16_off50Atom
  V1State.Chunked.Ct1Acknowledged ChunkedCt1AcknowledgedPBOwn V1State.Chunked.Ct1Acknowledged.mergeField
  chunkedCAStepCanon (fun m => optDecMax m.receivingEk) 2#32

/-! ## 6. `Chunked.Ct1Sampled` (`CS`) -/

def_v2_direct_core csCfg csMcs CsWp CsIH cs_err6 cs_err6_cst cs_ok cs_err5 cs_err5_cst cs_err38 cs_skip cs_loop cs_entry
  spqrMergeChCt1SampMachCFG spqrMergeChCt1SampHints spqrMergeChCt1SampIR spqrMergeChCt1Samp_decompiled
  mergeChunkedCt1SampledAtom chunkedCt1SampledCallOffs cst16_off0Atom 7
  V1State.Chunked.Ct1Sampled ChunkedCt1SampledPBOwn V1State.Chunked.Ct1Sampled.mergeField
  chunkedCSStepCanon protoPrefixStep_chunked_ct1Sampled_mergeField
  (fun m => Nat.max (optEncMax m.sendingCt1) (optDecMax m.receivingEk)) 30 38 1

def_v2_direct_uc_arm cs_tag1 csCfg csMcs CsWp CsIH cs_err38
  spqrMergeChCt1SampMachCFG spqrMergeChCt1SampHints
  V1State.Chunked.Ct1Sampled ChunkedCt1SampledPBOwn V1State.Chunked.Ct1Sampled.mergeField
  chunkedCSStepCanon protoPrefixStep_chunked_ct1Sampled_mergeField
  (fun m => Nat.max (optEncMax m.sendingCt1) (optDecMax m.receivingEk)) 1 6 25 27
  (fun b p (m : V1State.Chunked.Ct1Sampled) =>
    OptPolyEncoderPBOwn b (p + 0x80#64) .full m.sendingCt1 ∗ OptPolyDecoderPBOwn b (p + 0xb8#64) .full m.receivingEk)

def_v2_direct_poly_arm cs_tag2 csCfg csMcs CsWp CsIH cs_err38
  spqrMergeChCt1SampMachCFG spqrMergeChCt1SampHints
  V1State.Chunked.Ct1Sampled ChunkedCt1SampledPBOwn V1State.Chunked.Ct1Sampled.mergeField
  chunkedCSStepCanon protoPrefixStep_chunked_ct1Sampled_mergeField
  (fun m => Nat.max (optEncMax m.sendingCt1) (optDecMax m.receivingEk))
  1 1 2#32 0x80 5 21 23
  (fun m : V1State.Chunked.Ct1Sampled => m.sendingCt1) (fun (m : V1State.Chunked.Ct1Sampled) v => { m with sendingCt1 := v })
  (fun b p (m : V1State.Chunked.Ct1Sampled) =>
    OptUnchunkedCt1SentPBOwn b p .full m.uc ∗ OptPolyDecoderPBOwn b (p + 0xb8#64) .full m.receivingEk)

def_v2_direct_poly_arm cs_tag3 csCfg csMcs CsWp CsIH cs_err38
  spqrMergeChCt1SampMachCFG spqrMergeChCt1SampHints
  V1State.Chunked.Ct1Sampled ChunkedCt1SampledPBOwn V1State.Chunked.Ct1Sampled.mergeField
  chunkedCSStepCanon protoPrefixStep_chunked_ct1Sampled_mergeField
  (fun m => Nat.max (optEncMax m.sendingCt1) (optDecMax m.receivingEk))
  0 2 3#32 0xb8 4 17 19
  (fun m : V1State.Chunked.Ct1Sampled => m.receivingEk) (fun (m : V1State.Chunked.Ct1Sampled) v => { m with receivingEk := v })
  (fun b p (m : V1State.Chunked.Ct1Sampled) =>
    OptUnchunkedCt1SentPBOwn b p .full m.uc ∗ OptPolyEncoderPBOwn b (p + 0x80#64) .full m.sendingCt1)

theorem merge_chunked_ct1_sampled_unified_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (msg : V1State.Chunked.Ct1Sampled) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (wt : WireType)
    (hbs_max : bs.length ≤ deps.maxWireLen)
    (hvec_max : Nat.max (optEncMax msg.sendingCt1) (optDecMax msg.receivingEk) + bs.length ≤ deps.maxVecCap)
    (hgrow_min : mode = .linear → 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots)
    (hcan : mode = .canon → (mergeMsgCanon V1State.Chunked.Ct1Sampled.mergeField chunkedCSStepCanon wt () msg bs 99).isSome = true)
    (hcode : ctx ⊢ CodeAtomLoaded mergeChunkedCt1SampledAtom pl)
    (hcode_uc : ctx ⊢ CodeAtomLoaded mergeUnchunkedCt1SentAtom pl)
    (hcode_enc : ctx ⊢ CodeAtomLoaded mergePolyEncoderAtom pl)
    (hcode_dec : ctx ⊢ CodeAtomLoaded mergePolyDecoderAtom pl)
    (hcode_auth : ctx ⊢ CodeAtomLoaded mergeAuthenticatorAtom pl)
    (h_ro_cst16_0 : ctx ⊢ RODataAtomLoaded cst16_off0Atom pl)
    (h_ro_cst8_48 : ctx ⊢ RODataAtomLoaded cst8_off48Atom pl)
    (hven : AtomNoVeneers pl mergeChunkedCt1SampledAtom.id chunkedCt1SampledCallOffs)
    (hven_uc : AtomNoVeneers pl mergeUnchunkedCt1SentAtom.id unchunkedCt1SentCallOffs)
    (hven_enc : AtomNoVeneers pl mergePolyEncoderAtom.id polyEncoderCallOffs)
    (hven_dec : AtomNoVeneers pl mergePolyDecoderAtom.id polyDecoderCallOffs)
    (hven_auth : AtomNoVeneers pl mergeAuthenticatorAtom.id authenticatorCallOffs) :
    AbiCallOk onExit (pl.atomAddr mergeChunkedCt1SampledAtom.id) ctx
      (prostMessageMergeUnifiedSpec ChunkedCt1SampledPBOwn ChunkedCt1SampledPBOwn V1State.Chunked.Ct1Sampled.mergeField
        heap block wt 99 3 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (msgPhysNeedU mode V1State.Chunked.Ct1Sampled.mergeField chunkedCSStepCanon deps.stepPhys deps.errPhys 3 wt () msg bs 99)
        (msgSlotsNeedU mode V1State.Chunked.Ct1Sampled.mergeField chunkedCSStepCanon deps.stepSlots deps.errSlots 3 wt () msg bs 99)
        (deps.stackNeedU 2 5600)) := by
  refine cs_entry deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail wt hbs_max hvec_max hcan hcode h_ro_cst16_0 hven ?_
  intro ab tailPost rest0 len _hab0 hdv0 hr0_le hlen_le curM cur rest keyVal wt_f curPhys curSlots
    hcur_le hvec_cur hgt hlt_dv hwt_tr8 hdk hloop_eq hb hih
  iStart as [#hctx hcst ha48 hm hcur hdata hh]
  wp_steps; wp_branch ht1
  · have ht1_eq : keyVal.truncate 32 >>> 3 = 1#32 := pm_tag_eq (by simpa using ht1)
    iApply (cs_tag1 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab
      hbs_max hcode_uc hcode_auth h_ro_cst8_48 hven_uc hven_auth hdv0 hr0_le hlen_le curM cur rest keyVal wt_f curPhys curSlots
      hcur_le hvec_cur hgt hlt_dv hwt_tr8 (by rwa [← ht1_eq]) hloop_eq hb hih); iFrame
  · have ht1_ne : keyVal.truncate 32 >>> 3 ≠ 1#32 := pm_tag_ne (by simpa using ht1)
    wp_steps; wp_branch ht2
    · have ht2_eq : keyVal.truncate 32 >>> 3 = 2#32 := pm_tag_eq (by simpa using ht2)
      iApply (cs_tag2 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab
        hbs_max hgrow_min hcode_enc hven_enc hdv0 hr0_le hlen_le curM cur rest keyVal wt_f curPhys curSlots
        hcur_le hvec_cur hgt hlt_dv hwt_tr8 (by rwa [← ht2_eq]) hloop_eq hb hih); iFrame
    · have ht2_ne : keyVal.truncate 32 >>> 3 ≠ 2#32 := pm_tag_ne (by simpa using ht2)
      wp_steps; wp_branch ht3
      · have ht3_ne : keyVal.truncate 32 >>> 3 ≠ 3#32 := pm_tag_ne (by simpa using ht3)
        iApply (cs_skip deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab
          hbs_max hdv0 hr0_le hlen_le curM cur rest keyVal wt_f curPhys curSlots hcur_le hvec_cur hgt hlt_dv hwt_tr8
          (by simp [chunkedCSStepCanon, beq_iff_eq, ht1_ne, ht2_ne, ht3_ne])
          (by simp [V1State.Chunked.Ct1Sampled.mergeField, beq_iff_eq, ht1_ne, ht2_ne, ht3_ne]) hdk hloop_eq hb hih); iFrame
      · have ht3_eq : keyVal.truncate 32 >>> 3 = 3#32 := pm_tag_eq (by simpa using ht3)
        iApply (cs_tag3 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab
          hbs_max hgrow_min hcode_dec hven_dec hdv0 hr0_le hlen_le curM cur rest keyVal wt_f curPhys curSlots
          hcur_le hvec_cur hgt hlt_dv hwt_tr8 (by rwa [← ht3_eq]) hloop_eq hb hih); iFrame

end LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedDirect
