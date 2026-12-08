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
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergePolyDec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergePolyEnc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoProtoInlined144Engine -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import ProofLib.IPM
import LibsignalBinary.Proofs.SpqrV1.Prost.MessageMerge.Append
import LibsignalBinary.Proofs.Spqr.ProtoMergeLoop
import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedCSBase
import LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs
import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit
import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Chunked
import GeneratedLean.VDec.SpqrMergeChHdrSentDecomp
import GeneratedLean.VDec.SpqrMergeChEkRecvCt1SampDecomp
import GeneratedLean.VDec.SpqrMergeChKeysSampDecomp
import GeneratedLean.VDec.SpqrMergeChHdrRecvDecomp

/-!
# SPQR v1.6.0 144-Byte Frame Inlined Chunked Merge Contracts (`HS`, `ERCS`, `KS`, `HR`, ProofLib V2)

Unified `ProofLib.VDec.V2` + `IPM` + `ABI.V2` proofs of `prost::encoding::message::merge` for
all four 144-byte-frame inlined chunked state variants:
- `V1State.Chunked.HeaderSent` (`HS`)
- `V1State.Chunked.EkReceivedCt1Sampled` (`ERCS`)
- `V1State.Chunked.KeysSampled` (`KS`)
- `V1State.Chunked.HeaderReceived` (`HR`)
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedInlined144A

open Arm64 (ConditionHolds CondCode leBytes32 leBytes64 leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU64 ptsToU32 ptsToU8 ptsToUninit
  ptsTo_append ptsTo_uninit_of_full length_leBytes64 length_leBytes128)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ABI.V2 (CallSig)
open VDec.IR (Val AllocaId)
open VDec.V2 (CallCfg wpBlock)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator PolynomialEncoder PolynomialDecoder
  pbToProtoPolyEncoder pbToProtoPolyDecoder V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr decodeVarint decodeKey
  skipField mergeBytes mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (ProtoPrefixStep mergeLoopBin mergeMessageBin
  protoPrefixStep_unchunked_ekSent_mergeField protoPrefixStep_chunked_headerSent_mergeField
  protoPrefixStep_unchunked_ct1SentEkReceived_mergeField protoPrefixStep_chunked_ekReceivedCt1Sampled_mergeField
  protoPrefixStep_unchunked_headerSent_mergeField protoPrefixStep_chunked_keysSampled_mergeField
  protoPrefixStep_unchunked_headerReceived_mergeField protoPrefixStep_chunked_headerReceived_mergeField)
open LibsignalBinary.Proofs.Wire.Prost (ProstStackEntry)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn SpqrNestedByteVecOwn ProtoAuthenticatorOwn
  ProtoPolyEncoderOwn ProtoPolyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptProtoAuthenticatorOwn
  PolynomialEncoderPBOwn OptPolyEncoderPBOwn PolynomialDecoderPBOwn OptPolyDecoderPBOwn
  UnchunkedEkSentPBOwn OptUnchunkedEkSentPBOwn ChunkedHeaderSentPBOwn
  UnchunkedCt1SentEkReceivedPBOwn OptUnchunkedCt1SentEkReceivedPBOwn ChunkedEkReceivedCt1SampledPBOwn
  UnchunkedHeaderSentPBOwn OptUnchunkedHeaderSentPBOwn ChunkedKeysSampledPBOwn
  UnchunkedHeaderReceivedPBOwn OptUnchunkedHeaderReceivedPBOwn ChunkedHeaderReceivedPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn ProstDecodeErrOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (decodeVarintAtom skipFieldAtom bytesMergeAtom
  mergeAuthenticatorAtom mergePolyDecoderAtom mergePolyEncoderAtom
  mergeChunkedHeaderSentAtom mergeChunkedEkRecvCt1SampledAtom
  mergeChunkedKeysSampledAtom mergeChunkedHeaderReceivedAtom
  decodeVarint_suffix skipField_suffix mergeBytes_suffix mergeMessage_suffix
  decodeKey_err_of_hi32 decodeKey_err_of_wt_ge6 decodeKey_err_of_zero_tag decodeKey_ok_of_checks
  ProstSubCursorOwn prostErrStepPhys prostErrStepSlots prostDecodeErrOwn_mono
  mergePhysNeed mergeSlotsNeed)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (AtomNoVeneers mergeMessage_of_bin_none
  prostSubCursorOwn_finish_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLoop (mergeUint64_ne mergeUint64_err mergeUint64_ok
  mergeOptMessage_err mergeOptMessage_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch (authenticatorCallOffs
  merge_authenticator_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyEnc (polyEncoderCallOffs polyEnc_mergeMessage_pts_polys_le
  merge_polynomial_encoder_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyDec (polyDecoderCallOffs polyDec_mergeMessage_pts_le
  merge_polynomial_decoder_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedCSBase (cst16NicheBytes leBytes128_cst16NicheBytes
  sub_msg_err_rem SpqrByteVecCapRest spqrByteVecOwn_open spqrByteVecOwn_close
  SpqrNestedByteVecCapRest spqrNestedByteVecOwn_open spqrNestedByteVecOwn_close
  cst16Word ro_cst16_ptsTo ptsTo_16_to_uninit bv64_add_nat_add add_flags_niche_eq
  pm_wt_tr32_tr8 dv_ok_or_lin_of_canon pm_wt_ne2_of_sub64 pm_wt_eq2_of_sub64
  pm_wt_ne0_of_nz64 pm_wt_eq0_of_zr64 pm_lt_of_sub_cc pm_le_of_not_cc pm_tr32_zext64_lsr3
  pm_tag_ne_of_le2 pm_tag_ne_of_gt2 pm_tag_ne_of_gt2_gt pm_tag_ne_of_le2_gt
  join_pair64_at uninit_48_for_storePair niche_prefix_to_uninit_v2
  optPolyEnc_none_to_uninit_off polyEncFlexOwn_of_v2_stps_off
  optPolyDec_none_to_uninit_off polyDecFlexOwn_of_v2_stps_off
  polyEncPBOwn_open_cap polyDecPBOwn_open_cap
  optAuth_none_to_uninit_off authFlexOwn_of_v2_stps_off protoAuth_open_cap
  inner_exit_ok_gen bytes_step_err_budget inner_err_budget_from_cur inner_err3_budget_from_cur
  inner_auth_err_budget inner_varint_err_budget)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (optEncMax optDecMax)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeMsgCanon
  msgPhysNeedU msgSlotsNeedU LoopBudgetU prostMessageMergeUnifiedSpec
  MaybeZeroCapByteVecOwn AuthFlexOwn PolyEncFlexOwn PolyDecFlexOwn bytesCostP bytesCostS
  SpqrProtoCodecDepsU err_from_uninit_u_ok err_push_wrap_u_ok sub_decode_varint_u_ok
  sub_skip_field_u_ok sub_bytes_merge_u_ok sub_message_merge_u_ok
  loopBudgetU_has_step_lin loopU_err_of_eof loopU_exit_ok loopU_err_of_dk loopU_err_of_field
  loopU_ok_of_field loopU_step_not_canon)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (
  stackNeedU_varint_le stackNeedU_bytes_le stackNeedU_sub_le loopBudgetU_varint_le entry_dv_ok_or_lin
  UcEkSentFlexOwn ucEkSentFlexOwn_to_own UcCt1SentEkRecvFlexOwn ucCt1SentEkRecvFlexOwn_to_own
  UcHdrSentFlexOwn ucHdrSentFlexOwn_to_own UcHdrRecvFlexOwn ucHdrRecvFlexOwn_to_own
  authStepCanon polyEncStepCanon polyDecStepCanon
  ucEkSentStepCanon chunkedHSStepCanon ucCt1SentEkRecvStepCanon chunkedERCSStepCanon
  ucHeaderSentStepCanon chunkedKSStepCanon ucHeaderRecvStepCanon chunkedHRStepCanon)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit (sub_msg_need_le_u sub_msg_ok_loopU
  authFlexOwn_default_of_stps)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Chunked (InnerBudgetU
  polyEncFlexOwn_default_of_stps polyDecFlexOwn_default_of_stps
  ucEkSentFlexOwn_default_of_stps ucCt1SentEkRecvFlexOwn_default_of_stps
  ucHdrSentFlexOwn_default_of_stps
  innerBudgetU_init inner_none_of_field_err_gen inner_none_of_dk_err_gen inner_none_of_eof_gen
  inner_has_step_lin innerBudgetU_varint_le innerBudgetU_err_of_none
  innerBudgetU_step_not_canon innerBudgetU_step_ok innerBudgetU_bytes_budget
  innerBudgetU_sub_msg_budget innerBudgetU_exit_loopU)
open LibsignalBinary.Proofs.Spqr.AutoProtoInlined144Engine (
  chunkedHeaderSentCallOffs chunkedEkRecvCt1SampledCallOffs
  chunkedKeysSampledCallOffs chunkedHeaderReceivedCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs (
  pmPost pm_ret_ok pm_ret_err pm_errKind_tail_ok pm_err_ptr_ne_zero
  pm_tag_eq pm_tag_ne pm_tag_trunc32_zext64 pm_le_of_sub_cs pm_lt_of_not_cs pm_sub_len_eq
  pm_ofNat_le_of_ls pm_ofNat_gt_of_ls pm_ofNat_eq_of_subPState pm_ofNat_ne_of_subPState pm_join2_b8
  checkCall_ofFn_c liftFn_prostMerge_abiCallOk fnSpecAt_atom_add_zero
  fnSpecAt_errFromUninit fnSpecAt_errPushWrap fnSpecAt_subDecodeVarint
  fnSpecAt_subSkipField fnSpecAt_subBytesMerge fnSpecAt_subMessageMerge
  prostErrFromUninitV2Spec prostErrPushWrapV2Spec subDecodeVarintV2Spec
  subSkipFieldV2Spec subBytesMergeV2Spec subMessageMergeV2Spec
  ptsTo_nil_intro uninit_split_at uninit_split_8 uninit_rejoin_at add_bnd_v2
  uninit_48_for_err8 uninit_48_for_err10 uninit_48_for_err16
  forget_subCursor_v2 ptsToU64_to_raw raw_to_ptsToU64 raw_to_ptsToU32)
open LibsignalBinary.Generated.Spqr (cst16_off10Atom cst16_off30Atom cst16_off40Atom cst16_off70Atom cst8_off48Atom)
open GeneratedLean.VDec.SpqrMergeChHdrSentDecomp (
  spqrMergeChHdrSentMachCFG spqrMergeChHdrSentHints spqrMergeChHdrSentIR spqrMergeChHdrSent_decompiled)
open GeneratedLean.VDec.SpqrMergeChEkRecvCt1SampDecomp (
  spqrMergeChEkRecvCt1SampMachCFG spqrMergeChEkRecvCt1SampHints spqrMergeChEkRecvCt1SampIR spqrMergeChEkRecvCt1Samp_decompiled)
open GeneratedLean.VDec.SpqrMergeChKeysSampDecomp (
  spqrMergeChKeysSampMachCFG spqrMergeChKeysSampHints spqrMergeChKeysSampIR spqrMergeChKeysSamp_decompiled)
open GeneratedLean.VDec.SpqrMergeChHdrRecvDecomp (
  spqrMergeChHdrRecvMachCFG spqrMergeChHdrRecvHints spqrMergeChHdrRecvIR spqrMergeChHdrRecv_decompiled)

/-! ## 1. Variant-Specific `Unchunked` Niche-Init & Cap-Open Helpers -/

private theorem optUc80_none_to_uninit_v2 (p : BitVec 64) (tail : List (BitVec 8)) (ht : tail.length = 72) :
    (ptsTo p .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (p + 8#64) .full tail) ⊢
      |==> (ptsToUninit p 16 ∗ ptsToUninit (p + 0x10#64) 16 ∗
        ptsTo (p + 0x20#64) .full ((tail.drop 24).take 40) ∗ ptsToUninit (p + 0x48#64) 8) := by
  have hu := niche_prefix_to_uninit_v2 p tail 24 72 ht (by decide) (by decide)
  have h32 : ptsToUninit p 32 = (ptsToUninit p 16 ∗ ptsToUninit (p + 0x10#64) 16) :=
    uninit_split_at p 16 16 (by decide)
  rw [h32] at hu
  have h40 : ((tail.drop 24).take 40).length = 40 := by simp [ht]
  have h8 : ((tail.drop 24).drop 40).length = 8 := by simp [ht]
  have hsp := ptsTo_append (addr := p + 0x20#64) (dq := .full)
    (bs1 := (tail.drop 24).take 40) (bs2 := (tail.drop 24).drop 40) (by rw [h40, h8]; decide)
  rw [List.take_append_drop, h40, show (p + 0x20#64) + 40#64 = p + 0x48#64 by rw [BitVec.add_assoc]; rfl] at hsp
  have hu8 : ptsTo (p + 0x48#64) .full ((tail.drop 24).drop 40) ⊢ |==> ptsToUninit (p + 0x48#64) 8 := by
    have h := ptsTo_uninit_of_full (p + 0x48#64) ((tail.drop 24).drop 40); rwa [h8] at h
  iStart as [h0 htl]
  iMod (hu) with [h0 htl] as [[u0 u1] hrem]
  iDestruct (Entails.of_eq hsp) with [hrem] as [ht40 hlast]
  iMod (hu8) with [hlast] as u48; iFrame

private theorem ucEkSentFlexOwn_of_v2_stps (fresh : Bool) (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (tail40 : List (BitVec 8)) (hb : p.toNat + 0x50 ≤ 2 ^ 64) (ht40 : tail40.length = 40) :
    (ptsTo p .full (leBytes64 0#64) ∗ ptsTo (p + 8#64) .full (leBytes64 1#64) ∗
     ptsTo (p + 0x10#64) .full (leBytes128 cst16Word) ∗
     ptsTo (p + 0x20#64) .full tail40 ∗ ptsTo (p + 0x48#64) .full (leBytes64 0#64)) ⊢
      UcEkSentFlexOwn fresh block p default := by
  have hdef := ucEkSentFlexOwn_default_of_stps fresh block p tail40 hb ht40
  rw [← leBytes128_cst16NicheBytes] at hdef
  iStart as [a0 a1 a2 a3 a4]
  iDestruct (join_pair64_at rfl 0#64 1#64) with [a0 a1] as p0
  iApply (hdef); iFrame

private theorem ucEkSentPBOwn_open_cap (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (u : V1State.Unchunked.EkSent) :
    UnchunkedEkSentPBOwn block p .full u ⊢
      ∃ₛ cap : Nat, ∃ₛ R : SepProp,
        ⌜cap < 2 ^ 63 ∧ ((ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ R) ⊢
          UcEkSentFlexOwn false block p u)⌝ ∗
        ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ R := by
  iStart as h; unfold UnchunkedEkSentPBOwn; iDestruct h as ⟨%hb, hdk, hauth, hep⟩
  iDestruct (spqrByteVecOwn_open block p u.dk) with [hdk] as ⟨%cap, %bptr, %hcap, hcap_u, hrest⟩
  iDestruct (ptsToU64_to_raw p (BitVec.ofNat 64 cap)) with [hcap_u] as h0
  iExists cap; iExists (SpqrByteVecCapRest block p u.dk cap bptr ∗
    OptProtoAuthenticatorOwn block (p + 0x18#64) .full u.auth ∗ ptsToU64 (p + 0x48#64) .full u.epoch)
  iSplit
  · exact ⟨hcap, by
      iStart as [hc [hr [h1 h2]]]
      iDestruct (raw_to_ptsToU64 p (BitVec.ofNat 64 cap)) with [hc] as hcu
      iDestruct (spqrByteVecOwn_close block p u.dk cap bptr hcap) with [hcu hr] as hdk'
      unfold UcEkSentFlexOwn; simp only [MaybeZeroCapByteVecOwn, Bool.false_eq_true, ↓reduceIte]
      iSplit; · exact hb
      · iFrame⟩
  · iFrame

private theorem optUcCt1SentEkRecv_none_to_uninit_v2 (p : BitVec 64) (tail : List (BitVec 8)) (ht : tail.length = 120) :
    (ptsTo p .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (p + 8#64) .full tail) ⊢
      |==> (ptsToUninit p 16 ∗ ptsToUninit (p + 0x10#64) 16 ∗ ptsToUninit (p + 0x20#64) 16 ∗
        ptsToUninit (p + 0x30#64) 16 ∗ ptsToUninit (p + 0x40#64) 16 ∗
        ptsTo (p + 0x50#64) .full ((tail.drop 72).take 40) ∗ ptsToUninit (p + 0x78#64) 8) := by
  have hu := niche_prefix_to_uninit_v2 p tail 72 120 ht (by decide) (by decide)
  have h80 : ptsToUninit p 80 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 0x10#64) 16 ∗ ptsToUninit (p + 0x20#64) 16 ∗
        ptsToUninit (p + 0x30#64) 16 ∗ ptsToUninit (p + 0x40#64) 16) := by
    rw [uninit_split_at p 64 16 (by decide), uninit_split_at p 48 16 (by decide),
        uninit_split_at p 32 16 (by decide), uninit_split_at p 16 16 (by decide)]
    simp only [AtomSep.sepConj_assoc]
  rw [h80] at hu
  have h40 : ((tail.drop 72).take 40).length = 40 := by simp [ht]
  have h8 : ((tail.drop 72).drop 40).length = 8 := by simp [ht]
  have hsp := ptsTo_append (addr := p + 0x50#64) (dq := .full)
    (bs1 := (tail.drop 72).take 40) (bs2 := (tail.drop 72).drop 40) (by rw [h40, h8]; decide)
  rw [List.take_append_drop, h40, show (p + 0x50#64) + 40#64 = p + 0x78#64 by rw [BitVec.add_assoc]; rfl] at hsp
  have hu8 : ptsTo (p + 0x78#64) .full ((tail.drop 72).drop 40) ⊢ |==> ptsToUninit (p + 0x78#64) 8 := by
    have h := ptsTo_uninit_of_full (p + 0x78#64) ((tail.drop 72).drop 40); rwa [h8] at h
  iStart as [h0 htl]
  iMod (hu) with [h0 htl] as [[u0 [u1 [u2 [u3 u4]]]] hrem]
  iDestruct (Entails.of_eq hsp) with [hrem] as [ht40 hlast]
  iMod (hu8) with [hlast] as u78; iFrame

private theorem ucCt1SentEkRecvFlexOwn_of_v2_stps (fresh : Bool) (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (tail40 : List (BitVec 8)) (hb : p.toNat + 0x80 ≤ 2 ^ 64) (ht40 : tail40.length = 40) :
    (ptsTo p .full (leBytes64 0#64) ∗ ptsTo (p + 8#64) .full (leBytes64 1#64) ∗
     ptsTo (p + 0x10#64) .full (leBytes64 0#64) ∗ ptsTo (p + 0x18#64) .full (leBytes64 0#64) ∗
     ptsTo (p + 0x20#64) .full (leBytes64 1#64) ∗ ptsTo (p + 0x28#64) .full (leBytes64 0#64) ∗
     ptsTo (p + 0x30#64) .full (leBytes64 0#64) ∗ ptsTo (p + 0x38#64) .full (leBytes64 1#64) ∗
     ptsTo (p + 0x40#64) .full (leBytes128 cst16Word) ∗
     ptsTo (p + 0x50#64) .full tail40 ∗ ptsTo (p + 0x78#64) .full (leBytes64 0#64)) ⊢
      UcCt1SentEkRecvFlexOwn (fresh, fresh, fresh) block p default := by
  have hdef := ucCt1SentEkRecvFlexOwn_default_of_stps fresh block p tail40 hb ht40
  rw [← leBytes128_cst16NicheBytes] at hdef
  iStart as [a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10]
  iDestruct (join_pair64_at rfl 0#64 1#64) with [a0 a1] as p0
  iDestruct (join_pair64_at (by rw [BitVec.add_assoc]; rfl : (p + 0x10#64) + 8#64 = p + 0x18#64) 0#64 0#64) with [a2 a3] as p1
  iDestruct (join_pair64_at (by rw [BitVec.add_assoc]; rfl : (p + 0x20#64) + 8#64 = p + 0x28#64) 1#64 0#64) with [a4 a5] as p2
  iDestruct (join_pair64_at (by rw [BitVec.add_assoc]; rfl : (p + 0x30#64) + 8#64 = p + 0x38#64) 0#64 1#64) with [a6 a7] as p3
  iApply (hdef); iFrame

private theorem ucCt1SentEkRecvPBOwn_open_cap (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (u : V1State.Unchunked.Ct1SentEkReceived) :
    UnchunkedCt1SentEkReceivedPBOwn block p .full u ⊢
      ∃ₛ cap : Nat, ∃ₛ R : SepProp,
        ⌜cap < 2 ^ 63 ∧ ((ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ R) ⊢
          UcCt1SentEkRecvFlexOwn (false, false, false) block p u)⌝ ∗
        ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ R := by
  iStart as h; unfold UnchunkedCt1SentEkReceivedPBOwn; iDestruct h as ⟨%hb, hes, hek, hct1, hauth, hep⟩
  iDestruct (spqrByteVecOwn_open block p u.es) with [hes] as ⟨%cap, %bptr, %hcap, hcap_u, hrest⟩
  iDestruct (ptsToU64_to_raw p (BitVec.ofNat 64 cap)) with [hcap_u] as h0
  iExists cap; iExists (SpqrByteVecCapRest block p u.es cap bptr ∗
    SpqrByteVecOwn block (p + 0x18#64) .full u.ek ∗ SpqrByteVecOwn block (p + 0x30#64) .full u.ct1 ∗
    OptProtoAuthenticatorOwn block (p + 0x48#64) .full u.auth ∗ ptsToU64 (p + 0x78#64) .full u.epoch)
  iSplit
  · exact ⟨hcap, by
      iStart as [hc [hr [h1 [h2 [h3 h4]]]]]
      iDestruct (raw_to_ptsToU64 p (BitVec.ofNat 64 cap)) with [hc] as hcu
      iDestruct (spqrByteVecOwn_close block p u.es cap bptr hcap) with [hcu hr] as hes'
      unfold UcCt1SentEkRecvFlexOwn; simp only [MaybeZeroCapByteVecOwn, Bool.false_eq_true, ↓reduceIte]
      iSplit; · exact hb
      · iFrame⟩
  · iFrame


private theorem optUcHdrSent_none_to_uninit_v2 (p : BitVec 64) (tail : List (BitVec 8)) (ht : tail.length = 96) :
    (ptsTo p .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (p + 8#64) .full tail) ⊢
      |==> (ptsToUninit p 16 ∗ ptsToUninit (p + 0x10#64) 16 ∗ ptsToUninit (p + 0x20#64) 8 ∗
        ptsToUninit (p + 0x28#64) 16 ∗ ptsTo (p + 0x38#64) .full ((tail.drop 48).take 40) ∗
        ptsToUninit (p + 0x60#64) 8) := by
  have hu := niche_prefix_to_uninit_v2 p tail 48 96 ht (by decide) (by decide)
  have h56 : ptsToUninit p 56 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 0x10#64) 16 ∗ ptsToUninit (p + 0x20#64) 8 ∗ ptsToUninit (p + 0x28#64) 16) := by
    rw [uninit_split_at p 40 16 (by decide), uninit_split_at p 32 8 (by decide), uninit_split_at p 16 16 (by decide)]
    simp only [AtomSep.sepConj_assoc]
  rw [h56] at hu
  have h40 : ((tail.drop 48).take 40).length = 40 := by simp [ht]
  have h8 : ((tail.drop 48).drop 40).length = 8 := by simp [ht]
  have hsp := ptsTo_append (addr := p + 0x38#64) (dq := .full)
    (bs1 := (tail.drop 48).take 40) (bs2 := (tail.drop 48).drop 40) (by rw [h40, h8]; decide)
  rw [List.take_append_drop, h40, show (p + 0x38#64) + 40#64 = p + 0x60#64 by rw [BitVec.add_assoc]; rfl] at hsp
  have hu8 : ptsTo (p + 0x60#64) .full ((tail.drop 48).drop 40) ⊢ |==> ptsToUninit (p + 0x60#64) 8 := by
    have h := ptsTo_uninit_of_full (p + 0x60#64) ((tail.drop 48).drop 40); rwa [h8] at h
  iStart as [h0 htl]
  iMod (hu) with [h0 htl] as [[u0 [u1 [u2 u3]]] hrem]
  iDestruct (Entails.of_eq hsp) with [hrem] as [ht40 hlast]
  iMod (hu8) with [hlast] as u60; iFrame

private theorem ucHdrSentFlexOwn_of_v2_stps (fresh : Bool) (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (tail40 : List (BitVec 8)) (hb : p.toNat + 0x68 ≤ 2 ^ 64) (ht40 : tail40.length = 40) :
    (ptsTo p .full (leBytes64 0#64) ∗ ptsTo (p + 8#64) .full (leBytes64 1#64) ∗
     ptsTo (p + 0x10#64) .full (leBytes64 0#64) ∗ ptsTo (p + 0x18#64) .full (leBytes64 0#64) ∗
     ptsTo (p + 0x20#64) .full (leBytes64 1#64) ∗ ptsTo (p + 0x28#64) .full (leBytes128 cst16Word) ∗
     ptsTo (p + 0x38#64) .full tail40 ∗ ptsTo (p + 0x60#64) .full (leBytes64 0#64)) ⊢
      UcHdrSentFlexOwn (fresh, fresh) block p default := by
  have hdef := ucHdrSentFlexOwn_default_of_stps fresh block p tail40 hb ht40
  rw [← leBytes128_cst16NicheBytes] at hdef
  iStart as [a0 a1 a2 a3 a4 a5 a6 a7]
  iDestruct (join_pair64_at rfl 0#64 1#64) with [a0 a1] as p0
  iDestruct (join_pair64_at (by rw [BitVec.add_assoc]; rfl : (p + 0x10#64) + 8#64 = p + 0x18#64) 0#64 0#64) with [a2 a3] as p1
  iApply (hdef); iFrame

private theorem ucHdrSentPBOwn_open_cap (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (u : V1State.Unchunked.HeaderSent) :
    UnchunkedHeaderSentPBOwn block p .full u ⊢
      ∃ₛ cap : Nat, ∃ₛ R : SepProp,
        ⌜cap < 2 ^ 63 ∧ ((ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ R) ⊢
          UcHdrSentFlexOwn (false, false) block p u)⌝ ∗
        ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ R := by
  iStart as h; unfold UnchunkedHeaderSentPBOwn; iDestruct h as ⟨%hb, hek, hdk, hauth, hep⟩
  iDestruct (spqrByteVecOwn_open block p u.ek) with [hek] as ⟨%cap, %bptr, %hcap, hcap_u, hrest⟩
  iDestruct (ptsToU64_to_raw p (BitVec.ofNat 64 cap)) with [hcap_u] as h0
  iExists cap; iExists (SpqrByteVecCapRest block p u.ek cap bptr ∗
    SpqrByteVecOwn block (p + 0x18#64) .full u.dk ∗ OptProtoAuthenticatorOwn block (p + 0x30#64) .full u.auth ∗
    ptsToU64 (p + 0x60#64) .full u.epoch)
  iSplit
  · exact ⟨hcap, by
      iStart as [hc [hr [h1 [h2 h3]]]]
      iDestruct (raw_to_ptsToU64 p (BitVec.ofNat 64 cap)) with [hc] as hcu
      iDestruct (spqrByteVecOwn_close block p u.ek cap bptr hcap) with [hcu hr] as hek'
      unfold UcHdrSentFlexOwn; simp only [MaybeZeroCapByteVecOwn, Bool.false_eq_true, ↓reduceIte]
      iSplit; · exact hb
      · iFrame⟩
  · iFrame

private theorem ucHdrRecvFlexOwn_of_v2_stps (fresh : Bool) (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (tail40 : List (BitVec 8)) (hb : p.toNat + 0x50 ≤ 2 ^ 64) (ht40 : tail40.length = 40) :
    (ptsTo p .full (leBytes64 0#64) ∗ ptsTo (p + 8#64) .full (leBytes64 1#64) ∗
     ptsTo (p + 0x10#64) .full (leBytes128 cst16Word) ∗
     ptsTo (p + 0x20#64) .full tail40 ∗ ptsTo (p + 0x48#64) .full (leBytes64 0#64)) ⊢
      UcHdrRecvFlexOwn fresh block p default :=
  ucEkSentFlexOwn_of_v2_stps fresh block p tail40 hb ht40

private theorem ucHdrRecvPBOwn_open_cap (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (u : V1State.Unchunked.HeaderReceived) :
    UnchunkedHeaderReceivedPBOwn block p .full u ⊢
      ∃ₛ cap : Nat, ∃ₛ R : SepProp,
        ⌜cap < 2 ^ 63 ∧ ((ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ R) ⊢
          UcHdrRecvFlexOwn false block p u)⌝ ∗
        ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ R := by
  iStart as h; unfold UnchunkedHeaderReceivedPBOwn; iDestruct h as ⟨%hb, hhdr, hauth, hep⟩
  iDestruct (spqrByteVecOwn_open block p u.hdr) with [hhdr] as ⟨%cap, %bptr, %hcap, hcap_u, hrest⟩
  iDestruct (ptsToU64_to_raw p (BitVec.ofNat 64 cap)) with [hcap_u] as h0
  iExists cap; iExists (SpqrByteVecCapRest block p u.hdr cap bptr ∗
    OptProtoAuthenticatorOwn block (p + 0x18#64) .full u.auth ∗ ptsToU64 (p + 0x48#64) .full u.epoch)
  iSplit
  · exact ⟨hcap, by
      iStart as [hc [hr [h1 h2]]]
      iDestruct (raw_to_ptsToU64 p (BitVec.ofNat 64 cap)) with [hc] as hcu
      iDestruct (spqrByteVecOwn_close block p u.hdr cap bptr hcap) with [hcu hr] as hhdr'
      unfold UcHdrRecvFlexOwn; simp only [MaybeZeroCapByteVecOwn, Bool.false_eq_true, ↓reduceIte]
      iSplit; · exact hb
      · iFrame⟩
  · iFrame


local syntax "pm144b_norm_err_addrs" : tactic
local macro_rules
  | `(tactic| pm144b_norm_err_addrs) => `(tactic| (
      (try rw [show ∀ (p : BitVec 64) (n : Nat), (p + 16#64) + BitVec.ofNat 64 (8 + n) = p + BitVec.ofNat 64 (24 + n) by
        intro p n; rw [bv64_add_nat_add]; congr 1; congr 1; omega])
      (try rw [show ∀ (p : BitVec 64), (p + 16#64) + 8#64 = p + 24#64 by intro p; rw [BitVec.add_assoc]; rfl])
      (try rw [show ∀ (p : BitVec 64), (p + 16#64) + 10#64 = p + 26#64 by intro p; rw [BitVec.add_assoc]; rfl])
      (try rw [show ∀ (p : BitVec 64), (p + 16#64) + 16#64 = p + 32#64 by intro p; rw [BitVec.add_assoc]; rfl])
      (try rw [show ∀ (p : BitVec 64), (p + 16#64) + 8#64 + 1#64 = p + 25#64 by intro p; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl])
      (try rw [show ∀ (p : BitVec 64), (p + 16#64) + 8#64 + 8#64 = p + 32#64 by intro p; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl])
      (try rw [bv64_add_nat_add])))

/-! ## 2. Factored V2 Arm Macros for `HS` (`0`), `ERCS` (`1`), `KS` (`2`), `HR` (`3`) -/

private meta structure Info144 where
  M : Lean.TSyntax `term
  U : Lean.TSyntax `term
  F : Lean.TSyntax `term
  Own : Lean.Ident
  UOwn : Lean.Ident
  UOpt : Lean.Ident
  UFlex : Lean.Ident
  uToOwn : Lean.Ident
  mf : Lean.TSyntax `term
  umf : Lean.TSyntax `term
  sc : Lean.Ident
  usc : Lean.Ident
  hpre : Lean.Ident
  hupre : Lean.Ident
  vecOk : Lean.TSyntax `term
  restOwn : Lean.TSyntax `term
  szM : Lean.TSyntax `num
  destructFlex : Lean.TSyntax `tactic
  closeNilOuter : Lean.TSyntax `tactic

private meta def mkInfo144 (k : Nat) : Lean.MacroM Info144 := do
  let M ← match k with
    | 0 => `(term| V1State.Chunked.HeaderSent)
    | 1 => `(term| V1State.Chunked.EkReceivedCt1Sampled)
    | 2 => `(term| V1State.Chunked.KeysSampled)
    | _ => `(term| V1State.Chunked.HeaderReceived)
  let U ← match k with
    | 0 => `(term| V1State.Unchunked.EkSent)
    | 1 => `(term| V1State.Unchunked.Ct1SentEkReceived)
    | 2 => `(term| V1State.Unchunked.HeaderSent)
    | _ => `(term| V1State.Unchunked.HeaderReceived)
  let F ← match k with | 1 => `(term| Bool × Bool × Bool) | 2 => `(term| Bool × Bool) | _ => `(term| Bool)
  let Own ← match k with
    | 0 => `(ident| ChunkedHeaderSentPBOwn) | 1 => `(ident| ChunkedEkReceivedCt1SampledPBOwn)
    | 2 => `(ident| ChunkedKeysSampledPBOwn) | _ => `(ident| ChunkedHeaderReceivedPBOwn)
  let UOwn ← match k with
    | 0 => `(ident| UnchunkedEkSentPBOwn) | 1 => `(ident| UnchunkedCt1SentEkReceivedPBOwn)
    | 2 => `(ident| UnchunkedHeaderSentPBOwn) | _ => `(ident| UnchunkedHeaderReceivedPBOwn)
  let UOpt ← match k with
    | 0 => `(ident| OptUnchunkedEkSentPBOwn) | 1 => `(ident| OptUnchunkedCt1SentEkReceivedPBOwn)
    | 2 => `(ident| OptUnchunkedHeaderSentPBOwn) | _ => `(ident| OptUnchunkedHeaderReceivedPBOwn)
  let UFlex ← match k with
    | 0 => `(ident| UcEkSentFlexOwn) | 1 => `(ident| UcCt1SentEkRecvFlexOwn)
    | 2 => `(ident| UcHdrSentFlexOwn) | _ => `(ident| UcHdrRecvFlexOwn)
  let uToOwn ← match k with
    | 0 => `(ident| ucEkSentFlexOwn_to_own) | 1 => `(ident| ucCt1SentEkRecvFlexOwn_to_own)
    | 2 => `(ident| ucHdrSentFlexOwn_to_own) | _ => `(ident| ucHdrRecvFlexOwn_to_own)
  let mf ← match k with
    | 0 => `(term| V1State.Chunked.HeaderSent.mergeField) | 1 => `(term| V1State.Chunked.EkReceivedCt1Sampled.mergeField)
    | 2 => `(term| V1State.Chunked.KeysSampled.mergeField) | _ => `(term| V1State.Chunked.HeaderReceived.mergeField)
  let umf ← match k with
    | 0 => `(term| V1State.Unchunked.EkSent.mergeField) | 1 => `(term| V1State.Unchunked.Ct1SentEkReceived.mergeField)
    | 2 => `(term| V1State.Unchunked.HeaderSent.mergeField) | _ => `(term| V1State.Unchunked.HeaderReceived.mergeField)
  let sc ← match k with
    | 0 => `(ident| chunkedHSStepCanon) | 1 => `(ident| chunkedERCSStepCanon)
    | 2 => `(ident| chunkedKSStepCanon) | _ => `(ident| chunkedHRStepCanon)
  let usc ← match k with
    | 0 => `(ident| ucEkSentStepCanon) | 1 => `(ident| ucCt1SentEkRecvStepCanon)
    | 2 => `(ident| ucHeaderSentStepCanon) | _ => `(ident| ucHeaderRecvStepCanon)
  let hpre ← match k with
    | 0 => `(ident| protoPrefixStep_chunked_headerSent_mergeField)
    | 1 => `(ident| protoPrefixStep_chunked_ekReceivedCt1Sampled_mergeField)
    | 2 => `(ident| protoPrefixStep_chunked_keysSampled_mergeField)
    | _ => `(ident| protoPrefixStep_chunked_headerReceived_mergeField)
  let hupre ← match k with
    | 0 => `(ident| protoPrefixStep_unchunked_ekSent_mergeField)
    | 1 => `(ident| protoPrefixStep_unchunked_ct1SentEkReceived_mergeField)
    | 2 => `(ident| protoPrefixStep_unchunked_headerSent_mergeField)
    | _ => `(ident| protoPrefixStep_unchunked_headerReceived_mergeField)
  let vecOk ← match k with
    | 0 => `(term| fun (m : V1State.Chunked.HeaderSent) (n cap : Nat) => Nat.max (optEncMax m.sendingEk) (optDecMax m.receivingCt1) + n ≤ cap)
    | 1 => `(term| fun (m : V1State.Chunked.EkReceivedCt1Sampled) (n cap : Nat) => optEncMax m.sendingCt1 + n ≤ cap)
    | 2 => `(term| fun (m : V1State.Chunked.KeysSampled) (n cap : Nat) => optEncMax m.sendingHdr + n ≤ cap)
    | _ => `(term| fun (m : V1State.Chunked.HeaderReceived) (n cap : Nat) => optDecMax m.receivingEk + n ≤ cap)
  let restOwn ← match k with
    | 0 => `(term| OptPolyEncoderPBOwn block (msgPtr + 0x50#64) .full curM.sendingEk ∗ OptPolyDecoderPBOwn block (msgPtr + 0x88#64) .full curM.receivingCt1)
    | 1 => `(term| OptPolyEncoderPBOwn block (msgPtr + 0x80#64) .full curM.sendingCt1)
    | 2 => `(term| OptPolyEncoderPBOwn block (msgPtr + 0x68#64) .full curM.sendingHdr)
    | _ => `(term| OptPolyDecoderPBOwn block (msgPtr + 0x50#64) .full curM.receivingEk)
  let szM := Lean.Syntax.mkNumLit (match k with | 0 => "176" | 1 => "184" | 2 => "160" | _ => "120")
  let destructFlex ← match k with
    | 0 => `(tactic| (unfold $UFlex; iDestruct hu_o as ⟨%hb_uc, hdk, hauth_o, hep_o⟩))
    | 1 => `(tactic| (unfold $UFlex; iDestruct hu_o as ⟨%hb_uc, hes, hek, hct1, hauth_o, hep_o⟩))
    | 2 => `(tactic| (unfold $UFlex; iDestruct hu_o as ⟨%hb_uc, hek, hdk, hauth_o, hep_o⟩))
    | _ => `(tactic| (unfold $UFlex; iDestruct hu_o as ⟨%hb_uc, hhdr, hauth_o, hep_o⟩))
  let closeNilOuter ← if k != 0 then
      `(tactic| (unfold $Own $UOpt; (try dsimp only); iFrame; iSplitL []; { iApply (ptsTo_nil_intro _); iPureIntro }; iPureIntro; exact hb_m))
    else
      `(tactic| (unfold $Own $UOpt; (try dsimp only); iFrame; iSplitL []; { iApply (ptsTo_nil_intro _); iPureIntro }; iSplit; { exact hb_m }; iFrame))
  pure ⟨M, U, F, Own, UOwn, UOpt, UFlex, uToOwn, mf, umf, sc, usc, hpre, hupre, vecOk, restOwn, szM, destructFlex, closeNilOuter⟩

set_option linter.unusedVariables false in
local macro "def_v2_144b_base"
    kind:num cfgName:ident mcsName:ident wpName:ident outerIHName:ident inIHName:ident
    err7Name:ident err7cName:ident okName:ident err6Name:ident err6cName:ident
    err4Name:ident err4cName:ident outPushName:ident outPushUcName:ident
    inFromName:ident inStoreName:ident inPushName:ident
    machCFG:ident hints:ident ir:ident : command => do
  let k := kind.getNat
  let ⟨M, U, F, Own, _, _, UFlex, _, mf, umf, sc, usc, _, _, vecOk, restOwn, _, _, _⟩ ← mkInfo144 k
  let bOk := Lean.Syntax.mkNumLit (match k with | 0 => "60" | 1 => "62" | 2 => "59" | _ => "55")
  let bOutPush := Lean.Syntax.mkNumLit (match k with | 0 => "71" | 1 => "72" | 2 => "69" | _ => "65")
  let bOutPushUc := Lean.Syntax.mkNumLit (match k with | 0 => "70" | 1 => "71" | 2 => "68" | _ => "64")
  let bInFrom := Lean.Syntax.mkNumLit (match k with | 0 => "69" | 1 => "70" | 2 => "67" | _ => "63")
  let bInStore := Lean.Syntax.mkNumLit (match k with | 0 => "68" | 1 => "69" | 2 => "66" | _ => "62")
  let bInPush := Lean.Syntax.mkNumLit (match k with | 0 => "79" | 1 => "84" | 2 => "80" | _ => "73")
  let bInLoop := Lean.Syntax.mkNumLit (match k with | 0 => "39" | 1 => "30" | _ => "34")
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

    private abbrev $outerIHName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx : SepProp} {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs rest0 : List (BitVec 8)) (len : BitVec 64)
        (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp)
        (cur : List (BitVec 8)) : Prop :=
      ∀ (nextM : $M) (nextCur : List (BitVec 8)) (nextP nextS : Nat),
        nextCur.length < cur.length → nextCur.length ≤ rest0.length →
        $vecOk nextM nextCur.length deps.maxVecCap →
        mergeLoopBin $mf (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 98 =
          mergeLoopBin $mf (nextCur.length - (rest0.length - len.toNat)) nextM nextCur (rest0.length - len.toNat) 98 →
        LoopBudgetU mode $mf $sc deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots
          3 physAvail slotsAvail () msg bs 99 () nextM nextCur (rest0.length - len.toNat) 98 nextP nextS →
        (ctx ∗ ptsTo (ab 0) .full (leBytes128 cst16Word) ∗ ptsToUninit (ab 0 + 16#64) 48 ∗ $Own block msgPtr .full nextM ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs nextCur ∗ ptsTo dataPtr dq bs ∗ heap nextP nextS) ⊢
        $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
          .lengthDelimited 9 [.i64 slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)),
            .i64 bufPtrPtr, .i64 msgPtr, .i64 1#64, .i64 8#64]

    private abbrev $inIHName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx : SepProp} {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs rest0 : List (BitVec 8)) (len : BitVec 64)
        (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp)
        (curM : $M) (curPhys curSlots : Nat) (f0 : $F) (u0 : $U)
        (innerLen : BitVec 64) (innerRest0 cur_in : List (BitVec 8)) : Prop :=
      ∀ (nextF : $F) (nextU : $U) (nextCur : List (BitVec 8)) (nextP nextS : Nat),
        nextCur.length < cur_in.length → nextCur.length ≤ innerRest0.length →
        nextCur = bs.drop (bs.length - nextCur.length) →
        mergeLoopBin $umf (innerRest0.length - (innerRest0.length - innerLen.toNat)) u0 innerRest0 (innerRest0.length - innerLen.toNat) 97 =
          mergeLoopBin $umf (nextCur.length - (innerRest0.length - innerLen.toNat)) nextU nextCur (innerRest0.length - innerLen.toNat) 97 →
        InnerBudgetU mode $umf $usc deps.stepPhys deps.stepSlots curPhys curSlots
          f0 u0 innerRest0 (innerRest0.length - innerLen.toNat) 97 nextF nextU nextCur nextP nextS →
        (ctx ∗ ptsTo (ab 0) .full (leBytes128 cst16Word) ∗ ptsToUninit (ab 0 + 16#64) 48 ∗
          $UFlex nextF block msgPtr nextU ∗ $restOwn ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs nextCur ∗ ptsTo dataPtr dq bs ∗ heap nextP nextS) ⊢
        $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
          .lengthDelimited $bInLoop [.i64 slicePtr, .i64 (BitVec.ofNat 64 (innerRest0.length - innerLen.toNat)),
            .i64 bufPtrPtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 msgPtr, .i64 1#64, .i64 8#64]

    private theorem $err7Name {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
          wt 7 [.i64 boxPtr] := by
      subst hlin; iStart as [#hctx ha16 ha48 hm hb hs hd herr hh]
      iDestruct (uninit_rejoin_at (ab 0) 16 48 (by decide)) with [ha16 ha48] as ha64
      iDestruct (prostDecodeErrOwn_mono block boxPtr hk) with [herr] as herr3
      wp_steps; wp_ret; iApply (pm_ret_err (pa := pa') (sa := sa') mErr hmm hpa' hsa'); iFrame

    private theorem $err7cName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
          wt 7 [.i64 boxPtr] := by
      iStart as [#hctx hc16 ha48 hm hb hs hd herr hh]
      iMod (ptsTo_16_to_uninit (ab 0) cst16Word) with [hc16] as ha16
      iApply ($err7Name deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
        hlin wt mErr boxPtr k hk pa' sa' e hmm hpa' hsa'); iFrame

    private theorem $okName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
          .lengthDelimited $bOk [] := by
      iStart as [#hctx hc16 ha48 hm hbuf hd hh]
      iMod (ptsTo_16_to_uninit (ab 0) cst16Word) with [hc16] as ha16
      iDestruct (uninit_rejoin_at (ab 0) 16 48 (by decide)) with [ha16 ha48] as ha64
      wp_steps; wp_jump; wp_steps; wp_ret
      iApply (pm_ret_ok (pa := curPhys) (sa := curSlots) hmm hpa' hsa'); iFrame

    private theorem $err6Name {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
        (ctx ∗ ptsToUninit (ab 0) 16 ∗
          ptsTo (ab 0 + 16#64) .full (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k)) ∗
          ptsTo (ab 0 + 24#64) .full tailBs ∗
          ptsToUninit (ab 0 + BitVec.ofNat 64 (24 + tailBs.length)) (40 - tailBs.length) ∗
          $Own block msgPtr .full mErr ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
        $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
          wt 6 [] := by
      subst hlin; have hstk := deps.baseCalleeStack_bounds
      have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
      have hab16 : (ab 0 + 16#64).toNat + 48 ≤ 2 ^ 64 := add_bnd_v2 (off := 16) (sz := 48) (by omega)
      have hchk : ($cfgName pl ($mcsName deps)).checkCall (some 1) 1 1 (CallSig.c 1 1 (32 + deps.allocStack) .sysv) false 0 0 = true :=
        checkCall_ofFn_c pl $machCFG $hints ($mcsName deps) 1 1 1 (32 + deps.allocStack) (hstk := by
          dsimp only [$mcsName:term, $hints:term, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
      let init := leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) ++ tailBs
      have hkt := pm_errKind_tail_ok k hk tailBs ht
      have hspec := fnSpecAt_errFromUninit (err_from_uninit_u_ok deps rfl (ab 0 + 16#64) init 0 pa sa)
      rw [show pl.symAddr Defs.extProstDecodeErrorFromSym = ($cfgName pl ($mcsName deps)).symAddr 1 from rfl] at hspec
      rw [show (24 + tailBs.length : Nat) = 16 + (8 + tailBs.length) by omega]
      iStart as [#hctx ha16 h8 htail hrem hm hb hs hd hh]
      pm_do_errFrom hctx, hspec, (prostErrFromUninitV2Spec heap block (ab 0 + 16#64) init 0 pa sa deps.allocStack),
        (ab 0 + 16#64), (0x8000000000000000#64 + BitVec.ofNat 64 k), tailBs, ht,
        [h8 htail hrem hh], ⟨rfl, hab16, hkt.1, hkt.2.1, hkt.2.2, by omega, by omega⟩ => retF ha48' herr hh'
      wp_jump
      iApply ($err7Name deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
        rfl wt mErr retF 0 (by decide) (pa - prostErrStepPhys) (sa - prostErrStepSlots) e hmm (by omega) (by omega))
      iFrame

    private theorem $err6cName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
        (ctx ∗ ptsTo (ab 0) .full (leBytes128 cst16Word) ∗
          ptsTo (ab 0 + 16#64) .full (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k)) ∗
          ptsTo (ab 0 + 24#64) .full tailBs ∗
          ptsToUninit (ab 0 + BitVec.ofNat 64 (24 + tailBs.length)) (40 - tailBs.length) ∗
          $Own block msgPtr .full mErr ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
        $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
          wt 6 [] := by
      iStart as [#hctx hc16 h8 htail hrem hm hb hs hd hh]
      iMod (ptsTo_16_to_uninit (ab 0) cst16Word) with [hc16] as ha16
      iApply ($err6Name deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
        hlin wt mErr k hk tailBs ht pa sa e hab0 hmm hp_e hs_e hpa' hsa'); iFrame

    private theorem $err4Name {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
          ptsTo (ab 0 + 24#64) .full tailBs ∗
          ptsToUninit (ab 0 + BitVec.ofNat 64 (24 + tailBs.length)) (40 - tailBs.length) ∗
          $Own block msgPtr .full mErr ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
        $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
          wt 4 [.i64 (0x8000000000000000#64 + BitVec.ofNat 64 k)] := by
      iStart as [#hctx ha16 h8 htail hrem hm hb hs hd hh]
      wp_steps; wp_jump
      iApply ($err6Name deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
        hlin wt mErr k hk tailBs ht pa sa e hab0 hmm hp_e hs_e hpa' hsa'); iFrame

    private theorem $err4cName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
          ptsTo (ab 0 + 24#64) .full tailBs ∗
          ptsToUninit (ab 0 + BitVec.ofNat 64 (24 + tailBs.length)) (40 - tailBs.length) ∗
          $Own block msgPtr .full mErr ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
        $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
          wt 4 [.i64 (0x8000000000000000#64 + BitVec.ofNat 64 k)] := by
      iStart as [#hctx hc16 h8 htail hrem hm hb hs hd hh]
      iMod (ptsTo_16_to_uninit (ab 0) cst16Word) with [hc16] as ha16
      iApply ($err4Name deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
        hlin wt mErr k hk tailBs ht pa sa e hab0 hmm hp_e hs_e hpa' hsa'); iFrame

    private theorem $outPushName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
        {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
        (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}
        (hlin : mode = .linear) (wt : WireType) (mErr : $M)
        (boxPtr msgStr msgLen fldStr fldLen : BitVec 64) (k : Nat) (hk : k + 1 ≤ 3)
        (pa sa : Nat) (e : DecodeErr) (hmm : mergeMessage $mf wt msg bs 99 = .error e)
        (hp_s : prostErrStepPhys ≤ pa) (hs_s : prostErrStepSlots ≤ sa)
        (hpa' : physAvail - msgPhysNeedU mode $mf $sc deps.stepPhys deps.errPhys 3 wt () msg bs 99 ≤ pa - prostErrStepPhys)
        (hsa' : slotsAvail - msgSlotsNeedU mode $mf $sc deps.stepSlots deps.errSlots 3 wt () msg bs 99 ≤ sa - prostErrStepSlots) :
        (ctx ∗ ptsTo (ab 0) .full (leBytes128 cst16Word) ∗
          ptsTo (ab 0 + 16#64) .full (leBytes64 boxPtr) ∗ ptsToUninit (ab 0 + 24#64) 40 ∗
          $Own block msgPtr .full mErr ∗ ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
          ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block boxPtr k ∗ heap pa sa) ⊢
        $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
          wt $bOutPush [.i64 msgStr, .i64 msgLen, .i64 fldStr, .i64 fldLen] := by
      subst hlin; have hstk := deps.baseCalleeStack_bounds
      have hchk : ($cfgName pl ($mcsName deps)).checkCall (some 0) 5 0 (CallSig.c 5 0 (176 + Nat.max deps.allocStack deps.reallocStack) .sysv) false 0 0 = true :=
        checkCall_ofFn_c pl $machCFG $hints ($mcsName deps) 0 5 0 (176 + Nat.max deps.allocStack deps.reallocStack) (hstk := by
          dsimp only [$mcsName:term, $hints:term, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
      let entry : ProstStackEntry := ⟨msgStr, msgLen, fldStr, fldLen⟩
      have hspec := fnSpecAt_errPushWrap (err_push_wrap_u_ok deps rfl (ab 0 + 16#64) boxPtr entry k pa sa)
      rw [show pl.symAddr Defs.extProstDecodeErrorPushSym = ($cfgName pl ($mcsName deps)).symAddr 0 from rfl] at hspec
      iStart as [#hctx hc16 hbox ha40 hm hb hs hd herr hh]
      rw [show ab 0 + 24#64 = (ab 0 + 16#64) + 8#64 by rw [BitVec.add_assoc]; rfl]
      pm_do_errPush hctx, hspec,
        (prostErrPushWrapV2Spec heap block (ab 0 + 16#64) boxPtr entry k pa sa deps.allocStack deps.reallocStack),
        (ab 0 + 16#64), boxPtr, [hbox ha40 herr hh], ⟨rfl, rfl, rfl, rfl, rfl, by omega, hp_s, hs_s⟩ => pa' sa' hpe ha48 herr' hh'
      wp_jump
      iApply ($err7cName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
        rfl wt mErr boxPtr (k + 1) hk pa' sa' e hmm (by omega) (by omega)); iFrame

    private theorem $outPushUcName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
        {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
        (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}
        (hlin : mode = .linear) (wt : WireType) (mErr : $M)
        (boxPtr : BitVec 64) (k : Nat) (hk : k + 1 ≤ 3)
        (pa sa : Nat) (e : DecodeErr) (hmm : mergeMessage $mf wt msg bs 99 = .error e)
        (hp_s : prostErrStepPhys ≤ pa) (hs_s : prostErrStepSlots ≤ sa)
        (hpa' : physAvail - msgPhysNeedU mode $mf $sc deps.stepPhys deps.errPhys 3 wt () msg bs 99 ≤ pa - prostErrStepPhys)
        (hsa' : slotsAvail - msgSlotsNeedU mode $mf $sc deps.stepSlots deps.errSlots 3 wt () msg bs 99 ≤ sa - prostErrStepSlots) :
        (ctx ∗ ptsTo (ab 0) .full (leBytes128 cst16Word) ∗ ptsToUninit (ab 0 + 16#64) 48 ∗ $Own block msgPtr .full mErr ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
          ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block boxPtr k ∗ heap pa sa) ⊢
        $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
          wt $bOutPushUc [.i64 boxPtr] := by
      iStart as [#hctx hc16 ha48 hm hb hs hd herr hh]
      iDestruct (Entails.of_eq (uninit_split_8 (ab 0 + 16#64) 48 (by decide) (by decide))) with [ha48] as [ha8 ha40]
      wp_steps; wp_jump
      iApply ($outPushName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
        hlin wt mErr boxPtr _ _ _ _ k hk pa sa e hmm hp_s hs_s hpa' hsa'); pm144b_norm_err_addrs; iFrame

    private theorem $inFromName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
        {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
        (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}
        (hlin : mode = .linear) (mErr : $M)
        (k : Nat) (hk : k < 11) (tailBs : List (BitVec 8)) (ht : tailBs.length ≤ 40)
        (pa sa : Nat) (e : DecodeErr) (hab0 : (ab 0).toNat + 64 ≤ 2 ^ 64)
        (hmm : mergeMessage $mf .lengthDelimited msg bs 99 = .error e)
        (hp_e : 2 * deps.errPhys ≤ pa) (hs_e : 2 * deps.errSlots ≤ sa)
        (hpa' : physAvail - msgPhysNeedU mode $mf $sc deps.stepPhys deps.errPhys 3 .lengthDelimited () msg bs 99 ≤ pa - 2 * deps.errPhys)
        (hsa' : slotsAvail - msgSlotsNeedU mode $mf $sc deps.stepSlots deps.errSlots 3 .lengthDelimited () msg bs 99 ≤ sa - 2 * deps.errSlots) :
        (ctx ∗ ptsTo (ab 0) .full (leBytes128 cst16Word) ∗
          ptsTo (ab 0 + 16#64) .full (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k)) ∗
          ptsTo (ab 0 + 24#64) .full tailBs ∗
          ptsToUninit (ab 0 + BitVec.ofNat 64 (24 + tailBs.length)) (40 - tailBs.length) ∗
          $Own block msgPtr .full mErr ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
        $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
          .lengthDelimited $bInFrom [] := by
      subst hlin; have hstk := deps.baseCalleeStack_bounds
      have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
      have hab16 : (ab 0 + 16#64).toNat + 48 ≤ 2 ^ 64 := add_bnd_v2 (off := 16) (sz := 48) (by omega)
      have hchk : ($cfgName pl ($mcsName deps)).checkCall (some 1) 1 1 (CallSig.c 1 1 (32 + deps.allocStack) .sysv) false 0 0 = true :=
        checkCall_ofFn_c pl $machCFG $hints ($mcsName deps) 1 1 1 (32 + deps.allocStack) (hstk := by
          dsimp only [$mcsName:term, $hints:term, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
      let init := leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) ++ tailBs
      have hkt := pm_errKind_tail_ok k hk tailBs ht
      have hspec := fnSpecAt_errFromUninit (err_from_uninit_u_ok deps rfl (ab 0 + 16#64) init 0 pa sa)
      rw [show pl.symAddr Defs.extProstDecodeErrorFromSym = ($cfgName pl ($mcsName deps)).symAddr 1 from rfl] at hspec
      rw [show (24 + tailBs.length : Nat) = 16 + (8 + tailBs.length) by omega]
      iStart as [#hctx hc16 h8 htail hrem hm hb hs hd hh]
      pm_do_errFrom hctx, hspec, (prostErrFromUninitV2Spec heap block (ab 0 + 16#64) init 0 pa sa deps.allocStack),
        (ab 0 + 16#64), (0x8000000000000000#64 + BitVec.ofNat 64 k), tailBs, ht,
        [h8 htail hrem hh], ⟨rfl, hab16, hkt.1, hkt.2.1, hkt.2.2, by omega, by omega⟩ => retF ha48' herr hh'
      wp_jump
      iApply ($outPushUcName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
        rfl .lengthDelimited mErr retF 0 (by decide) (pa - prostErrStepPhys) (sa - prostErrStepSlots) e hmm
        (by omega) (by omega) (by omega) (by omega)); iFrame

    private theorem $inStoreName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
        {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
        (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}
        (hlin : mode = .linear) (mErr : $M)
        (k : Nat) (hk : k < 11) (tailBs : List (BitVec 8)) (ht : tailBs.length ≤ 40)
        (pa sa : Nat) (e : DecodeErr) (hab0 : (ab 0).toNat + 64 ≤ 2 ^ 64)
        (hmm : mergeMessage $mf .lengthDelimited msg bs 99 = .error e)
        (hp_e : 2 * deps.errPhys ≤ pa) (hs_e : 2 * deps.errSlots ≤ sa)
        (hpa' : physAvail - msgPhysNeedU mode $mf $sc deps.stepPhys deps.errPhys 3 .lengthDelimited () msg bs 99 ≤ pa - 2 * deps.errPhys)
        (hsa' : slotsAvail - msgSlotsNeedU mode $mf $sc deps.stepSlots deps.errSlots 3 .lengthDelimited () msg bs 99 ≤ sa - 2 * deps.errSlots) :
        (ctx ∗ ptsTo (ab 0) .full (leBytes128 cst16Word) ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
          ptsTo (ab 0 + 24#64) .full tailBs ∗
          ptsToUninit (ab 0 + BitVec.ofNat 64 (24 + tailBs.length)) (40 - tailBs.length) ∗
          $Own block msgPtr .full mErr ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
        $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
          .lengthDelimited $bInStore [.i64 (0x8000000000000000#64 + BitVec.ofNat 64 k)] := by
      iStart as [#hctx hc16 h8 htail hrem hm hb hs hd hh]
      wp_steps; wp_jump
      iApply ($inFromName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
        hlin mErr k hk tailBs ht pa sa e hab0 hmm hp_e hs_e hpa' hsa'); iFrame

    private theorem $inPushName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
        {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
        (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}
        (hlin : mode = .linear) (mErr : $M)
        (boxPtr msgStr msgLen fldStr fldLen : BitVec 64) (k : Nat) (hk : k + 2 ≤ 3)
        (pa sa : Nat) (e : DecodeErr) (hmm : mergeMessage $mf .lengthDelimited msg bs 99 = .error e)
        (hp_s : 2 * prostErrStepPhys ≤ pa) (hs_s : 2 * prostErrStepSlots ≤ sa)
        (hpa' : physAvail - msgPhysNeedU mode $mf $sc deps.stepPhys deps.errPhys 3 .lengthDelimited () msg bs 99 ≤ pa - 2 * prostErrStepPhys)
        (hsa' : slotsAvail - msgSlotsNeedU mode $mf $sc deps.stepSlots deps.errSlots 3 .lengthDelimited () msg bs 99 ≤ sa - 2 * prostErrStepSlots) :
        (ctx ∗ ptsTo (ab 0) .full (leBytes128 cst16Word) ∗
          ptsTo (ab 0 + 16#64) .full (leBytes64 boxPtr) ∗ ptsToUninit (ab 0 + 24#64) 40 ∗
          $Own block msgPtr .full mErr ∗ ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
          ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block boxPtr k ∗ heap pa sa) ⊢
        $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
          .lengthDelimited $bInPush [.i64 msgStr, .i64 msgLen, .i64 fldStr, .i64 fldLen] := by
      subst hlin; have hstk := deps.baseCalleeStack_bounds
      have hchk : ($cfgName pl ($mcsName deps)).checkCall (some 0) 5 0 (CallSig.c 5 0 (176 + Nat.max deps.allocStack deps.reallocStack) .sysv) false 0 0 = true :=
        checkCall_ofFn_c pl $machCFG $hints ($mcsName deps) 0 5 0 (176 + Nat.max deps.allocStack deps.reallocStack) (hstk := by
          dsimp only [$mcsName:term, $hints:term, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
      let entry : ProstStackEntry := ⟨msgStr, msgLen, fldStr, fldLen⟩
      have hspec := fnSpecAt_errPushWrap (err_push_wrap_u_ok deps rfl (ab 0 + 16#64) boxPtr entry k pa sa)
      rw [show pl.symAddr Defs.extProstDecodeErrorPushSym = ($cfgName pl ($mcsName deps)).symAddr 0 from rfl] at hspec
      iStart as [#hctx hc16 hbox ha40 hm hb hs hd herr hh]
      rw [show ab 0 + 24#64 = (ab 0 + 16#64) + 8#64 by rw [BitVec.add_assoc]; rfl]
      pm_do_errPush hctx, hspec,
        (prostErrPushWrapV2Spec heap block (ab 0 + 16#64) boxPtr entry k pa sa deps.allocStack deps.reallocStack),
        (ab 0 + 16#64), boxPtr, [hbox ha40 herr hh], ⟨rfl, rfl, rfl, rfl, rfl, by omega, by omega, by omega⟩ => pa' sa' hpe ha48 herr' hh'
      wp_jump
      iApply ($outPushUcName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
        rfl .lengthDelimited mErr boxPtr (k + 1) (by omega) pa' sa' e hmm
        (by omega) (by omega) (by omega) (by omega)); iFrame
  )

set_option linter.unusedVariables false in
local macro "def_v2_144b_poly"
    slot:num cfgName:ident mcsName:ident wpName:ident outerIHName:ident outPolyName:ident
    outPushName:ident machCFG:ident hints:ident : command => do
  -- slot 0: HS PolyEnc@0x50 (tag 2, sym 7, B21..B24, err B74->B71)
  -- slot 1: HS PolyDec@0x88 (tag 3, sym 6, B17..B20, err B73->B71)
  -- slot 2: ERCS PolyEnc@0x80 (tag 2, sym 6, B16..B20, err B74->B72)
  -- slot 3: KS PolyEnc@0x68 (tag 2, sym 6, B16..B20, err B74->B69)
  -- slot 4: HR PolyDec@0x50 (tag 2, sym 6, B16..B20, err B70->B65)
  let s := slot.getNat
  let isSinglePoly := s >= 2
  let isEnc := s == 0 || s == 2 || s == 3
  let ⟨M, _, _, Own, _, _, _, _, mf, _, sc, _, hpre, _, vecOk, _, _, _, _⟩ ← mkInfo144 (if s <= 1 then 0 else s - 1)
  let tagLit ← if s == 1 then `(term| 3#32) else `(term| 2#32)
  let subOffNat := Lean.Syntax.mkNumLit (match s with | 0 => "80" | 1 => "136" | 2 => "128" | 3 => "104" | _ => "80")
  let subSzNat := Lean.Syntax.mkNumLit (if isEnc then "56" else "40")
  let subPtr ← match s with
    | 0 | 4 => `(term| msgPtr + 0x50#64)
    | 1 => `(term| msgPtr + 0x88#64)
    | 2 => `(term| msgPtr + 0x80#64)
    | _ => `(term| msgPtr + 0x68#64)
  let subSymLit := Lean.Syntax.mkNumLit (if s == 0 then "7" else "6")
  let subTy ← if isEnc then `(term| PolynomialEncoder) else `(term| PolynomialDecoder)
  let subMf ← if isEnc then `(term| PolynomialEncoder.mergeField) else `(term| PolynomialDecoder.mergeField)
  let subSc ← if isEnc then `(ident| polyEncStepCanon) else `(ident| polyDecStepCanon)
  let subFlex ← if isEnc then `(ident| PolyEncFlexOwn) else `(ident| PolyDecFlexOwn)
  let subPb ← if isEnc then `(ident| PolynomialEncoderPBOwn) else `(ident| PolynomialDecoderPBOwn)
  let subOpt ← if isEnc then `(ident| OptPolyEncoderPBOwn) else `(ident| OptPolyDecoderPBOwn)
  let subAtom ← if isEnc then `(ident| mergePolyEncoderAtom) else `(ident| mergePolyDecoderAtom)
  let subCallOffs ← if isEnc then `(ident| polyEncoderCallOffs) else `(ident| polyDecoderCallOffs)
  let subMerge ← if isEnc then `(ident| merge_polynomial_encoder_unified_atom_ok) else `(ident| merge_polynomial_decoder_unified_atom_ok)
  let subNone ← if isEnc then `(ident| optPolyEnc_none_to_uninit_off) else `(ident| optPolyDec_none_to_uninit_off)
  let subDef ← if isEnc then `(ident| polyEncFlexOwn_of_v2_stps_off) else `(ident| polyDecFlexOwn_of_v2_stps_off)
  let subOpen ← if isEnc then `(ident| polyEncPBOwn_open_cap) else `(ident| polyDecPBOwn_open_cap)
  let padDrop := Lean.Syntax.mkNumLit (if isEnc then "44" else "25")
  let getFld ← match s with
    | 0 => `(term| fun (m : V1State.Chunked.HeaderSent) => m.sendingEk)
    | 1 => `(term| fun (m : V1State.Chunked.HeaderSent) => m.receivingCt1)
    | 2 => `(term| fun (m : V1State.Chunked.EkReceivedCt1Sampled) => m.sendingCt1)
    | 3 => `(term| fun (m : V1State.Chunked.KeysSampled) => m.sendingHdr)
    | _ => `(term| fun (m : V1State.Chunked.HeaderReceived) => m.receivingEk)
  let setFld ← match s with
    | 0 => `(term| fun (m : V1State.Chunked.HeaderSent) v => { m with sendingEk := v })
    | 1 => `(term| fun (m : V1State.Chunked.HeaderSent) v => { m with receivingCt1 := v })
    | 2 => `(term| fun (m : V1State.Chunked.EkReceivedCt1Sampled) v => { m with sendingCt1 := v })
    | 3 => `(term| fun (m : V1State.Chunked.KeysSampled) v => { m with sendingHdr := v })
    | _ => `(term| fun (m : V1State.Chunked.HeaderReceived) v => { m with receivingEk := v })
  let otherOwn ← match s with
    | 0 => `(term| OptUnchunkedEkSentPBOwn block msgPtr .full curM.uc ∗ OptPolyDecoderPBOwn block (msgPtr + 0x88#64) .full curM.receivingCt1)
    | 1 => `(term| OptUnchunkedEkSentPBOwn block msgPtr .full curM.uc ∗ OptPolyEncoderPBOwn block (msgPtr + 0x50#64) .full curM.sendingEk)
    | 2 => `(term| OptUnchunkedCt1SentEkReceivedPBOwn block msgPtr .full curM.uc)
    | 3 => `(term| OptUnchunkedHeaderSentPBOwn block msgPtr .full curM.uc)
    | _ => `(term| OptUnchunkedHeaderReceivedPBOwn block msgPtr .full curM.uc)
  let openMsg ← match s with
    | 0 => `(tactic| (unfold $Own; iDestruct hmsg as ⟨%hb_m, huc_r, hsub_o, hoth_r⟩))
    | 1 => `(tactic| (unfold $Own; iDestruct hmsg as ⟨%hb_m, huc_r, hoth_r, hsub_o⟩))
    | _ => `(tactic| (unfold $Own; iDestruct hmsg as ⟨%hb_m, huc_r, hsub_o⟩))
  let bEntry := Lean.Syntax.mkNumLit (if s == 0 then "21" else if s == 1 then "17" else "16")
  let bCall := Lean.Syntax.mkNumLit (if s == 0 then "23" else if s == 1 then "19" else "18")
  let entryArgs ← if isSinglePoly then
      `(term| [.i64 msgPtr, .i64 (keyVal &&& 7#64), .i64 bufPtrPtr, .i64 8#64,
               .i64 slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 1#64])
    else
      `(term| [.i64 msgPtr, .i64 bufPtrPtr, .i64 (keyVal &&& 7#64), .i64 8#64,
               .i64 slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 1#64])
  let callArgs ← if isSinglePoly then
      `(term| [.i64 msgPtr, .i64 (keyVal &&& 7#64), .i64 bufPtrPtr, .i64 slicePtr,
               .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 1#64, .i64 8#64])
    else
      `(term| [.i64 msgPtr, .i64 bufPtrPtr, .i64 (keyVal &&& 7#64), .i64 slicePtr,
               .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 1#64, .i64 8#64])
  let wtArgProof ← if isSinglePoly then `(term| pm_wt_tr32_tr8 _ hwt_tr8) else `(term| hwt_tr8.symm)
  let okBranchTac ← if isSinglePoly then
      `(tactic| (wp_steps; wp_branch hzr
                 · iApply (hih_next (($setFld) curM (some s')) rest' pa' sa' (by omega) (by omega) hvec' hloop' hb')
                   unfold $Own $subOpt; (try dsimp only); iFrame
                 · exfalso; simp [hpe.1] at hzr))
    else
      `(tactic| (wp_steps; wp_jump
                 iApply (hih_next (($setFld) curM (some s')) rest' pa' sa' (by omega) (by omega) hvec' hloop' hb')
                 unfold $Own $subOpt; (try dsimp only); iFrame))
  let u0c := Lean.mkIdent `u0_clean
  let u10c := Lean.mkIdent `u10_clean
  let u20c := Lean.mkIdent `u20_clean
  let destructSubNone ← if isEnc then
      `(tactic| (have hn := $subNone msgPtr $subOffNat tail ht_p.2
                 (try rw [bv64_add_nat_add] at hn)
                 iMod (hn) with [hniche htail] as [$u0c:ident [$u10c:ident [$u20c:ident [u30 hpad]]]]))
    else
      `(tactic| (have hn := $subNone msgPtr $subOffNat tail ht_p.2
                 (try rw [bv64_add_nat_add] at hn)
                 iMod (hn) with [hniche htail] as [$u0c:ident [$u10c:ident [u20 hpad]]]))
  let optMax ← if isEnc then `(ident| optEncMax) else `(ident| optDecMax)
  let defZeroTac ← if isEnc then
    `(tactic| (have : (default : PolynomialEncoder).pts.length = 0 := rfl; have : (default : PolynomialEncoder).polys.length = 0 := rfl))
  else
    `(tactic| (have : (default : PolynomialDecoder).pts.length = 0 := rfl))
  let mkLenLeTerm ← `(term| by
    cases hof : ($getFld) curM with
    | none => have : subInit = default := by rw [hsub_init, hof]; rfl
              subst this; change 0 + rest.length ≤ deps.maxVecCap; (try dsimp only at hvec_cur); omega
    | some v => have : subInit = v := by rw [hsub_init, hof]; rfl
                subst this; (try dsimp only at hof hvec_cur); rw [hof] at hvec_cur
                (try dsimp only [$optMax:term] at hvec_cur)
                try simp only [Nat.max_def, max_def] at hvec_cur
                try split_ifs at hvec_cur
                all_goals omega)
  let subCallTerm ← if isEnc then
      `(term| $subMerge deps $subPtr bufPtrPtr slicePtr
          (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) dq subInit rest curPhys curSlots wt_f (by omega)
          ($mkLenLeTerm) ($mkLenLeTerm) hgrow_min hsub_can hcode_sub hven_sub)
    else
      `(term| $subMerge deps $subPtr bufPtrPtr slicePtr
          (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) dq subInit rest curPhys curSlots wt_f (by omega)
          ($mkLenLeTerm) hgrow_min hsub_can hcode_sub hven_sub)
  let vecStepTac ← if isEnc then `(tactic| have ⟨h1, h2⟩ := polyEnc_mergeMessage_pts_polys_le hsub)
                   else `(tactic| have h1 := polyDec_mergeMessage_pts_le hsub)
  let vecOkTac ← `(tactic| (
    $vecStepTac:tactic
    cases hof : ($getFld) curM with
    | none => have h0d : subInit = default := by rw [hsub_init, hof]; rfl
              subst h0d; $defZeroTac:tactic
              (try dsimp only at hof hvec_cur ⊢); rw [hof] at hvec_cur
              (try dsimp only [$optMax:term] at hvec_cur ⊢)
              try simp only [Nat.max_def, max_def] at hvec_cur ⊢
              try split_ifs at hvec_cur ⊢
              all_goals omega
    | some v => have hve : subInit = v := by rw [hsub_init, hof]; rfl
                subst hve; (try dsimp only at hof hvec_cur ⊢); rw [hof] at hvec_cur
                (try dsimp only [$optMax:term] at hvec_cur ⊢)
                try simp only [Nat.max_def, max_def] at hvec_cur ⊢
                try split_ifs at hvec_cur ⊢
                all_goals omega))
  `(
    private theorem $outPolyName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
        {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs rest0 : List (BitVec 8)) (len : BitVec 64)
        (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}
        (hbs_max : bs.length ≤ deps.maxWireLen)
        (hgrow_min : mode = .linear → 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots)
        (hcode_sub : ctx ⊢ CodeAtomLoaded $subAtom pl)
        (hven_sub : AtomNoVeneers pl ($subAtom).id $subCallOffs)
        (hdv0 : decodeVarint bs = .ok (len, rest0)) (hr0_le : rest0.length ≤ bs.length) (hlen_le : len.toNat ≤ rest0.length)
        (curM : $M) (cur rest : List (BitVec 8)) (curPhys curSlots : Nat) (keyVal : BitVec 64) (wt_f : WireType)
        (hcur_le : cur.length ≤ rest0.length) (hvec_cur : $vecOk curM cur.length deps.maxVecCap)
        (hgt : rest0.length - len.toNat < cur.length) (hlt_dv : rest.length < cur.length)
        (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
        (hdk_p : decodeKey cur = .ok (($tagLit, wt_f), rest))
        (hloop_eq : mergeLoopBin $mf (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 98 =
          mergeLoopBin $mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 98)
        (hb : LoopBudgetU mode $mf $sc deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots
          3 physAvail slotsAvail () msg bs 99 () curM cur (rest0.length - len.toNat) 98 curPhys curSlots)
        (hih_next : $outerIHName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab tailPost cur) :
        (ctx ∗ ptsTo (ab 0) .full (leBytes128 cst16Word) ∗ ptsToUninit (ab 0 + 16#64) 48 ∗ $Own block msgPtr .full curM ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
        $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
          .lengthDelimited $bEntry $entryArgs := by
      have hmax_lt := deps.h_maxWireLen_lt; have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
      have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds; have hstk := deps.baseCalleeStack_bounds
      have hchk_sub : ($cfgName pl ($mcsName deps)).checkCall (some $subSymLit) 3 1 (CallSig.c 3 1 (deps.stackNeedU 0 5424) .sysv) false 0 0 = true :=
        checkCall_ofFn_c pl $machCFG $hints ($mcsName deps) $subSymLit 3 1 (deps.stackNeedU 0 5424)
          (hstk := stackNeedU_sub_le deps 0 2 5424 5600 144 (by decide) (by decide) (by decide))
      iStart as [#hctx hc16 ha48 hmsg hcur hdata hh]
      $openMsg:tactic
      have hcall_poly : ∀ (subInit : $subTy),
          subInit = (($getFld) curM).getD default → (mode = .canon → ($getFld) curM = none) →
          (ctx ∗ ptsTo (ab 0) .full (leBytes128 cst16Word) ∗ ptsToUninit (ab 0 + 16#64) 48 ∗
            $subFlex (mode == .canon) block $subPtr subInit ∗ $otherOwn ∗
            ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
          $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
            .lengthDelimited $bCall $callArgs := by
        intro subInit hsub_init hsub_can0
        have herr_imp : ∀ e, mergeMessage $subMf wt_f subInit rest 98 = .error e → $mf curM $tagLit wt_f rest 98 = .error e := by
          intro e he; subst hsub_init; simp [$mf:term, mergeOptMessage_err he, Bind.bind, Except.bind]
        have hok_imp : ∀ s' rest', mergeMessage $subMf wt_f subInit rest 98 = .ok (s', rest') →
            $mf curM $tagLit wt_f rest 98 = .ok (($setFld) curM (some s'), rest') := by
          intro s' rest' hok; subst hsub_init; simp [$mf:term, mergeOptMessage_ok hok, Bind.bind, Except.bind]
        have ⟨hsub_p, hsub_s, hsub_can, hcan_eq⟩ := sub_msg_need_le_u
          (subSc := $subSc) (subF0 := ()) (nextF := ()) (by decide : 1 ≤ 3) hgt hlt_dv hdk_p
          herr_imp (fun s' rest' hok => ⟨($setFld) curM (some s'), hok_imp s' rest' hok⟩)
          (fun hcan f' p s hsc => by
            have hnone := hsub_can0 hcan; have hinit_eq : subInit = default := by rw [hsub_init, hnone]; rfl
            subst hcan; subst hinit_eq; (try dsimp only at hnone)
            rcases hmc : mergeMsgCanon $subMf $subSc wt_f () default rest 98 with _ | ⟨rf, p0, s0⟩
            · simp [$sc:term, hnone, hmc] at hsc
            · simp [$sc:term, hnone, hmc] at hsc; rcases hsc with ⟨hp0, hs0⟩; cases f'; subst hp0 hs0; exact ⟨rfl, rf, rfl⟩) hb
        have hspec_s := fnSpecAt_atom_add_zero (fnSpecAt_subMessageMerge (sub_message_merge_u_ok ($subCallTerm)))
        rw [show pl.atomAddr ($subAtom).id + 0#64 = ($cfgName pl ($mcsName deps)).symAddr $subSymLit from rfl] at hspec_s
        iStart as [#hctx hc16 ha48 hsub_fl hoth hcur hdata hh]
        pm_call_submsg hctx, hspec_s,
          (subMessageMergeV2Spec (fun b p _ u => $subFlex (mode == .canon) b p u) $subPb $subMf
            heap block wt_f 98 1 $subPtr bufPtrPtr slicePtr dataPtr dq subInit bs rest curPhys curSlots
            (msgPhysNeedU mode $subMf $subSc deps.stepPhys deps.errPhys 1 wt_f () subInit rest 98)
            (msgSlotsNeedU mode $subMf $subSc deps.stepSlots deps.errSlots 1 wt_f () subInit rest 98)
            (deps.stackNeedU 0 5424)),
          [hsub_fl hcur hdata hh], ⟨$wtArgProof, rfl, rfl, by decide, by omega, hsub_p, hsub_s⟩ => retS hpostS
        rcases hsub : mergeMessage $subMf wt_f subInit rest 98 with esub | ⟨s', rest'⟩
        · dsimp only; iDestruct hpostS as ⟨%mErrS, %pa', %sa', %hpe, hsub', hb', hs', hd', herr, hh'⟩
          iDestruct (pm_err_ptr_ne_zero (block := block) (errPtr := retS) (k := 1)) with [herr] as [%hne0 herr]
          obtain ⟨hlin, e, hmm, _, _⟩ := loopU_err_of_field $hpre hdv0 hlen_le hgt hdk_p (herr_imp esub hsub) hloop_eq hb
          subst hlin; obtain ⟨hbp, hbs⟩ := hb
          dsimp only [msgPhysNeedU, msgSlotsNeedU, mergeSlotsNeed] at hpe
          have ⟨hep_rem, hpa_rem⟩ := sub_msg_err_rem (by decide : 1 < 3) hgt hdk_p hsub (herr_imp esub hsub) hpe.1 hbp
          have ⟨hes_rem, hsa_rem⟩ := sub_msg_err_rem (by decide : 1 < 3) hgt hdk_p hsub (herr_imp esub hsub) hpe.2 hbs
          wp_steps; wp_branch hnz
          · iDestruct (Entails.of_eq (uninit_split_8 (ab 0 + 16#64) 48 (by decide) (by decide))) with [ha48] as [ha8 ha40]
            wp_steps; wp_jump
            iApply ($outPushName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
              rfl .lengthDelimited (($setFld) curM (some mErrS)) retS _ _ _ _ 1 (by decide) pa' sa' e hmm
              (by omega) (by omega)
              (by dsimp only [msgPhysNeedU] at hpa_rem ⊢; omega)
              (by dsimp only [msgSlotsNeedU, mergeSlotsNeed] at hsa_rem ⊢; omega))
            pm144b_norm_err_addrs; unfold $Own $subOpt; (try dsimp only); iFrame
          · exfalso; exact hne0 (by simpa using hnz)
        · dsimp only; iDestruct hpostS as ⟨%pa', %sa', %hpe, hsub', hcur', hd', hh'⟩
          have ⟨hlt_s, _⟩ := mergeMessage_suffix hsub
          have hvec' : $vecOk (($setFld) curM (some s')) rest'.length deps.maxVecCap := by skip; $vecOkTac
          have ⟨hloop', hb'⟩ := sub_msg_ok_loopU $hpre hgt hlt_dv hdk_p hsub (hok_imp s' rest' hsub) hcan_eq hpe.2.1 hpe.2.2 hloop_eq hb
          wp_steps; wp_branch hnz
          · exfalso; simp [hpe.1] at hnz
          · $okBranchTac:tactic
      rcases hopt : ($getFld) curM with _ | v0
      · (try dsimp only at hopt); rw [hopt]; dsimp only [$subOpt:term]
        iDestruct hsub_o as ⟨%tail, %ht_p, hniche, htail⟩
        iDestruct (ptsToU64_to_raw $subPtr vecNoneNicheWord) with [hniche] as hniche
        wp_steps; wp_branch hne
        · exfalso; simp [vecNoneNicheWord, ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry] at hne
        · $destructSubNone:tactic
          wp_steps; wp_jump
          iApply (hcall_poly default (by (try dsimp only); rw [hopt]; rfl) (fun _ => by (try dsimp only); exact hopt))
          iFrame; (try dsimp only)
          iApply ($subDef (mode == .canon) block msgPtr $subOffNat (tail.drop $padDrop) ht_p.1 (by simp [ht_p.2])); iFrame
      · (try dsimp only at hopt)
        have hlin := loopU_step_not_canon hgt hdk_p (by simp [$sc:term, hopt]) hb
        subst hlin; rw [hopt]; dsimp only [$subOpt:term]
        iDestruct ($subOpen block $subPtr v0) with [hsub_o] as ⟨%cap, %R, %hcap_r, hcap_r, hR⟩
        wp_steps; wp_branch hne
        · iDestruct (hcap_r.2) with [hcap_r hR] as hsub_fl
          iApply (hcall_poly v0 (by (try dsimp only); rw [hopt]; rfl) (fun h => nomatch h)); iFrame
        · exfalso; rw [add_flags_niche_eq cap hcap_r.1] at hne; cases hne
  )

set_option linter.unusedVariables false in
local macro "def_v2_144b_in_epoch"
    kind:num cfgName:ident mcsName:ident wpName:ident inIHName:ident inEpochName:ident
    inPushName:ident machCFG:ident hints:ident : command => do
  let k := kind.getNat
  let isErcs := k == 1
  let ⟨M, U, F, Own, _, UOpt, UFlex, uFlexToOwn, mf, umf, sc, usc, hpre, hupre, _, restOwn, szM, destructFlex, _⟩ ← mkInfo144 k
  let epPtr ← match k with
    | 0 | 3 => `(term| msgPtr + 0x48#64)
    | 1 => `(term| msgPtr + 0x78#64)
    | _ => `(term| msgPtr + 0x60#64)
  let bInEpoch := Lean.Syntax.mkNumLit (match k with | 0 => "52" | 1 | 2 => "51" | _ => "47")
  -- In HS, B54 checks eqZero64 -> B37 (false = B55->B78->B79); in ERCS, B53 checks neZero64 -> B81->B84 (false = B54->B55)
  let dvErrBranch ← if isErcs then
      `(tactic| (wp_steps; wp_branch hnz_ep
                 · iDestruct (Entails.of_eq (uninit_split_8 (ab 0 + 16#64) 48 (by decide) (by decide))) with [ha48] as [ha8 ha40]
                   wp_steps; wp_jump
                   iDestruct ($uFlexToOwn curF block msgPtr curU) with [hu_o] as hu_pb
                   iApply ($inPushName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
                     rfl { curM with uc := some curU } ret1_ep _ _ _ _ 0 (by decide) pa' sa' e hmm
                     hstep_ep.1 hstep_ep.2.1 hstep_ep.2.2.1 hstep_ep.2.2.2)
                   pm144b_norm_err_addrs; unfold $Own $UOpt; (try dsimp only); iFrame
                 · exfalso; exact hne0 (by simpa using hnz_ep)))
    else
      `(tactic| (wp_steps; wp_branch hzr_ep
                 · exfalso; exact hne0 (by simpa using hzr_ep)
                 · wp_steps; wp_jump
                   iDestruct (Entails.of_eq (uninit_split_8 (ab 0 + 16#64) 48 (by decide) (by decide))) with [ha48] as [ha8 ha40]
                   wp_steps; wp_jump
                   iDestruct ($uFlexToOwn curF block msgPtr curU) with [hu_o] as hu_pb
                   iApply ($inPushName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
                     rfl { curM with uc := some curU } ret1_ep _ _ _ _ 0 (by decide) pa' sa' e hmm
                     hstep_ep.1 hstep_ep.2.1 hstep_ep.2.2.1 hstep_ep.2.2.2)
                   pm144b_norm_err_addrs; unfold $Own $UOpt; (try dsimp only); iFrame))
  -- In HS, B56 jumps to B38 (.neZero64 -> B70, false -> B39); in ERCS, B58 jumps to B55 (.eqZero64 -> B30, false -> B56)
  let okTailTac ← if isErcs then
      `(tactic| (wp_steps; wp_jump; wp_steps; wp_branch hzr_ep
                 · iDestruct (raw_to_ptsToU64 $epPtr epVal) with [hepoch_r] as hepoch_new
                   iApply (ihIn curF { curU with epoch := epVal } rest_ep pa_in sa_in (by omega) (by omega) hr_ep_sub_bs hloop_in' hb_in')
                   iFrame; unfold $UFlex; (try dsimp only); iSplit; { exact hb_uc }; iFrame
                 · exfalso; simp at hzr_ep))
    else
      `(tactic| (wp_steps; wp_jump; wp_steps; wp_branch hnz_ep
                 · exfalso; simp at hnz_ep
                 · iDestruct (raw_to_ptsToU64 $epPtr epVal) with [hepoch_r] as hepoch_new
                   iApply (ihIn curF { curU with epoch := epVal } rest_ep pa_in sa_in (by omega) (by omega) hr_ep_sub_bs hloop_in' hb_in')
                   iFrame; unfold $UFlex; (try dsimp only); iSplit; { exact hb_uc }; iFrame))
  `(
    private theorem $inEpochName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
        {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs rest0 : List (BitVec 8)) (len : BitVec 64)
        (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}
        (hab0 : (ab 0).toNat + 64 ≤ 2 ^ 64) (hbs_max : bs.length ≤ deps.maxWireLen)
        (hdv0 : decodeVarint bs = .ok (len, rest0)) (hr0_le : rest0.length ≤ bs.length) (hlen_le : len.toNat ≤ rest0.length)
        (curM : $M) (cur rest : List (BitVec 8)) (curPhys curSlots : Nat)
        (hcur_le : cur.length ≤ rest0.length) (hgt : rest0.length - len.toNat < cur.length)
        (hdk1 : decodeKey cur = .ok ((1#32, .lengthDelimited), rest))
        (hloop_eq : mergeLoopBin $mf (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 98 =
          mergeLoopBin $mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 98)
        (hb : LoopBudgetU mode $mf $sc deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots
          3 physAvail slotsAvail () msg bs 99 () curM cur (rest0.length - len.toNat) 98 curPhys curSlots)
        (f0 : $F) (u0 : $U) (innerLen : BitVec 64) (innerRest0 : List (BitVec 8))
        (hdv_in : decodeVarint rest = .ok (innerLen, innerRest0))
        (hir_le : innerRest0.length ≤ rest.length) (hrest_lt : rest.length < cur.length)
        (hlen_in : innerLen.toNat ≤ innerRest0.length)
        (herr_out : ∀ e, mergeMessage $umf .lengthDelimited u0 rest 98 = .error e → $mf curM 1#32 .lengthDelimited rest 98 = .error e)
        (hout_split : ∀ nextM rest', $mf curM 1#32 .lengthDelimited rest 98 = .ok (nextM, rest') →
          ∃ uFin, mergeMessage $umf .lengthDelimited u0 rest 98 = .ok (uFin, rest'))
        (hb_m : msgPtr.toNat + $szM ≤ 2 ^ 64)
        (curF : $F) (curU : $U) (cur_in rest_in : List (BitVec 8)) (pa_in sa_in : Nat) (keyIn : BitVec 64) (wt_in : WireType)
        (hcur_in_le : cur_in.length ≤ innerRest0.length) (hgt_in : innerRest0.length - innerLen.toNat < cur_in.length)
        (hlt_dvk : rest_in.length < cur_in.length) (hr_in_sub_bs : rest_in = bs.drop (bs.length - rest_in.length))
        (hwt_in_tr8 : wt_in.toU32.truncate 8 = (keyIn &&& 7#64).truncate 8) (hwt_in_lt : (keyIn &&& 7#64).toNat < 6)
        (hdk_in1 : decodeKey cur_in = .ok ((1#32, wt_in), rest_in))
        (hloop_in : mergeLoopBin $umf (innerRest0.length - (innerRest0.length - innerLen.toNat)) u0 innerRest0 (innerRest0.length - innerLen.toNat) 97 =
          mergeLoopBin $umf (cur_in.length - (innerRest0.length - innerLen.toNat)) curU cur_in (innerRest0.length - innerLen.toNat) 97)
        (hb_in : InnerBudgetU mode $umf $usc deps.stepPhys deps.stepSlots curPhys curSlots
          f0 u0 innerRest0 (innerRest0.length - innerLen.toNat) 97 curF curU cur_in pa_in sa_in)
        (ihIn : $inIHName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab tailPost curM curPhys curSlots f0 u0 innerLen innerRest0 cur_in) :
        (ctx ∗ ptsTo (ab 0) .full (leBytes128 cst16Word) ∗ ptsToUninit (ab 0 + 16#64) 48 ∗
          $UFlex curF block msgPtr curU ∗ $restOwn ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest_in ∗ ptsTo dataPtr dq bs ∗ heap pa_in sa_in) ⊢
        $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
          .lengthDelimited $bInEpoch [.i64 (keyIn &&& 7#64), .i64 bufPtrPtr, .i64 msgPtr, .i64 slicePtr,
            .i64 (BitVec.ofNat 64 (innerRest0.length - innerLen.toNat)),
            .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 1#64, .i64 8#64] := by
      have hmax_lt := deps.h_maxWireLen_lt; have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
      have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds; have hstk := deps.baseCalleeStack_bounds
      have hchk_dv : ($cfgName pl ($mcsName deps)).checkCall (some 4) 1 2 (CallSig.c 1 2 deps.varintStack .sysv) false 0 0 = true :=
        checkCall_ofFn_c pl $machCFG $hints ($mcsName deps) 4 1 2 deps.varintStack
          (hstk := stackNeedU_varint_le deps 2 5600 144 (by decide) (by decide))
      iStart as [#hctx hc16 ha48 hu_o hpoly_o hcur hdata hh]
      wp_steps; wp_branch hwt_ep
      · have hwt_ne0 := pm_wt_ne0_of_nz64 (keyIn &&& 7#64) hwt_in_tr8 hwt_in_lt (by simpa using hwt_ep)
        have herr_ep : $umf curU 1#32 wt_in rest_in 97 = .error (.unexpectedWireType .varint wt_in) := by
          simp [$umf:term, mergeUint64_ne rest_in hwt_ne0, Bind.bind, Except.bind]
        obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none $hpre $hupre hdv0 hlen_le hgt hdk1 hdv_in hlen_in herr_out
          (inner_none_of_field_err_gen hgt_in hdk_in1 herr_ep) hloop_in hloop_eq hb hb_in
        subst hlin; have hp_le := hb_in.1; have hs_le := hb_in.2
        have hab16 : (ab 0 + 16#64).toNat + 48 ≤ 2 ^ 64 := add_bnd_v2 (off := 16) (sz := 48) (by omega)
        have hchk_ef : ($cfgName pl ($mcsName deps)).checkCall (some 1) 1 1 (CallSig.c 1 1 (32 + deps.allocStack) .sysv) false 0 0 = true :=
          checkCall_ofFn_c pl $machCFG $hints ($mcsName deps) 1 1 1 (32 + deps.allocStack) (hstk := by
            dsimp only [$mcsName:term, $hints:term, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
        have hstep_ep := inner_err3_budget_from_cur hbp_err hbs_err hp_le hs_le (by omega)
        iMod (forget_subCursor_v2 bufPtrPtr slicePtr dataPtr bs rest_in) with [hcur] as [hbp' hsp']
        iDestruct (Entails.of_eq (uninit_48_for_err10 (ab 0 + 16#64))) with [ha48] as [ha8 [ha1a [ha1b ha38]]]
        pm144b_norm_err_addrs; wp_steps
        have hjoin2 := pm_join2_b8 (ab 0 + 16#64) ((keyIn &&& 7#64).truncate 8) 0#8
        rw [ProtoMergeV2Defs.bv64_add16_8, ProtoMergeV2Defs.bv64_add16_9] at hjoin2
        iDestruct (hjoin2) with [ha1a ha1b] as htail2
        let init := leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 6) ++ [((keyIn &&& 7#64).truncate 8), 0#8]
        have hkt := pm_errKind_tail_ok 6 (by decide) [((keyIn &&& 7#64).truncate 8), 0#8] (by simp)
        have hspec_ef := fnSpecAt_errFromUninit (err_from_uninit_u_ok deps rfl (ab 0 + 16#64) init 0 pa_in sa_in)
        rw [show pl.symAddr Defs.extProstDecodeErrorFromSym = ($cfgName pl ($mcsName deps)).symAddr 1 from rfl] at hspec_ef
        pm_do_errFrom hctx, hspec_ef, (prostErrFromUninitV2Spec heap block (ab 0 + 16#64) init 0 pa_in sa_in deps.allocStack),
          (ab 0 + 16#64), (0x8000000000000000#64 + BitVec.ofNat 64 6), [((keyIn &&& 7#64).truncate 8), 0#8], (by simp),
          [ha8 htail2 ha38 hh], ⟨rfl, hab16, hkt.1, hkt.2.1, hkt.2.2, by omega, by omega⟩ => retF ha48' herr hh'
        wp_steps; wp_jump
        iDestruct (Entails.of_eq (uninit_split_8 (ab 0 + 16#64) 48 (by decide) (by decide))) with [ha48'] as [ha8' ha40']
        pm144b_norm_err_addrs; wp_steps; wp_jump
        iDestruct ($uFlexToOwn curF block msgPtr curU) with [hu_o] as hu_pb
        iApply ($inPushName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
          rfl { curM with uc := some curU } retF _ _ _ _ 0 (by decide) (pa_in - prostErrStepPhys) (sa_in - prostErrStepSlots) e hmm
          (by omega) (by omega) (by omega) (by omega))
        pm144b_norm_err_addrs; unfold $Own $UOpt; (try dsimp only); iFrame
      have hwt_eq0 := pm_wt_eq0_of_zr64 (keyIn &&& 7#64) hwt_in_tr8 (by simpa using hwt_ep); subst hwt_eq0
      have hdv_ep_ok_or_lin : mode = .canon → (decodeVarint rest_in).isOk = true := by
        intro hcm; subst hcm
        rcases hdv_c : decodeVarint rest_in with e_c | ⟨_, _⟩
        · exfalso
          have herr_ep : $umf curU 1#32 .varint rest_in 97 = .error e_c := by simp [$umf:term, mergeUint64_err hdv_c, Bind.bind, Except.bind]
          have ⟨hlin, _⟩ := innerBudgetU_err_of_none $hpre $hupre hdv0 hlen_le hgt hdk1 hdv_in hlen_in herr_out
            (inner_none_of_field_err_gen hgt_in hdk_in1 herr_ep) hloop_in hloop_eq hb hb_in
          cases hlin
        · rfl
      have ⟨hp_dv_ep, hs_dv_ep⟩ := innerBudgetU_varint_le deps $hupre hgt hdk1 hdv_in hlen_in hcur_in_le hgt_in hout_split hb hb_in
      have hspec_dv_ep := fnSpecAt_atom_add_zero (fnSpecAt_subDecodeVarint
        (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs rest_in pa_in sa_in (by omega) (dv_ok_or_lin_of_canon hdv_ep_ok_or_lin)))
      rw [show pl.atomAddr decodeVarintAtom.id + 0#64 = ($cfgName pl ($mcsName deps)).symAddr 4 from rfl] at hspec_dv_ep
      pm_call_dv hctx, hspec_dv_ep,
        (subDecodeVarintV2Spec heap block bufPtrPtr slicePtr dataPtr dq bs rest_in pa_in sa_in deps.varintPhys deps.varintSlots deps.varintStack),
        [hcur hdata hh], ⟨rfl, hp_dv_ep, hs_dv_ep⟩ => ret0_ep ret1_ep hpostDvEp
      rcases hdv_ep : decodeVarint rest_in with edv_ep | ⟨epVal, rest_ep⟩
      · dsimp only; iDestruct hpostDvEp as ⟨%pa', %sa', %hpe, hb', hs', hd', herr, hh'⟩
        iDestruct (pm_err_ptr_ne_zero (block := block) (errPtr := ret1_ep) (k := 0)) with [herr] as [%hne0 herr]
        have herr_ep : $umf curU 1#32 .varint rest_in 97 = .error edv_ep := by simp [$umf:term, mergeUint64_err hdv_ep, Bind.bind, Except.bind]
        obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none $hpre $hupre hdv0 hlen_le hgt hdk1 hdv_in hlen_in herr_out
          (inner_none_of_field_err_gen hgt_in hdk_in1 herr_ep) hloop_in hloop_eq hb hb_in
        subst hlin; have hp_le := hb_in.1; have hs_le := hb_in.2
        have hstep_ep := inner_varint_err_budget hbp_err hbs_err hp_le hs_le hpe.2.1 hpe.2.2
          (by omega) (by omega) (by omega) (by omega) (by omega)
        wp_steps; wp_branch hbz_ep
        · exfalso; simp [hpe.1] at hbz_ep
        · $dvErrBranch:tactic
      dsimp only; iDestruct hpostDvEp as ⟨%hpok_ep, hcur, hdata, hh⟩
      have ⟨hlt_ep, hr_ep_sub⟩ := decodeVarint_suffix hdv_ep
      have hr_ep_sub_bs : rest_ep = bs.drop (bs.length - rest_ep.length) := by
        rw [hr_ep_sub, hr_in_sub_bs, List.drop_drop]; congr 1; simp only [List.length_drop]; omega
      have hok_ep : $umf curU 1#32 .varint rest_in 97 = .ok ({ curU with epoch := epVal }, rest_ep) := by
        simp [$umf:term, mergeUint64_ok hdv_ep, Bind.bind, Except.bind]
      have ⟨hloop_in', hb_in'⟩ := innerBudgetU_step_ok $hupre hcur_in_le hgt_in hdk_in1 hok_ep
        (costP := 0) (costS := 0) (nextF := curF)
        (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩) (fun _ => by simp [$usc:term, hdv_ep])
        (Nat.le_refl _) (Nat.le_refl _) hloop_in hb_in
      simp only [Nat.sub_zero] at hb_in'
      wp_steps; wp_branch hbz_ep
      swap; · exfalso; simp [hpok_ep.1] at hbz_ep
      rw [hpok_ep.2]
      $destructFlex:tactic
      iDestruct (ptsToU64_to_raw $epPtr curU.epoch) with [hep_o] as hepoch_r
      $okTailTac:tactic
  )

set_option linter.unusedVariables false in
local macro "def_v2_144b_in_auth"
    kind:num cfgName:ident mcsName:ident wpName:ident inIHName:ident inAuthName:ident
    inPushName:ident machCFG:ident hints:ident : command => do
  let k := kind.getNat
  let isErcs := k == 1
  let ⟨M, U, F, Own, UOwn, UOpt, UFlex, _, mf, umf, sc, usc, hpre, hupre, _, restOwn, szM, destructFlex, _⟩ ← mkInfo144 k
  let authOffNat := Lean.Syntax.mkNumLit (match k with | 0 | 3 => "24" | 1 => "72" | _ => "48")
  let authPtr ← match k with
    | 0 | 3 => `(term| msgPtr + 0x18#64)
    | 1 => `(term| msgPtr + 0x48#64)
    | _ => `(term| msgPtr + 0x30#64)
  let bAuthEntry := Lean.Syntax.mkNumLit (match k with | 0 => "48" | 1 | 3 => "43" | _ => "42")
  let bAuthCall := Lean.Syntax.mkNumLit (match k with | 0 => "50" | 1 | 3 => "45" | _ => "44")
  let otherFieldsTy ← match k with
    | 0 => `(term| MaybeZeroCapByteVecOwn curF block msgPtr curU.dk ∗ ptsToU64 (msgPtr + 0x48#64) .full curU.epoch)
    | 1 => `(term| MaybeZeroCapByteVecOwn curF.1 block msgPtr curU.es ∗ MaybeZeroCapByteVecOwn curF.2.1 block (msgPtr + 0x18#64) curU.ek ∗ MaybeZeroCapByteVecOwn curF.2.2 block (msgPtr + 0x30#64) curU.ct1 ∗ ptsToU64 (msgPtr + 0x78#64) .full curU.epoch)
    | 2 => `(term| MaybeZeroCapByteVecOwn curF.1 block msgPtr curU.ek ∗ MaybeZeroCapByteVecOwn curF.2 block (msgPtr + 0x18#64) curU.dk ∗ ptsToU64 (msgPtr + 0x60#64) .full curU.epoch)
    | _ => `(term| MaybeZeroCapByteVecOwn curF block msgPtr curU.hdr ∗ ptsToU64 (msgPtr + 0x48#64) .full curU.epoch)
  let packErr ← match k with
    | 0 => `(tactic| (iDestruct hoth_u as [hdk hep_o]
                      iDestruct (AutoArm64W1S3Base.maybeZeroCapByteVec_to_spqrByteVecOwn curF block msgPtr curU.dk) with [hdk] as hdk
                      unfold $Own $UOpt $UOwn OptProtoAuthenticatorOwn; (try dsimp only); iFrame))
    | 1 => `(tactic| (iDestruct hoth_u as [hes [hek [hct1 hep_o]]]
                      iDestruct (AutoArm64W1S3Base.maybeZeroCapByteVec_to_spqrByteVecOwn curF.1 block msgPtr curU.es) with [hes] as hes
                      iDestruct (AutoArm64W1S3Base.maybeZeroCapByteVec_to_spqrByteVecOwn curF.2.1 block (msgPtr + 0x18#64) curU.ek) with [hek] as hek
                      iDestruct (AutoArm64W1S3Base.maybeZeroCapByteVec_to_spqrByteVecOwn curF.2.2 block (msgPtr + 0x30#64) curU.ct1) with [hct1] as hct1
                      unfold $Own $UOpt $UOwn OptProtoAuthenticatorOwn; (try dsimp only); iFrame))
    | 2 => `(tactic| (iDestruct hoth_u as [hek [hdk hep_o]]
                      iDestruct (AutoArm64W1S3Base.maybeZeroCapByteVec_to_spqrByteVecOwn curF.1 block msgPtr curU.ek) with [hek] as hek
                      iDestruct (AutoArm64W1S3Base.maybeZeroCapByteVec_to_spqrByteVecOwn curF.2 block (msgPtr + 0x18#64) curU.dk) with [hdk] as hdk
                      unfold $Own $UOpt $UOwn OptProtoAuthenticatorOwn; (try dsimp only); iFrame))
    | _ => `(tactic| (iDestruct hoth_u as [hhdr hep_o]
                      iDestruct (AutoArm64W1S3Base.maybeZeroCapByteVec_to_spqrByteVecOwn curF block msgPtr curU.hdr) with [hhdr] as hhdr
                      unfold $Own $UOpt $UOwn OptProtoAuthenticatorOwn; (try dsimp only); iFrame))
  let packOk ← match k with
    | 0 => `(tactic| (iDestruct hoth_u as [hdk hep_o]
                      unfold UcEkSentFlexOwn OptProtoAuthenticatorOwn; (try dsimp only); iSplit; { exact hb_uc }; iFrame))
    | 1 => `(tactic| (iDestruct hoth_u as [hes [hek [hct1 hep_o]]]
                      unfold UcCt1SentEkRecvFlexOwn OptProtoAuthenticatorOwn; (try dsimp only); iSplit; { exact hb_uc }; iFrame))
    | 2 => `(tactic| (iDestruct hoth_u as [hek [hdk hep_o]]
                      unfold UcHdrSentFlexOwn OptProtoAuthenticatorOwn; (try dsimp only); iSplit; { exact hb_uc }; iFrame))
    | _ => `(tactic| (iDestruct hoth_u as [hhdr hep_o]
                      unfold UcHdrRecvFlexOwn OptProtoAuthenticatorOwn; (try dsimp only); iSplit; { exact hb_uc }; iFrame))
  let okJumpTac ← if isErcs then
      `(tactic| (wp_steps; wp_jump; wp_steps; wp_branch hzr_a2
                 · iApply (ihIn curF { curU with auth := some a' } rest_a pa' sa' (by omega) (by omega) hr_a_sub_bs hloop_in' hb_in')
                   iFrame; $packOk:tactic
                 · exfalso; simp at hzr_a2))
    else
      `(tactic| (wp_steps; wp_jump; wp_steps; wp_branch hnz_a
                 · exfalso; simp at hnz_a
                 · iApply (ihIn curF { curU with auth := some a' } rest_a pa' sa' (by omega) (by omega) hr_a_sub_bs hloop_in' hb_in')
                   iFrame; $packOk:tactic))
  let u0c := Lean.mkIdent `u0_clean
  let u10c := Lean.mkIdent `u10_clean
  let u20c := Lean.mkIdent `u20_clean
  `(
    private theorem $inAuthName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
        {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs rest0 : List (BitVec 8)) (len : BitVec 64)
        (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}
        (hbs_max : bs.length ≤ deps.maxWireLen)
        (hcode_auth : ctx ⊢ CodeAtomLoaded mergeAuthenticatorAtom pl)
        (h_ro_cst8_48 : ctx ⊢ RODataAtomLoaded cst8_off48Atom pl)
        (hven_auth : AtomNoVeneers pl mergeAuthenticatorAtom.id authenticatorCallOffs)
        (hdv0 : decodeVarint bs = .ok (len, rest0)) (hr0_le : rest0.length ≤ bs.length) (hlen_le : len.toNat ≤ rest0.length)
        (curM : $M) (cur rest : List (BitVec 8)) (curPhys curSlots : Nat)
        (hcur_le : cur.length ≤ rest0.length) (hgt : rest0.length - len.toNat < cur.length)
        (hdk1 : decodeKey cur = .ok ((1#32, .lengthDelimited), rest))
        (hloop_eq : mergeLoopBin $mf (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 98 =
          mergeLoopBin $mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 98)
        (hb : LoopBudgetU mode $mf $sc deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots
          3 physAvail slotsAvail () msg bs 99 () curM cur (rest0.length - len.toNat) 98 curPhys curSlots)
        (f0 : $F) (u0 : $U) (innerLen : BitVec 64) (innerRest0 : List (BitVec 8))
        (hdv_in : decodeVarint rest = .ok (innerLen, innerRest0))
        (hir_le : innerRest0.length ≤ rest.length) (hrest_lt : rest.length < cur.length)
        (hlen_in : innerLen.toNat ≤ innerRest0.length)
        (herr_out : ∀ e, mergeMessage $umf .lengthDelimited u0 rest 98 = .error e → $mf curM 1#32 .lengthDelimited rest 98 = .error e)
        (hout_split : ∀ nextM rest', $mf curM 1#32 .lengthDelimited rest 98 = .ok (nextM, rest') →
          ∃ uFin, mergeMessage $umf .lengthDelimited u0 rest 98 = .ok (uFin, rest'))
        (hb_m : msgPtr.toNat + $szM ≤ 2 ^ 64)
        (curF : $F) (curU : $U) (cur_in rest_in : List (BitVec 8)) (pa_in sa_in : Nat) (keyIn : BitVec 64) (wt_in : WireType)
        (hcur_in_le : cur_in.length ≤ innerRest0.length) (hgt_in : innerRest0.length - innerLen.toNat < cur_in.length)
        (hlt_dvk : rest_in.length < cur_in.length) (hr_in_sub_bs : rest_in = bs.drop (bs.length - rest_in.length))
        (hwt_in_tr8 : wt_in.toU32.truncate 8 = (keyIn &&& 7#64).truncate 8)
        (hdk_in2 : decodeKey cur_in = .ok ((2#32, wt_in), rest_in))
        (hloop_in : mergeLoopBin $umf (innerRest0.length - (innerRest0.length - innerLen.toNat)) u0 innerRest0 (innerRest0.length - innerLen.toNat) 97 =
          mergeLoopBin $umf (cur_in.length - (innerRest0.length - innerLen.toNat)) curU cur_in (innerRest0.length - innerLen.toNat) 97)
        (hb_in : InnerBudgetU mode $umf $usc deps.stepPhys deps.stepSlots curPhys curSlots
          f0 u0 innerRest0 (innerRest0.length - innerLen.toNat) 97 curF curU cur_in pa_in sa_in)
        (ihIn : $inIHName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab tailPost curM curPhys curSlots f0 u0 innerLen innerRest0 cur_in) :
        (ctx ∗ ptsTo (ab 0) .full (leBytes128 cst16Word) ∗ ptsToUninit (ab 0 + 16#64) 48 ∗
          $UFlex curF block msgPtr curU ∗ $restOwn ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest_in ∗ ptsTo dataPtr dq bs ∗ heap pa_in sa_in) ⊢
        $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
          .lengthDelimited $bAuthEntry [.i64 msgPtr, .i64 bufPtrPtr, .i64 (keyIn &&& 7#64), .i64 1#64, .i64 slicePtr,
            .i64 (BitVec.ofNat 64 (innerRest0.length - innerLen.toNat)),
            .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 8#64] := by
      have hmax_lt := deps.h_maxWireLen_lt; have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
      have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds; have hstk := deps.baseCalleeStack_bounds
      have hchk_au : ($cfgName pl ($mcsName deps)).checkCall (some 5) 3 1 (CallSig.c 3 1 (deps.stackNeedU 0 5360) .sysv) false 0 0 = true :=
        checkCall_ofFn_c pl $machCFG $hints ($mcsName deps) 5 3 1 (deps.stackNeedU 0 5360)
          (hstk := stackNeedU_sub_le deps 0 2 5360 5600 144 (by decide) (by decide) (by decide))
      iStart as [#hctx hc16 ha48 hu_o hpoly_o hcur hdata hh]
      $destructFlex:tactic
      have hcall_auth : ∀ (aInit : ProtoAuthenticator),
          aInit = curU.auth.getD default → (mode = .canon → curU.auth = none) →
          (ctx ∗ ptsTo (ab 0) .full (leBytes128 cst16Word) ∗ ptsToUninit (ab 0 + 16#64) 48 ∗
            AuthFlexOwn (mode == .canon, mode == .canon) block $authPtr aInit ∗
            $otherFieldsTy ∗ $restOwn ∗
            ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest_in ∗ ptsTo dataPtr dq bs ∗ heap pa_in sa_in) ⊢
          $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
            .lengthDelimited $bAuthCall [.i64 msgPtr, .i64 bufPtrPtr, .i64 (keyIn &&& 7#64), .i64 slicePtr,
              .i64 (BitVec.ofNat 64 (innerRest0.length - innerLen.toNat)),
              .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 1#64, .i64 8#64] := by
        intro aInit ha_init ha_can
        have herr_a : ∀ e, mergeMessage ProtoAuthenticator.mergeField wt_in aInit rest_in 97 = .error e →
            $umf curU 2#32 wt_in rest_in 97 = .error e := by
          intro e he; subst ha_init; simp [$umf:term, mergeOptMessage_err he, Bind.bind, Except.bind]
        have hok_a : ∀ a' r', mergeMessage ProtoAuthenticator.mergeField wt_in aInit rest_in 97 = .ok (a', r') →
            $umf curU 2#32 wt_in rest_in 97 = .ok ({ curU with auth := some a' }, r') := by
          intro a' r' hok; subst ha_init; simp [$umf:term, mergeOptMessage_ok hok, Bind.bind, Except.bind]
        have ⟨hsub_p, hsub_s, hsub_can, hcan_a_eq⟩ := innerBudgetU_sub_msg_budget
          (subSc := authStepCanon) (subF0 := (mode == .canon, mode == .canon)) (nextF := curF)
          $hupre (by decide : 1 ≤ 3) hgt hdk1 hdv_in hlen_in hcur_in_le hgt_in hdk_in2
          herr_out hout_split herr_a (fun a' r' hok => ⟨{ curU with auth := some a' }, hok_a a' r' hok⟩)
          (fun hcm f' p s hsc_e => by
            have hnone := ha_can hcm; have hinit : aInit = default := by rw [ha_init, hnone]; rfl
            subst hcm; subst hinit
            rcases hmc : mergeMsgCanon ProtoAuthenticator.mergeField authStepCanon wt_in (true, true) default rest_in 97 with _ | ⟨rf, p0, s0⟩
            · simp [$usc:term, hnone, hmc] at hsc_e
            · simp [$usc:term, hnone, hmc] at hsc_e; rcases hsc_e with ⟨hf', hp0, hs0⟩; subst hf' hp0 hs0
              exact ⟨rfl, rf, by simpa only [beq_self_eq_true] using hmc⟩)
          hloop_in hb hb_in
        have hspec_a := fnSpecAt_atom_add_zero (fnSpecAt_subMessageMerge
          (sub_message_merge_u_ok (merge_authenticator_unified_atom_ok deps $authPtr bufPtrPtr slicePtr
            (dataPtr + BitVec.ofNat 64 (bs.length - rest_in.length)) dq (mode == .canon, mode == .canon)
            aInit rest_in pa_in sa_in wt_in (by omega) hsub_can hcode_auth h_ro_cst8_48 hven_auth)))
        rw [show pl.atomAddr mergeAuthenticatorAtom.id + 0#64 = ($cfgName pl ($mcsName deps)).symAddr 5 from rfl] at hspec_a
        iStart as [#hctx hc16 ha48 ha_fl hoth_u hpoly_o hcur hdata hh]
        pm_call_submsg hctx, hspec_a,
          (subMessageMergeV2Spec (fun b p _ u => AuthFlexOwn (mode == .canon, mode == .canon) b p u)
            ProtoAuthenticatorOwn ProtoAuthenticator.mergeField heap block wt_in 97 1
            $authPtr bufPtrPtr slicePtr dataPtr dq aInit bs rest_in pa_in sa_in
            (msgPhysNeedU mode ProtoAuthenticator.mergeField authStepCanon deps.stepPhys deps.errPhys 1 wt_in (mode == .canon, mode == .canon) aInit rest_in 97)
            (msgSlotsNeedU mode ProtoAuthenticator.mergeField authStepCanon deps.stepSlots deps.errSlots 1 wt_in (mode == .canon, mode == .canon) aInit rest_in 97)
            (deps.stackNeedU 0 5360)),
          [ha_fl hcur hdata hh], ⟨hwt_in_tr8.symm, rfl, rfl, by decide, by omega, hsub_p, hsub_s⟩ => retA hpostA
        rcases hsub : mergeMessage ProtoAuthenticator.mergeField wt_in aInit rest_in 97 with esub | ⟨a', rest_a⟩
        · dsimp only; iDestruct hpostA as ⟨%mErrA, %pa', %sa', %hpe, ha', hb', hs', hd', herr, hh'⟩
          iDestruct (pm_err_ptr_ne_zero (block := block) (errPtr := retA) (k := 1)) with [herr] as [%hne0 herr]
          obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none $hpre $hupre hdv0 hlen_le hgt hdk1 hdv_in hlen_in herr_out
            (inner_none_of_field_err_gen hgt_in hdk_in2 (herr_a esub hsub)) hloop_in hloop_eq hb hb_in
          subst hlin; have hp_le := hb_in.1; have hs_le := hb_in.2
          dsimp only [msgPhysNeedU, msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed] at hpe
          rw [hsub] at hpe; dsimp only at hpe
          have hstep_a := inner_auth_err_budget hbp_err hbs_err hp_le hs_le hpe.1 hpe.2
            (by omega) (by omega) (by omega)
          wp_steps; wp_branch hzr_a
          · exfalso; exact hne0 (by simpa using hzr_a)
          · wp_steps; wp_jump
            iDestruct (Entails.of_eq (uninit_split_8 (ab 0 + 16#64) 48 (by decide) (by decide))) with [ha48] as [ha8 ha40]
            pm144b_norm_err_addrs; wp_steps; wp_jump
            iApply ($inPushName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
              rfl { curM with uc := some { curU with auth := some mErrA } } retA _ _ _ _ 1 (by decide) pa' sa' e hmm
              hstep_a.1 hstep_a.2.1 hstep_a.2.2.1 hstep_a.2.2.2)
            pm144b_norm_err_addrs; iFrame; $packErr:tactic
        dsimp only; iDestruct hpostA as ⟨%pa', %sa', %hpe, ha', hcur', hd', hh'⟩
        have ⟨hlt_a, hr_a_sub⟩ := mergeMessage_suffix hsub
        have hr_a_sub_bs : rest_a = bs.drop (bs.length - rest_a.length) := by
          rw [hr_a_sub, hr_in_sub_bs, List.drop_drop]; congr 1; simp only [List.length_drop]; omega
        have ⟨hloop_in', hb_in'⟩ := innerBudgetU_step_ok $hupre hcur_in_le hgt_in hdk_in2 (hok_a a' rest_a hsub)
          (nextF := curF)
          (fun hlin => by
            subst hlin; dsimp only [msgPhysNeedU, msgSlotsNeedU, mergePhysNeed, mergeSlotsNeed]
            rw [hsub]; dsimp only; exact ⟨Nat.mul_le_mul_left _ (by omega), Nat.mul_le_mul_left _ (by omega)⟩)
          hcan_a_eq hpe.2.1 hpe.2.2 hloop_in hb_in
        wp_steps; wp_branch hzr_a
        swap; · exfalso; simp [hpe.1] at hzr_a
        $okJumpTac:tactic
      rcases hopt_a : curU.auth with _ | a0
      · dsimp only [OptProtoAuthenticatorOwn]; iDestruct hauth_o as ⟨%tailA, %htA, hnicheA, htailA⟩
        iDestruct (ptsToU64_to_raw $authPtr vecNoneNicheWord) with [hnicheA] as hnicheA
        wp_steps; wp_branch hne_a
        · exfalso; simp [vecNoneNicheWord, ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry] at hne_a
        · have hn := optAuth_none_to_uninit_off msgPtr $authOffNat tailA htA.2
          (try rw [bv64_add_nat_add] at hn)
          iMod (hn) with [hnicheA htailA] as [$u0c:ident [$u10c:ident $u20c:ident]]
          wp_steps; wp_jump
          iApply (hcall_auth default (by rw [hopt_a]; rfl) (fun _ => hopt_a)); iFrame
          iApply (authFlexOwn_of_v2_stps_off (mode == .canon) block msgPtr $authOffNat htA.1); iFrame
      · have hlin := innerBudgetU_step_not_canon hgt_in hdk_in2 (by simp [$usc:term, hopt_a]) hb_in
        subst hlin; dsimp only [OptProtoAuthenticatorOwn]
        iDestruct (protoAuth_open_cap block $authPtr a0) with [hauth_o] as ⟨%capA, %RA, %hcapA, hcapA_r, hRA⟩
        wp_steps; wp_branch hne_a
        · iDestruct (hcapA.2) with [hcapA_r hRA] as ha_fl
          iApply (hcall_auth a0 (by rw [hopt_a]; rfl) (fun h => nomatch h)); iFrame
        · exfalso; rw [add_flags_niche_eq capA hcapA.1] at hne_a; cases hne_a
  )

set_option linter.unusedVariables false in
local macro "def_v2_144b_in_bytes"
    slot:num cfgName:ident mcsName:ident wpName:ident inIHName:ident inBytesName:ident
    inPushName:ident machCFG:ident hints:ident : command => do
  -- slot 0: HS dk@0x00 (tag 3, B36, neZero64 -> B76->B79, false -> B37->B38 neZero64)
  -- slot 1: ERCS es@0x00 (tag 3, B47, eqZero64 -> B54->B55 eqZero64, false -> B48->B79->B83->B84)
  -- slot 2: ERCS ek@0x18 (tag 4, B49, eqZero64 -> B54->B55 eqZero64, false -> B50->B82->B83->B84)
  -- slot 3: ERCS ct1@0x30 (tag 5, B39, eqZero64 -> B54->B55 eqZero64, false -> B40->B77->B84)
  -- slot 4: KS ek@0x00 (tag 3, B31, neZero64 -> 2-jump err, false -> B32->B33 neZero64)
  -- slot 5: KS dk@0x18 (tag 4, B48, eqZero64 -> B32->B33 neZero64, false -> 2-jump err)
  -- slot 6: HR hdr@0x00 (tag 3, B31, neZero64 -> 1-jump err, false -> B32->B33 neZero64)
  let s := slot.getNat
  let k : Nat := if s == 0 then 0 else if s <= 3 then 1 else if s <= 5 then 2 else 3
  let ⟨M, U, F, Own, UOwn, UOpt, UFlex, _, mf, umf, sc, usc, hpre, hupre, _, restOwn, szM, destructFlex, _⟩ ← mkInfo144 k
  let tagLit ← match s with | 2 | 5 => `(term| 4#32) | 3 => `(term| 5#32) | _ => `(term| 3#32)
  let fldPtr ← match s with | 2 | 5 => `(term| msgPtr + 0x18#64) | 3 => `(term| msgPtr + 0x30#64) | _ => `(term| msgPtr)
  let getVec ← match s with
    | 0 | 5 => `(term| curU.dk)
    | 1 => `(term| curU.es)
    | 2 | 4 => `(term| curU.ek)
    | 3 => `(term| curU.ct1)
    | _ => `(term| curU.hdr)
  let setVec ← match s with
    | 0 | 5 => `(term| fun v => { curU with dk := v })
    | 1 => `(term| fun v => { curU with es := v })
    | 2 | 4 => `(term| fun v => { curU with ek := v })
    | 3 => `(term| fun v => { curU with ct1 := v })
    | _ => `(term| fun v => { curU with hdr := v })
  let curFlag ← match s with
    | 0 | 6 => `(term| curF)
    | 1 | 4 => `(term| curF.1)
    | 2 => `(term| curF.2.1)
    | 3 => `(term| curF.2.2)
    | _ => `(term| curF.2)
  let nextFlag ← match s with
    | 0 | 6 => `(term| false)
    | 1 => `(term| (false, curF.2.1, curF.2.2))
    | 2 => `(term| (curF.1, false, curF.2.2))
    | 3 => `(term| (curF.1, curF.2.1, false))
    | 4 => `(term| (false, curF.2))
    | _ => `(term| (curF.1, false))
  let bEntry := Lean.Syntax.mkNumLit (match s with | 0 => "36" | 1 => "47" | 2 => "49" | 3 => "39" | 4 | 6 => "31" | _ => "48")
  let bmHyp ← match s with | 0 | 5 => `(ident| hdk) | 1 => `(ident| hes) | 2 | 4 => `(ident| hek) | 3 => `(ident| hct1) | _ => `(ident| hhdr)
  let convOtherErr ← match s with
    | 0 | 6 => `(tactic| skip)
    | 1 => `(tactic| (
      iDestruct (AutoArm64W1S3Base.maybeZeroCapByteVec_to_spqrByteVecOwn curF.2.1 block (msgPtr + 0x18#64) curU.ek) with [hek] as hek
      iDestruct (AutoArm64W1S3Base.maybeZeroCapByteVec_to_spqrByteVecOwn curF.2.2 block (msgPtr + 0x30#64) curU.ct1) with [hct1] as hct1))
    | 2 => `(tactic| (
      iDestruct (AutoArm64W1S3Base.maybeZeroCapByteVec_to_spqrByteVecOwn curF.1 block msgPtr curU.es) with [hes] as hes
      iDestruct (AutoArm64W1S3Base.maybeZeroCapByteVec_to_spqrByteVecOwn curF.2.2 block (msgPtr + 0x30#64) curU.ct1) with [hct1] as hct1))
    | 3 => `(tactic| (
      iDestruct (AutoArm64W1S3Base.maybeZeroCapByteVec_to_spqrByteVecOwn curF.1 block msgPtr curU.es) with [hes] as hes
      iDestruct (AutoArm64W1S3Base.maybeZeroCapByteVec_to_spqrByteVecOwn curF.2.1 block (msgPtr + 0x18#64) curU.ek) with [hek] as hek))
    | 4 => `(tactic| (
      iDestruct (AutoArm64W1S3Base.maybeZeroCapByteVec_to_spqrByteVecOwn curF.2 block (msgPtr + 0x18#64) curU.dk) with [hdk] as hdk))
    | _ => `(tactic| (
      iDestruct (AutoArm64W1S3Base.maybeZeroCapByteVec_to_spqrByteVecOwn curF.1 block msgPtr curU.ek) with [hek] as hek))
  let errJumpTac ← match s with
    | 0 | 6 =>
      `(tactic| (wp_steps; wp_branch hnz_b
                 · iDestruct (Entails.of_eq (uninit_split_8 (ab 0 + 16#64) 48 (by decide) (by decide))) with [ha48] as [ha8 ha40]
                   pm144b_norm_err_addrs; wp_steps; wp_jump
                   $convOtherErr:tactic
                   iApply ($inPushName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
                     rfl { curM with uc := some curU } retBm _ _ _ _ 0 (by decide) pa' sa' e hmm
                     (by omega) (by omega) (by omega) (by omega))
                   pm144b_norm_err_addrs; unfold $Own $UOpt $UOwn; (try dsimp only); iFrame
                 · exfalso; exact hne0 (by simpa using hnz_b)))
    | 4 =>
      `(tactic| (wp_steps; wp_branch hnz_b
                 · iDestruct (Entails.of_eq (uninit_split_8 (ab 0 + 16#64) 48 (by decide) (by decide))) with [ha48] as [ha8 ha40]
                   pm144b_norm_err_addrs; wp_steps; wp_jump; wp_steps; wp_jump
                   $convOtherErr:tactic
                   iApply ($inPushName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
                     rfl { curM with uc := some curU } retBm _ _ _ _ 0 (by decide) pa' sa' e hmm
                     (by omega) (by omega) (by omega) (by omega))
                   pm144b_norm_err_addrs; unfold $Own $UOpt $UOwn; (try dsimp only); iFrame
                 · exfalso; exact hne0 (by simpa using hnz_b)))
    | 3 =>
      `(tactic| (wp_steps; wp_branch hzr_b
                 · exfalso; exact hne0 (by simpa using hzr_b)
                 · wp_steps; wp_jump
                   iDestruct (Entails.of_eq (uninit_split_8 (ab 0 + 16#64) 48 (by decide) (by decide))) with [ha48] as [ha8 ha40]
                   pm144b_norm_err_addrs; wp_steps; wp_jump
                   $convOtherErr:tactic
                   iApply ($inPushName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
                     rfl { curM with uc := some curU } retBm _ _ _ _ 0 (by decide) pa' sa' e hmm
                     (by omega) (by omega) (by omega) (by omega))
                   pm144b_norm_err_addrs; unfold $Own $UOpt $UOwn; (try dsimp only); iFrame))
    | _ =>
      `(tactic| (wp_steps; wp_branch hzr_b
                 · exfalso; exact hne0 (by simpa using hzr_b)
                 · wp_steps; wp_jump
                   iDestruct (Entails.of_eq (uninit_split_8 (ab 0 + 16#64) 48 (by decide) (by decide))) with [ha48] as [ha8 ha40]
                   pm144b_norm_err_addrs; wp_steps; wp_jump; wp_steps; wp_jump
                   $convOtherErr:tactic
                   iApply ($inPushName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
                     rfl { curM with uc := some curU } retBm _ _ _ _ 0 (by decide) pa' sa' e hmm
                     (by omega) (by omega) (by omega) (by omega))
                   pm144b_norm_err_addrs; unfold $Own $UOpt $UOwn; (try dsimp only); iFrame))
  let okJumpTac ← match s with
    | 0 | 4 | 6 =>
      `(tactic| (wp_steps; wp_branch hnz_b
                 · exfalso; simp [hpe.1] at hnz_b
                 · wp_steps; wp_jump; wp_steps; wp_branch hnz_j
                   · exfalso; simp at hnz_j
                   · iApply (ihIn $nextFlag (($setVec) newBs) rest_b pa' sa' (by omega) (by omega) hr_b_sub_bs hloop_in' hb_in')
                     iFrame; unfold $UFlex; simp only [MaybeZeroCapByteVecOwn, Bool.false_eq_true, ↓reduceIte]; (try dsimp only); iSplit; { exact hb_uc }; iFrame))
    | 5 =>
      `(tactic| (wp_steps; wp_branch hzr_b
                 swap; · exfalso; simp [hpe.1] at hzr_b
                 wp_steps; wp_jump; wp_steps; wp_branch hnz_j
                 · exfalso; simp at hnz_j
                 · iApply (ihIn $nextFlag (($setVec) newBs) rest_b pa' sa' (by omega) (by omega) hr_b_sub_bs hloop_in' hb_in')
                   iFrame; unfold $UFlex; simp only [MaybeZeroCapByteVecOwn, Bool.false_eq_true, ↓reduceIte]; (try dsimp only); iSplit; { exact hb_uc }; iFrame))
    | _ =>
      `(tactic| (wp_steps; wp_branch hzr_b
                 swap; · exfalso; simp [hpe.1] at hzr_b
                 wp_steps; wp_jump; wp_steps; wp_branch hzr_j
                 · iApply (ihIn $nextFlag (($setVec) newBs) rest_b pa' sa' (by omega) (by omega) hr_b_sub_bs hloop_in' hb_in')
                   iFrame; unfold $UFlex; simp only [MaybeZeroCapByteVecOwn, Bool.false_eq_true, ↓reduceIte]; (try dsimp only); iSplit; { exact hb_uc }; iFrame
                 · exfalso; simp at hzr_j))
  `(
    private theorem $inBytesName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
        {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs rest0 : List (BitVec 8)) (len : BitVec 64)
        (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}
        (hbs_max : bs.length ≤ deps.maxWireLen)
        (hdv0 : decodeVarint bs = .ok (len, rest0)) (hr0_le : rest0.length ≤ bs.length) (hlen_le : len.toNat ≤ rest0.length)
        (curM : $M) (cur rest : List (BitVec 8)) (curPhys curSlots : Nat)
        (hcur_le : cur.length ≤ rest0.length) (hgt : rest0.length - len.toNat < cur.length)
        (hdk1 : decodeKey cur = .ok ((1#32, .lengthDelimited), rest))
        (hloop_eq : mergeLoopBin $mf (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 98 =
          mergeLoopBin $mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 98)
        (hb : LoopBudgetU mode $mf $sc deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots
          3 physAvail slotsAvail () msg bs 99 () curM cur (rest0.length - len.toNat) 98 curPhys curSlots)
        (f0 : $F) (u0 : $U) (innerLen : BitVec 64) (innerRest0 : List (BitVec 8))
        (hdv_in : decodeVarint rest = .ok (innerLen, innerRest0))
        (hir_le : innerRest0.length ≤ rest.length) (hrest_lt : rest.length < cur.length)
        (hlen_in : innerLen.toNat ≤ innerRest0.length)
        (herr_out : ∀ e, mergeMessage $umf .lengthDelimited u0 rest 98 = .error e → $mf curM 1#32 .lengthDelimited rest 98 = .error e)
        (hout_split : ∀ nextM rest', $mf curM 1#32 .lengthDelimited rest 98 = .ok (nextM, rest') →
          ∃ uFin, mergeMessage $umf .lengthDelimited u0 rest 98 = .ok (uFin, rest'))
        (hb_m : msgPtr.toNat + $szM ≤ 2 ^ 64)
        (curF : $F) (curU : $U) (cur_in rest_in : List (BitVec 8)) (pa_in sa_in : Nat) (keyIn : BitVec 64) (wt_in : WireType)
        (hcur_in_le : cur_in.length ≤ innerRest0.length) (hgt_in : innerRest0.length - innerLen.toNat < cur_in.length)
        (hlt_dvk : rest_in.length < cur_in.length) (hr_in_sub_bs : rest_in = bs.drop (bs.length - rest_in.length))
        (hwt_in_tr8 : wt_in.toU32.truncate 8 = (keyIn &&& 7#64).truncate 8)
        (hdk_b : decodeKey cur_in = .ok (($tagLit, wt_in), rest_in))
        (hloop_in : mergeLoopBin $umf (innerRest0.length - (innerRest0.length - innerLen.toNat)) u0 innerRest0 (innerRest0.length - innerLen.toNat) 97 =
          mergeLoopBin $umf (cur_in.length - (innerRest0.length - innerLen.toNat)) curU cur_in (innerRest0.length - innerLen.toNat) 97)
        (hb_in : InnerBudgetU mode $umf $usc deps.stepPhys deps.stepSlots curPhys curSlots
          f0 u0 innerRest0 (innerRest0.length - innerLen.toNat) 97 curF curU cur_in pa_in sa_in)
        (ihIn : $inIHName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab tailPost curM curPhys curSlots f0 u0 innerLen innerRest0 cur_in) :
        (ctx ∗ ptsTo (ab 0) .full (leBytes128 cst16Word) ∗ ptsToUninit (ab 0 + 16#64) 48 ∗
          $UFlex curF block msgPtr curU ∗ $restOwn ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest_in ∗ ptsTo dataPtr dq bs ∗ heap pa_in sa_in) ⊢
        $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
          .lengthDelimited $bEntry [.i64 msgPtr, .i64 bufPtrPtr, .i64 (keyIn &&& 7#64), .i64 slicePtr,
            .i64 (BitVec.ofNat 64 (innerRest0.length - innerLen.toNat)),
            .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 1#64, .i64 8#64] := by
      have hmax_lt := deps.h_maxWireLen_lt; have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
      have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds; have hstk := deps.baseCalleeStack_bounds
      have hchk_bm : ($cfgName pl ($mcsName deps)).checkCall (some 3) 3 1 (CallSig.c 3 1 deps.bytesStack .sysv) false 0 0 = true :=
        checkCall_ofFn_c pl $machCFG $hints ($mcsName deps) 3 3 1 deps.bytesStack
          (hstk := stackNeedU_bytes_le deps 2 5600 144 (by decide) (by decide))
      iStart as [#hctx hc16 ha48 hu_o hpoly_o hcur hdata hh]
      $destructFlex:tactic
      have ⟨hbm_p, hbm_s, hbm_can, hcan_eq⟩ := innerBudgetU_bytes_budget deps $hupre
        $curFlag (nextF := $nextFlag) hgt hdk1 hdv_in hlen_in hcur_in_le hgt_in hdk_b hout_split
        (by simp [$usc:term]) hb hb_in
      have hspec_bm := fnSpecAt_atom_add_zero (fnSpecAt_subBytesMerge
        (sub_bytes_merge_u_ok deps $curFlag wt_in $fldPtr bufPtrPtr slicePtr dataPtr dq $getVec bs rest_in pa_in sa_in
          (by omega) hbm_can))
      rw [show pl.atomAddr bytesMergeAtom.id + 0#64 = ($cfgName pl ($mcsName deps)).symAddr 3 from rfl] at hspec_bm
      pm_call_bytes hctx, hspec_bm,
        (subBytesMergeV2Spec $curFlag heap block wt_in $fldPtr bufPtrPtr slicePtr dataPtr dq $getVec bs rest_in pa_in sa_in
          (bytesCostP mode deps.bytesPhys wt_in rest_in) (bytesCostS mode deps.bytesSlots wt_in rest_in) deps.bytesStack),
        [$bmHyp hcur hdata hh], ⟨hwt_in_tr8.symm, rfl, rfl, by omega, hbm_p, hbm_s⟩ => retBm hpostBm
      rcases hmb : mergeBytes wt_in rest_in with eb | ⟨newBs, rest_b⟩
      · dsimp only; iDestruct hpostBm as ⟨%pa', %sa', %hpe, hv_err, hb', hs', hd', herr, hh'⟩
        iDestruct (pm_err_ptr_ne_zero (block := block) (errPtr := retBm) (k := 0)) with [herr] as [%hne0 herr]
        have herr_b : $umf curU $tagLit wt_in rest_in 97 = .error eb := by simp [$umf:term, hmb, Bind.bind, Except.bind]
        obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none $hpre $hupre hdv0 hlen_le hgt hdk1 hdv_in hlen_in herr_out
          (inner_none_of_field_err_gen hgt_in hdk_b herr_b) hloop_in hloop_eq hb hb_in
        subst hlin; have hp_le := hb_in.1; have hs_le := hb_in.2
        dsimp only [bytesCostP, bytesCostS] at hpe
        have hstep_b := bytes_step_err_budget hbp_err hbs_err hp_le hs_le hpe.1 hpe.2
          (by omega) (by omega) (by omega) (by omega) (by omega)
        $errJumpTac:tactic
      dsimp only; iDestruct hpostBm as ⟨%pa', %sa', %hpe, hv_ok, hcur', hd', hh'⟩
      have ⟨hlt_b, hr_b_sub⟩ := mergeBytes_suffix hmb
      have hr_b_sub_bs : rest_b = bs.drop (bs.length - rest_b.length) := by
        rw [hr_b_sub, hr_in_sub_bs, List.drop_drop]; congr 1; simp only [List.length_drop]; omega
      have hok_b : $umf curU $tagLit wt_in rest_in 97 = .ok (($setVec) newBs, rest_b) := by
        simp [$umf:term, hmb, Bind.bind, Except.bind]
      have ⟨hloop_in', hb_in'⟩ := innerBudgetU_step_ok $hupre hcur_in_le hgt_in hdk_b hok_b (nextF := $nextFlag)
        (fun hlin => by
          subst hlin; dsimp only [bytesCostP, bytesCostS]
          exact ⟨Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega)),
                 Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))⟩)
        hcan_eq hpe.2.1 hpe.2.2 hloop_in hb_in
      $okJumpTac:tactic
  )

set_option linter.unusedVariables false in
local macro "def_v2_144b_inner"
    kind:num cfgName:ident mcsName:ident wpName:ident outerIHName:ident inIHName:ident
    inEpochName:ident inAuthName:ident inB1Name:ident inB2Name:ident inB3Name:ident innerLoopName:ident
    outPushUcName:ident inStoreName:ident machCFG:ident hints:ident : command => do
  let k := kind.getNat
  let isErcs := k == 1
  let ⟨M, U, F, Own, _, UOpt, UFlex, uToOwn, mf, umf, sc, usc, hpre, hupre, vecOk, restOwn, szM, _, closeNilOuter⟩ ← mkInfo144 k
  let bInLoop := Lean.Syntax.mkNumLit (match k with | 0 => "39" | 1 => "30" | _ => "34")
  let bInSkip := Lean.Syntax.mkNumLit (match k with | 0 => "47" | 1 => "57" | 2 => "50" | _ => "42")
  let skipErrTac ← if isErcs then
      `(tactic| (wp_steps; wp_jump; wp_steps; wp_branch hzr_sk
                 · exfalso; exact hne0 (by simpa using hzr_sk)
                 · wp_steps; wp_jump
                   iDestruct ($uToOwn curF block msgPtr curU) with [hu_o] as hu_own
                   iApply ($outPushUcName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
                     rfl .lengthDelimited { curM with uc := some curU } retSk 0 (by decide) pa' sa' e hmm
                     (by omega) (by omega) (by omega) (by omega))
                   unfold $Own $UOpt; (try dsimp only); iFrame))
    else
      `(tactic| (wp_steps; wp_jump; wp_steps; wp_branch hnz_sk
                 · iDestruct ($uToOwn curF block msgPtr curU) with [hu_o] as hu_own
                   iApply ($outPushUcName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
                     rfl .lengthDelimited { curM with uc := some curU } retSk 0 (by decide) pa' sa' e hmm
                     (by omega) (by omega) (by omega) (by omega))
                   unfold $Own $UOpt; (try dsimp only); iFrame
                 · exfalso; exact hne0 (by simpa using hnz_sk)))
  let skipOkTac ← if isErcs then
      `(tactic| (wp_steps; wp_jump; wp_steps; wp_branch hzr_sk
                 · iApply (hih_in curF curU rest_sk pa_in sa_in (by omega) (by omega) hr_sk_sub_bs hloop_in' hb_in'); iFrame
                 · exfalso; simp [hpok_sk] at hzr_sk))
    else
      `(tactic| (wp_steps; wp_jump; wp_steps; wp_branch hnz_sk
                 · exfalso; simp [hpok_sk] at hnz_sk
                 · iApply (hih_in curF curU rest_sk pa_in sa_in (by omega) (by omega) hr_sk_sub_bs hloop_in' hb_in'); iFrame))
  let callEpoch (heq : Lean.Ident) : Lean.MacroM (Lean.TSyntax `tactic) :=
    `(tactic| (
      iApply ($inEpochName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab
        hab0 hbs_max hdv0 hr0_le hlen_le curM cur rest curPhys curSlots hcur_le hgt hdk1 hloop_eq hb
        inF0 u0 innerLen innerRest0 hdv_in hir_le hrest_lt hlen_in herr_out hout_split hb_m
        curF curU cur_in rest_in pa_in sa_in keyIn wt_in hcur_in_le hgt_in hlt_dvk hr_in_sub_bs
        hwt_in_tr8 hwt_in_lt (by rwa [← $heq:ident]) hloop_in hb_in hih_in); iFrame))
  let callAuth (heq : Lean.Ident) : Lean.MacroM (Lean.TSyntax `tactic) :=
    `(tactic| (
      iApply ($inAuthName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab
        hbs_max hcode_auth h_ro_cst8_48 hven_auth hdv0 hr0_le hlen_le curM cur rest curPhys curSlots hcur_le hgt hdk1 hloop_eq hb
        inF0 u0 innerLen innerRest0 hdv_in hir_le hrest_lt hlen_in herr_out hout_split hb_m
        curF curU cur_in rest_in pa_in sa_in keyIn wt_in hcur_in_le hgt_in hlt_dvk hr_in_sub_bs
        hwt_in_tr8 (by rwa [← $heq:ident]) hloop_in hb_in hih_in); iFrame))
  let callBytes (fnName heq : Lean.Ident) : Lean.MacroM (Lean.TSyntax `tactic) :=
    `(tactic| (
      iApply ($fnName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab
        hbs_max hdv0 hr0_le hlen_le curM cur rest curPhys curSlots hcur_le hgt hdk1 hloop_eq hb
        inF0 u0 innerLen innerRest0 hdv_in hir_le hrest_lt hlen_in herr_out hout_split hb_m
        curF curU cur_in rest_in pa_in sa_in keyIn wt_in hcur_in_le hgt_in hlt_dvk hr_in_sub_bs
        hwt_in_tr8 (by rwa [← $heq:ident]) hloop_in hb_in hih_in); iFrame))
  let hin1Eq := Lean.mkIdent `hin1_eq; let hin2Eq := Lean.mkIdent `hin2_eq
  let hin3Eq := Lean.mkIdent `hin3_eq; let hin4Eq := Lean.mkIdent `hin4_eq; let hin5Eq := Lean.mkIdent `hin5_eq
  let cEp ← callEpoch hin1Eq; let cAu ← callAuth hin2Eq
  let cB1 ← callBytes inB1Name hin3Eq; let cB2 ← callBytes inB2Name hin4Eq; let cB3 ← callBytes inB3Name hin5Eq
  let dispatchTac ← match k with
    | 1 =>
    `(tactic| (
      wp_steps; wp_branch hle2
      · have ⟨hin3_ne, hin4_ne, hin5_ne⟩ := pm_tag_ne_of_le2 (t := keyIn.truncate 32 >>> 3) (by simpa [pm_tr32_zext64_lsr3] using hle2)
        wp_steps; wp_branch hin1
        · have $hin1Eq:ident : keyIn.truncate 32 >>> 3 = 1#32 := pm_tag_eq (by simpa using hin1); $cEp:tactic
        · have hin1_ne : keyIn.truncate 32 >>> 3 ≠ 1#32 := pm_tag_ne (by simpa using hin1)
          wp_steps; wp_branch hin2
          · have hin2_ne : keyIn.truncate 32 >>> 3 ≠ 2#32 := pm_tag_ne (by simpa using hin2)
            iApply (h_in_skip
              (by simp [ucCt1SentEkRecvStepCanon, beq_iff_eq, hin1_ne, hin2_ne, hin3_ne, hin4_ne, hin5_ne])
              (fun esk hsk => by simp [V1State.Unchunked.Ct1SentEkReceived.mergeField, beq_iff_eq, hin1_ne, hin2_ne, hin3_ne, hin4_ne, hin5_ne, hsk, Bind.bind, Except.bind])
              (fun r' hsk => by simp [V1State.Unchunked.Ct1SentEkReceived.mergeField, beq_iff_eq, hin1_ne, hin2_ne, hin3_ne, hin4_ne, hin5_ne, hsk, Bind.bind, Except.bind])); iFrame
          · have $hin2Eq:ident : keyIn.truncate 32 >>> 3 = 2#32 := pm_tag_eq (by simpa using hin2); $cAu:tactic
      · have ⟨hin1_ne, hin2_ne⟩ := pm_tag_ne_of_gt2 (t := keyIn.truncate 32 >>> 3) (by simpa [pm_tr32_zext64_lsr3] using hle2)
        wp_steps; wp_branch hin3
        · have $hin3Eq:ident : keyIn.truncate 32 >>> 3 = 3#32 := pm_tag_eq (by simpa using hin3); $cB1:tactic
        · have hin3_ne : keyIn.truncate 32 >>> 3 ≠ 3#32 := pm_tag_ne (by simpa using hin3)
          wp_steps; wp_branch hin4
          · have $hin4Eq:ident : keyIn.truncate 32 >>> 3 = 4#32 := pm_tag_eq (by simpa using hin4); $cB2:tactic
          · have hin4_ne : keyIn.truncate 32 >>> 3 ≠ 4#32 := pm_tag_ne (by simpa using hin4)
            wp_steps; wp_branch hin5
            · have hin5_ne : keyIn.truncate 32 >>> 3 ≠ 5#32 := pm_tag_ne (by simpa using hin5)
              iApply (h_in_skip
                (by simp [ucCt1SentEkRecvStepCanon, beq_iff_eq, hin1_ne, hin2_ne, hin3_ne, hin4_ne, hin5_ne])
                (fun esk hsk => by simp [V1State.Unchunked.Ct1SentEkReceived.mergeField, beq_iff_eq, hin1_ne, hin2_ne, hin3_ne, hin4_ne, hin5_ne, hsk, Bind.bind, Except.bind])
                (fun r' hsk => by simp [V1State.Unchunked.Ct1SentEkReceived.mergeField, beq_iff_eq, hin1_ne, hin2_ne, hin3_ne, hin4_ne, hin5_ne, hsk, Bind.bind, Except.bind])); iFrame
            · have $hin5Eq:ident : keyIn.truncate 32 >>> 3 = 5#32 := pm_tag_eq (by simpa using hin5); $cB3:tactic))
    | 2 =>
    `(tactic| (
      wp_steps; wp_branch hgt2
      · have ⟨hin1_ne, hin2_ne⟩ := pm_tag_ne_of_gt2_gt (t := keyIn.truncate 32 >>> 3) (by simpa [pm_tr32_zext64_lsr3] using hgt2)
        wp_steps; wp_branch hin3
        · have $hin3Eq:ident : keyIn.truncate 32 >>> 3 = 3#32 := pm_tag_eq (by simpa using hin3); $cB1:tactic
        · have hin3_ne : keyIn.truncate 32 >>> 3 ≠ 3#32 := pm_tag_ne (by simpa using hin3)
          wp_steps; wp_branch hin4
          · have hin4_ne : keyIn.truncate 32 >>> 3 ≠ 4#32 := pm_tag_ne (by simpa using hin4)
            iApply (h_in_skip
              (by simp [ucHeaderSentStepCanon, beq_iff_eq, hin1_ne, hin2_ne, hin3_ne, hin4_ne])
              (fun esk hsk => by simp [V1State.Unchunked.HeaderSent.mergeField, beq_iff_eq, hin1_ne, hin2_ne, hin3_ne, hin4_ne, hsk, Bind.bind, Except.bind])
              (fun r' hsk => by simp [V1State.Unchunked.HeaderSent.mergeField, beq_iff_eq, hin1_ne, hin2_ne, hin3_ne, hin4_ne, hsk, Bind.bind, Except.bind])); iFrame
          · have $hin4Eq:ident : keyIn.truncate 32 >>> 3 = 4#32 := pm_tag_eq (by simpa using hin4); $cB2:tactic
      · have ⟨hin3_ne, hin4_ne⟩ := pm_tag_ne_of_le2_gt (t := keyIn.truncate 32 >>> 3) (by simpa [pm_tr32_zext64_lsr3] using hgt2)
        wp_steps; wp_branch hin1
        · have $hin1Eq:ident : keyIn.truncate 32 >>> 3 = 1#32 := pm_tag_eq (by simpa using hin1); $cEp:tactic
        · have hin1_ne : keyIn.truncate 32 >>> 3 ≠ 1#32 := pm_tag_ne (by simpa using hin1)
          wp_steps; wp_branch hin2
          · have hin2_ne : keyIn.truncate 32 >>> 3 ≠ 2#32 := pm_tag_ne (by simpa using hin2)
            iApply (h_in_skip
              (by simp [ucHeaderSentStepCanon, beq_iff_eq, hin1_ne, hin2_ne, hin3_ne, hin4_ne])
              (fun esk hsk => by simp [V1State.Unchunked.HeaderSent.mergeField, beq_iff_eq, hin1_ne, hin2_ne, hin3_ne, hin4_ne, hsk, Bind.bind, Except.bind])
              (fun r' hsk => by simp [V1State.Unchunked.HeaderSent.mergeField, beq_iff_eq, hin1_ne, hin2_ne, hin3_ne, hin4_ne, hsk, Bind.bind, Except.bind])); iFrame
          · have $hin2Eq:ident : keyIn.truncate 32 >>> 3 = 2#32 := pm_tag_eq (by simpa using hin2); $cAu:tactic))
    | _ =>
    `(tactic| (
      wp_steps; wp_branch hin1
      · have $hin1Eq:ident : keyIn.truncate 32 >>> 3 = 1#32 := pm_tag_eq (by simpa using hin1); $cEp:tactic
      · have hin1_ne : keyIn.truncate 32 >>> 3 ≠ 1#32 := pm_tag_ne (by simpa using hin1)
        wp_steps; wp_branch hin2
        · have $hin2Eq:ident : keyIn.truncate 32 >>> 3 = 2#32 := pm_tag_eq (by simpa using hin2); $cAu:tactic
        · have hin2_ne : keyIn.truncate 32 >>> 3 ≠ 2#32 := pm_tag_ne (by simpa using hin2)
          wp_steps; wp_branch hin3
          · have $hin3Eq:ident : keyIn.truncate 32 >>> 3 = 3#32 := pm_tag_eq (by simpa using hin3); $cB1:tactic
          · have hin3_ne : keyIn.truncate 32 >>> 3 ≠ 3#32 := pm_tag_ne (by simpa using hin3)
            iApply (h_in_skip
              (by simp [$usc:term, beq_iff_eq, hin1_ne, hin2_ne, hin3_ne])
              (fun esk hsk => by simp [$umf:term, beq_iff_eq, hin1_ne, hin2_ne, hin3_ne, hsk, Bind.bind, Except.bind])
              (fun r' hsk => by simp [$umf:term, beq_iff_eq, hin1_ne, hin2_ne, hin3_ne, hsk, Bind.bind, Except.bind])); iFrame))
  `(
    private theorem $innerLoopName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
        {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs rest0 : List (BitVec 8)) (len : BitVec 64)
        (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}
        (hab0 : (ab 0).toNat + 64 ≤ 2 ^ 64) (hbs_max : bs.length ≤ deps.maxWireLen)
        (hcode_auth : ctx ⊢ CodeAtomLoaded mergeAuthenticatorAtom pl)
        (h_ro_cst8_48 : ctx ⊢ RODataAtomLoaded cst8_off48Atom pl)
        (hven_auth : AtomNoVeneers pl mergeAuthenticatorAtom.id authenticatorCallOffs)
        (hdv0 : decodeVarint bs = .ok (len, rest0)) (hr0_le : rest0.length ≤ bs.length) (hlen_le : len.toNat ≤ rest0.length)
        (curM : $M) (cur rest : List (BitVec 8)) (curPhys curSlots : Nat)
        (hcur_le : cur.length ≤ rest0.length) (hvec_cur : $vecOk curM cur.length deps.maxVecCap)
        (hgt : rest0.length - len.toNat < cur.length)
        (hdk1 : decodeKey cur = .ok ((1#32, .lengthDelimited), rest))
        (hloop_eq : mergeLoopBin $mf (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 98 =
          mergeLoopBin $mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 98)
        (hb : LoopBudgetU mode $mf $sc deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots
          3 physAvail slotsAvail () msg bs 99 () curM cur (rest0.length - len.toNat) 98 curPhys curSlots)
        (inF0 : $F) (u0 : $U) (innerLen : BitVec 64) (innerRest0 : List (BitVec 8))
        (hdv_in : decodeVarint rest = .ok (innerLen, innerRest0))
        (hir_le : innerRest0.length ≤ rest.length) (hrest_lt : rest.length < cur.length)
        (hir_sub : innerRest0 = bs.drop (bs.length - innerRest0.length))
        (hlen_in : innerLen.toNat ≤ innerRest0.length)
        (herr_out : ∀ e, mergeMessage $umf .lengthDelimited u0 rest 98 = .error e → $mf curM 1#32 .lengthDelimited rest 98 = .error e)
        (hok_out : ∀ u' rest', mergeMessage $umf .lengthDelimited u0 rest 98 = .ok (u', rest') →
          $mf curM 1#32 .lengthDelimited rest 98 = .ok ({ curM with uc := some u' }, rest'))
        (hout_split : ∀ nextM rest', $mf curM 1#32 .lengthDelimited rest 98 = .ok (nextM, rest') →
          ∃ uFin, mergeMessage $umf .lengthDelimited u0 rest 98 = .ok (uFin, rest'))
        (hcan_sc : mode = .canon → ∀ f' p s, $sc () curM 1#32 .lengthDelimited rest = some (f', p, s) →
          f' = () ∧ ∃ rf, mergeMsgCanon $umf $usc .lengthDelimited inF0 u0 rest 98 = some (rf, p, s))
        (hb_m : msgPtr.toNat + $szM ≤ 2 ^ 64)
        (hih_next : $outerIHName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab tailPost cur)
        (fuelIn : Nat) (curF : $F) (curU : $U) (cur_in : List (BitVec 8)) (pa_in sa_in : Nat)
        (hfuel_in : cur_in.length ≤ fuelIn) (hcur_in_le : cur_in.length ≤ innerRest0.length)
        (hcur_in_sub : cur_in = bs.drop (bs.length - cur_in.length))
        (hloop_in : mergeLoopBin $umf (innerRest0.length - (innerRest0.length - innerLen.toNat)) u0 innerRest0 (innerRest0.length - innerLen.toNat) 97 =
          mergeLoopBin $umf (cur_in.length - (innerRest0.length - innerLen.toNat)) curU cur_in (innerRest0.length - innerLen.toNat) 97)
        (hb_in : InnerBudgetU mode $umf $usc deps.stepPhys deps.stepSlots curPhys curSlots
          inF0 u0 innerRest0 (innerRest0.length - innerLen.toNat) 97 curF curU cur_in pa_in sa_in) :
        (ctx ∗ ptsTo (ab 0) .full (leBytes128 cst16Word) ∗ ptsToUninit (ab 0 + 16#64) 48 ∗
          $UFlex curF block msgPtr curU ∗ $restOwn ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur_in ∗ ptsTo dataPtr dq bs ∗ heap pa_in sa_in) ⊢
        $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
          .lengthDelimited $bInLoop [.i64 slicePtr, .i64 (BitVec.ofNat 64 (innerRest0.length - innerLen.toNat)),
            .i64 bufPtrPtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 msgPtr, .i64 1#64, .i64 8#64] := by
      have hmax_lt := deps.h_maxWireLen_lt; have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
      have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds; have hstk := deps.baseCalleeStack_bounds
      have hchk_dv : ($cfgName pl ($mcsName deps)).checkCall (some 4) 1 2 (CallSig.c 1 2 deps.varintStack .sysv) false 0 0 = true :=
        checkCall_ofFn_c pl $machCFG $hints ($mcsName deps) 4 1 2 deps.varintStack
          (hstk := stackNeedU_varint_le deps 2 5600 144 (by decide) (by decide))
      revert curF curU cur_in pa_in sa_in hfuel_in hcur_in_le hcur_in_sub hloop_in hb_in
      refine Nat.strongRecOn fuelIn fun fuelIn ihIn curF curU cur_in pa_in sa_in hfuel_in hcur_in_le hcur_in_sub hloop_in hb_in => ?_
      have hcur_in_lt64 : cur_in.length < 2 ^ 64 := by omega
      have hilim_lt64 : innerRest0.length - innerLen.toNat < 2 ^ 64 := by omega
      have hih_in : $inIHName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab tailPost curM curPhys curSlots inF0 u0 innerLen innerRest0 cur_in :=
        fun nf nu nc np ns hlt hle => ihIn nc.length (by omega) nf nu nc np ns (Nat.le_refl _) hle
      have h_in_err_of_none : ∀ (hnone : mergeLoopBin $umf (cur_in.length - (innerRest0.length - innerLen.toNat)) curU cur_in (innerRest0.length - innerLen.toNat) 97 = none),
          mode = .linear ∧ ∃ e, mergeMessage $mf .lengthDelimited msg bs 99 = .error e ∧
            2 * deps.errPhys ≤ pa_in ∧
            physAvail - msgPhysNeedU mode $mf $sc deps.stepPhys deps.errPhys 3 .lengthDelimited () msg bs 99 ≤ pa_in - 2 * deps.errPhys ∧
            2 * deps.errSlots ≤ sa_in ∧
            slotsAvail - msgSlotsNeedU mode $mf $sc deps.stepSlots deps.errSlots 3 .lengthDelimited () msg bs 99 ≤ sa_in - 2 * deps.errSlots := by
        intro hnone
        obtain ⟨hlin_in, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none $hpre $hupre hdv0 hlen_le hgt hdk1 hdv_in hlen_in herr_out hnone hloop_in hloop_eq hb hb_in
        subst hlin_in; have hp_le := hb_in.1; have hs_le := hb_in.2
        have ⟨h1, h2, h3, h4⟩ := inner_err_budget_from_cur hbp_err hbs_err hp_le hs_le (by omega)
        exact ⟨rfl, e, hmm, h1, h2, h3, h4⟩
      iStart as [#hctx hcst ha48 hu_o hpoly_o hcur hdata hh]
      pm_step_subcur bufPtrPtr, slicePtr, dataPtr, bs, cur_in, hcur
      wp_branch hls_in
      · have hle_in := pm_ofNat_le_of_ls hcur_in_lt64 hilim_lt64 hls_in
        wp_steps; wp_branch hne_in
        · have hne_lim_in := pm_ofNat_ne_of_subPState hcur_in_lt64 hilim_lt64 hne_in
          obtain ⟨hlin, e, hmm, hp_e, hpa_rem, hs_e, hsa_rem⟩ := h_in_err_of_none (inner_none_of_eof_gen hle_in hne_lim_in)
          iDestruct ($uToOwn curF block msgPtr curU) with [hu_o] as hu_own
          iMod (forget_subCursor_v2 bufPtrPtr slicePtr dataPtr bs cur_in) with [hcur] as [hbp' hsp']
          iDestruct (Entails.of_eq (uninit_48_for_err8 (ab 0 + 16#64))) with [ha48] as [ha8 ha40]
          pm144b_norm_err_addrs; wp_steps; wp_jump
          iApply ($inStoreName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
            hlin { curM with uc := some curU } 8 (by decide) [] (by decide) pa_in sa_in e hab0 hmm hp_e hs_e hpa_rem hsa_rem)
          dsimp only [List.length_nil, Nat.add_zero, Nat.sub_zero]; pm144b_norm_err_addrs
          $closeNilOuter:tactic
        · have heq_lim_in := pm_ofNat_eq_of_subPState hcur_in_lt64 hilim_lt64 hne_in
          have hsub_ok := inner_exit_ok_gen $hupre hdv_in (by omega) hir_sub hcur_in_sub hlen_in heq_lim_in hloop_in
          have ⟨hloop', hb'⟩ := innerBudgetU_exit_loopU $hpre hgt hdk1 hdv_in hlen_in heq_lim_in
            (hok_out curU cur_in hsub_ok) hcan_sc hloop_eq hb hb_in
          iDestruct ($uToOwn curF block msgPtr curU) with [hu_o] as hu_own
          wp_steps; wp_jump
          iApply (hih_next { curM with uc := some curU } cur_in pa_in sa_in (by omega) (by omega)
            (by (try dsimp only at hvec_cur ⊢); omega) hloop' hb')
          unfold $Own $UOpt; (try dsimp only); iFrame
      have hgt_in := pm_ofNat_gt_of_ls hcur_in_lt64 hilim_lt64 hls_in
      have ⟨hp_dv_k, hs_dv_k⟩ := innerBudgetU_varint_le deps $hupre hgt hdk1 hdv_in hlen_in hcur_in_le hgt_in hout_split hb hb_in
      have hdv_k_ok_or_lin : mode = .canon → (decodeVarint cur_in).isOk = true := by
        intro hcm; subst hcm
        rcases hdv_c : decodeVarint cur_in with _ | ⟨_, _⟩
        · exfalso
          have ⟨hlin, _⟩ := innerBudgetU_err_of_none $hpre $hupre hdv0 hlen_le hgt hdk1 hdv_in hlen_in herr_out
            (inner_none_of_dk_err_gen hgt_in (by simp [decodeKey, hdv_c, Bind.bind, Except.bind, Except.toOption])) hloop_in hloop_eq hb hb_in
          cases hlin
        · rfl
      have hspec_dv_k := fnSpecAt_atom_add_zero (fnSpecAt_subDecodeVarint
        (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs cur_in pa_in sa_in (by omega) (dv_ok_or_lin_of_canon hdv_k_ok_or_lin)))
      rw [show pl.atomAddr decodeVarintAtom.id + 0#64 = ($cfgName pl ($mcsName deps)).symAddr 4 from rfl] at hspec_dv_k
      pm_call_dv hctx, hspec_dv_k,
        (subDecodeVarintV2Spec heap block bufPtrPtr slicePtr dataPtr dq bs cur_in pa_in sa_in deps.varintPhys deps.varintSlots deps.varintStack),
        [hcur hdata hh], ⟨rfl, hp_dv_k, hs_dv_k⟩ => ret0_k ret1_k hpostDvK
      rcases hdv_ki : decodeVarint cur_in with edv_k | ⟨keyIn, rest_in⟩
      · dsimp only; iDestruct hpostDvK as ⟨%pa', %sa', %hpe, hb', hs', hd', herr, hh'⟩
        obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none $hpre $hupre hdv0 hlen_le hgt hdk1 hdv_in hlen_in herr_out
          (inner_none_of_dk_err_gen hgt_in (by simp [decodeKey, hdv_ki, Bind.bind, Except.bind, Except.toOption])) hloop_in hloop_eq hb hb_in
        subst hlin; have hp_le := hb_in.1; have hs_le := hb_in.2
        have hstep_k := inner_varint_err_budget hbp_err hbs_err hp_le hs_le hpe.2.1 hpe.2.2
          (by omega) (by omega) (by omega) (by omega) (by omega)
        wp_steps; wp_branch hbit_k
        · iDestruct ($uToOwn curF block msgPtr curU) with [hu_o] as hu_own
          iApply ($outPushUcName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
            rfl .lengthDelimited { curM with uc := some curU } ret1_k 0 (by decide) pa' sa' e hmm
            (by omega) (by omega) (by omega) (by omega))
          unfold $Own $UOpt; (try dsimp only); iFrame
        · exfalso; simp [hpe.1] at hbit_k
      dsimp only; iDestruct hpostDvK as ⟨%hpok_k, hcur, hdata, hh⟩
      have ⟨hlt_dvk, hr_in_sub⟩ := decodeVarint_suffix hdv_ki
      have hr_in_sub_bs : rest_in = bs.drop (bs.length - rest_in.length) := by
        rw [hr_in_sub, hcur_in_sub, List.drop_drop]; congr 1; simp only [List.length_drop]; omega
      wp_steps; wp_branch hbit_k
      · exfalso; simp [hpok_k.1] at hbit_k
      rw [hpok_k.2]; wp_steps; wp_branch hhi_in
      · obtain ⟨hlin, e, hmm, hp_e, hpa_rem, hs_e, hsa_rem⟩ := h_in_err_of_none
          (inner_none_of_dk_err_gen hgt_in (by simp [decodeKey_err_of_hi32 hdv_ki (bne_iff_ne.mp hhi_in)]))
        iDestruct ($uToOwn curF block msgPtr curU) with [hu_o] as hu_own
        iMod (forget_subCursor_v2 bufPtrPtr slicePtr dataPtr bs rest_in) with [hcur] as [hbp' hsp']
        iDestruct (Entails.of_eq (uninit_48_for_err16 (ab 0 + 16#64))) with [ha48] as [ha8 [ha8b ha32]]
        pm144b_norm_err_addrs; wp_steps; wp_jump
        iApply ($inStoreName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
          hlin { curM with uc := some curU } 4 (by decide) (leBytes64 keyIn) (by simp) pa_in sa_in e hab0 hmm hp_e hs_e hpa_rem hsa_rem)
        rw [length_leBytes64]; pm144b_norm_err_addrs; unfold $Own $UOpt; (try dsimp only); iFrame
      have hhi_in_eq : keyIn >>> 32 = 0#64 := bne_eq_false_iff_eq.mp hhi_in
      wp_steps; wp_branch hwt6_in
      · have hwt_ge : 6 ≤ (keyIn &&& 7#64).toNat := by
          have hcs : 6#64 ≤ (keyIn &&& 7#64) := by simpa using hwt6_in
          rw [BitVec.le_def] at hcs; exact hcs
        obtain ⟨hlin, e, hmm, hp_e, hpa_rem, hs_e, hsa_rem⟩ := h_in_err_of_none
          (inner_none_of_dk_err_gen hgt_in (by simp [decodeKey_err_of_wt_ge6 hdv_ki hhi_in_eq (by omega)]))
        iDestruct ($uToOwn curF block msgPtr curU) with [hu_o] as hu_own
        iMod (forget_subCursor_v2 bufPtrPtr slicePtr dataPtr bs rest_in) with [hcur] as [hbp' hsp']
        iDestruct (Entails.of_eq (uninit_48_for_err16 (ab 0 + 16#64))) with [ha48] as [ha8 [ha8b ha32]]
        pm144b_norm_err_addrs; wp_steps; wp_jump
        iApply ($inStoreName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
          hlin { curM with uc := some curU } 3 (by decide) (leBytes64 (keyIn &&& 7#64)) (by simp) pa_in sa_in e hab0 hmm hp_e hs_e hpa_rem hsa_rem)
        rw [length_leBytes64]; pm144b_norm_err_addrs; unfold $Own $UOpt; (try dsimp only); iFrame
      have hwt_in_lt : (keyIn &&& 7#64).toNat < 6 := by
        have hcs : ¬ (6#64 ≤ (keyIn &&& 7#64)) := by simpa using hwt6_in
        rw [BitVec.le_def] at hcs; change ¬ (6 ≤ (keyIn &&& 7#64).toNat) at hcs; omega
      wp_steps; wp_branch htag0_in
      · obtain ⟨hlin, e, hmm, hp_e, hpa_rem, hs_e, hsa_rem⟩ := h_in_err_of_none
          (inner_none_of_dk_err_gen hgt_in (by simp [decodeKey_err_of_zero_tag hdv_ki hhi_in_eq hwt_in_lt (by simpa using htag0_in)]))
        iDestruct ($uToOwn curF block msgPtr curU) with [hu_o] as hu_own
        iMod (forget_subCursor_v2 bufPtrPtr slicePtr dataPtr bs rest_in) with [hcur] as [hbp' hsp']
        iDestruct (Entails.of_eq (uninit_48_for_err8 (ab 0 + 16#64))) with [ha48] as [ha8 ha40]
        pm144b_norm_err_addrs; wp_steps; wp_jump
        iApply ($inStoreName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
          hlin { curM with uc := some curU } 5 (by decide) [] (by decide) pa_in sa_in e hab0 hmm hp_e hs_e hpa_rem hsa_rem)
        dsimp only [List.length_nil, Nat.add_zero, Nat.sub_zero]; pm144b_norm_err_addrs
        $closeNilOuter:tactic
      have htag_in_ne0 : keyIn.truncate 32 >>> 3 ≠ 0#32 := by simpa using htag0_in
      obtain ⟨wt_in, hwt_in_tr8, _, _, hdk_in⟩ := decodeKey_ok_of_checks hdv_ki hhi_in_eq hwt_in_lt htag_in_ne0
      have h_in_skip :
          $usc curF curU (keyIn.truncate 32 >>> 3) wt_in rest_in = none →
          (∀ esk, skipField wt_in (keyIn.truncate 32 >>> 3) rest_in 97 = .error esk →
            $umf curU (keyIn.truncate 32 >>> 3) wt_in rest_in 97 = .error esk) →
          (∀ r', skipField wt_in (keyIn.truncate 32 >>> 3) rest_in 97 = .ok r' →
            $umf curU (keyIn.truncate 32 >>> 3) wt_in rest_in 97 = .ok (curU, r')) →
          (ctx ∗ ptsTo (ab 0) .full (leBytes128 cst16Word) ∗ ptsToUninit (ab 0 + 16#64) 48 ∗
            $UFlex curF block msgPtr curU ∗ $restOwn ∗
            ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest_in ∗ ptsTo dataPtr dq bs ∗ heap pa_in sa_in) ⊢
          $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
            .lengthDelimited $bInSkip [.i64 bufPtrPtr, .i64 (keyIn &&& 7#64),
              .i64 (BitVec.zeroExtend 64 (keyIn.truncate 32 >>> 3)), .i64 slicePtr,
              .i64 (BitVec.ofNat 64 (innerRest0.length - innerLen.toNat)),
              .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 msgPtr, .i64 1#64, .i64 8#64] := by
        intro hsc_none hmf_err hmf_ok
        have hlin := innerBudgetU_step_not_canon hgt_in hdk_in hsc_none hb_in
        subst hlin
        have hchk_sk : ($cfgName pl ($mcsName deps)).checkCall (some 2) 4 1 (CallSig.c 4 1 deps.skipStack .sysv) false 0 0 = true :=
          checkCall_ofFn_c pl $machCFG $hints ($mcsName deps) 2 4 1 deps.skipStack (hstk := by
            dsimp only [$mcsName:term, $hints:term, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
        have hp_s := inner_has_step_lin $hupre hgt hdk1 hdv_in hlen_in hcur_in_le hgt_in hout_split hb.1 hb_in.1
        have hs_s := inner_has_step_lin $hupre hgt hdk1 hdv_in hlen_in hcur_in_le hgt_in hout_split hb.2 hb_in.2
        have hspec_sk_in := fnSpecAt_atom_add_zero (fnSpecAt_subSkipField
          (sub_skip_field_u_ok deps rfl wt_in (keyIn.truncate 32 >>> 3) 97 bufPtrPtr slicePtr dataPtr dq bs rest_in pa_in sa_in (by omega)))
        rw [show pl.atomAddr skipFieldAtom.id + 0#64 = ($cfgName pl ($mcsName deps)).symAddr 2 from rfl] at hspec_sk_in
        iStart as [#hctx hcst ha48 hu_o hpoly_o hcur hdata hh]
        pm_call_skip hctx, hspec_sk_in,
          (subSkipFieldV2Spec heap block wt_in (keyIn.truncate 32 >>> 3) 97 bufPtrPtr slicePtr dataPtr dq bs rest_in pa_in sa_in deps.skipPhys deps.skipSlots deps.skipStack),
          [hcur hdata hh], ⟨hwt_in_tr8.symm, pm_tag_trunc32_zext64 _, rfl, rfl, by omega, by omega, by omega⟩ => retSk hpostSk
        rcases hsk_r : skipField wt_in (keyIn.truncate 32 >>> 3) rest_in 97 with esk | rest_sk
        · dsimp only; iDestruct hpostSk as ⟨%pa', %sa', %hpe, hb', hs', hd', herr, hh'⟩
          iDestruct (pm_err_ptr_ne_zero (block := block) (errPtr := retSk) (k := 0)) with [herr] as [%hne0 herr]
          obtain ⟨_, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none $hpre $hupre hdv0 hlen_le hgt hdk1 hdv_in hlen_in herr_out
            (inner_none_of_field_err_gen hgt_in hdk_in (hmf_err esk hsk_r)) hloop_in hloop_eq hb hb_in
          have hp_le := hb_in.1; have hs_le := hb_in.2
          have hstep_sk := inner_varint_err_budget hbp_err hbs_err hp_le hs_le hpe.1 hpe.2
            (by omega) (by omega) (by omega) (by omega) (by omega)
          $skipErrTac:tactic
        dsimp only; iDestruct hpostSk as ⟨%hpok_sk, hcur, hdata, hh⟩
        have ⟨hlt_sk, hr_sk_sub⟩ := skipField_suffix hsk_r
        have hr_sk_sub_bs : rest_sk = bs.drop (bs.length - rest_sk.length) := by
          rw [hr_sk_sub, hr_in_sub_bs, List.drop_drop]; congr 1; simp only [List.length_drop]; omega
        have ⟨hloop_in', hb_in'⟩ := innerBudgetU_step_ok $hupre hcur_in_le hgt_in hdk_in (hmf_ok rest_sk hsk_r)
          (costP := 0) (costS := 0) (nextF := curF)
          (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩) (fun (h : BudgetMode.linear = .canon) => nomatch h) (Nat.le_refl _) (Nat.le_refl _) hloop_in hb_in
        simp only [Nat.sub_zero] at hb_in'
        $skipOkTac:tactic
      $dispatchTac:tactic
  )

set_option linter.unusedVariables false in
local macro "def_v2_144b_out_tag1"
    kind:num cfgName:ident mcsName:ident wpName:ident outerIHName:ident innerLoopName:ident outTag1Name:ident
    outPushUcName:ident inFromName:ident inStoreName:ident machCFG:ident hints:ident : command => do
  let k := kind.getNat
  let isErcs := k == 1
  let ⟨M, U, F, Own, _, UOpt, UFlex, uToOwn, mf, umf, sc, usc, hpre, hupre, vecOk, restOwn, _, _, closeNilOuter⟩ ← mkInfo144 k
  let openOuter ← if k != 0 then `(tactic| (unfold $Own; iDestruct hmsg as ⟨%hb_m, huc_o, hpoly_o⟩))
                  else `(tactic| (unfold $Own; iDestruct hmsg as ⟨%hb_m, huc_o, hpe_o, hpd_o⟩))
  let freshDef ← match k with
    | 1 => `(term| (mode == .canon, mode == .canon, mode == .canon))
    | 2 => `(term| (mode == .canon, mode == .canon))
    | _ => `(term| (mode == .canon))
  let freshTrue ← match k with
    | 1 => `(term| (true, true, true))
    | 2 => `(term| (true, true))
    | _ => `(term| true)
  let freshFalse ← match k with
    | 1 => `(term| (false, false, false))
    | 2 => `(term| (false, false))
    | _ => `(term| false)
  let bOutTag1 := Lean.Syntax.mkNumLit (if k == 0 then "25" else "21")
  let bInStart := Lean.Syntax.mkNumLit (if k == 0 then "27" else "23")
  let u0c := Lean.mkIdent `u0_clean
  let u10c := Lean.mkIdent `u10_clean
  let u20c := Lean.mkIdent `u20_clean
  let u30c := Lean.mkIdent `u30_clean
  let qHyp := Lean.mkIdent `u_q
  let (modNoneTac, qOff, dropN, flexStps) ← match k with
    | 1 => do
      let t ← `(tactic| iMod (optUcCt1SentEkRecv_none_to_uninit_v2 msgPtr tailU htU.2) with [hnicheU htailU]
        as [$u0c:ident [$u10c:ident [$u20c:ident [$u30c:ident [$qHyp:ident [ht40 u78]]]]]])
      pure (t, ← `(term| 0x40#64), ← `(term| 72), ← `(ident| ucCt1SentEkRecvFlexOwn_of_v2_stps))
    | 2 => do
      let t ← `(tactic| iMod (optUcHdrSent_none_to_uninit_v2 msgPtr tailU htU.2) with [hnicheU htailU]
        as [$u0c:ident [$u10c:ident [u20 [$qHyp:ident [ht40 u60]]]]])
      pure (t, ← `(term| 0x28#64), ← `(term| 48), ← `(ident| ucHdrSentFlexOwn_of_v2_stps))
    | 3 => do
      let t ← `(tactic| iMod (optUc80_none_to_uninit_v2 msgPtr tailU htU.2) with [hnicheU htailU] as [$u0c:ident [$qHyp:ident [ht40 u48]]])
      pure (t, ← `(term| 0x10#64), ← `(term| 24), ← `(ident| ucHdrRecvFlexOwn_of_v2_stps))
    | _ => do
      let t ← `(tactic| iMod (optUc80_none_to_uninit_v2 msgPtr tailU htU.2) with [hnicheU htailU] as [$u0c:ident [$qHyp:ident [ht40 u48]]])
      pure (t, ← `(term| 0x10#64), ← `(term| 24), ← `(ident| ucEkSentFlexOwn_of_v2_stps))
  let qHypW : Lean.TSyntax `ipmWithHyp ← `(ipmWithHyp| $qHyp:ident)
  let qHypP : Lean.TSyntax `ipat ← `(ipat| $qHyp:ident)
  let initNoneTac ← `(tactic| (
    $modNoneTac:tactic
    wp_steps; wp_jump
    iDestruct (Entails.of_eq (by rw [AtomSep.word128OfBytesLE_leBytes128] :
      ptsTo (msgPtr + $qOff) .full (leBytes128 (word128OfBytesLE (leBytes128 cst16Word) 0)) =
      ptsTo (msgPtr + $qOff) .full (leBytes128 cst16Word))) with [$qHypW] as $qHypP
    iApply (h_in_start $freshDef default (by rw [hopt_uc]; rfl) (fun hcm => by subst hcm; exact ⟨rfl, hopt_uc⟩)); iFrame
    iApply ($flexStps (mode == .canon) block msgPtr ((tailU.drop $dropN).take 40) htU.1 (by simp [htU.2])); iFrame))
  let openSome ← match k with
    | 0 => `(ident| ucEkSentPBOwn_open_cap)
    | 1 => `(ident| ucCt1SentEkRecvPBOwn_open_cap)
    | 2 => `(ident| ucHdrSentPBOwn_open_cap)
    | _ => `(ident| ucHdrRecvPBOwn_open_cap)
  let lenErrJump ← if isErcs then `(tactic| (wp_steps; wp_jump)) else `(tactic| (wp_steps; wp_jump; wp_steps; wp_jump))
  let lenErrBody ← `(tactic| (
    obtain ⟨e_in, herr_in⟩ := mergeMessage_of_bin_none $hupre
      (show mergeMessageBin $umf .lengthDelimited u0 rest 97 = none by unfold mergeMessageBin; simp [hdv_in, Except.toOption, hlt_len_in])
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field $hpre hdv0 hlen_le hgt hdk1 (herr_out _ herr_in) hloop_eq hb
    subst hlin
    iDestruct ($uToOwn inF0 block msgPtr u0) with [hu_o] as hu_own
    iMod (forget_subCursor_v2 bufPtrPtr slicePtr dataPtr bs innerRest0) with [hcur] as [hbp' hsp']
    iDestruct (Entails.of_eq (uninit_48_for_err8 (ab 0 + 16#64))) with [ha48] as [ha8 ha40]
    pm144b_norm_err_addrs; $lenErrJump:tactic
    iApply ($inStoreName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
      rfl { curM with uc := some u0 } 7 (by decide) [] (by decide) curPhys curSlots e hab0 hmm
      (by omega) (by omega)
      (by dsimp only [msgPhysNeedU] at hbp_err ⊢; omega)
      (by dsimp only [msgSlotsNeedU, mergeSlotsNeed] at hbs_err ⊢; omega))
    dsimp only [List.length_nil, Nat.add_zero, Nat.sub_zero]; pm144b_norm_err_addrs
    $closeNilOuter:tactic))
  let lenBranchTac ← if isErcs then
    `(tactic| (
      wp_branch hcc_in
      · have hlt_len_in := pm_lt_of_sub_cc hir_lt64 (by simpa using hcc_in); $lenErrBody:tactic
      have hlen_in := pm_le_of_not_cc hir_lt64 (by simpa using hcc_in)))
  else
    `(tactic| (
      wp_branch hcs_in; rotate_left
      · have hlt_len_in := pm_lt_of_not_cs hir_lt64 (by simpa using hcs_in); $lenErrBody:tactic
      have hlen_in := pm_le_of_sub_cs hir_lt64 (by simpa using hcs_in)))
  `(
    private theorem $outTag1Name {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
        {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs rest0 : List (BitVec 8)) (len : BitVec 64)
        (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}
        (hab0 : (ab 0).toNat + 64 ≤ 2 ^ 64) (hbs_max : bs.length ≤ deps.maxWireLen)
        (hcode_auth : ctx ⊢ CodeAtomLoaded mergeAuthenticatorAtom pl)
        (h_ro_cst8_48 : ctx ⊢ RODataAtomLoaded cst8_off48Atom pl)
        (hven_auth : AtomNoVeneers pl mergeAuthenticatorAtom.id authenticatorCallOffs)
        (hdv0 : decodeVarint bs = .ok (len, rest0)) (hr0_le : rest0.length ≤ bs.length) (hlen_le : len.toNat ≤ rest0.length)
        (curM : $M) (cur rest : List (BitVec 8)) (curPhys curSlots : Nat) (keyVal : BitVec 64) (wt_f : WireType)
        (hcur_le : cur.length ≤ rest0.length) (hvec_cur : $vecOk curM cur.length deps.maxVecCap)
        (hgt : rest0.length - len.toNat < cur.length) (hlt_dv : rest.length < cur.length)
        (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8) (hwt_lt : (keyVal &&& 7#64).toNat < 6)
        (hdk1 : decodeKey cur = .ok ((1#32, wt_f), rest))
        (hloop_eq : mergeLoopBin $mf (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 98 =
          mergeLoopBin $mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 98)
        (hb : LoopBudgetU mode $mf $sc deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots
          3 physAvail slotsAvail () msg bs 99 () curM cur (rest0.length - len.toNat) 98 curPhys curSlots)
        (hih_next : $outerIHName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab tailPost cur) :
        (ctx ∗ ptsTo (ab 0) .full (leBytes128 cst16Word) ∗ ptsToUninit (ab 0 + 16#64) 48 ∗ $Own block msgPtr .full curM ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
        $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
          .lengthDelimited $bOutTag1 [.i64 msgPtr, .i64 (keyVal &&& 7#64), .i64 1#64, .i64 bufPtrPtr,
            .i64 slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 8#64] := by
      have hmax_lt := deps.h_maxWireLen_lt; have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
      have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds; have hstk := deps.baseCalleeStack_bounds
      have hchk_dv : ($cfgName pl ($mcsName deps)).checkCall (some 4) 1 2 (CallSig.c 1 2 deps.varintStack .sysv) false 0 0 = true :=
        checkCall_ofFn_c pl $machCFG $hints ($mcsName deps) 4 1 2 deps.varintStack
          (hstk := stackNeedU_varint_le deps 2 5600 144 (by decide) (by decide))
      iStart as [#hctx hcst ha48 hmsg hcur hdata hh]
      $openOuter:tactic
      have h_in_start : ∀ (inF0 : $F) (u0 : $U),
          u0 = curM.uc.getD default → (mode = .canon → inF0 = $freshTrue ∧ curM.uc = none) →
          (ctx ∗ ptsTo (ab 0) .full (leBytes128 cst16Word) ∗ ptsToUninit (ab 0 + 16#64) 48 ∗
            $UFlex inF0 block msgPtr u0 ∗ $restOwn ∗
            ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
          $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
            .lengthDelimited $bInStart [.i64 (keyVal &&& 7#64), .i64 bufPtrPtr, .i64 slicePtr,
              .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 msgPtr, .i64 1#64, .i64 8#64] := by
        intro inF0 u0 hu0_eq hu0_can
        have herr_out : ∀ e, mergeMessage $umf wt_f u0 rest 98 = .error e → $mf curM 1#32 wt_f rest 98 = .error e := by
          intro e he; subst hu0_eq; simp [$mf:term, mergeOptMessage_err he, Bind.bind, Except.bind]
        have hok_out : ∀ u' rest', mergeMessage $umf wt_f u0 rest 98 = .ok (u', rest') →
            $mf curM 1#32 wt_f rest 98 = .ok ({ curM with uc := some u' }, rest') := by
          intro u' rest' hok; subst hu0_eq; simp [$mf:term, mergeOptMessage_ok hok, Bind.bind, Except.bind]
        iStart as [#hctx hcst ha48 hu_o hpoly_o hcur hdata hh]
        wp_steps; wp_branch hwt_in
        · have hwt_ne2 := pm_wt_ne2_of_sub64 (keyVal &&& 7#64) hwt_tr8 hwt_lt (by simpa using hwt_in)
          have herr_in : mergeMessage $umf wt_f u0 rest 98 = .error (.unexpectedWireType .lengthDelimited wt_f) := by
            simp [mergeMessage, CryptoVerification.LibsignalSpqrV1.Proto.checkWireType, Bind.bind, Except.bind, Ne.symm hwt_ne2]
          obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field $hpre hdv0 hlen_le hgt hdk1 (herr_out _ herr_in) hloop_eq hb
          subst hlin
          iDestruct ($uToOwn inF0 block msgPtr u0) with [hu_o] as hu_own
          iMod (forget_subCursor_v2 bufPtrPtr slicePtr dataPtr bs rest) with [hcur] as [hbp' hsp']
          iDestruct (Entails.of_eq (uninit_48_for_err10 (ab 0 + 16#64))) with [ha48] as [ha8 [ha1a [ha1b ha38]]]
          pm144b_norm_err_addrs; wp_steps; wp_jump
          have hjoin2 := pm_join2_b8 (ab 0 + 16#64) ((keyVal &&& 7#64).truncate 8) 2#8
          rw [ProtoMergeV2Defs.bv64_add16_8, ProtoMergeV2Defs.bv64_add16_9] at hjoin2
          iDestruct (hjoin2) with [ha1a ha1b] as htail2
          iApply ($inFromName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
            rfl { curM with uc := some u0 } 6 (by decide) [((keyVal &&& 7#64).truncate 8), 2#8] (by simp)
            curPhys curSlots e hab0 hmm (by omega) (by omega)
            (by dsimp only [msgPhysNeedU] at hbp_err ⊢; omega)
            (by dsimp only [msgSlotsNeedU, mergeSlotsNeed] at hbs_err ⊢; omega))
          rw [show BitVec.ofNat 64 (24 + [((keyVal &&& 7#64).truncate 8), 2#8].length) = 26#64 from rfl,
              show 40 - [((keyVal &&& 7#64).truncate 8), 2#8].length = 38 from rfl]
          pm144b_norm_err_addrs; unfold $Own $UOpt; (try dsimp only); iFrame
        have hwt_eq2 := pm_wt_eq2_of_sub64 (keyVal &&& 7#64) hwt_tr8 (by simpa using hwt_in); subst hwt_eq2
        have ⟨hp_dv_in, hs_dv_in⟩ : deps.varintPhys ≤ curPhys ∧ deps.varintSlots ≤ curSlots := by
          cases mode with
          | linear => have ⟨hp_s, hs_s⟩ := loopBudgetU_has_step_lin hgt rfl hb; omega
          | canon => have ⟨hvp, hvs⟩ := deps.h_canon_varint rfl; omega
        have hdv_in_ok_or_lin : mode = .canon → (decodeVarint rest).isOk = true := by
          intro hcm; subst hcm; have ⟨_, hnone⟩ := hu0_can rfl
          have ⟨_, _, _, _, _, hsc_eq, _, _, _⟩ := AutoArm64W1S3Base.loopU_step_canon_info hgt hdk1 hb
          rcases hdv_c : decodeVarint rest with _ | ⟨_, _⟩
          · simp [$sc:term, hnone, mergeMsgCanon, hdv_c, Except.toOption] at hsc_eq
          · rfl
        have hspec_dv_in := fnSpecAt_atom_add_zero (fnSpecAt_subDecodeVarint
          (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots (by omega) (dv_ok_or_lin_of_canon hdv_in_ok_or_lin)))
        rw [show pl.atomAddr decodeVarintAtom.id + 0#64 = ($cfgName pl ($mcsName deps)).symAddr 4 from rfl] at hspec_dv_in
        pm_call_dv hctx, hspec_dv_in,
          (subDecodeVarintV2Spec heap block bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots deps.varintPhys deps.varintSlots deps.varintStack),
          [hcur hdata hh], ⟨rfl, hp_dv_in, hs_dv_in⟩ => ret0_in ret1_in hpostDvIn
        rcases hdv_in : decodeVarint rest with edv_in | ⟨innerLen, innerRest0⟩
        · dsimp only; iDestruct hpostDvIn as ⟨%pa', %sa', %hpe, hb', hs', hd', herr, hh'⟩
          iDestruct (pm_err_ptr_ne_zero (block := block) (errPtr := ret1_in) (k := 0)) with [herr] as [%hne0 herr]
          have herr_in : mergeMessage $umf .lengthDelimited u0 rest 98 = .error edv_in := by
            simp [mergeMessage, CryptoVerification.LibsignalSpqrV1.Proto.checkWireType, Bind.bind, Except.bind, hdv_in]
          obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field $hpre hdv0 hlen_le hgt hdk1 (herr_out _ herr_in) hloop_eq hb
          subst hlin
          wp_steps; wp_branch hbz
          · exfalso; simp [hpe.1] at hbz
          · wp_steps; wp_branch hnz
            · iDestruct ($uToOwn inF0 block msgPtr u0) with [hu_o] as hu_own
              iApply ($outPushUcName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
                rfl .lengthDelimited { curM with uc := some u0 } ret1_in 0 (by decide) pa' sa' e hmm
                (by omega) (by omega)
                (by dsimp only [msgPhysNeedU] at hbp_err ⊢; omega)
                (by dsimp only [msgSlotsNeedU, mergeSlotsNeed] at hbs_err ⊢; omega))
              unfold $Own $UOpt; (try dsimp only); iFrame
            · exfalso; exact hne0 (by simpa using hnz)
        dsimp only; iDestruct hpostDvIn as ⟨%hpok_in, hcur, hdata, hh⟩
        have ⟨hlt_in0, _⟩ := decodeVarint_suffix hdv_in
        have hir_lt64 : innerRest0.length < 2 ^ 64 := by omega
        wp_steps; wp_branch hbz
        swap; · exfalso; simp [hpok_in.1] at hbz
        rw [hpok_in.2]
        pm_step_subcur bufPtrPtr, slicePtr, dataPtr, bs, innerRest0, hcur
        $lenBranchTac:tactic
        rw [pm_sub_len_eq hir_lt64 hlen_in]
        have hout_split : ∀ nextM rest', $mf curM 1#32 .lengthDelimited rest 98 = .ok (nextM, rest') →
            ∃ uFin, mergeMessage $umf .lengthDelimited u0 rest 98 = .ok (uFin, rest') := by
          intro nextM rest' hm; subst hu0_eq
          rcases hmr : mergeMessage $umf .lengthDelimited (curM.uc.getD default) rest 98 with e | ⟨uFin, r'⟩
          · simp [$mf:term, mergeOptMessage_err hmr, Bind.bind, Except.bind] at hm
          · simp [$mf:term, mergeOptMessage_ok hmr, Bind.bind, Except.bind] at hm; rcases hm with ⟨_, hre⟩; subst hre; exact ⟨uFin, rfl⟩
        have hcan_sc : mode = .canon → ∀ f' p s, $sc () curM 1#32 .lengthDelimited rest = some (f', p, s) →
            f' = () ∧ ∃ rf, mergeMsgCanon $umf $usc .lengthDelimited inF0 u0 rest 98 = some (rf, p, s) := by
          intro hcm f' p s hsc_eq
          have ⟨hfr, hnone⟩ := hu0_can hcm; have hinit : u0 = default := by rw [hu0_eq, hnone]; rfl
          subst hcm; subst hfr; subst hinit
          rcases hmc : mergeMsgCanon $umf $usc .lengthDelimited $freshTrue default rest 98 with _ | ⟨rf, p0, s0⟩
          · simp [$sc:term, hnone, hmc] at hsc_eq
          · simp [$sc:term, hnone, hmc] at hsc_eq; rcases hsc_eq with ⟨hp0, hs0⟩; cases f'; subst hp0 hs0; exact ⟨rfl, rf, rfl⟩
        have hb_in0 := innerBudgetU_init hgt hdk1 hdv_in hlen_in (nextFOut := ()) hcan_sc hb
        iDestruct (ProtoMergeV2Defs.subCursor_expose_raw bufPtrPtr slicePtr dataPtr bs innerRest0)
          with [hcur] as [%hcb_ir hbp_ir hsp_ir hlp_ir]
        iDestruct (ProtoMergeV2Defs.subCursor_reclose_raw bufPtrPtr slicePtr dataPtr bs innerRest0
          hcb_ir.1 hcb_ir.2.1 hcb_ir.2.2.1 hcb_ir.2.2.2.1 hcb_ir.2.2.2.2) with [hbp_ir hsp_ir hlp_ir] as hcur
        iApply ($innerLoopName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab
          hab0 hbs_max hcode_auth h_ro_cst8_48 hven_auth hdv0 hr0_le hlen_le curM cur rest curPhys curSlots
          hcur_le hvec_cur hgt hdk1 hloop_eq hb inF0 u0 innerLen innerRest0 hdv_in (Nat.le_of_lt hlt_in0) hlt_dv
          hcb_ir.2.1 hlen_in herr_out hok_out hout_split hcan_sc hb_m hih_next
          innerRest0.length inF0 u0 innerRest0 curPhys curSlots (Nat.le_refl _) (Nat.le_refl _) hcb_ir.2.1 rfl hb_in0)
        iFrame
      rcases hopt_uc : curM.uc with _ | u0
      · dsimp only [$UOpt:term]; iDestruct huc_o as ⟨%tailU, %htU, hnicheU, htailU⟩
        iDestruct (ptsToU64_to_raw msgPtr vecNoneNicheWord) with [hnicheU] as hnicheU
        wp_steps; wp_branch hne_uc
        · exfalso; simp [vecNoneNicheWord, ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry] at hne_uc
        · $initNoneTac:tactic
      · have hlin := loopU_step_not_canon hgt hdk1 (by simp [$sc:term, hopt_uc]) hb
        subst hlin; dsimp only [$UOpt:term]
        iDestruct ($openSome block msgPtr u0) with [huc_o] as ⟨%capU, %RU, %hcapU, hcapU_r, hRU⟩
        wp_steps; wp_branch hne_uc
        · iDestruct (hcapU.2) with [hcapU_r hRU] as hu_fl
          iApply (h_in_start $freshFalse u0 (by rw [hopt_uc]; rfl) (fun h => nomatch h)); iFrame
        · exfalso; rw [add_flags_niche_eq capU hcapU.1] at hne_uc; cases hne_uc
  )

set_option linter.unusedVariables false in
local macro "def_v2_144b_outer_top"
    kind:num topName:ident
    cfgName:ident mcsName:ident wpName:ident outerIHName:ident outTag1Name:ident outPoly1Name:ident outPoly2Name:ident outerLoopName:ident
    err7Name:ident err7cName:ident okName:ident err6Name:ident err6cName:ident err4Name:ident err4cName:ident
    machCFG:ident hints:ident ir:ident decomp:ident atom:ident callOffs:ident roCst16Atom:ident : command => do
  let k := kind.getNat
  let isSinglePoly := k != 0
  let ⟨M, _, _, Own, _, _, _, _, mf, _, sc, _, hpre, _, vecOk, _, _, _, _⟩ ← mkInfo144 k
  let roSym := Lean.Syntax.mkNumLit (if k == 0 then "8" else "7")
  let codePeTy ← if k == 3 then `(term| True) else `(term| ctx ⊢ CodeAtomLoaded mergePolyEncoderAtom pl)
  let venPeTy ← if k == 3 then `(term| True) else `(term| AtomNoVeneers pl mergePolyEncoderAtom.id polyEncoderCallOffs)
  let codePdTy ← if k == 1 || k == 2 then `(term| True) else `(term| ctx ⊢ CodeAtomLoaded mergePolyDecoderAtom pl)
  let venPdTy ← if k == 1 || k == 2 then `(term| True) else `(term| AtomNoVeneers pl mergePolyDecoderAtom.id polyDecoderCallOffs)
  let u16c := Lean.mkIdent `u16_clean
  let wt6ErrTac ← if isSinglePoly then
    `(tactic| (
      iDestruct (Entails.of_eq (uninit_48_for_storePair (ab 0 + 16#64))) with [ha48] as [$u16c:ident ha32]
      pm144b_norm_err_addrs; wp_steps; wp_jump
      iApply ($err6cName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
        rfl .lengthDelimited curM 3 (by decide) (leBytes64 (keyVal &&& 7#64)) (by simp) curPhys curSlots e hab0 hmm hp_e hs_e hpa_rem hsa_rem)
      rw [length_leBytes64]; pm144b_norm_err_addrs; iFrame))
  else
    `(tactic| (
      iDestruct (Entails.of_eq (uninit_48_for_err16 (ab 0 + 16#64))) with [ha48] as [ha8 [ha8b ha32]]
      pm144b_norm_err_addrs; wp_steps; wp_jump
      iApply ($err4cName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
        rfl .lengthDelimited curM 3 (by decide) (leBytes64 (keyVal &&& 7#64)) (by simp) curPhys curSlots e hab0 hmm hp_e hs_e hpa_rem hsa_rem)
      rw [length_leBytes64]; pm144b_norm_err_addrs; iFrame))
  let wtArgSkip ← if isSinglePoly then `(term| pm_wt_tr32_tr8 _ hwt_tr8) else `(term| hwt_tr8.symm)
  let singlePolyCode ← if k == 3 then `(term| hcode_pd) else `(term| hcode_pe)
  let singlePolyVen ← if k == 3 then `(term| hven_pd) else `(term| hven_pe)
  let mkSkip144 (extraNe : Option Lean.Ident) : Lean.MacroM (Lean.TSyntax `tactic) := do
    let notCan ← match extraNe with
      | none => `(term| by simp [$sc:term, beq_iff_eq, ht1_ne, ht2_ne])
      | some h3 => `(term| by simp [$sc:term, beq_iff_eq, ht1_ne, ht2_ne, $h3:ident])
    let stepErrT ← match extraNe with
      | none => `(term| fun (esk : DecodeErr) (hsk : skipField wt_f (keyVal.truncate 32 >>> 3) rest 98 = .error esk) =>
          (by simp [$mf:term, beq_iff_eq, ht1_ne, ht2_ne, hsk, Bind.bind, Except.bind] : $mf curM (keyVal.truncate 32 >>> 3) wt_f rest 98 = .error esk))
      | some h3 => `(term| fun (esk : DecodeErr) (hsk : skipField wt_f (keyVal.truncate 32 >>> 3) rest 98 = .error esk) =>
          (by simp [$mf:term, beq_iff_eq, ht1_ne, ht2_ne, $h3:ident, hsk, Bind.bind, Except.bind] : $mf curM (keyVal.truncate 32 >>> 3) wt_f rest 98 = .error esk))
    let stepOkT ← match extraNe with
      | none => `(term| fun rest' hsk => by simp [$mf:term, beq_iff_eq, ht1_ne, ht2_ne, hsk, Bind.bind, Except.bind])
      | some h3 => `(term| fun rest' hsk => by simp [$mf:term, beq_iff_eq, ht1_ne, ht2_ne, $h3:ident, hsk, Bind.bind, Except.bind])
    `(tactic| (
      have hlin := loopU_step_not_canon hgt hdk ($notCan) hb
      subst hlin; have ⟨hc_p, hc_s⟩ := loopBudgetU_has_step_lin hgt rfl hb
      have hchk_sk : ($cfgName pl ($mcsName deps)).checkCall (some 2) 4 1 (CallSig.c 4 1 deps.skipStack .sysv) false 0 0 = true :=
        checkCall_ofFn_c pl $machCFG $hints ($mcsName deps) 2 4 1 deps.skipStack (hstk := by
          dsimp only [$mcsName:term, $hints:term, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
      have hspec_sk := fnSpecAt_atom_add_zero (fnSpecAt_subSkipField
        (sub_skip_field_u_ok deps rfl wt_f (keyVal.truncate 32 >>> 3) 98 bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots (by omega)))
      rw [show pl.atomAddr skipFieldAtom.id + 0#64 = ($cfgName pl ($mcsName deps)).symAddr 2 from rfl] at hspec_sk
      pm_skip_arm_eq hctx, hspec_sk,
        (subSkipFieldV2Spec heap block wt_f (keyVal.truncate 32 >>> 3) 98 bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots deps.skipPhys deps.skipSlots deps.skipStack),
        [hmsg hcur hdata hh], ⟨$wtArgSkip, pm_tag_trunc32_zext64 _, rfl, rfl, by omega, by omega, by omega⟩,
        (), curM, $hpre, hdv0, hlen_le, hgt, hdk, hloop_eq, hb,
        flexToOwn := Entails.rfl, stepErr := ($stepErrT), stepOk := ($stepOkT),
        errRet := (fun hlin bp pa sa e hmm hpa hsa =>
          $err7cName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
            hlin .lengthDelimited curM bp 1 (by decide) pa sa e hmm hpa hsa)
        => rest' hlt_sk hloop' hb'
      iApply (hih_next curM rest' curPhys curSlots (by omega) (by omega) (by (try dsimp only at hvec_cur ⊢); omega) hloop' hb'); iFrame))
  let outerRestTac ← if isSinglePoly then do
    let sk2 ← mkSkip144 none
    `(tactic| (
      wp_steps; wp_branch ht2
      · have ht2_ne : keyVal.truncate 32 >>> 3 ≠ 2#32 := pm_tag_ne (by simpa using ht2)
        $sk2:tactic
      · have ht2_eq : keyVal.truncate 32 >>> 3 = 2#32 := pm_tag_eq (by simpa using ht2)
        iApply ($outPoly1Name deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab
          hbs_max hgrow_min $singlePolyCode $singlePolyVen hdv0 hr0_le hlen_le curM cur rest curPhys curSlots keyVal wt_f
          hcur_le hvec_cur hgt hlt_dv hwt_tr8 (by rwa [← ht2_eq]) hloop_eq hb hih_next); iFrame))
  else do
    let ht3ne := Lean.mkIdent `ht3_ne
    let sk3 ← mkSkip144 (some ht3ne)
    `(tactic| (
      wp_steps; wp_branch ht2
      · have ht2_eq : keyVal.truncate 32 >>> 3 = 2#32 := pm_tag_eq (by simpa using ht2)
        iApply ($outPoly1Name deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab
          hbs_max hgrow_min hcode_pe hven_pe hdv0 hr0_le hlen_le curM cur rest curPhys curSlots keyVal wt_f
          hcur_le hvec_cur hgt hlt_dv hwt_tr8 (by rwa [← ht2_eq]) hloop_eq hb hih_next); iFrame
      · have ht2_ne : keyVal.truncate 32 >>> 3 ≠ 2#32 := pm_tag_ne (by simpa using ht2)
        wp_steps; wp_branch ht3
        · have $ht3ne:ident : keyVal.truncate 32 >>> 3 ≠ 3#32 := pm_tag_ne (by simpa using ht3)
          $sk3:tactic
        · have ht3_eq : keyVal.truncate 32 >>> 3 = 3#32 := pm_tag_eq (by simpa using ht3)
          iApply ($outPoly2Name deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab
            hbs_max hgrow_min hcode_pd hven_pd hdv0 hr0_le hlen_le curM cur rest curPhys curSlots keyVal wt_f
            hcur_le hvec_cur hgt hlt_dv hwt_tr8 (by rwa [← ht3_eq]) hloop_eq hb hih_next); iFrame))
  let vecMaxTy ← match k with
    | 0 => `(term| Nat.max (optEncMax msg.sendingEk) (optDecMax msg.receivingCt1) + bs.length ≤ deps.maxVecCap)
    | 1 => `(term| optEncMax msg.sendingCt1 + bs.length ≤ deps.maxVecCap)
    | 2 => `(term| optEncMax msg.sendingHdr + bs.length ≤ deps.maxVecCap)
    | _ => `(term| optDecMax msg.receivingEk + bs.length ≤ deps.maxVecCap)
  let abiRet ← `(term|
    (hven_auth : AtomNoVeneers pl mergeAuthenticatorAtom.id authenticatorCallOffs) →
    AbiCallOk onExit (pl.atomAddr ($atom).id) ctx
      (prostMessageMergeUnifiedSpec $Own $Own $mf heap block wt 99 3
        msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (msgPhysNeedU mode $mf $sc deps.stepPhys deps.errPhys 3 wt () msg bs 99)
        (msgSlotsNeedU mode $mf $sc deps.stepSlots deps.errSlots 3 wt () msg bs 99)
        (deps.stackNeedU 2 5600)))
  let topSig ← if k == 0 then
    `(term|
      (hvec_max : $vecMaxTy) →
      (hgrow_min : mode = .linear → 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots) →
      (hcan : mode = .canon → (mergeMsgCanon $mf $sc wt () msg bs 99).isSome = true) →
      (hcode : ctx ⊢ CodeAtomLoaded $atom pl) →
      (hcode_pe : ctx ⊢ CodeAtomLoaded mergePolyEncoderAtom pl) →
      (hcode_pd : ctx ⊢ CodeAtomLoaded mergePolyDecoderAtom pl) →
      (hcode_auth : ctx ⊢ CodeAtomLoaded mergeAuthenticatorAtom pl) →
      (h_ro_cst16 : ctx ⊢ RODataAtomLoaded $roCst16Atom pl) →
      (h_ro_cst8_48 : ctx ⊢ RODataAtomLoaded cst8_off48Atom pl) →
      (hven : AtomNoVeneers pl ($atom).id $callOffs) →
      (hven_pe : AtomNoVeneers pl mergePolyEncoderAtom.id polyEncoderCallOffs) →
      (hven_pd : AtomNoVeneers pl mergePolyDecoderAtom.id polyDecoderCallOffs) → $abiRet)
  else do
    let subAtom ← if k == 3 then `(ident| mergePolyDecoderAtom) else `(ident| mergePolyEncoderAtom)
    let subOffs ← if k == 3 then `(ident| polyDecoderCallOffs) else `(ident| polyEncoderCallOffs)
    `(term|
      (hvec_max : $vecMaxTy) →
      (hgrow_min : mode = .linear → 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots) →
      (hcan : mode = .canon → (mergeMsgCanon $mf $sc wt () msg bs 99).isSome = true) →
      (hcode : ctx ⊢ CodeAtomLoaded $atom pl) →
      (hcode_sub : ctx ⊢ CodeAtomLoaded $subAtom pl) →
      (hcode_auth : ctx ⊢ CodeAtomLoaded mergeAuthenticatorAtom pl) →
      (h_ro_cst16 : ctx ⊢ RODataAtomLoaded $roCst16Atom pl) →
      (h_ro_cst8_48 : ctx ⊢ RODataAtomLoaded cst8_off48Atom pl) →
      (hven : AtomNoVeneers pl ($atom).id $callOffs) →
      (hven_sub : AtomNoVeneers pl ($subAtom).id $subOffs) → $abiRet)
  let introTop ← match k with
    | 0 => `(tactic| intro hvec_max hgrow_min hcan hcode hcode_pe hcode_pd hcode_auth h_ro_cst16 h_ro_cst8_48 hven hven_pe hven_pd hven_auth)
    | 3 => `(tactic| intro hvec_max hgrow_min hcan hcode hcode_pd hcode_auth h_ro_cst16 h_ro_cst8_48 hven hven_pd hven_auth)
    | _ => `(tactic| intro hvec_max hgrow_min hcan hcode hcode_pe hcode_auth h_ro_cst16 h_ro_cst8_48 hven hven_pe hven_auth)
  let argCodePe ← if k == 3 then `(term| trivial) else `(term| hcode_pe)
  let argVenPe ← if k == 3 then `(term| trivial) else `(term| hven_pe)
  let argCodePd ← if k == 1 || k == 2 then `(term| trivial) else `(term| hcode_pd)
  let argVenPd ← if k == 1 || k == 2 then `(term| trivial) else `(term| hven_pd)
  `(
    private theorem $outerLoopName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
        {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs rest0 : List (BitVec 8)) (len : BitVec 64)
        (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}
        (hab0 : (ab 0).toNat + 64 ≤ 2 ^ 64) (hbs_max : bs.length ≤ deps.maxWireLen)
        (hgrow_min : mode = .linear → 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots)
        (hcode_pe : $codePeTy) (hcode_pd : $codePdTy)
        (hcode_auth : ctx ⊢ CodeAtomLoaded mergeAuthenticatorAtom pl)
        (h_ro_cst8_48 : ctx ⊢ RODataAtomLoaded cst8_off48Atom pl)
        (hven_pe : $venPeTy) (hven_pd : $venPdTy)
        (hven_auth : AtomNoVeneers pl mergeAuthenticatorAtom.id authenticatorCallOffs)
        (hdv0 : decodeVarint bs = .ok (len, rest0)) (hr0_sub : rest0 = bs.drop (bs.length - rest0.length))
        (hr0_le : rest0.length ≤ bs.length) (hlen_le : len.toNat ≤ rest0.length)
        (fuel : Nat) (curM : $M) (cur : List (BitVec 8)) (curPhys curSlots : Nat)
        (hfuel : cur.length ≤ fuel) (hcur_le : cur.length ≤ rest0.length)
        (hvec_cur : $vecOk curM cur.length deps.maxVecCap)
        (hloop_eq : mergeLoopBin $mf (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 98 =
          mergeLoopBin $mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 98)
        (hb : LoopBudgetU mode $mf $sc deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots
          3 physAvail slotsAvail () msg bs 99 () curM cur (rest0.length - len.toNat) 98 curPhys curSlots) :
        (ctx ∗ ptsTo (ab 0) .full (leBytes128 cst16Word) ∗ ptsToUninit (ab 0 + 16#64) 48 ∗ $Own block msgPtr .full curM ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
        $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
          .lengthDelimited 9 [.i64 slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)),
            .i64 bufPtrPtr, .i64 msgPtr, .i64 1#64, .i64 8#64] := by
      have hmax_lt := deps.h_maxWireLen_lt; have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
      have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds; have hstk := deps.baseCalleeStack_bounds
      have hchk_dv : ($cfgName pl ($mcsName deps)).checkCall (some 4) 1 2 (CallSig.c 1 2 deps.varintStack .sysv) false 0 0 = true :=
        checkCall_ofFn_c pl $machCFG $hints ($mcsName deps) 4 1 2 deps.varintStack
          (hstk := stackNeedU_varint_le deps 2 5600 144 (by decide) (by decide))
      revert curM cur curPhys curSlots hfuel hcur_le hvec_cur hloop_eq hb
      refine Nat.strongRecOn fuel fun fuel ih curM cur curPhys curSlots hfuel hcur_le hvec_cur hloop_eq hb => ?_
      have hcur_lt64 : cur.length < 2 ^ 64 := by omega
      have hlim_lt64 : rest0.length - len.toNat < 2 ^ 64 := by omega
      have hih_next : $outerIHName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab tailPost cur :=
        fun nm nc np ns hlt hle => ih nc.length (by omega) nm nc np ns (Nat.le_refl _) hle
      iStart as [#hctx hcst ha48 hmsg hcur hdata hh]
      pm_step_subcur bufPtrPtr, slicePtr, dataPtr, bs, cur, hcur
      wp_branch hls
      · have hle_lim := pm_ofNat_le_of_ls hcur_lt64 hlim_lt64 hls
        wp_steps; wp_branch hne
        · have hne_lim := pm_ofNat_ne_of_subPState hcur_lt64 hlim_lt64 hne
          obtain ⟨hlin, e, hmm, hp_e, hpa_rem, hs_e, hsa_rem⟩ := loopU_err_of_eof $hpre hdv0 hlen_le hle_lim hne_lim hloop_eq hb
          iMod (forget_subCursor_v2 bufPtrPtr slicePtr dataPtr bs cur) with [hcur] as [hbp' hsp']
          iDestruct (Entails.of_eq (uninit_48_for_err8 (ab 0 + 16#64))) with [ha48] as [ha8 ha40]
          pm144b_norm_err_addrs; wp_steps; wp_jump
          iApply ($err4cName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
            hlin .lengthDelimited curM 8 (by decide) [] (by decide) curPhys curSlots e hab0 hmm hp_e hs_e hpa_rem hsa_rem)
          dsimp only [List.length_nil, Nat.add_zero, Nat.sub_zero]; pm144b_norm_err_addrs; iFrame
          iApply (ptsTo_nil_intro _); iFrame
        · have heq_lim := pm_ofNat_eq_of_subPState hcur_lt64 hlim_lt64 hne
          have ⟨hmm, hpa_ok, hsa_ok⟩ := loopU_exit_ok $hpre hdv0 hlen_le heq_lim hloop_eq hb
          iDestruct (prostSubCursorOwn_finish_ok bufPtrPtr slicePtr dataPtr bs rest0 cur len.toNat hr0_sub hr0_le hlen_le heq_lim)
            with [hcur] as [%hfin hbuf_end]
          rw [← hfin] at hmm ⊢
          iApply ($okName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
            curM cur curPhys curSlots hmm hpa_ok hsa_ok); iFrame
      have hgt := pm_ofNat_gt_of_ls hcur_lt64 hlim_lt64 hls
      have ⟨hp_dv, hs_dv⟩ := loopBudgetU_varint_le deps hgt hb
      have hspec_dv := fnSpecAt_atom_add_zero (fnSpecAt_subDecodeVarint
        (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs cur curPhys curSlots (by omega)
          (AutoArm64W1S3Base.loopBudgetU_decode_varint_ok_or_lin hgt hb)))
      rw [show pl.atomAddr decodeVarintAtom.id + 0#64 = ($cfgName pl ($mcsName deps)).symAddr 4 from rfl] at hspec_dv
      pm_call_dv hctx, hspec_dv,
        (subDecodeVarintV2Spec heap block bufPtrPtr slicePtr dataPtr dq bs cur curPhys curSlots deps.varintPhys deps.varintSlots deps.varintStack),
        [hcur hdata hh], ⟨rfl, hp_dv, hs_dv⟩ => ret0 ret1 hpostDv
      rcases hdv_k : decodeVarint cur with edv | ⟨keyVal, rest⟩
      · dsimp only; iDestruct hpostDv as ⟨%pa', %sa', %hpe, hb', hs', hd', herr, hh'⟩
        obtain ⟨hlin, e, hmm, _, hpa_rem, _, hsa_rem⟩ := loopU_err_of_dk $hpre hdv0 hlen_le hgt
          (by simp [decodeKey, hdv_k, Bind.bind, Except.bind, Except.toOption]) hloop_eq hb
        wp_steps; wp_branch hbit
        · iApply ($err7cName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
            hlin .lengthDelimited curM ret1 0 (by decide) pa' sa' e hmm (by omega) (by omega)); iFrame
        · exfalso; simp [hpe.1] at hbit
      dsimp only; iDestruct hpostDv as ⟨%hpok, hcur, hdata, hh⟩
      have ⟨hlt_dv, _⟩ := decodeVarint_suffix hdv_k
      wp_steps; wp_branch hbit
      · exfalso; simp [hpok.1] at hbit
      rw [hpok.2]; wp_steps; wp_branch hhi
      · obtain ⟨hlin, e, hmm, hp_e, hpa_rem, hs_e, hsa_rem⟩ := loopU_err_of_dk $hpre hdv0 hlen_le hgt
          (decodeKey_err_of_hi32 hdv_k (bne_iff_ne.mp hhi)) hloop_eq hb
        iMod (forget_subCursor_v2 bufPtrPtr slicePtr dataPtr bs rest) with [hcur] as [hbp' hsp']
        iDestruct (Entails.of_eq (uninit_48_for_err16 (ab 0 + 16#64))) with [ha48] as [ha8 [ha8b ha32]]
        pm144b_norm_err_addrs; wp_steps; wp_jump
        iApply ($err4cName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
          hlin .lengthDelimited curM 4 (by decide) (leBytes64 keyVal) (by simp) curPhys curSlots e hab0 hmm hp_e hs_e hpa_rem hsa_rem)
        rw [length_leBytes64]; pm144b_norm_err_addrs; iFrame
      have hhi_eq : keyVal >>> 32 = 0#64 := bne_eq_false_iff_eq.mp hhi
      wp_steps; wp_branch hwt6
      · have hwt_ge : 6 ≤ (keyVal &&& 7#64).toNat := by
          have hcs : 6#64 ≤ (keyVal &&& 7#64) := by simpa using hwt6
          rw [BitVec.le_def] at hcs; exact hcs
        obtain ⟨hlin, e, hmm, hp_e, hpa_rem, hs_e, hsa_rem⟩ := loopU_err_of_dk $hpre hdv0 hlen_le hgt
          (decodeKey_err_of_wt_ge6 hdv_k hhi_eq (by omega)) hloop_eq hb
        subst hlin
        iMod (forget_subCursor_v2 bufPtrPtr slicePtr dataPtr bs rest) with [hcur] as [hbp' hsp']
        $wt6ErrTac:tactic
      have hwt_lt : (keyVal &&& 7#64).toNat < 6 := by
        have hcs : ¬ (6#64 ≤ (keyVal &&& 7#64)) := by simpa using hwt6
        rw [BitVec.le_def] at hcs; change ¬ (6 ≤ (keyVal &&& 7#64).toNat) at hcs; omega
      wp_steps; wp_branch htag0
      · obtain ⟨hlin, e, hmm, hp_e, hpa_rem, hs_e, hsa_rem⟩ := loopU_err_of_dk $hpre hdv0 hlen_le hgt
          (decodeKey_err_of_zero_tag hdv_k hhi_eq hwt_lt (by simpa using htag0)) hloop_eq hb
        iMod (forget_subCursor_v2 bufPtrPtr slicePtr dataPtr bs rest) with [hcur] as [hbp' hsp']
        iDestruct (Entails.of_eq (uninit_48_for_err8 (ab 0 + 16#64))) with [ha48] as [ha8 ha40]
        pm144b_norm_err_addrs; wp_steps; wp_jump
        iApply ($err4cName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
          hlin .lengthDelimited curM 5 (by decide) [] (by decide) curPhys curSlots e hab0 hmm hp_e hs_e hpa_rem hsa_rem)
        dsimp only [List.length_nil, Nat.add_zero, Nat.sub_zero]; pm144b_norm_err_addrs; iFrame
        iApply (ptsTo_nil_intro _); iFrame
      have htag_ne0 : keyVal.truncate 32 >>> 3 ≠ 0#32 := by simpa using htag0
      obtain ⟨wt_f, hwt_tr8, _, _, hdk⟩ := decodeKey_ok_of_checks hdv_k hhi_eq hwt_lt htag_ne0
      wp_steps; wp_branch ht1
      · have ht1_eq : keyVal.truncate 32 >>> 3 = 1#32 := pm_tag_eq (by simpa using ht1)
        iApply ($outTag1Name deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab
          hab0 hbs_max hcode_auth h_ro_cst8_48 hven_auth hdv0 hr0_le hlen_le curM cur rest curPhys curSlots keyVal wt_f
          hcur_le hvec_cur hgt hlt_dv hwt_tr8 hwt_lt (by rwa [← ht1_eq]) hloop_eq hb hih_next); iFrame
      · have ht1_ne : keyVal.truncate 32 >>> 3 ≠ 1#32 := pm_tag_ne (by simpa using ht1)
        $outerRestTac:tactic

    theorem $topName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
        {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (wt : WireType)
        (hbs_max : bs.length ≤ deps.maxWireLen) : $topSig := by
      $introTop:tactic
      have hmax_lt := deps.h_maxWireLen_lt; have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
      have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds; have hstk := deps.baseCalleeStack_bounds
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
      have hchk_dv : ($cfgName pl ($mcsName deps)).checkCall (some 4) 1 2 (CallSig.c 1 2 deps.varintStack .sysv) false 0 0 = true :=
        checkCall_ofFn_c pl $machCFG $hints ($mcsName deps) 4 1 2 deps.varintStack
          (hstk := stackNeedU_varint_le deps 2 5600 144 (by decide) (by decide))
      iStart as [#hctx ha64 hmsg hbuf hdata hh]
      iDestruct (Entails.of_eq (uninit_split_at (ab 0) 16 48 (by decide))) with [ha64] as [ha16 ha48]
      pm_entry_styleB $mf, msg, 99, 98,
        bufPtrPtr, slicePtr, dataPtr, bs, wt, wtVal, hwt_tr, (ab 0 + 16#64),
        [hctx ha48 hmsg hbuf hdata hh], $hpre, hcan, hphys, hslots, deps,
        (by
          have h := fnSpecAt_atom_add_zero (fnSpecAt_subDecodeVarint
            (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs bs physAvail slotsAvail hbs_max (entry_dv_ok_or_lin hcan)))
          rw [show pl.atomAddr decodeVarintAtom.id + 0#64 = ($cfgName pl ($mcsName deps)).symAddr 4 from rfl] at h; exact h),
        (subDecodeVarintV2Spec heap block bufPtrPtr slicePtr dataPtr dq bs bs physAvail slotsAvail deps.varintPhys deps.varintSlots deps.varintStack),
        flexToOwn := Entails.rfl,
        errRet := (fun hlin bp pa sa e hmm hpa hsa =>
          $err7Name deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
            hlin .lengthDelimited msg bp 1 (by decide) pa sa e hmm hpa hsa),
        errStore := (fun hlin wt' k hk tbs ht e hmm hp hs hpa hsa =>
          $err4Name deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
            hlin wt' msg k hk tbs ht physAvail slotsAvail e hab0 hmm hp hs hpa hsa),
        errFrom := (fun hlin wt' k hk tbs ht e hmm hp hs hpa hsa =>
          $err6Name deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
            hlin wt' msg k hk tbs ht physAvail slotsAvail e hab0 hmm hp hs hpa hsa)
        => len rest0 hdv0 hlt0 hr0_sub hr0_lt64 hlen_le hb0 hcur
      have hro16 := Entails.trans h_ro_cst16 (ro_cst16_ptsTo $roCst16Atom pl)
      rw [show pl.atomAddr ($roCst16Atom).id + 0#64 = ($cfgName pl ($mcsName deps)).symAddr $roSym from rfl] at hro16
      dsimp only [$cfgName:term, CallCfg.ofFn, VDec.V2.symAddrOfSigs] at hro16
      iDestruct (hro16) with [#hctx] as #hro16_p
      wp_steps; wp_jump
      iDestruct (Entails.of_eq (by rw [AtomSep.word128OfBytesLE_leBytes128] :
        ptsTo (ab 0) .full (leBytes128 (word128OfBytesLE (leBytes128 cst16Word) 0)) =
        ptsTo (ab 0) .full (leBytes128 cst16Word))) with [ha16] as hc16
      iApply ($outerLoopName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab
        hab0 hbs_max hgrow_min $argCodePe $argCodePd hcode_auth h_ro_cst8_48 $argVenPe $argVenPd hven_auth
        hdv0 hr0_sub (Nat.le_of_lt hlt0) hlen_le rest0.length msg rest0 physAvail slotsAvail
        (Nat.le_refl _) (Nat.le_refl _) (by (try dsimp only at hvec_max ⊢); omega) rfl hb0)
      iFrame
  )

/-! ## 3. `Chunked.HeaderSent` (`HS`) -/

def_v2_144b_base 0 hsCfg hsMcs HsWp HsOuterIH HsInIH
  hs_err7 hs_err7c hs_ok hs_err6 hs_err6c hs_err4 hs_err4c hs_outPush hs_outPushUc hs_inFrom hs_inStore hs_inPush
  spqrMergeChHdrSentMachCFG spqrMergeChHdrSentHints spqrMergeChHdrSentIR
def_v2_144b_poly 0 hsCfg hsMcs HsWp HsOuterIH hs_out_pe hs_outPush
  spqrMergeChHdrSentMachCFG spqrMergeChHdrSentHints
def_v2_144b_poly 1 hsCfg hsMcs HsWp HsOuterIH hs_out_pd hs_outPush
  spqrMergeChHdrSentMachCFG spqrMergeChHdrSentHints
def_v2_144b_in_epoch 0 hsCfg hsMcs HsWp HsInIH hs_in_epoch hs_inPush
  spqrMergeChHdrSentMachCFG spqrMergeChHdrSentHints
def_v2_144b_in_auth 0 hsCfg hsMcs HsWp HsInIH hs_in_auth hs_inPush
  spqrMergeChHdrSentMachCFG spqrMergeChHdrSentHints
def_v2_144b_in_bytes 0 hsCfg hsMcs HsWp HsInIH hs_in_dk hs_inPush
  spqrMergeChHdrSentMachCFG spqrMergeChHdrSentHints
private theorem hs_in_b2_unused : True := trivial
private theorem hs_in_b3_unused : True := trivial
def_v2_144b_inner 0 hsCfg hsMcs HsWp HsOuterIH HsInIH hs_in_epoch hs_in_auth hs_in_dk hs_in_b2_unused hs_in_b3_unused hs_inner_loop
  hs_outPushUc hs_inStore spqrMergeChHdrSentMachCFG spqrMergeChHdrSentHints
def_v2_144b_out_tag1 0 hsCfg hsMcs HsWp HsOuterIH hs_inner_loop hs_out_tag1
  hs_outPushUc hs_inFrom hs_inStore spqrMergeChHdrSentMachCFG spqrMergeChHdrSentHints
def_v2_144b_outer_top 0 merge_chunked_header_sent_unified_atom_ok
  hsCfg hsMcs HsWp HsOuterIH hs_out_tag1 hs_out_pe hs_out_pd hs_outer_loop
  hs_err7 hs_err7c hs_ok hs_err6 hs_err6c hs_err4 hs_err4c
  spqrMergeChHdrSentMachCFG spqrMergeChHdrSentHints spqrMergeChHdrSentIR spqrMergeChHdrSent_decompiled
  mergeChunkedHeaderSentAtom chunkedHeaderSentCallOffs cst16_off10Atom

/-! ## 4. `Chunked.EkReceivedCt1Sampled` (`ERCS`) -/

def_v2_144b_base 1 ercsCfg ercsMcs ErcsWp ErcsOuterIH ErcsInIH
  ercs_err7 ercs_err7c ercs_ok ercs_err6 ercs_err6c ercs_err4 ercs_err4c ercs_outPush ercs_outPushUc ercs_inFrom ercs_inStore ercs_inPush
  spqrMergeChEkRecvCt1SampMachCFG spqrMergeChEkRecvCt1SampHints spqrMergeChEkRecvCt1SampIR
def_v2_144b_poly 2 ercsCfg ercsMcs ErcsWp ErcsOuterIH ercs_out_pe ercs_outPush
  spqrMergeChEkRecvCt1SampMachCFG spqrMergeChEkRecvCt1SampHints
private theorem ercs_out_pd_unused : True := trivial
def_v2_144b_in_epoch 1 ercsCfg ercsMcs ErcsWp ErcsInIH ercs_in_epoch ercs_inPush
  spqrMergeChEkRecvCt1SampMachCFG spqrMergeChEkRecvCt1SampHints
def_v2_144b_in_auth 1 ercsCfg ercsMcs ErcsWp ErcsInIH ercs_in_auth ercs_inPush
  spqrMergeChEkRecvCt1SampMachCFG spqrMergeChEkRecvCt1SampHints
def_v2_144b_in_bytes 1 ercsCfg ercsMcs ErcsWp ErcsInIH ercs_in_es ercs_inPush
  spqrMergeChEkRecvCt1SampMachCFG spqrMergeChEkRecvCt1SampHints
def_v2_144b_in_bytes 2 ercsCfg ercsMcs ErcsWp ErcsInIH ercs_in_ek ercs_inPush
  spqrMergeChEkRecvCt1SampMachCFG spqrMergeChEkRecvCt1SampHints
def_v2_144b_in_bytes 3 ercsCfg ercsMcs ErcsWp ErcsInIH ercs_in_ct1 ercs_inPush
  spqrMergeChEkRecvCt1SampMachCFG spqrMergeChEkRecvCt1SampHints
def_v2_144b_inner 1 ercsCfg ercsMcs ErcsWp ErcsOuterIH ErcsInIH ercs_in_epoch ercs_in_auth ercs_in_es ercs_in_ek ercs_in_ct1 ercs_inner_loop
  ercs_outPushUc ercs_inStore spqrMergeChEkRecvCt1SampMachCFG spqrMergeChEkRecvCt1SampHints
def_v2_144b_out_tag1 1 ercsCfg ercsMcs ErcsWp ErcsOuterIH ercs_inner_loop ercs_out_tag1
  ercs_outPushUc ercs_inFrom ercs_inStore spqrMergeChEkRecvCt1SampMachCFG spqrMergeChEkRecvCt1SampHints
def_v2_144b_outer_top 1 merge_chunked_ek_received_ct1_sampled_unified_atom_ok
  ercsCfg ercsMcs ErcsWp ErcsOuterIH ercs_out_tag1 ercs_out_pe ercs_out_pd_unused ercs_outer_loop
  ercs_err7 ercs_err7c ercs_ok ercs_err6 ercs_err6c ercs_err4 ercs_err4c
  spqrMergeChEkRecvCt1SampMachCFG spqrMergeChEkRecvCt1SampHints spqrMergeChEkRecvCt1SampIR spqrMergeChEkRecvCt1Samp_decompiled
  mergeChunkedEkRecvCt1SampledAtom chunkedEkRecvCt1SampledCallOffs cst16_off70Atom

/-! ## 5. `Chunked.KeysSampled` (`KS`) -/

def_v2_144b_base 2 ksCfg ksMcs KsWp KsOuterIH KsInIH
  ks_err7 ks_err7c ks_ok ks_err6 ks_err6c ks_err4 ks_err4c ks_outPush ks_outPushUc ks_inFrom ks_inStore ks_inPush
  spqrMergeChKeysSampMachCFG spqrMergeChKeysSampHints spqrMergeChKeysSampIR
def_v2_144b_poly 3 ksCfg ksMcs KsWp KsOuterIH ks_out_pe ks_outPush
  spqrMergeChKeysSampMachCFG spqrMergeChKeysSampHints
private theorem ks_out_pd_unused : True := trivial
def_v2_144b_in_epoch 2 ksCfg ksMcs KsWp KsInIH ks_in_epoch ks_inPush
  spqrMergeChKeysSampMachCFG spqrMergeChKeysSampHints
def_v2_144b_in_auth 2 ksCfg ksMcs KsWp KsInIH ks_in_auth ks_inPush
  spqrMergeChKeysSampMachCFG spqrMergeChKeysSampHints
def_v2_144b_in_bytes 4 ksCfg ksMcs KsWp KsInIH ks_in_ek ks_inPush
  spqrMergeChKeysSampMachCFG spqrMergeChKeysSampHints
def_v2_144b_in_bytes 5 ksCfg ksMcs KsWp KsInIH ks_in_dk ks_inPush
  spqrMergeChKeysSampMachCFG spqrMergeChKeysSampHints
private theorem ks_in_b3_unused : True := trivial
def_v2_144b_inner 2 ksCfg ksMcs KsWp KsOuterIH KsInIH ks_in_epoch ks_in_auth ks_in_ek ks_in_dk ks_in_b3_unused ks_inner_loop
  ks_outPushUc ks_inStore spqrMergeChKeysSampMachCFG spqrMergeChKeysSampHints
def_v2_144b_out_tag1 2 ksCfg ksMcs KsWp KsOuterIH ks_inner_loop ks_out_tag1
  ks_outPushUc ks_inFrom ks_inStore spqrMergeChKeysSampMachCFG spqrMergeChKeysSampHints
def_v2_144b_outer_top 2 merge_chunked_keys_sampled_unified_atom_ok
  ksCfg ksMcs KsWp KsOuterIH ks_out_tag1 ks_out_pe ks_out_pd_unused ks_outer_loop
  ks_err7 ks_err7c ks_ok ks_err6 ks_err6c ks_err4 ks_err4c
  spqrMergeChKeysSampMachCFG spqrMergeChKeysSampHints spqrMergeChKeysSampIR spqrMergeChKeysSamp_decompiled
  mergeChunkedKeysSampledAtom chunkedKeysSampledCallOffs cst16_off30Atom

/-! ## 6. `Chunked.HeaderReceived` (`HR`) -/

def_v2_144b_base 3 hrCfg hrMcs HrWp HrOuterIH HrInIH
  hr_err7 hr_err7c hr_ok hr_err6 hr_err6c hr_err4 hr_err4c hr_outPush hr_outPushUc hr_inFrom hr_inStore hr_inPush
  spqrMergeChHdrRecvMachCFG spqrMergeChHdrRecvHints spqrMergeChHdrRecvIR
def_v2_144b_poly 4 hrCfg hrMcs HrWp HrOuterIH hr_out_pd hr_outPush
  spqrMergeChHdrRecvMachCFG spqrMergeChHdrRecvHints
private theorem hr_out_pe_unused : True := trivial
def_v2_144b_in_epoch 3 hrCfg hrMcs HrWp HrInIH hr_in_epoch hr_inPush
  spqrMergeChHdrRecvMachCFG spqrMergeChHdrRecvHints
def_v2_144b_in_auth 3 hrCfg hrMcs HrWp HrInIH hr_in_auth hr_inPush
  spqrMergeChHdrRecvMachCFG spqrMergeChHdrRecvHints
def_v2_144b_in_bytes 6 hrCfg hrMcs HrWp HrInIH hr_in_hdr hr_inPush
  spqrMergeChHdrRecvMachCFG spqrMergeChHdrRecvHints
private theorem hr_in_b2_unused : True := trivial
private theorem hr_in_b3_unused : True := trivial
def_v2_144b_inner 3 hrCfg hrMcs HrWp HrOuterIH HrInIH hr_in_epoch hr_in_auth hr_in_hdr hr_in_b2_unused hr_in_b3_unused hr_inner_loop
  hr_outPushUc hr_inStore spqrMergeChHdrRecvMachCFG spqrMergeChHdrRecvHints
def_v2_144b_out_tag1 3 hrCfg hrMcs HrWp HrOuterIH hr_inner_loop hr_out_tag1
  hr_outPushUc hr_inFrom hr_inStore spqrMergeChHdrRecvMachCFG spqrMergeChHdrRecvHints
def_v2_144b_outer_top 3 merge_chunked_header_received_unified_atom_ok
  hrCfg hrMcs HrWp HrOuterIH hr_out_tag1 hr_out_pd hr_out_pe_unused hr_outer_loop
  hr_err7 hr_err7c hr_ok hr_err6 hr_err6c hr_err4 hr_err4c
  spqrMergeChHdrRecvMachCFG spqrMergeChHdrRecvHints spqrMergeChHdrRecvIR spqrMergeChHdrRecv_decompiled
  mergeChunkedHeaderReceivedAtom chunkedHeaderReceivedCallOffs cst16_off40Atom

end LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedInlined144A
