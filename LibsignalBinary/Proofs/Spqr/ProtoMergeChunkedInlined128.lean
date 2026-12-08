/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergePolyDec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergePolyEnc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoProtoChunkedEngine -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import ProofLib.IPM
import LibsignalBinary.Proofs.SpqrV1.Prost.MessageMerge.Append
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs
import LibsignalBinary.Proofs.Spqr.ProtoMergeLoop
import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedCSBase
import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit
import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Chunked
import LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs
import GeneratedLean.VDec.SpqrMergeChKeysUnsampDecomp
import GeneratedLean.VDec.SpqrMergeChNoHdrRecvDecomp
import GeneratedLean.VDec.SpqrMergeChCt2SampDecomp

/-!
# SPQR v1.6.0 Inlined-128 `chunked::*` `prost::encoding::message::merge` Proofs (`ProtoMergeChunkedInlined128`, V2)

Unified `.linear`/`.canon` `0-sorry` `AbiCallOk` contracts (`depth = 99`, `maxStack = 3`,
`deps.stackNeedU 2 5600`) for all three Archetype-IIb 128-byte-frame inlined-`Unchunked` merge atoms:
- `mergeChunkedKeysUnsampledAtom` (`merge_chunked_keys_unsampled_unified_atom_ok`)
- `mergeChunkedNoHeaderReceivedAtom` (`merge_chunked_no_header_received_unified_atom_ok`)
- `mergeChunkedCt2SampledAtom` (`merge_chunked_ct2_sampled_unified_atom_ok`)
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedInlined128

open Arm64 (ConditionHolds CondCode leBytes32 leBytes64)
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU64 ptsToU32 ptsToU8 ptsToUninit
  ptsTo_append ptsTo_uninit_of_full length_leBytes64)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ABI.V2 (CallSig)
open VDec.IR (Val AllocaId)
open VDec.V2 (CallCfg wpBlock)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator PolynomialDecoder PolynomialEncoder
  pbToProtoPolyDecoder pbToProtoPolyEncoder V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr decodeVarint decodeKey
  skipField mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (ProtoPrefixStep mergeLoopBin mergeMessageBin
  protoPrefixStep_unchunked_keysUnsampled_mergeField protoPrefixStep_chunked_keysUnsampled_mergeField
  protoPrefixStep_unchunked_noHeaderReceived_mergeField protoPrefixStep_chunked_noHeaderReceived_mergeField
  protoPrefixStep_unchunked_ct2Sent_mergeField protoPrefixStep_chunked_ct2Sampled_mergeField)
open LibsignalBinary.Proofs.Wire.Prost (ProstStackEntry)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord
  SpqrByteVecOwn SpqrNestedByteVecOwn ProtoAuthenticatorOwn ProtoPolyDecoderOwn ProtoPolyEncoderOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (nicheMinus2Word OptProtoAuthenticatorOwn
  PolynomialDecoderPBOwn OptPolyDecoderPBOwn PolynomialEncoderPBOwn OptPolyEncoderPBOwn
  UnchunkedKeysUnsampledPBOwn OptUnchunkedKeysUnsampledPBOwn ChunkedKeysUnsampledPBOwn
  UnchunkedNoHeaderReceivedPBOwn OptUnchunkedNoHeaderReceivedPBOwn ChunkedNoHeaderReceivedPBOwn
  UnchunkedCt2SentPBOwn OptUnchunkedCt2SentPBOwn ChunkedCt2SampledPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn ProstDecodeErrOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (decodeVarintAtom skipFieldAtom
  mergeAuthenticatorAtom mergePolyDecoderAtom mergePolyEncoderAtom
  mergeChunkedKeysUnsampledAtom mergeChunkedNoHeaderReceivedAtom mergeChunkedCt2SampledAtom
  decodeVarint_suffix skipField_suffix mergeMessage_suffix
  decodeKey_err_of_hi32 decodeKey_err_of_wt_ge6 decodeKey_err_of_zero_tag decodeKey_ok_of_checks
  ProstSubCursorOwn prostDecodeErrOwn_mono mergePhysNeed mergeSlotsNeed
  prostErrStepPhys prostErrStepSlots)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (AtomNoVeneers
  mergeMessage_of_bin_none mergeMessage_of_bin_some prostSubCursorOwn_finish_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLoop (mergeUint64_ne mergeUint64_err mergeUint64_ok
  mergeOptMessage_err mergeOptMessage_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch (authenticatorCallOffs
  merge_authenticator_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyDec (polyDecoderCallOffs polyDec_mergeMessage_pts_le
  merge_polynomial_decoder_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyEnc (polyEncoderCallOffs polyEnc_mergeMessage_pts_polys_le
  merge_polynomial_encoder_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedCSBase (sub_msg_err_rem
  SpqrByteVecCapRest spqrByteVecOwn_open spqrByteVecOwn_close
  SpqrNestedByteVecCapRest spqrNestedByteVecOwn_open spqrNestedByteVecOwn_close
  bv64_add_nat_add add_flags_niche_eq pm_wt_tr32_tr8 dv_ok_or_lin_of_canon
  pm_wt_ne2_of_sub64 pm_wt_eq2_of_sub64 pm_wt_ne0_of_nz64 pm_wt_eq0_of_zr64
  join_pair64_at protoAuth_open_cap polyDecPBOwn_open_cap polyEncPBOwn_open_cap
  inner_exit_ok_gen inner_err_budget_from_cur inner_err3_budget_from_cur
  inner_varint_err_budget inner_auth_err_budget)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (optDecMax optEncMax)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeMsgCanon
  msgPhysNeedU msgSlotsNeedU LoopBudgetU prostMessageMergeUnifiedSpec
  AuthFlexOwn PolyDecFlexOwn PolyEncFlexOwn SpqrProtoCodecDepsU
  err_from_uninit_u_ok err_push_wrap_u_ok sub_decode_varint_u_ok
  sub_skip_field_u_ok sub_message_merge_u_ok
  loopBudgetU_has_step_lin loopU_err_of_eof loopU_exit_ok loopU_err_of_dk loopU_err_of_field
  loopU_ok_of_field loopU_step_not_canon)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (
  stackNeedU_varint_le stackNeedU_sub_le loopBudgetU_varint_le entry_dv_ok_or_lin
  authStepCanon polyDecStepCanon polyEncStepCanon
  ucKeysUnsampledStepCanon chunkedKUStepCanon
  ucNoHeaderRecvStepCanon chunkedNHRStepCanon
  ucCt2SentStepCanon chunkedC2SStepCanon)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit (
  sub_msg_need_le_u sub_msg_ok_loopU authFlexOwn_default_of_stps)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Chunked (InnerBudgetU
  polyDecFlexOwn_default_of_stps polyEncFlexOwn_default_of_stps
  inner_none_of_field_err_gen inner_none_of_dk_err_gen inner_none_of_eof_gen
  inner_has_step_lin innerBudgetU_varint_le innerBudgetU_err_of_none
  innerBudgetU_step_not_canon innerBudgetU_step_ok
  innerBudgetU_sub_msg_budget innerBudgetU_exit_loopU innerBudgetU_init)
open LibsignalBinary.Proofs.Spqr.AutoProtoChunkedEngine (
  chunkedKeysUnsampledCallOffs chunkedNoHeaderReceivedCallOffs chunkedCt2SampledCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs (
  pmPost pm_ret_ok pm_ret_err pm_errKind_tail_ok pm_err_ptr_ne_zero
  pm_tag_eq pm_tag_ne pm_tag_trunc32_zext64 pm_le_of_sub_cs pm_lt_of_not_cs pm_sub_len_eq
  pm_ofNat_le_of_ls pm_ofNat_gt_of_ls pm_ofNat_eq_of_subPState pm_ofNat_ne_of_subPState pm_join2_b8
  checkCall_ofFn_c liftFn_prostMerge_abiCallOk fnSpecAt_atom_add_zero
  fnSpecAt_errFromUninit fnSpecAt_errPushWrap fnSpecAt_subDecodeVarint
  fnSpecAt_subSkipField fnSpecAt_subMessageMerge
  prostErrFromUninitV2Spec prostErrPushWrapV2Spec subDecodeVarintV2Spec
  subSkipFieldV2Spec subMessageMergeV2Spec
  ptsTo_nil_intro uninit_split_at uninit_split_8 uninit_48_for_err8 uninit_48_for_err10 uninit_48_for_err16
  forget_subCursor_v2 ptsToU64_to_raw raw_to_ptsToU64 raw_to_ptsToU32)
open LibsignalBinary.Generated.Spqr (cst8_off48Atom)
open GeneratedLean.VDec.SpqrMergeChKeysUnsampDecomp (
  spqrMergeChKeysUnsampMachCFG spqrMergeChKeysUnsampHints spqrMergeChKeysUnsampIR spqrMergeChKeysUnsamp_decompiled)
open GeneratedLean.VDec.SpqrMergeChNoHdrRecvDecomp (
  spqrMergeChNoHdrRecvMachCFG spqrMergeChNoHdrRecvHints spqrMergeChNoHdrRecvIR spqrMergeChNoHdrRecv_decompiled)
open GeneratedLean.VDec.SpqrMergeChCt2SampDecomp (
  spqrMergeChCt2SampMachCFG spqrMergeChCt2SampHints spqrMergeChCt2SampIR spqrMergeChCt2Samp_decompiled)

/-! ## 1. Inlined-128 Specific Niche & Layout Helpers -/

private theorem add2_flags_ne_of_cap (cap : Nat) (hcap : cap < 2 ^ 63) :
    ConditionHolds .NE (AtomSep.addPState (BitVec.ofNat 64 cap) 2#64) = true := by
  simp only [ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry,
    Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', beq_eq_false_iff_ne]
  intro h0
  have hto := congrArg BitVec.toNat h0
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat] at hto
  omega

private theorem add2_flags_ne_of_minus1 :
    ConditionHolds .NE (AtomSep.addPState vecNoneNicheWord 2#64) = true := by decide

private theorem uc56_none_to_init_slots (p ep : BitVec 64) (hep : p + 0x30#64 = ep)
    (tail : List (BitVec 8)) (ht : tail.length = 48) :
    (ptsTo p .full (leBytes64 nicheMinus2Word) ∗ ptsTo (p + 8#64) .full tail) ⊢
      |==> (ptsToUninit p 8 ∗ ptsTo (p + 8#64) .full (tail.take 40) ∗ ptsToUninit ep 8) := by
  subst hep
  have ht40 : (tail.take 40).length = 40 := by simp [ht]
  have ht8 : (tail.drop 40).length = 8 := by simp [ht]
  have hsp := ptsTo_append (addr := p + 8#64) (dq := .full)
    (bs1 := tail.take 40) (bs2 := tail.drop 40) (by rw [ht40, ht8]; decide)
  rw [List.take_append_drop, ht40, show (p + 8#64) + 40#64 = p + 0x30#64 by rw [BitVec.add_assoc]; rfl] at hsp
  have hu0 : ptsTo p .full (leBytes64 nicheMinus2Word) ⊢ |==> ptsToUninit p 8 := by
    simpa [length_leBytes64] using ptsTo_uninit_of_full p (leBytes64 nicheMinus2Word)
  have hu30 : ptsTo (p + 0x30#64) .full (tail.drop 40) ⊢ |==> ptsToUninit (p + 0x30#64) 8 := by
    simpa [ht8] using ptsTo_uninit_of_full (p + 0x30#64) (tail.drop 40)
  iStart as [h0 htl]
  iDestruct (Entails.of_eq hsp) with [htl] as [h40 h8]
  iMod (hu0) with [h0] as u0
  iMod (hu30) with [h8] as u30
  iFrame

private theorem optAuth_open_word0_ne_minus2 (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (opt : Option ProtoAuthenticator) :
    OptProtoAuthenticatorOwn block p .full opt ⊢
      ∃ₛ w : BitVec 64, ∃ₛ R : SepProp,
        ⌜ConditionHolds .NE (AtomSep.addPState w 2#64) = true ∧
          ((ptsTo p .full (leBytes64 w) ∗ R) ⊢ OptProtoAuthenticatorOwn block p .full opt)⌝ ∗
        ptsTo p .full (leBytes64 w) ∗ R := by
  rcases opt with _ | a
  · iStart as h
    unfold OptProtoAuthenticatorOwn; dsimp only
    iDestruct h as ⟨%tail, %ht, hniche, htail⟩
    iDestruct (ptsToU64_to_raw p vecNoneNicheWord) with [hniche] as h0
    iExists vecNoneNicheWord; iExists (ptsTo (p + 8#64) .full tail)
    iSplit
    · exact ⟨add2_flags_ne_of_minus1, by
        iStart as [hw htl]
        iDestruct (raw_to_ptsToU64 p vecNoneNicheWord) with [hw] as hu
        iExists tail; iSplit; · exact ht
        · iFrame⟩
    · iFrame
  · iStart as h
    unfold OptProtoAuthenticatorOwn ProtoAuthenticatorOwn; dsimp only
    iDestruct h as ⟨%hb, hchain, hkey⟩
    iDestruct (spqrByteVecOwn_open block p a.rootKey) with [hchain] as ⟨%cap, %bptr, %hcap, hcap_u, hrest⟩
    iDestruct (ptsToU64_to_raw p (BitVec.ofNat 64 cap)) with [hcap_u] as h0
    iExists (BitVec.ofNat 64 cap)
    iExists (SpqrByteVecCapRest block p a.rootKey cap bptr ∗ SpqrByteVecOwn block (p + 0x18#64) .full a.macKey)
    iSplit
    · exact ⟨add2_flags_ne_of_cap cap hcap, by
        iStart as [hw [hr hk]]
        iDestruct (raw_to_ptsToU64 p (BitVec.ofNat 64 cap)) with [hw] as hu
        iDestruct (spqrByteVecOwn_close block p a.rootKey cap bptr hcap) with [hu hr] as hc
        iSplit; · exact hb
        · iFrame⟩
    · iFrame

private theorem optAuth_none_to_uninit_v2 (p0 p1 p2 : BitVec 64)
    (h1 : p0 + 0x10#64 = p1) (h2 : p0 + 0x20#64 = p2)
    (tail : List (BitVec 8)) (ht : tail.length = 40) :
    (ptsTo p0 .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (p0 + 8#64) .full tail) ⊢
      |==> (ptsToUninit p0 16 ∗ ptsToUninit p1 16 ∗ ptsToUninit p2 16) := by
  subst h1; subst h2
  have hu0 : ptsTo p0 .full (leBytes64 vecNoneNicheWord) ⊢ |==> ptsToUninit p0 8 := by
    simpa [length_leBytes64] using ptsTo_uninit_of_full p0 (leBytes64 vecNoneNicheWord)
  have hu40 : ptsTo (p0 + 8#64) .full tail ⊢ |==> ptsToUninit (p0 + 8#64) 40 := by
    simpa [ht] using ptsTo_uninit_of_full (p0 + 8#64) tail
  have hsp : ptsToUninit p0 48 = (ptsToUninit p0 16 ∗ ptsToUninit (p0 + 0x10#64) 16 ∗ ptsToUninit (p0 + 0x20#64) 16) := by
    rw [uninit_split_at p0 32 16 (by decide), uninit_split_at p0 16 16 (by decide)]
    simp only [AtomSep.sepConj_assoc]
  iStart as [h0 htl]; iMod (hu0) with [h0] as u0; iMod (hu40) with [htl] as u40
  have h48 : (ptsToUninit p0 8 ∗ ptsToUninit (p0 + 8#64) 40) = ptsToUninit p0 48 :=
    (uninit_split_at p0 8 40 (by decide)).symm
  rw [← hsp, ← h48]; iFrame

private theorem authFlexOwn_of_v2_stps (fresh : Bool) (block : BitVec 64 → Nat → SepProp)
    (p0 p1 p2 q0 q1 q2 : BitVec 64)
    (h1 : p0 + 0x10#64 = p1) (h2 : p0 + 0x20#64 = p2)
    (hq0 : p0 + 8#64 = q0) (hq1 : p1 + 8#64 = q1) (hq2 : p2 + 8#64 = q2)
    (hb : p0.toNat + 0x30 ≤ 2 ^ 64) :
    (ptsTo p0 .full (leBytes64 0#64) ∗ ptsTo q0 .full (leBytes64 1#64) ∗
     ptsTo p1 .full (leBytes64 0#64) ∗ ptsTo q1 .full (leBytes64 0#64) ∗
     ptsTo p2 .full (leBytes64 1#64) ∗ ptsTo q2 .full (leBytes64 0#64)) ⊢
      AuthFlexOwn (fresh, fresh) block p0 default := by
  subst h1; subst h2
  have hdef := authFlexOwn_default_of_stps fresh block p0 hb
  iStart as [a0 a1 a2 a3 a4 a5]
  iDestruct (join_pair64_at hq0 0#64 1#64) with [a0 a1] as p0'
  iDestruct (join_pair64_at hq1 0#64 0#64) with [a2 a3] as p1'
  iDestruct (join_pair64_at hq2 1#64 0#64) with [a4 a5] as p2'
  iApply (hdef); iFrame

private theorem optPolyDec_none_to_uninit_0 (p : BitVec 64) (tail : List (BitVec 8)) (ht : tail.length = 32) :
    (ptsTo p .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (p + 8#64) .full tail) ⊢
      |==> (ptsToUninit p 16 ∗ ptsToUninit (p + 0x10#64) 16 ∗
        ptsToUninit (p + 0x20#64) 1 ∗ ptsTo (p + 0x21#64) .full (tail.drop 25)) := by
  have ht25 : (tail.take 25).length = 25 := by simp [ht]
  have ht7 : (tail.drop 25).length = 7 := by simp [ht]
  have hsp := ptsTo_append (addr := p + 8#64) (dq := .full)
    (bs1 := tail.take 25) (bs2 := tail.drop 25) (by rw [ht25, ht7]; decide)
  rw [List.take_append_drop, ht25, show (p + 8#64) + 25#64 = p + 0x21#64 by rw [BitVec.add_assoc]; rfl] at hsp
  have hu0 : ptsTo p .full (leBytes64 vecNoneNicheWord) ⊢ |==> ptsToUninit p 8 := by
    simpa [length_leBytes64] using ptsTo_uninit_of_full p (leBytes64 vecNoneNicheWord)
  have hu25 : ptsTo (p + 8#64) .full (tail.take 25) ⊢ |==> ptsToUninit (p + 8#64) 25 := by
    simpa [ht25] using ptsTo_uninit_of_full (p + 8#64) (tail.take 25)
  have hsp33 : ptsToUninit p 33 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 0x10#64) 16 ∗ ptsToUninit (p + 0x20#64) 1) := by
    rw [uninit_split_at p 32 1 (by decide), uninit_split_at p 16 16 (by decide)]
    simp only [AtomSep.sepConj_assoc]
  have h33 : (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 25) = ptsToUninit p 33 :=
    (uninit_split_at p 8 25 (by decide)).symm
  iStart as [h0 htl]; iDestruct (Entails.of_eq hsp) with [htl] as [h25 h7]
  iMod (hu0) with [h0] as u0; iMod (hu25) with [h25] as u25
  iDestruct (Entails.of_eq (h33.trans hsp33)) with [u0 u25] as [u16 [u10 u20]]; iFrame

private theorem polyDecFlexOwn_of_v2_stps_0 (exact : Bool) (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (pad7 : List (BitVec 8)) (hb : p.toNat + 0x28 ≤ 2 ^ 64) (hp : pad7.length = 7) :
    (ptsTo p .full (leBytes64 0#64) ∗ ptsTo (p + 8#64) .full (leBytes64 8#64) ∗
     ptsTo (p + 0x10#64) .full (leBytes64 0#64) ∗ ptsTo (p + 0x18#64) .full (leBytes64 0#64) ∗
     ptsTo (p + 0x20#64) .full [0#8] ∗ ptsTo (p + 0x21#64) .full pad7) ⊢
      PolyDecFlexOwn exact block p default := by
  have hdef := polyDecFlexOwn_default_of_stps exact block p pad7 hb hp
  iStart as [a0 a1 a2 a3 a4 a5]
  iDestruct (join_pair64_at rfl 0#64 8#64) with [a0 a1] as p0
  iDestruct (join_pair64_at (by rw [BitVec.add_assoc]; rfl : (p + 0x10#64) + 8#64 = p + 0x18#64) 0#64 0#64) with [a2 a3] as p1
  iApply (hdef); iFrame

private theorem optPolyEnc_none_to_uninit_0 (p : BitVec 64) (tail : List (BitVec 8)) (ht : tail.length = 48) :
    (ptsTo p .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (p + 8#64) .full tail) ⊢
      |==> (ptsToUninit p 16 ∗ ptsToUninit (p + 0x10#64) 16 ∗
        ptsToUninit (p + 0x20#64) 16 ∗ ptsToUninit (p + 0x30#64) 4 ∗
        ptsTo (p + 0x34#64) .full (tail.drop 44)) := by
  have ht44 : (tail.take 44).length = 44 := by simp [ht]
  have ht4 : (tail.drop 44).length = 4 := by simp [ht]
  have hsp := ptsTo_append (addr := p + 8#64) (dq := .full)
    (bs1 := tail.take 44) (bs2 := tail.drop 44) (by rw [ht44, ht4]; decide)
  rw [List.take_append_drop, ht44, show (p + 8#64) + 44#64 = p + 0x34#64 by rw [BitVec.add_assoc]; rfl] at hsp
  have hu0 : ptsTo p .full (leBytes64 vecNoneNicheWord) ⊢ |==> ptsToUninit p 8 := by
    simpa [length_leBytes64] using ptsTo_uninit_of_full p (leBytes64 vecNoneNicheWord)
  have hu44 : ptsTo (p + 8#64) .full (tail.take 44) ⊢ |==> ptsToUninit (p + 8#64) 44 := by
    simpa [ht44] using ptsTo_uninit_of_full (p + 8#64) (tail.take 44)
  have hsp52 : ptsToUninit p 52 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 0x10#64) 16 ∗
       ptsToUninit (p + 0x20#64) 16 ∗ ptsToUninit (p + 0x30#64) 4) := by
    rw [uninit_split_at p 48 4 (by decide), uninit_split_at p 32 16 (by decide),
        uninit_split_at p 16 16 (by decide)]
    simp only [AtomSep.sepConj_assoc]
  have h52 : (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 44) = ptsToUninit p 52 :=
    (uninit_split_at p 8 44 (by decide)).symm
  iStart as [h0 htl]; iDestruct (Entails.of_eq hsp) with [htl] as [h44 h4]
  iMod (hu0) with [h0] as u0; iMod (hu44) with [h44] as u44
  iDestruct (Entails.of_eq (h52.trans hsp52)) with [u0 u44] as [u16 [u10 [u20 u30]]]; iFrame

private theorem polyEncFlexOwn_of_v2_stps_0 (exact : Bool) (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (pad4 : List (BitVec 8)) (hb : p.toNat + 0x38 ≤ 2 ^ 64) (hp : pad4.length = 4) :
    (ptsTo p .full (leBytes64 0#64) ∗ ptsTo (p + 8#64) .full (leBytes64 8#64) ∗
     ptsTo (p + 0x10#64) .full (leBytes64 0#64) ∗ ptsTo (p + 0x18#64) .full (leBytes64 0#64) ∗
     ptsTo (p + 0x20#64) .full (leBytes64 8#64) ∗ ptsTo (p + 0x28#64) .full (leBytes64 0#64) ∗
     ptsTo (p + 0x30#64) .full (leBytes32 0#32) ∗ ptsTo (p + 0x34#64) .full pad4) ⊢
      PolyEncFlexOwn exact block p default := by
  have hdef := polyEncFlexOwn_default_of_stps exact block p pad4 hb hp
  iStart as [a0 a1 a2 a3 a4 a5 a6 a7]
  iDestruct (join_pair64_at rfl 0#64 8#64) with [a0 a1] as p0
  iDestruct (join_pair64_at (by rw [BitVec.add_assoc]; rfl : (p + 0x10#64) + 8#64 = p + 0x18#64) 0#64 0#64) with [a2 a3] as p1
  iDestruct (join_pair64_at (by rw [BitVec.add_assoc]; rfl : (p + 0x20#64) + 8#64 = p + 0x28#64) 8#64 0#64) with [a4 a5] as p2
  iDestruct (raw_to_ptsToU32 (p + 0x30#64) 0#32) with [a6] as u30
  iApply (hdef); iFrame

/-! ## 2. V2 Inlined-128 Proof Macros (`Info128` + Split Macros) -/

private meta structure Info128 where
  M : Lean.TSyntax `term
  U : Lean.TSyntax `term
  Own : Lean.Ident
  UOwn : Lean.Ident
  UOpt : Lean.Ident
  mf : Lean.TSyntax `term
  umf : Lean.TSyntax `term
  sc : Lean.Ident
  usc : Lean.Ident
  hpre : Lean.Ident
  hupre : Lean.Ident
  ucPtr : Lean.TSyntax `term
  epPtr : Lean.TSyntax `term
  vecOk : Lean.TSyntax `term
  szM : Lean.TSyntax `term
  assocOrRfl : Lean.TSyntax `tactic
  restPolyOwn : Lean.TSyntax `term
  growTy : Lean.TSyntax `term
  codeSubTy : Lean.TSyntax `term
  venSubTy : Lean.TSyntax `term
  bOutLoop : Lean.TSyntax `num
  bInLoop : Lean.TSyntax `num
  bInLoopArgs : Lean.TSyntax `term
  bOutLoopArgs : Lean.TSyntax `term

private meta def mkInfo128 (p : Nat) : Lean.MacroM Info128 := do
  let hasPoly := p != 0
  let isEnc := p == 2
  let M ← if p == 0 then `(term| V1State.Chunked.KeysUnsampled)
          else if p == 1 then `(term| V1State.Chunked.NoHeaderReceived) else `(term| V1State.Chunked.Ct2Sampled)
  let U ← if p == 0 then `(term| V1State.Unchunked.KeysUnsampled)
          else if p == 1 then `(term| V1State.Unchunked.NoHeaderReceived) else `(term| V1State.Unchunked.Ct2Sent)
  let Own ← if p == 0 then `(ident| ChunkedKeysUnsampledPBOwn)
            else if p == 1 then `(ident| ChunkedNoHeaderReceivedPBOwn) else `(ident| ChunkedCt2SampledPBOwn)
  let UOwn ← if p == 0 then `(ident| UnchunkedKeysUnsampledPBOwn)
             else if p == 1 then `(ident| UnchunkedNoHeaderReceivedPBOwn) else `(ident| UnchunkedCt2SentPBOwn)
  let UOpt ← if p == 0 then `(ident| OptUnchunkedKeysUnsampledPBOwn)
             else if p == 1 then `(ident| OptUnchunkedNoHeaderReceivedPBOwn) else `(ident| OptUnchunkedCt2SentPBOwn)
  let mf ← if p == 0 then `(term| V1State.Chunked.KeysUnsampled.mergeField)
           else if p == 1 then `(term| V1State.Chunked.NoHeaderReceived.mergeField) else `(term| V1State.Chunked.Ct2Sampled.mergeField)
  let umf ← if p == 0 then `(term| V1State.Unchunked.KeysUnsampled.mergeField)
            else if p == 1 then `(term| V1State.Unchunked.NoHeaderReceived.mergeField) else `(term| V1State.Unchunked.Ct2Sent.mergeField)
  let sc ← if p == 0 then `(ident| chunkedKUStepCanon) else if p == 1 then `(ident| chunkedNHRStepCanon) else `(ident| chunkedC2SStepCanon)
  let usc ← if p == 0 then `(ident| ucKeysUnsampledStepCanon) else if p == 1 then `(ident| ucNoHeaderRecvStepCanon) else `(ident| ucCt2SentStepCanon)
  let hpre ← if p == 0 then `(ident| protoPrefixStep_chunked_keysUnsampled_mergeField)
             else if p == 1 then `(ident| protoPrefixStep_chunked_noHeaderReceived_mergeField) else `(ident| protoPrefixStep_chunked_ct2Sampled_mergeField)
  let hupre ← if p == 0 then `(ident| protoPrefixStep_unchunked_keysUnsampled_mergeField)
              else if p == 1 then `(ident| protoPrefixStep_unchunked_noHeaderReceived_mergeField) else `(ident| protoPrefixStep_unchunked_ct2Sent_mergeField)
  let ucPtr ← if p == 0 then `(term| msgPtr) else if p == 1 then `(term| msgPtr + 0x28#64) else `(term| msgPtr + 0x38#64)
  let epPtr ← if p == 0 then `(term| msgPtr + 0x30#64) else if p == 1 then `(term| msgPtr + 0x58#64) else `(term| msgPtr + 0x68#64)
  let vecOk ← if p == 0 then `(term| fun (_ : V1State.Chunked.KeysUnsampled) (_ _ : Nat) => True)
              else if p == 1 then `(term| fun (m : V1State.Chunked.NoHeaderReceived) (n cap : Nat) => optDecMax m.receivingHdr + n ≤ cap)
              else `(term| fun (m : V1State.Chunked.Ct2Sampled) (n cap : Nat) => optEncMax m.sendingCt2 + n ≤ cap)
  let szM ← if p == 0 then `(term| 0x38) else if p == 1 then `(term| 0x60) else `(term| 0x70)
  let assocOrRfl ← if hasPoly then `(tactic| (rw [BitVec.add_assoc]; rfl)) else `(tactic| rfl)
  let restPolyOwn ← if p == 0 then `(term| AtomSep.emp)
                    else if p == 1 then `(term| OptPolyDecoderPBOwn block msgPtr .full curM.receivingHdr)
                    else `(term| OptPolyEncoderPBOwn block msgPtr .full curM.sendingCt2)
  let growTy ← if hasPoly then `(term| mode = .linear → 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots) else `(term| True)
  let codeSubTy ← if hasPoly then
      if isEnc then `(term| ctx ⊢ CodeAtomLoaded mergePolyEncoderAtom pl) else `(term| ctx ⊢ CodeAtomLoaded mergePolyDecoderAtom pl)
    else `(term| True)
  let venSubTy ← if hasPoly then
      if isEnc then `(term| AtomNoVeneers pl mergePolyEncoderAtom.id polyEncoderCallOffs) else `(term| AtomNoVeneers pl mergePolyDecoderAtom.id polyDecoderCallOffs)
    else `(term| True)
  let bOutLoop := Lean.Syntax.mkNumLit (if hasPoly then "9" else "10")
  let bInLoop := Lean.Syntax.mkNumLit (if hasPoly then "33" else "26")
  let bInLoopArgs ← if hasPoly then
    `(term| [.i64 slicePtr, .i64 (BitVec.ofNat 64 (innerRest0.length - innerLen.toNat)), .i64 bufPtrPtr,
             .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 msgPtr, .i64 1#64, .i64 vecNoneNicheWord, .i64 8#64])
  else
    `(term| [.i64 slicePtr, .i64 (BitVec.ofNat 64 (innerRest0.length - innerLen.toNat)), .i64 bufPtrPtr,
             .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 msgPtr, .i64 1#64, .i64 vecNoneNicheWord])
  let bOutLoopArgs ← if hasPoly then
    `(term| [.i64 slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)),
             .i64 bufPtrPtr, .i64 msgPtr, .i64 vecNoneNicheWord, .i64 8#64, .i64 1#64])
  else
    `(term| [.i64 slicePtr, .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)),
             .i64 bufPtrPtr, .i64 msgPtr, .i64 vecNoneNicheWord, .i64 1#64])
  pure ⟨M, U, Own, UOwn, UOpt, mf, umf, sc, usc, hpre, hupre, ucPtr, epPtr, vecOk, szM, assocOrRfl, restPolyOwn, growTy, codeSubTy, venSubTy, bOutLoop, bInLoop, bInLoopArgs, bOutLoopArgs⟩

set_option linter.unusedVariables false in
local macro "def_v2_inlined128_base"
    kind:num topName:ident
    cfgName:ident mcsName:ident wpName:ident outerIHName:ident innerLoopName:ident outerLoopName:ident
    errRetName:ident errFromName:ident errStoreName:ident okRetName:ident
    errOutPushName:ident errOutPushUcName:ident errInFromName:ident errInStoreName:ident errInPushName:ident
    machCFG:ident hints:ident ir:ident decomp:ident atom:ident callOffs:ident : command => do
  let p := kind.getNat; let hasPoly := p != 0
  let ⟨M, _, Own, _, _, mf, _, sc, _, _, _, _, _, vecOk, _, _, _, _, _, _, bOutLoop, _, _, bOutLoopArgs⟩ ← mkInfo128 p
  let bOkRet := Lean.Syntax.mkNumLit (if hasPoly then "52" else "45")
  let bOutPush := Lean.Syntax.mkNumLit (if hasPoly then "62" else "53")
  let bOutPushUc := Lean.Syntax.mkNumLit (if hasPoly then "61" else "53")
  let bInStore := Lean.Syntax.mkNumLit (if hasPoly then "59" else "51")
  let bInFrom := Lean.Syntax.mkNumLit (if hasPoly then "60" else "52")
  let bInPush := Lean.Syntax.mkNumLit (if hasPoly then "69" else "60")
  let errOutPushDef ← if hasPoly then
    `(
      private theorem $errOutPushName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
          (ctx ∗ ptsTo (ab 0) .full (leBytes64 boxPtr) ∗ ptsToUninit (ab 0 + 8#64) 40 ∗
            $Own block msgPtr .full mErr ∗ ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
            ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block boxPtr k ∗ heap pa sa) ⊢
          $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
            wt $bOutPush [.i64 msgStr, .i64 msgLen, .i64 fldStr, .i64 fldLen] := by
        subst hlin; have hstk := deps.baseCalleeStack_bounds
        have hchk : ($cfgName pl ($mcsName deps)).checkCall (some 0) 5 0 (CallSig.c 5 0 (176 + Nat.max deps.allocStack deps.reallocStack) .sysv) false 0 0 = true :=
          checkCall_ofFn_c pl $machCFG $hints ($mcsName deps) 0 5 0 (176 + Nat.max deps.allocStack deps.reallocStack) (hstk := by
            dsimp only [$mcsName:term, $hints:term, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
        let entry : ProstStackEntry := ⟨msgStr, msgLen, fldStr, fldLen⟩
        have hspec := fnSpecAt_errPushWrap (err_push_wrap_u_ok deps rfl (ab 0) boxPtr entry k pa sa)
        rw [show pl.symAddr Defs.extProstDecodeErrorPushSym = ($cfgName pl ($mcsName deps)).symAddr 0 from rfl] at hspec
        iStart as [#hctx hbox ha40 hm hb hs hd herr hh]
        pm_do_errPush hctx, hspec,
          (prostErrPushWrapV2Spec heap block (ab 0) boxPtr entry k pa sa deps.allocStack deps.reallocStack),
          (ab 0), boxPtr, [hbox ha40 herr hh], ⟨rfl, rfl, rfl, rfl, rfl, by omega, hp_s, hs_s⟩ => pa' sa' hpe ha48 herr' hh'
        wp_jump
        iApply ($errRetName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
          rfl wt mErr boxPtr (k + 1) hk pa' sa' e hmm (by omega) (by omega)); iFrame

      private theorem $errOutPushUcName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
          (ctx ∗ ptsToUninit (ab 0) 48 ∗ $Own block msgPtr .full mErr ∗
            ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
            ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block boxPtr k ∗ heap pa sa) ⊢
          $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
            wt $bOutPushUc [.i64 boxPtr] := by
        iStart as [#hctx ha48 hm hb hs hd herr hh]
        iDestruct (Entails.of_eq (uninit_split_8 (ab 0) 48 (by decide) (by decide))) with [ha48] as [ha8 ha40]
        wp_steps; wp_jump
        iApply ($errOutPushName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
          hlin wt mErr boxPtr _ _ _ _ k hk pa sa e hmm hp_s hs_s hpa' hsa'); iFrame
    )
  else
    `(
      private theorem $errOutPushUcName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
          (ctx ∗ ptsToUninit (ab 0) 48 ∗ $Own block msgPtr .full mErr ∗
            ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
            ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block boxPtr k ∗ heap pa sa) ⊢
          $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
            wt $bOutPushUc [.i64 boxPtr] := by
        subst hlin; have hstk := deps.baseCalleeStack_bounds
        have hchk : ($cfgName pl ($mcsName deps)).checkCall (some 0) 5 0 (CallSig.c 5 0 (176 + Nat.max deps.allocStack deps.reallocStack) .sysv) false 0 0 = true :=
          checkCall_ofFn_c pl $machCFG $hints ($mcsName deps) 0 5 0 (176 + Nat.max deps.allocStack deps.reallocStack) (hstk := by
            dsimp only [$mcsName:term, $hints:term, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
        iStart as [#hctx ha48 hm hb hs hd herr hh]
        iDestruct (Entails.of_eq (uninit_split_8 (ab 0) 48 (by decide) (by decide))) with [ha48] as [ha8 ha40]
        wp_steps
        let entry : ProstStackEntry :=
          ⟨($cfgName pl ($mcsName deps)).symAddr 5, BitVec.zeroExtend 64 0xd#32,
           ($cfgName pl ($mcsName deps)).symAddr 6, BitVec.zeroExtend 64 0x2#32⟩
        have hspec := fnSpecAt_errPushWrap (err_push_wrap_u_ok deps rfl (ab 0) boxPtr entry k pa sa)
        rw [show pl.symAddr Defs.extProstDecodeErrorPushSym = ($cfgName pl ($mcsName deps)).symAddr 0 from rfl] at hspec
        pm_do_errPush hctx, hspec,
          (prostErrPushWrapV2Spec heap block (ab 0) boxPtr entry k pa sa deps.allocStack deps.reallocStack),
          (ab 0), boxPtr, [ha8 ha40 herr hh], ⟨rfl, rfl, rfl, rfl, rfl, by omega, hp_s, hs_s⟩ => pa' sa' hpe ha48 herr' hh'
        wp_jump
        iApply ($errRetName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
          rfl wt mErr boxPtr (k + 1) hk pa' sa' e hmm (by omega) (by omega)); iFrame
    )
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
          (msgSlotsNeedU mode $mf $sc deps.stepSlots deps.errSlots 3 wt () msg bs 99) ab 48)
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
        (ctx ∗ ptsToUninit (ab 0) 48 ∗ $Own block msgPtr .full nextM ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs nextCur ∗ ptsTo dataPtr dq bs ∗ heap nextP nextS) ⊢
        $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
          .lengthDelimited $bOutLoop $bOutLoopArgs

    private theorem $errRetName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
        (ctx ∗ ptsToUninit (ab 0) 48 ∗ $Own block msgPtr .full mErr ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
          ProstDecodeErrOwn block boxPtr k ∗ heap pa' sa') ⊢
        $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
          wt 7 [.i64 boxPtr] := by
      subst hlin; iStart as [#hctx ha48 hm hb hs hd herr hh]
      iDestruct (prostDecodeErrOwn_mono block boxPtr hk) with [herr] as herr3
      wp_steps; wp_ret; iApply (pm_ret_err (pa := pa') (sa := sa') mErr hmm hpa' hsa'); iFrame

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
        (ctx ∗ ptsToUninit (ab 0) 48 ∗ $Own block msgPtr .full msg' ∗
          ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) cur ∗
          ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
        $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
          .lengthDelimited $bOkRet [] := by
      iStart as [#hctx ha48 hm hbuf hd hh]
      wp_steps; wp_jump; wp_steps; wp_ret
      iApply (pm_ret_ok (pa := curPhys) (sa := curSlots) hmm hpa' hsa'); iFrame

    private theorem $errFromName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
        {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
        (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}
        (hlin : mode = .linear) (wt : WireType) (mErr : $M)
        (k : Nat) (hk : k < 11) (tailBs : List (BitVec 8)) (ht : tailBs.length ≤ 40)
        (pa sa : Nat) (e : DecodeErr) (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
        (hmm : mergeMessage $mf wt msg bs 99 = .error e)
        (hp_e : deps.errPhys ≤ pa) (hs_e : deps.errSlots ≤ sa)
        (hpa' : physAvail - msgPhysNeedU mode $mf $sc deps.stepPhys deps.errPhys 3 wt () msg bs 99 ≤ pa - deps.errPhys)
        (hsa' : slotsAvail - msgSlotsNeedU mode $mf $sc deps.stepSlots deps.errSlots 3 wt () msg bs 99 ≤ sa - deps.errSlots) :
        (ctx ∗ ptsTo (ab 0) .full (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k)) ∗
          ptsTo (ab 0 + 8#64) .full tailBs ∗
          ptsToUninit (ab 0 + BitVec.ofNat 64 (8 + tailBs.length)) (40 - tailBs.length) ∗
          $Own block msgPtr .full mErr ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
        $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
          wt 6 [] := by
      subst hlin; have hstk := deps.baseCalleeStack_bounds
      have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
      have hchk : ($cfgName pl ($mcsName deps)).checkCall (some 1) 1 1 (CallSig.c 1 1 (32 + deps.allocStack) .sysv) false 0 0 = true :=
        checkCall_ofFn_c pl $machCFG $hints ($mcsName deps) 1 1 1 (32 + deps.allocStack) (hstk := by
          dsimp only [$mcsName:term, $hints:term, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
      let init := leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) ++ tailBs
      have hkt := pm_errKind_tail_ok k hk tailBs ht
      have hspec := fnSpecAt_errFromUninit (err_from_uninit_u_ok deps rfl (ab 0) init 0 pa sa)
      rw [show pl.symAddr Defs.extProstDecodeErrorFromSym = ($cfgName pl ($mcsName deps)).symAddr 1 from rfl] at hspec
      iStart as [#hctx h8 htail hrem hm hb hs hd hh]
      pm_do_errFrom hctx, hspec, (prostErrFromUninitV2Spec heap block (ab 0) init 0 pa sa deps.allocStack),
        (ab 0), (0x8000000000000000#64 + BitVec.ofNat 64 k), tailBs, ht,
        [h8 htail hrem hh], ⟨rfl, hab0, hkt.1, hkt.2.1, hkt.2.2, by omega, by omega⟩ => retF ha48' herr hh'
      wp_jump
      iApply ($errRetName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
        rfl wt mErr retF 0 (by decide) (pa - prostErrStepPhys) (sa - prostErrStepSlots) e hmm (by omega) (by omega))
      iFrame

    private theorem $errStoreName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
        {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
        (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}
        (hlin : mode = .linear) (wt : WireType) (mErr : $M)
        (k : Nat) (hk : k < 11) (tailBs : List (BitVec 8)) (ht : tailBs.length ≤ 40)
        (pa sa : Nat) (e : DecodeErr) (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
        (hmm : mergeMessage $mf wt msg bs 99 = .error e)
        (hp_e : deps.errPhys ≤ pa) (hs_e : deps.errSlots ≤ sa)
        (hpa' : physAvail - msgPhysNeedU mode $mf $sc deps.stepPhys deps.errPhys 3 wt () msg bs 99 ≤ pa - deps.errPhys)
        (hsa' : slotsAvail - msgSlotsNeedU mode $mf $sc deps.stepSlots deps.errSlots 3 wt () msg bs 99 ≤ sa - deps.errSlots) :
        (ctx ∗ ptsToUninit (ab 0) 8 ∗ ptsTo (ab 0 + 8#64) .full tailBs ∗
          ptsToUninit (ab 0 + BitVec.ofNat 64 (8 + tailBs.length)) (40 - tailBs.length) ∗
          $Own block msgPtr .full mErr ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
        $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
          wt 4 [.i64 (0x8000000000000000#64 + BitVec.ofNat 64 k)] := by
      iStart as [#hctx h8 htail hrem hm hb hs hd hh]
      wp_steps; wp_jump
      iApply ($errFromName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
        hlin wt mErr k hk tailBs ht pa sa e hab0 hmm hp_e hs_e hpa' hsa'); iFrame

    $errOutPushDef:command

    private theorem $errInFromName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
        {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
        (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}
        (hlin : mode = .linear) (mErr : $M)
        (k : Nat) (hk : k < 11) (tailBs : List (BitVec 8)) (ht : tailBs.length ≤ 40)
        (pa sa : Nat) (e : DecodeErr) (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
        (hmm : mergeMessage $mf .lengthDelimited msg bs 99 = .error e)
        (hp_e : 2 * deps.errPhys ≤ pa) (hs_e : 2 * deps.errSlots ≤ sa)
        (hpa' : physAvail - msgPhysNeedU mode $mf $sc deps.stepPhys deps.errPhys 3 .lengthDelimited () msg bs 99 ≤ pa - 2 * deps.errPhys)
        (hsa' : slotsAvail - msgSlotsNeedU mode $mf $sc deps.stepSlots deps.errSlots 3 .lengthDelimited () msg bs 99 ≤ sa - 2 * deps.errSlots) :
        (ctx ∗ ptsTo (ab 0) .full (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k)) ∗
          ptsTo (ab 0 + 8#64) .full tailBs ∗
          ptsToUninit (ab 0 + BitVec.ofNat 64 (8 + tailBs.length)) (40 - tailBs.length) ∗
          $Own block msgPtr .full mErr ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
        $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
          .lengthDelimited $bInFrom [] := by
      subst hlin; have hstk := deps.baseCalleeStack_bounds
      have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
      have hchk : ($cfgName pl ($mcsName deps)).checkCall (some 1) 1 1 (CallSig.c 1 1 (32 + deps.allocStack) .sysv) false 0 0 = true :=
        checkCall_ofFn_c pl $machCFG $hints ($mcsName deps) 1 1 1 (32 + deps.allocStack) (hstk := by
          dsimp only [$mcsName:term, $hints:term, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
      let init := leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) ++ tailBs
      have hkt := pm_errKind_tail_ok k hk tailBs ht
      have hspec := fnSpecAt_errFromUninit (err_from_uninit_u_ok deps rfl (ab 0) init 0 pa sa)
      rw [show pl.symAddr Defs.extProstDecodeErrorFromSym = ($cfgName pl ($mcsName deps)).symAddr 1 from rfl] at hspec
      iStart as [#hctx h8 htail hrem hm hb hs hd hh]
      pm_do_errFrom hctx, hspec, (prostErrFromUninitV2Spec heap block (ab 0) init 0 pa sa deps.allocStack),
        (ab 0), (0x8000000000000000#64 + BitVec.ofNat 64 k), tailBs, ht,
        [h8 htail hrem hh], ⟨rfl, hab0, hkt.1, hkt.2.1, hkt.2.2, by omega, by omega⟩ => retF ha48' herr hh'
      wp_jump
      iApply ($errOutPushUcName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
        rfl .lengthDelimited mErr retF 0 (by decide) (pa - prostErrStepPhys) (sa - prostErrStepSlots) e hmm
        (by omega) (by omega) (by omega) (by omega)); iFrame

    private theorem $errInStoreName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
        {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
        (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}
        (hlin : mode = .linear) (mErr : $M)
        (k : Nat) (hk : k < 11) (tailBs : List (BitVec 8)) (ht : tailBs.length ≤ 40)
        (pa sa : Nat) (e : DecodeErr) (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
        (hmm : mergeMessage $mf .lengthDelimited msg bs 99 = .error e)
        (hp_e : 2 * deps.errPhys ≤ pa) (hs_e : 2 * deps.errSlots ≤ sa)
        (hpa' : physAvail - msgPhysNeedU mode $mf $sc deps.stepPhys deps.errPhys 3 .lengthDelimited () msg bs 99 ≤ pa - 2 * deps.errPhys)
        (hsa' : slotsAvail - msgSlotsNeedU mode $mf $sc deps.stepSlots deps.errSlots 3 .lengthDelimited () msg bs 99 ≤ sa - 2 * deps.errSlots) :
        (ctx ∗ ptsToUninit (ab 0) 8 ∗ ptsTo (ab 0 + 8#64) .full tailBs ∗
          ptsToUninit (ab 0 + BitVec.ofNat 64 (8 + tailBs.length)) (40 - tailBs.length) ∗
          $Own block msgPtr .full mErr ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
        $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
          .lengthDelimited $bInStore [.i64 (0x8000000000000000#64 + BitVec.ofNat 64 k)] := by
      iStart as [#hctx h8 htail hrem hm hb hs hd hh]
      wp_steps; wp_jump
      iApply ($errInFromName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
        hlin mErr k hk tailBs ht pa sa e hab0 hmm hp_e hs_e hpa' hsa'); iFrame

    private theorem $errInPushName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
        (ctx ∗ ptsTo (ab 0) .full (leBytes64 boxPtr) ∗ ptsToUninit (ab 0 + 8#64) 40 ∗
          $Own block msgPtr .full mErr ∗ ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
          ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block boxPtr k ∗ heap pa sa) ⊢
        $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
          .lengthDelimited $bInPush [.i64 msgStr, .i64 msgLen, .i64 fldStr, .i64 fldLen] := by
      subst hlin; have hstk := deps.baseCalleeStack_bounds
      have hchk : ($cfgName pl ($mcsName deps)).checkCall (some 0) 5 0 (CallSig.c 5 0 (176 + Nat.max deps.allocStack deps.reallocStack) .sysv) false 0 0 = true :=
        checkCall_ofFn_c pl $machCFG $hints ($mcsName deps) 0 5 0 (176 + Nat.max deps.allocStack deps.reallocStack) (hstk := by
          dsimp only [$mcsName:term, $hints:term, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
      let entry : ProstStackEntry := ⟨msgStr, msgLen, fldStr, fldLen⟩
      have hspec := fnSpecAt_errPushWrap (err_push_wrap_u_ok deps rfl (ab 0) boxPtr entry k pa sa)
      rw [show pl.symAddr Defs.extProstDecodeErrorPushSym = ($cfgName pl ($mcsName deps)).symAddr 0 from rfl] at hspec
      iStart as [#hctx hbox ha40 hm hb hs hd herr hh]
      pm_do_errPush hctx, hspec,
        (prostErrPushWrapV2Spec heap block (ab 0) boxPtr entry k pa sa deps.allocStack deps.reallocStack),
        (ab 0), boxPtr, [hbox ha40 herr hh], ⟨rfl, rfl, rfl, rfl, rfl, by omega, by omega, by omega⟩ => pa' sa' hpe ha48 herr' hh'
      wp_jump
      iApply ($errOutPushUcName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
        rfl .lengthDelimited mErr boxPtr (k + 1) (by omega) pa' sa' e hmm
        (by omega) (by omega) (by omega) (by omega)); iFrame

  )

set_option linter.unusedVariables false in
local macro "def_v2_inlined128_in_epoch"
    kind:num cfgName:ident mcsName:ident wpName:ident inIHName:ident inEpochName:ident
    errInPushName:ident machCFG:ident hints:ident : command => do
  let p := kind.getNat; let hasPoly := p != 0
  let ⟨M, U, Own, UOwn, UOpt, mf, umf, sc, usc, hpre, hupre, ucPtr, epPtr, _, szM, assocOrRfl, restPolyOwn, _, _, _, _, bInLoop, bInLoopArgs, _⟩ ← mkInfo128 p
  let packOuterFromUc ← `(tactic| (unfold $Own $UOpt; (try dsimp only); iFrame))
  let bInEpoch := Lean.Syntax.mkNumLit (if hasPoly then "44" else "37")
  let bInEpochArgs ← if hasPoly then
    `(term| [.i64 (keyIn &&& 7#64), .i64 bufPtrPtr, .i64 msgPtr, .i64 slicePtr,
             .i64 (BitVec.ofNat 64 (innerRest0.length - innerLen.toNat)),
             .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 1#64, .i64 vecNoneNicheWord, .i64 8#64])
  else
    `(term| [.i64 (keyIn &&& 7#64), .i64 bufPtrPtr, .i64 msgPtr, .i64 slicePtr,
             .i64 (BitVec.ofNat 64 (innerRest0.length - innerLen.toNat)),
             .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 1#64, .i64 vecNoneNicheWord])
  `(
    private abbrev $inIHName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx : SepProp} {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs rest0 : List (BitVec 8)) (len : BitVec 64)
        (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp)
        (curM : $M) (curPhys curSlots : Nat) (u0 : $U) (innerLen : BitVec 64) (innerRest0 cur_in : List (BitVec 8)) : Prop :=
      ∀ (nextU : $U) (nextCur : List (BitVec 8)) (nextP nextS : Nat),
        nextCur.length < cur_in.length → nextCur.length ≤ innerRest0.length →
        nextCur = bs.drop (bs.length - nextCur.length) →
        mergeLoopBin $umf (innerRest0.length - (innerRest0.length - innerLen.toNat)) u0 innerRest0 (innerRest0.length - innerLen.toNat) 97 =
          mergeLoopBin $umf (nextCur.length - (innerRest0.length - innerLen.toNat)) nextU nextCur (innerRest0.length - innerLen.toNat) 97 →
        InnerBudgetU mode $umf $usc deps.stepPhys deps.stepSlots curPhys curSlots
          () u0 innerRest0 (innerRest0.length - innerLen.toNat) 97 () nextU nextCur nextP nextS →
        (ctx ∗ ptsToUninit (ab 0) 48 ∗ $UOwn block $ucPtr .full nextU ∗ $restPolyOwn ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs nextCur ∗ ptsTo dataPtr dq bs ∗ heap nextP nextS) ⊢
        $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
          .lengthDelimited $bInLoop $bInLoopArgs

    private theorem $inEpochName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
        {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs rest0 : List (BitVec 8)) (len : BitVec 64)
        (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}
        (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64) (hbs_max : bs.length ≤ deps.maxWireLen)
        (hdv0 : decodeVarint bs = .ok (len, rest0)) (hr0_le : rest0.length ≤ bs.length) (hlen_le : len.toNat ≤ rest0.length)
        (curM : $M) (cur rest : List (BitVec 8)) (curPhys curSlots : Nat)
        (hcur_le : cur.length ≤ rest0.length) (hgt : rest0.length - len.toNat < cur.length)
        (hdk1 : decodeKey cur = .ok ((1#32, .lengthDelimited), rest))
        (hloop_eq : mergeLoopBin $mf (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 98 =
          mergeLoopBin $mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 98)
        (hb : LoopBudgetU mode $mf $sc deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots
          3 physAvail slotsAvail () msg bs 99 () curM cur (rest0.length - len.toNat) 98 curPhys curSlots)
        (u0 : $U) (innerLen : BitVec 64) (innerRest0 : List (BitVec 8))
        (hdv_in : decodeVarint rest = .ok (innerLen, innerRest0))
        (hir_le : innerRest0.length ≤ rest.length) (hrest_lt : rest.length < cur.length)
        (hlen_in : innerLen.toNat ≤ innerRest0.length)
        (herr_out : ∀ e, mergeMessage $umf .lengthDelimited u0 rest 98 = .error e → $mf curM 1#32 .lengthDelimited rest 98 = .error e)
        (hout_split : ∀ nextM rest', $mf curM 1#32 .lengthDelimited rest 98 = .ok (nextM, rest') →
          ∃ uFin, mergeMessage $umf .lengthDelimited u0 rest 98 = .ok (uFin, rest'))
        (hb_m : msgPtr.toNat + $szM ≤ 2 ^ 64)
        (curU : $U) (cur_in rest_in : List (BitVec 8)) (pa_in sa_in : Nat) (keyIn : BitVec 64) (wt_in : WireType)
        (hcur_in_le : cur_in.length ≤ innerRest0.length) (hgt_in : innerRest0.length - innerLen.toNat < cur_in.length)
        (hlt_dvk : rest_in.length < cur_in.length) (hr_in_sub_bs : rest_in = bs.drop (bs.length - rest_in.length))
        (hwt_in_tr8 : wt_in.toU32.truncate 8 = (keyIn &&& 7#64).truncate 8) (hwt_in_lt : (keyIn &&& 7#64).toNat < 6)
        (hdk_in1 : decodeKey cur_in = .ok ((1#32, wt_in), rest_in))
        (hloop_in : mergeLoopBin $umf (innerRest0.length - (innerRest0.length - innerLen.toNat)) u0 innerRest0 (innerRest0.length - innerLen.toNat) 97 =
          mergeLoopBin $umf (cur_in.length - (innerRest0.length - innerLen.toNat)) curU cur_in (innerRest0.length - innerLen.toNat) 97)
        (hb_in : InnerBudgetU mode $umf $usc deps.stepPhys deps.stepSlots curPhys curSlots
          () u0 innerRest0 (innerRest0.length - innerLen.toNat) 97 () curU cur_in pa_in sa_in)
        (ihIn : $inIHName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab tailPost curM curPhys curSlots u0 innerLen innerRest0 cur_in) :
        (ctx ∗ ptsToUninit (ab 0) 48 ∗ $UOwn block $ucPtr .full curU ∗ $restPolyOwn ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest_in ∗ ptsTo dataPtr dq bs ∗ heap pa_in sa_in) ⊢
        $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
          .lengthDelimited $bInEpoch $bInEpochArgs := by
      have hmax_lt := deps.h_maxWireLen_lt; have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
      have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds; have hstk := deps.baseCalleeStack_bounds
      have hchk_dv : ($cfgName pl ($mcsName deps)).checkCall (some 3) 1 2 (CallSig.c 1 2 deps.varintStack .sysv) false 0 0 = true :=
        checkCall_ofFn_c pl $machCFG $hints ($mcsName deps) 3 1 2 deps.varintStack
          (hstk := stackNeedU_varint_le deps 2 5600 128 (by decide) (by decide))
      have hep_addr : $ucPtr + 0x30#64 = $epPtr := by $assocOrRfl:tactic
      iStart as [#hctx ha48 hu_o hpoly_o hcur hdata hh]
      wp_steps; wp_branch hwt_ep
      · have hwt_ne0 := pm_wt_ne0_of_nz64 (keyIn &&& 7#64) hwt_in_tr8 hwt_in_lt (by simpa using hwt_ep)
        have herr_ep : $umf curU 1#32 wt_in rest_in 97 = .error (.unexpectedWireType .varint wt_in) := by
          simp [$umf:term, mergeUint64_ne rest_in hwt_ne0, Bind.bind, Except.bind]
        obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none $hpre $hupre hdv0 hlen_le hgt hdk1 hdv_in hlen_in herr_out
          (inner_none_of_field_err_gen hgt_in hdk_in1 herr_ep) hloop_in hloop_eq hb hb_in
        subst hlin; have hp_le := hb_in.1; have hs_le := hb_in.2
        have hchk_ef : ($cfgName pl ($mcsName deps)).checkCall (some 1) 1 1 (CallSig.c 1 1 (32 + deps.allocStack) .sysv) false 0 0 = true :=
          checkCall_ofFn_c pl $machCFG $hints ($mcsName deps) 1 1 1 (32 + deps.allocStack) (hstk := by
            dsimp only [$mcsName:term, $hints:term, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
        have hstep_ep := inner_err3_budget_from_cur hbp_err hbs_err hp_le hs_le (by omega)
        iMod (forget_subCursor_v2 bufPtrPtr slicePtr dataPtr bs rest_in) with [hcur] as [hbp' hsp']
        iDestruct (Entails.of_eq (uninit_48_for_err10 (ab 0))) with [ha48] as [ha8 [ha1a [ha1b ha38]]]
        wp_steps
        iDestruct (pm_join2_b8 (ab 0) ((keyIn &&& 7#64).truncate 8) 0#8) with [ha1a ha1b] as htail2
        let init := leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 6) ++ [((keyIn &&& 7#64).truncate 8), 0#8]
        have hkt := pm_errKind_tail_ok 6 (by decide) [((keyIn &&& 7#64).truncate 8), 0#8] (by simp)
        have hspec_ef := fnSpecAt_errFromUninit (err_from_uninit_u_ok deps rfl (ab 0) init 0 pa_in sa_in)
        rw [show pl.symAddr Defs.extProstDecodeErrorFromSym = ($cfgName pl ($mcsName deps)).symAddr 1 from rfl] at hspec_ef
        pm_do_errFrom hctx, hspec_ef, (prostErrFromUninitV2Spec heap block (ab 0) init 0 pa_in sa_in deps.allocStack),
          (ab 0), (0x8000000000000000#64 + BitVec.ofNat 64 6), [((keyIn &&& 7#64).truncate 8), 0#8], (by simp),
          [ha8 htail2 ha38 hh], ⟨rfl, hab0, hkt.1, hkt.2.1, hkt.2.2, by omega, by omega⟩ => retF ha48' herr hh'
        wp_steps; wp_jump
        iDestruct (Entails.of_eq (uninit_split_8 (ab 0) 48 (by decide) (by decide))) with [ha48'] as [ha8' ha40']
        wp_steps; wp_jump
        iApply ($errInPushName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
          rfl { curM with uc := some curU } retF _ _ _ _ 0 (by decide) (pa_in - prostErrStepPhys) (sa_in - prostErrStepSlots) e hmm
          (by omega) (by omega) (by omega) (by omega))
        iFrame; $packOuterFromUc:tactic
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
      rw [show pl.atomAddr decodeVarintAtom.id + 0#64 = ($cfgName pl ($mcsName deps)).symAddr 3 from rfl] at hspec_dv_ep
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
        · wp_steps; wp_branch hnz_ep
          · iDestruct (Entails.of_eq (uninit_split_8 (ab 0) 48 (by decide) (by decide))) with [ha48] as [ha8 ha40]
            wp_steps; wp_jump
            iApply ($errInPushName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
              rfl { curM with uc := some curU } ret1_ep _ _ _ _ 0 (by decide) pa' sa' e hmm
              hstep_ep.1 hstep_ep.2.1 hstep_ep.2.2.1 hstep_ep.2.2.2)
            $packOuterFromUc:tactic
          · exfalso; exact hne0 (by simpa using hnz_ep)
      dsimp only; iDestruct hpostDvEp as ⟨%hpok_ep, hcur, hdata, hh⟩
      have ⟨hlt_ep, hr_ep_sub⟩ := decodeVarint_suffix hdv_ep
      have hr_ep_sub_bs : rest_ep = bs.drop (bs.length - rest_ep.length) := by
        rw [hr_ep_sub, hr_in_sub_bs, List.drop_drop]; congr 1; simp only [List.length_drop]; omega
      have hok_ep : $umf curU 1#32 .varint rest_in 97 = .ok ({ curU with epoch := epVal }, rest_ep) := by
        simp [$umf:term, mergeUint64_ok hdv_ep, Bind.bind, Except.bind]
      have ⟨hloop_in', hb_in'⟩ := innerBudgetU_step_ok $hupre hcur_in_le hgt_in hdk_in1 hok_ep
        (costP := 0) (costS := 0) (nextF := ())
        (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩) (fun _ => by simp [$usc:term, hdv_ep])
        (Nat.le_refl _) (Nat.le_refl _) hloop_in hb_in
      simp only [Nat.sub_zero] at hb_in'
      wp_steps; wp_branch hbz_ep
      swap; · exfalso; simp [hpok_ep.1] at hbz_ep
      rw [hpok_ep.2]
      unfold $UOwn; iDestruct hu_o as ⟨%hb_uc, hauth_o, hepoch_o⟩
      iDestruct (Entails.of_eq (congrArg (fun a => ptsToU64 a .full curU.epoch) hep_addr)) with [hepoch_o] as hepoch_o
      iDestruct (ptsToU64_to_raw $epPtr curU.epoch) with [hepoch_o] as hepoch_r
      wp_steps; wp_jump; wp_steps; wp_branch hnz_ep
      · exfalso; simp at hnz_ep
      · iDestruct (raw_to_ptsToU64 $epPtr epVal) with [hepoch_r] as hepoch_new
        iDestruct (Entails.of_eq (congrArg (fun a => ptsToU64 a .full epVal) hep_addr.symm)) with [hepoch_new] as hepoch_new
        iApply (ihIn { curU with epoch := epVal } rest_ep pa_in sa_in (by omega) (by omega) hr_ep_sub_bs hloop_in' hb_in')
        iFrame; unfold $UOwn; iSplit; · exact hb_uc
        · iFrame
  )

set_option linter.unusedVariables false in
local macro "def_v2_inlined128_in_auth"
    kind:num cfgName:ident mcsName:ident wpName:ident inIHName:ident inAuthName:ident
    errInPushName:ident machCFG:ident hints:ident : command => do
  let p := kind.getNat; let hasPoly := p != 0
  let ⟨M, U, Own, UOwn, UOpt, mf, umf, sc, usc, hpre, hupre, ucPtr, _, _, szM, assocOrRfl, restPolyOwn, _, _, _, _, _, _, _⟩ ← mkInfo128 p
  let auP1 ← if p == 0 then `(term| msgPtr + 0x10#64) else if p == 1 then `(term| msgPtr + 0x38#64) else `(term| msgPtr + 0x48#64)
  let auP2 ← if p == 0 then `(term| msgPtr + 0x20#64) else if p == 1 then `(term| msgPtr + 0x48#64) else `(term| msgPtr + 0x58#64)
  let auQ0 ← if p == 0 then `(term| msgPtr + 8#64) else if p == 1 then `(term| msgPtr + 0x30#64) else `(term| msgPtr + 0x40#64)
  let auQ1 ← if p == 0 then `(term| msgPtr + 0x18#64) else if p == 1 then `(term| msgPtr + 0x40#64) else `(term| msgPtr + 0x50#64)
  let auQ2 ← if p == 0 then `(term| msgPtr + 0x28#64) else if p == 1 then `(term| msgPtr + 0x50#64) else `(term| msgPtr + 0x60#64)
  let u0c := Lean.mkIdent `u0_clean
  let u10c := Lean.mkIdent `u10_clean
  let u20c := Lean.mkIdent `u20_clean
  let packAuthErr ← if !hasPoly then `(tactic| (unfold $Own $UOpt $UOwn OptProtoAuthenticatorOwn; (try dsimp only); iFrame))
                    else `(tactic| (unfold $Own $UOpt $UOwn OptProtoAuthenticatorOwn; (try dsimp only); (try rw [bv64_add_nat_add]); iFrame))
  let bAuthEntry := Lean.Syntax.mkNumLit (if hasPoly then "40" else "33")
  let bAuthEntryArgs ← if hasPoly then
    `(term| [.i64 msgPtr, .i64 bufPtrPtr, .i64 (keyIn &&& 7#64), .i64 1#64, .i64 slicePtr,
             .i64 (BitVec.ofNat 64 (innerRest0.length - innerLen.toNat)),
             .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 vecNoneNicheWord, .i64 8#64])
  else
    `(term| [.i64 msgPtr, .i64 bufPtrPtr, .i64 (keyIn &&& 7#64), .i64 1#64, .i64 slicePtr,
             .i64 (BitVec.ofNat 64 (innerRest0.length - innerLen.toNat)),
             .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 vecNoneNicheWord])
  let bAuthCall := Lean.Syntax.mkNumLit (if hasPoly then "42" else "35")
  let bAuthCallArgs ← if hasPoly then
    `(term| [.i64 msgPtr, .i64 bufPtrPtr, .i64 (keyIn &&& 7#64), .i64 slicePtr,
             .i64 (BitVec.ofNat 64 (innerRest0.length - innerLen.toNat)),
             .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 1#64, .i64 vecNoneNicheWord, .i64 8#64])
  else
    `(term| [.i64 msgPtr, .i64 bufPtrPtr, .i64 (keyIn &&& 7#64), .i64 slicePtr,
             .i64 (BitVec.ofNat 64 (innerRest0.length - innerLen.toNat)),
             .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 1#64, .i64 vecNoneNicheWord])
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
        (u0 : $U) (innerLen : BitVec 64) (innerRest0 : List (BitVec 8))
        (hdv_in : decodeVarint rest = .ok (innerLen, innerRest0))
        (hir_le : innerRest0.length ≤ rest.length) (hrest_lt : rest.length < cur.length)
        (hlen_in : innerLen.toNat ≤ innerRest0.length)
        (herr_out : ∀ e, mergeMessage $umf .lengthDelimited u0 rest 98 = .error e → $mf curM 1#32 .lengthDelimited rest 98 = .error e)
        (hout_split : ∀ nextM rest', $mf curM 1#32 .lengthDelimited rest 98 = .ok (nextM, rest') →
          ∃ uFin, mergeMessage $umf .lengthDelimited u0 rest 98 = .ok (uFin, rest'))
        (hb_m : msgPtr.toNat + $szM ≤ 2 ^ 64)
        (curU : $U) (cur_in rest_in : List (BitVec 8)) (pa_in sa_in : Nat) (keyIn : BitVec 64) (wt_in : WireType)
        (hcur_in_le : cur_in.length ≤ innerRest0.length) (hgt_in : innerRest0.length - innerLen.toNat < cur_in.length)
        (hlt_dvk : rest_in.length < cur_in.length) (hr_in_sub_bs : rest_in = bs.drop (bs.length - rest_in.length))
        (hwt_in_tr8 : wt_in.toU32.truncate 8 = (keyIn &&& 7#64).truncate 8)
        (hdk_in2 : decodeKey cur_in = .ok ((2#32, wt_in), rest_in))
        (hloop_in : mergeLoopBin $umf (innerRest0.length - (innerRest0.length - innerLen.toNat)) u0 innerRest0 (innerRest0.length - innerLen.toNat) 97 =
          mergeLoopBin $umf (cur_in.length - (innerRest0.length - innerLen.toNat)) curU cur_in (innerRest0.length - innerLen.toNat) 97)
        (hb_in : InnerBudgetU mode $umf $usc deps.stepPhys deps.stepSlots curPhys curSlots
          () u0 innerRest0 (innerRest0.length - innerLen.toNat) 97 () curU cur_in pa_in sa_in)
        (ihIn : $inIHName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab tailPost curM curPhys curSlots u0 innerLen innerRest0 cur_in) :
        (ctx ∗ ptsToUninit (ab 0) 48 ∗ $UOwn block $ucPtr .full curU ∗ $restPolyOwn ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest_in ∗ ptsTo dataPtr dq bs ∗ heap pa_in sa_in) ⊢
        $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
          .lengthDelimited $bAuthEntry $bAuthEntryArgs := by
      have hmax_lt := deps.h_maxWireLen_lt; have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
      have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds; have hstk := deps.baseCalleeStack_bounds
      have hchk_au : ($cfgName pl ($mcsName deps)).checkCall (some 4) 3 1 (CallSig.c 3 1 (deps.stackNeedU 0 5360) .sysv) false 0 0 = true :=
        checkCall_ofFn_c pl $machCFG $hints ($mcsName deps) 4 3 1 (deps.stackNeedU 0 5360)
          (hstk := stackNeedU_sub_le deps 0 2 5360 5600 128 (by decide) (by decide) (by decide))
      have hau1 : $ucPtr + 0x10#64 = $auP1 := by $assocOrRfl:tactic
      have hau2 : $ucPtr + 0x20#64 = $auP2 := by $assocOrRfl:tactic
      have hauq0 : $ucPtr + 8#64 = $auQ0 := by $assocOrRfl:tactic
      have hauq1 : $auP1 + 8#64 = $auQ1 := by rw [BitVec.add_assoc]; rfl
      have hauq2 : $auP2 + 8#64 = $auQ2 := by rw [BitVec.add_assoc]; rfl
      iStart as [#hctx ha48 hu_o hpoly_o hcur hdata hh]
      unfold $UOwn; iDestruct hu_o as ⟨%hb_uc, hauth_o, hepoch_o⟩
      have hcall_auth : ∀ (aInit : ProtoAuthenticator),
          aInit = curU.auth.getD default → (mode = .canon → curU.auth = none) →
          (ctx ∗ ptsToUninit (ab 0) 48 ∗ AuthFlexOwn (mode == .canon, mode == .canon) block $ucPtr aInit ∗
            ptsToU64 ($ucPtr + 0x30#64) .full curU.epoch ∗ $restPolyOwn ∗
            ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest_in ∗ ptsTo dataPtr dq bs ∗ heap pa_in sa_in) ⊢
          $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
            .lengthDelimited $bAuthCall $bAuthCallArgs := by
        intro aInit ha_init ha_can
        have herr_a : ∀ e, mergeMessage ProtoAuthenticator.mergeField wt_in aInit rest_in 97 = .error e →
            $umf curU 2#32 wt_in rest_in 97 = .error e := by
          intro e he; subst ha_init; simp [$umf:term, mergeOptMessage_err he, Bind.bind, Except.bind]
        have hok_a : ∀ a' r', mergeMessage ProtoAuthenticator.mergeField wt_in aInit rest_in 97 = .ok (a', r') →
            $umf curU 2#32 wt_in rest_in 97 = .ok ({ curU with auth := some a' }, r') := by
          intro a' r' hok; subst ha_init; simp [$umf:term, mergeOptMessage_ok hok, Bind.bind, Except.bind]
        have ⟨hsub_p, hsub_s, hsub_can, hcan_a_eq⟩ := innerBudgetU_sub_msg_budget
          (subSc := authStepCanon) (subF0 := (mode == .canon, mode == .canon)) (nextF := ())
          $hupre (by decide : 1 ≤ 3) hgt hdk1 hdv_in hlen_in hcur_in_le hgt_in hdk_in2
          herr_out hout_split herr_a (fun a' r' hok => ⟨{ curU with auth := some a' }, hok_a a' r' hok⟩)
          (fun hcm f' p s hsc_e => by
            have hnone := ha_can hcm; have hinit : aInit = default := by rw [ha_init, hnone]; rfl
            subst hcm; subst hinit
            rcases hmc : mergeMsgCanon ProtoAuthenticator.mergeField authStepCanon wt_in (true, true) default rest_in 97 with _ | ⟨rf, p0, s0⟩
            · simp [$usc:term, hnone, hmc] at hsc_e
            · simp [$usc:term, hnone, hmc] at hsc_e; rcases hsc_e with ⟨hp0, hs0⟩; cases f'; subst hp0 hs0
              exact ⟨rfl, rf, by simpa only [beq_self_eq_true] using hmc⟩)
          hloop_in hb hb_in
        have hspec_a := fnSpecAt_atom_add_zero (fnSpecAt_subMessageMerge
          (sub_message_merge_u_ok (merge_authenticator_unified_atom_ok deps $ucPtr bufPtrPtr slicePtr
            (dataPtr + BitVec.ofNat 64 (bs.length - rest_in.length)) dq (mode == .canon, mode == .canon)
            aInit rest_in pa_in sa_in wt_in (by omega) hsub_can hcode_auth h_ro_cst8_48 hven_auth)))
        rw [show pl.atomAddr mergeAuthenticatorAtom.id + 0#64 = ($cfgName pl ($mcsName deps)).symAddr 4 from rfl] at hspec_a
        iStart as [#hctx ha48 ha_fl hep_o hpoly_o hcur hdata hh]
        pm_call_submsg hctx, hspec_a,
          (subMessageMergeV2Spec (fun b p _ u => AuthFlexOwn (mode == .canon, mode == .canon) b p u)
            ProtoAuthenticatorOwn ProtoAuthenticator.mergeField heap block wt_in 97 1
            $ucPtr bufPtrPtr slicePtr dataPtr dq aInit bs rest_in pa_in sa_in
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
            iDestruct (Entails.of_eq (uninit_split_8 (ab 0) 48 (by decide) (by decide))) with [ha48] as [ha8 ha40]
            wp_steps; wp_jump
            iApply ($errInPushName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
              rfl { curM with uc := some { curU with auth := some mErrA } } retA _ _ _ _ 1 (by decide) pa' sa' e hmm
              hstep_a.1 hstep_a.2.1 hstep_a.2.2.1 hstep_a.2.2.2)
            iFrame; $packAuthErr:tactic
        dsimp only; iDestruct hpostA as ⟨%pa', %sa', %hpe, ha', hcur', hd', hh'⟩
        have ⟨hlt_a, hr_a_sub⟩ := mergeMessage_suffix hsub
        have hr_a_sub_bs : rest_a = bs.drop (bs.length - rest_a.length) := by
          rw [hr_a_sub, hr_in_sub_bs, List.drop_drop]; congr 1; simp only [List.length_drop]; omega
        have ⟨hloop_in', hb_in'⟩ := innerBudgetU_step_ok $hupre hcur_in_le hgt_in hdk_in2 (hok_a a' rest_a hsub)
          (nextF := ())
          (fun hlin => by
            subst hlin; dsimp only [msgPhysNeedU, msgSlotsNeedU, mergePhysNeed, mergeSlotsNeed]
            rw [hsub]; dsimp only; exact ⟨Nat.mul_le_mul_left _ (by omega), Nat.mul_le_mul_left _ (by omega)⟩)
          hcan_a_eq hpe.2.1 hpe.2.2 hloop_in hb_in
        wp_steps; wp_branch hzr_a
        swap; · exfalso; simp [hpe.1] at hzr_a
        wp_steps; wp_jump; wp_steps; wp_branch hnz_a
        · exfalso; simp at hnz_a
        · iApply (ihIn { curU with auth := some a' } rest_a pa' sa' (by omega) (by omega) hr_a_sub_bs hloop_in' hb_in')
          iFrame; unfold $UOwn OptProtoAuthenticatorOwn; (try dsimp only); iSplit; · exact hb_uc
          · (try rw [bv64_add_nat_add]); iFrame
      rcases hopt_a : curU.auth with _ | a0
      · dsimp only [OptProtoAuthenticatorOwn]; iDestruct hauth_o as ⟨%tailA, %htA, hnicheA, htailA⟩
        iDestruct (ptsToU64_to_raw $ucPtr vecNoneNicheWord) with [hnicheA] as hnicheA
        wp_steps; wp_branch hne_a
        · exfalso; simp [vecNoneNicheWord, ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry] at hne_a
        · have hn_au := optAuth_none_to_uninit_v2 $ucPtr $auP1 $auP2 hau1 hau2 tailA htA.2
          (try rw [bv64_add_nat_add] at hn_au)
          iMod (hn_au) with [hnicheA htailA] as [$u0c:ident [$u10c:ident $u20c:ident]]
          wp_steps; wp_jump
          iApply (hcall_auth default (by rw [hopt_a]; rfl) (fun _ => hopt_a)); (try rw [bv64_add_nat_add]); iFrame
          iApply (authFlexOwn_of_v2_stps (mode == .canon) block $ucPtr $auP1 $auP2 $auQ0 $auQ1 $auQ2
            hau1 hau2 hauq0 hauq1 hauq2 htA.1); iFrame
      · have hlin := innerBudgetU_step_not_canon hgt_in hdk_in2 (by simp [$usc:term, hopt_a]) hb_in
        subst hlin; dsimp only [OptProtoAuthenticatorOwn]
        iDestruct (protoAuth_open_cap block $ucPtr a0) with [hauth_o] as ⟨%capA, %RA, %hcapA, hcapA_r, hRA⟩
        wp_steps; wp_branch hne_a
        · iDestruct (hcapA.2) with [hcapA_r hRA] as ha_fl
          iApply (hcall_auth a0 (by rw [hopt_a]; rfl) (fun h => nomatch h)); (try rw [bv64_add_nat_add]); iFrame
        · exfalso; rw [add_flags_niche_eq capA hcapA.1] at hne_a; cases hne_a
  )

set_option linter.unusedVariables false in
local macro "def_v2_inlined128_inner"
    kind:num cfgName:ident mcsName:ident wpName:ident outerIHName:ident inIHName:ident
    inEpochName:ident inAuthName:ident innerLoopName:ident
    errOutPushUcName:ident errInStoreName:ident machCFG:ident hints:ident : command => do
  let p := kind.getNat; let hasPoly := p != 0
  let ⟨M, U, Own, UOwn, UOpt, mf, umf, sc, usc, hpre, hupre, ucPtr, _, vecOk, szM, _, restPolyOwn, _, _, _, _, bInLoop, bInLoopArgs, _⟩ ← mkInfo128 p
  let packOuterFromUc ← `(tactic| (unfold $Own $UOpt; (try dsimp only); iFrame))
  let closeNilOuter ← if !hasPoly then
      `(tactic| (unfold $Own $UOpt; (try dsimp only); iFrame; iApply (ptsTo_nil_intro _); try iPureIntro))
    else
      `(tactic| (unfold $Own $UOpt; (try dsimp only); iFrame; iSplitL []; { iApply (ptsTo_nil_intro _); try iPureIntro }; iPureIntro; exact hb_m))
  let hvecStepArg ← if !hasPoly then `(term| trivial) else `(term| by (try dsimp only at hvec_cur ⊢); omega)
  `(
    private theorem $innerLoopName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
        {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs rest0 : List (BitVec 8)) (len : BitVec 64)
        (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}
        (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64) (hbs_max : bs.length ≤ deps.maxWireLen)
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
        (u0 : $U) (innerLen : BitVec 64) (innerRest0 : List (BitVec 8))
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
          f' = () ∧ ∃ rf, mergeMsgCanon $umf $usc .lengthDelimited () u0 rest 98 = some (rf, p, s))
        (hb_m : msgPtr.toNat + $szM ≤ 2 ^ 64)
        (hih_next : $outerIHName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab tailPost cur)
        (fuelIn : Nat) (curU : $U) (cur_in : List (BitVec 8)) (pa_in sa_in : Nat)
        (hfuel_in : cur_in.length ≤ fuelIn) (hcur_in_le : cur_in.length ≤ innerRest0.length)
        (hcur_in_sub : cur_in = bs.drop (bs.length - cur_in.length))
        (hloop_in : mergeLoopBin $umf (innerRest0.length - (innerRest0.length - innerLen.toNat)) u0 innerRest0 (innerRest0.length - innerLen.toNat) 97 =
          mergeLoopBin $umf (cur_in.length - (innerRest0.length - innerLen.toNat)) curU cur_in (innerRest0.length - innerLen.toNat) 97)
        (hb_in : InnerBudgetU mode $umf $usc deps.stepPhys deps.stepSlots curPhys curSlots
          () u0 innerRest0 (innerRest0.length - innerLen.toNat) 97 () curU cur_in pa_in sa_in) :
        (ctx ∗ ptsToUninit (ab 0) 48 ∗ $UOwn block $ucPtr .full curU ∗ $restPolyOwn ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur_in ∗ ptsTo dataPtr dq bs ∗ heap pa_in sa_in) ⊢
        $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
          .lengthDelimited $bInLoop $bInLoopArgs := by
      have hmax_lt := deps.h_maxWireLen_lt; have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
      have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds; have hstk := deps.baseCalleeStack_bounds
      have hchk_dv : ($cfgName pl ($mcsName deps)).checkCall (some 3) 1 2 (CallSig.c 1 2 deps.varintStack .sysv) false 0 0 = true :=
        checkCall_ofFn_c pl $machCFG $hints ($mcsName deps) 3 1 2 deps.varintStack
          (hstk := stackNeedU_varint_le deps 2 5600 128 (by decide) (by decide))
      revert curU cur_in pa_in sa_in hfuel_in hcur_in_le hcur_in_sub hloop_in hb_in
      refine Nat.strongRecOn fuelIn fun fuelIn ihIn curU cur_in pa_in sa_in hfuel_in hcur_in_le hcur_in_sub hloop_in hb_in => ?_
      have hcur_in_lt64 : cur_in.length < 2 ^ 64 := by omega
      have hilim_lt64 : innerRest0.length - innerLen.toNat < 2 ^ 64 := by omega
      have hih_in : $inIHName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab tailPost curM curPhys curSlots u0 innerLen innerRest0 cur_in :=
        fun nu nc np ns hlt hle => ihIn nc.length (by omega) nu nc np ns (Nat.le_refl _) hle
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
      iStart as [#hctx ha48 hu_o hpoly_o hcur hdata hh]
      pm_step_subcur bufPtrPtr, slicePtr, dataPtr, bs, cur_in, hcur
      wp_branch hls_in
      · have hle_in := pm_ofNat_le_of_ls hcur_in_lt64 hilim_lt64 hls_in
        wp_steps; wp_branch hne_in
        · have hne_lim_in := pm_ofNat_ne_of_subPState hcur_in_lt64 hilim_lt64 hne_in
          obtain ⟨hlin, e, hmm, hp_e, hpa_rem, hs_e, hsa_rem⟩ := h_in_err_of_none (inner_none_of_eof_gen hle_in hne_lim_in)
          iMod (forget_subCursor_v2 bufPtrPtr slicePtr dataPtr bs cur_in) with [hcur] as [hbp' hsp']
          iDestruct (Entails.of_eq (uninit_48_for_err8 (ab 0))) with [ha48] as [ha8 ha40]
          wp_steps; wp_jump
          iApply ($errInStoreName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
            hlin { curM with uc := some curU } 8 (by decide) [] (by decide) pa_in sa_in e hab0 hmm hp_e hs_e hpa_rem hsa_rem)
          dsimp only [List.length_nil, Nat.add_zero, Nat.sub_zero]
          $closeNilOuter:tactic
        · have heq_lim_in := pm_ofNat_eq_of_subPState hcur_in_lt64 hilim_lt64 hne_in
          have hsub_ok := inner_exit_ok_gen $hupre hdv_in (by omega) hir_sub hcur_in_sub hlen_in heq_lim_in hloop_in
          have ⟨hloop', hb'⟩ := innerBudgetU_exit_loopU $hpre hgt hdk1 hdv_in hlen_in heq_lim_in
            (hok_out curU cur_in hsub_ok) hcan_sc hloop_eq hb hb_in
          wp_steps; wp_jump
          iApply (hih_next { curM with uc := some curU } cur_in pa_in sa_in (by omega) (by omega)
            $hvecStepArg hloop' hb')
          $packOuterFromUc:tactic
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
      rw [show pl.atomAddr decodeVarintAtom.id + 0#64 = ($cfgName pl ($mcsName deps)).symAddr 3 from rfl] at hspec_dv_k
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
        · iApply ($errOutPushUcName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
            rfl .lengthDelimited { curM with uc := some curU } ret1_k 0 (by decide) pa' sa' e hmm
            (by omega) (by omega) (by omega) (by omega))
          $packOuterFromUc:tactic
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
        iMod (forget_subCursor_v2 bufPtrPtr slicePtr dataPtr bs rest_in) with [hcur] as [hbp' hsp']
        iDestruct (Entails.of_eq (uninit_48_for_err16 (ab 0))) with [ha48] as [ha8 [ha8b ha32]]
        wp_steps; wp_jump
        iApply ($errInStoreName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
          hlin { curM with uc := some curU } 4 (by decide) (leBytes64 keyIn) (by simp) pa_in sa_in e hab0 hmm hp_e hs_e hpa_rem hsa_rem)
        rw [length_leBytes64]; $packOuterFromUc:tactic
      have hhi_in_eq : keyIn >>> 32 = 0#64 := bne_eq_false_iff_eq.mp hhi_in
      wp_steps; wp_branch hwt6_in
      · have hwt_ge : 6 ≤ (keyIn &&& 7#64).toNat := by
          have hcs : 6#64 ≤ (keyIn &&& 7#64) := by simpa using hwt6_in
          rw [BitVec.le_def] at hcs; exact hcs
        obtain ⟨hlin, e, hmm, hp_e, hpa_rem, hs_e, hsa_rem⟩ := h_in_err_of_none
          (inner_none_of_dk_err_gen hgt_in (by simp [decodeKey_err_of_wt_ge6 hdv_ki hhi_in_eq (by omega)]))
        iMod (forget_subCursor_v2 bufPtrPtr slicePtr dataPtr bs rest_in) with [hcur] as [hbp' hsp']
        iDestruct (Entails.of_eq (uninit_48_for_err16 (ab 0))) with [ha48] as [ha8 [ha8b ha32]]
        wp_steps; wp_jump
        iApply ($errInStoreName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
          hlin { curM with uc := some curU } 3 (by decide) (leBytes64 (keyIn &&& 7#64)) (by simp) pa_in sa_in e hab0 hmm hp_e hs_e hpa_rem hsa_rem)
        rw [length_leBytes64]; $packOuterFromUc:tactic
      have hwt_in_lt : (keyIn &&& 7#64).toNat < 6 := by
        have hcs : ¬ (6#64 ≤ (keyIn &&& 7#64)) := by simpa using hwt6_in
        rw [BitVec.le_def] at hcs; change ¬ (6 ≤ (keyIn &&& 7#64).toNat) at hcs; omega
      wp_steps; wp_branch htag0_in
      · obtain ⟨hlin, e, hmm, hp_e, hpa_rem, hs_e, hsa_rem⟩ := h_in_err_of_none
          (inner_none_of_dk_err_gen hgt_in (by simp [decodeKey_err_of_zero_tag hdv_ki hhi_in_eq hwt_in_lt (by simpa using htag0_in)]))
        iMod (forget_subCursor_v2 bufPtrPtr slicePtr dataPtr bs rest_in) with [hcur] as [hbp' hsp']
        iDestruct (Entails.of_eq (uninit_48_for_err8 (ab 0))) with [ha48] as [ha8 ha40]
        wp_steps; wp_jump
        iApply ($errInStoreName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
          hlin { curM with uc := some curU } 5 (by decide) [] (by decide) pa_in sa_in e hab0 hmm hp_e hs_e hpa_rem hsa_rem)
        dsimp only [List.length_nil, Nat.add_zero, Nat.sub_zero]
        $closeNilOuter:tactic
      have htag_in_ne0 : keyIn.truncate 32 >>> 3 ≠ 0#32 := by simpa using htag0_in
      obtain ⟨wt_in, hwt_in_tr8, _, _, hdk_in⟩ := decodeKey_ok_of_checks hdv_ki hhi_in_eq hwt_in_lt htag_in_ne0
      wp_steps; wp_branch hin1
      · have hin1_eq : keyIn.truncate 32 >>> 3 = 1#32 := pm_tag_eq (by simpa using hin1)
        iApply ($inEpochName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab
          hab0 hbs_max hdv0 hr0_le hlen_le curM cur rest curPhys curSlots hcur_le hgt hdk1 hloop_eq hb
          u0 innerLen innerRest0 hdv_in hir_le hrest_lt hlen_in herr_out hout_split hb_m
          curU cur_in rest_in pa_in sa_in keyIn wt_in hcur_in_le hgt_in hlt_dvk hr_in_sub_bs
          hwt_in_tr8 hwt_in_lt (by rwa [← hin1_eq]) hloop_in hb_in hih_in); iFrame
      have hin1_ne : keyIn.truncate 32 >>> 3 ≠ 1#32 := pm_tag_ne (by simpa using hin1)
      wp_steps; wp_branch hin2
      · have hin2_ne : keyIn.truncate 32 >>> 3 ≠ 2#32 := pm_tag_ne (by simpa using hin2)
        have hlin := innerBudgetU_step_not_canon hgt_in hdk_in (by simp [$usc:term, beq_iff_eq, hin1_ne, hin2_ne]) hb_in
        subst hlin
        have hchk_sk : ($cfgName pl ($mcsName deps)).checkCall (some 2) 4 1 (CallSig.c 4 1 deps.skipStack .sysv) false 0 0 = true :=
          checkCall_ofFn_c pl $machCFG $hints ($mcsName deps) 2 4 1 deps.skipStack (hstk := by
            dsimp only [$mcsName:term, $hints:term, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
        have hp_s := inner_has_step_lin $hupre hgt hdk1 hdv_in hlen_in hcur_in_le hgt_in hout_split hb.1 hb_in.1
        have hs_s := inner_has_step_lin $hupre hgt hdk1 hdv_in hlen_in hcur_in_le hgt_in hout_split hb.2 hb_in.2
        have hspec_sk_in := fnSpecAt_atom_add_zero (fnSpecAt_subSkipField
          (sub_skip_field_u_ok deps rfl wt_in (keyIn.truncate 32 >>> 3) 97 bufPtrPtr slicePtr dataPtr dq bs rest_in pa_in sa_in (by omega)))
        rw [show pl.atomAddr skipFieldAtom.id + 0#64 = ($cfgName pl ($mcsName deps)).symAddr 2 from rfl] at hspec_sk_in
        pm_call_skip hctx, hspec_sk_in,
          (subSkipFieldV2Spec heap block wt_in (keyIn.truncate 32 >>> 3) 97 bufPtrPtr slicePtr dataPtr dq bs rest_in pa_in sa_in deps.skipPhys deps.skipSlots deps.skipStack),
          [hcur hdata hh], ⟨hwt_in_tr8.symm, pm_tag_trunc32_zext64 _, rfl, rfl, by omega, by omega, by omega⟩ => retSk hpostSk
        rcases hsk_r : skipField wt_in (keyIn.truncate 32 >>> 3) rest_in 97 with esk | rest_sk
        · dsimp only; iDestruct hpostSk as ⟨%pa', %sa', %hpe, hb', hs', hd', herr, hh'⟩
          iDestruct (pm_err_ptr_ne_zero (block := block) (errPtr := retSk) (k := 0)) with [herr] as [%hne0 herr]
          obtain ⟨_, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none $hpre $hupre hdv0 hlen_le hgt hdk1 hdv_in hlen_in herr_out
            (inner_none_of_field_err_gen hgt_in hdk_in
              (show $umf curU (keyIn.truncate 32 >>> 3) wt_in rest_in 97 = .error esk by
                simp [$umf:term, beq_iff_eq, hin1_ne, hin2_ne, hsk_r, Bind.bind, Except.bind])) hloop_in hloop_eq hb hb_in
          have hp_le := hb_in.1; have hs_le := hb_in.2
          have hstep_sk := inner_varint_err_budget hbp_err hbs_err hp_le hs_le hpe.1 hpe.2
            (by omega) (by omega) (by omega) (by omega) (by omega)
          wp_steps; wp_jump; wp_steps; wp_branch hnz_sk
          · iApply ($errOutPushUcName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
              rfl .lengthDelimited { curM with uc := some curU } retSk 0 (by decide) pa' sa' e hmm
              (by omega) (by omega) (by omega) (by omega))
            $packOuterFromUc:tactic
          · exfalso; exact hne0 (by simpa using hnz_sk)
        dsimp only; iDestruct hpostSk as ⟨%hpok_sk, hcur, hdata, hh⟩
        have ⟨hlt_sk, hr_sk_sub⟩ := skipField_suffix hsk_r
        have hr_sk_sub_bs : rest_sk = bs.drop (bs.length - rest_sk.length) := by
          rw [hr_sk_sub, hr_in_sub_bs, List.drop_drop]; congr 1; simp only [List.length_drop]; omega
        have ⟨hloop_in', hb_in'⟩ := innerBudgetU_step_ok $hupre hcur_in_le hgt_in hdk_in
          (by simp [$umf:term, beq_iff_eq, hin1_ne, hin2_ne, hsk_r, Bind.bind, Except.bind] : $umf curU _ wt_in rest_in 97 = .ok (curU, rest_sk))
          (costP := 0) (costS := 0) (nextF := ())
          (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩) (fun (h : BudgetMode.linear = .canon) => nomatch h) (Nat.le_refl _) (Nat.le_refl _) hloop_in hb_in
        simp only [Nat.sub_zero] at hb_in'
        wp_steps; wp_jump; wp_steps; wp_branch hnz_sk
        · exfalso; simp [hpok_sk] at hnz_sk
        · iApply (hih_in curU rest_sk pa_in sa_in (by omega) (by omega) hr_sk_sub_bs hloop_in' hb_in'); iFrame
      have hin2_eq : keyIn.truncate 32 >>> 3 = 2#32 := pm_tag_eq (by simpa using hin2)
      iApply ($inAuthName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab
        hbs_max hcode_auth h_ro_cst8_48 hven_auth hdv0 hr0_le hlen_le curM cur rest curPhys curSlots hcur_le hgt hdk1 hloop_eq hb
        u0 innerLen innerRest0 hdv_in hir_le hrest_lt hlen_in herr_out hout_split hb_m
        curU cur_in rest_in pa_in sa_in keyIn wt_in hcur_in_le hgt_in hlt_dvk hr_in_sub_bs
        hwt_in_tr8 (by rwa [← hin2_eq]) hloop_in hb_in hih_in); iFrame
  )

set_option linter.unusedVariables false in
local macro "def_v2_inlined128_out_tag2"
    kind:num cfgName:ident mcsName:ident wpName:ident outerIHName:ident outTag2Name:ident
    errOutPushName:ident machCFG:ident hints:ident : command => do
  let p := kind.getNat
  if p == 0 then
    `(private theorem $outTag2Name : True := trivial)
  else
    let isEnc := p == 2
    let ⟨M, _, Own, _, UOpt, mf, _, sc, _, hpre, _, ucPtr, _, vecOk, _, _, _, _, codeSubTy, venSubTy, _, _, _, _⟩ ← mkInfo128 p
    let vecLen ← if isEnc then `(term| fun (m : V1State.Chunked.Ct2Sampled) => optEncMax m.sendingCt2)
                 else `(term| fun (m : V1State.Chunked.NoHeaderReceived) => optDecMax m.receivingHdr)
    let subAtom ← if isEnc then `(ident| mergePolyEncoderAtom) else `(ident| mergePolyDecoderAtom)
    let subTy ← if isEnc then `(term| PolynomialEncoder) else `(term| PolynomialDecoder)
    let subMf ← if isEnc then `(term| PolynomialEncoder.mergeField) else `(term| PolynomialDecoder.mergeField)
    let subSc ← if isEnc then `(ident| polyEncStepCanon) else `(ident| polyDecStepCanon)
    let subFlex ← if isEnc then `(ident| PolyEncFlexOwn) else `(ident| PolyDecFlexOwn)
    let subPb ← if isEnc then `(ident| PolynomialEncoderPBOwn) else `(ident| PolynomialDecoderPBOwn)
    let subOpt ← if isEnc then `(ident| OptPolyEncoderPBOwn) else `(ident| OptPolyDecoderPBOwn)
    let subMerge ← if isEnc then `(ident| merge_polynomial_encoder_unified_atom_ok) else `(ident| merge_polynomial_decoder_unified_atom_ok)
    let subNone ← if isEnc then `(ident| optPolyEnc_none_to_uninit_0) else `(ident| optPolyDec_none_to_uninit_0)
    let subDef ← if isEnc then `(ident| polyEncFlexOwn_of_v2_stps_0) else `(ident| polyDecFlexOwn_of_v2_stps_0)
    let subOpen ← if isEnc then `(ident| polyEncPBOwn_open_cap) else `(ident| polyDecPBOwn_open_cap)
    let padDrop ← if isEnc then `(term| 44) else `(term| 25)
    let getFld ← if isEnc then `(term| fun (m : V1State.Chunked.Ct2Sampled) => m.sendingCt2)
                 else `(term| fun (m : V1State.Chunked.NoHeaderReceived) => m.receivingHdr)
    let setFld ← if isEnc then `(term| fun (m : V1State.Chunked.Ct2Sampled) v => { m with sendingCt2 := v })
                 else `(term| fun (m : V1State.Chunked.NoHeaderReceived) v => { m with receivingHdr := v })
    let u0c := Lean.mkIdent `u0_clean
    let u10c := Lean.mkIdent `u10_clean
    let u20c := Lean.mkIdent `u20_clean
    let destructSubNone ← if isEnc then
      `(tactic| iMod ($subNone msgPtr tail ht_p.2) with [hniche htail] as [$u0c:ident [$u10c:ident [$u20c:ident [u30 hpad]]]])
    else
      `(tactic| iMod ($subNone msgPtr tail ht_p.2) with [hniche htail] as [$u0c:ident [$u10c:ident [u20 hpad]]])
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
      `(term| $subMerge deps msgPtr bufPtrPtr slicePtr
          (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) dq subInit rest curPhys curSlots wt_f
          (by omega) ($mkLenLeTerm) ($mkLenLeTerm) hgrow_min hsub_can hcode_sub hven_sub)
    else
      `(term| $subMerge deps msgPtr bufPtrPtr slicePtr
          (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) dq subInit rest curPhys curSlots wt_f
          (by omega) ($mkLenLeTerm) hgrow_min hsub_can hcode_sub hven_sub)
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
      private theorem $outTag2Name {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
          {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
          {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
          (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
          (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
          (msg : $M) (bs rest0 : List (BitVec 8)) (len : BitVec 64)
          (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}
          (hbs_max : bs.length ≤ deps.maxWireLen)
          (hgrow_min : mode = .linear → 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots)
          (hcode_sub : $codeSubTy) (hven_sub : $venSubTy)
          (hdv0 : decodeVarint bs = .ok (len, rest0)) (hr0_le : rest0.length ≤ bs.length) (hlen_le : len.toNat ≤ rest0.length)
          (curM : $M) (cur rest : List (BitVec 8)) (curPhys curSlots : Nat) (keyVal : BitVec 64) (wt_f : WireType)
          (hcur_le : cur.length ≤ rest0.length) (hvec_cur : $vecOk curM cur.length deps.maxVecCap)
          (hgt : rest0.length - len.toNat < cur.length) (hlt_dv : rest.length < cur.length)
          (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
          (hdk2 : decodeKey cur = .ok ((2#32, wt_f), rest))
          (hloop_eq : mergeLoopBin $mf (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 98 =
            mergeLoopBin $mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 98)
          (hb : LoopBudgetU mode $mf $sc deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots
            3 physAvail slotsAvail () msg bs 99 () curM cur (rest0.length - len.toNat) 98 curPhys curSlots)
          (hih_next : $outerIHName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab tailPost cur) :
          (ctx ∗ ptsToUninit (ab 0) 48 ∗ $Own block msgPtr .full curM ∗
            ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
          $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
            .lengthDelimited 16 [.i64 msgPtr, .i64 (keyVal &&& 7#64), .i64 bufPtrPtr, .i64 8#64, .i64 slicePtr,
              .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 vecNoneNicheWord, .i64 1#64] := by
        have hmax_lt := deps.h_maxWireLen_lt; have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
        have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds; have hstk := deps.baseCalleeStack_bounds
        have hchk_sub : ($cfgName pl ($mcsName deps)).checkCall (some 5) 3 1 (CallSig.c 3 1 (deps.stackNeedU 0 5424) .sysv) false 0 0 = true :=
          checkCall_ofFn_c pl $machCFG $hints ($mcsName deps) 5 3 1 (deps.stackNeedU 0 5424)
            (hstk := stackNeedU_sub_le deps 0 2 5424 5600 128 (by decide) (by decide) (by decide))
        iStart as [#hctx ha48 hmsg hcur hdata hh]
        unfold $Own; iDestruct hmsg as ⟨%hb_m, hsub_o, huc_rest⟩
        have hcall_poly : ∀ (subInit : $subTy),
            subInit = (($getFld) curM).getD default → (mode = .canon → ($getFld) curM = none) →
            (ctx ∗ ptsToUninit (ab 0) 48 ∗ $subFlex (mode == .canon) block msgPtr subInit ∗
              $UOpt block $ucPtr .full curM.uc ∗
              ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
            $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
              .lengthDelimited 18 [.i64 (keyVal &&& 7#64), .i64 msgPtr, .i64 bufPtrPtr, .i64 slicePtr,
                .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 vecNoneNicheWord, .i64 8#64, .i64 1#64] := by
          intro subInit hsub_init hsub_can0
          have herr_imp : ∀ e, mergeMessage $subMf wt_f subInit rest 98 = .error e → $mf curM 2#32 wt_f rest 98 = .error e := by
            intro e he; subst hsub_init; simp [$mf:term, mergeOptMessage_err he, Bind.bind, Except.bind]
          have hok_imp : ∀ s' rest', mergeMessage $subMf wt_f subInit rest 98 = .ok (s', rest') →
              $mf curM 2#32 wt_f rest 98 = .ok (($setFld) curM (some s'), rest') := by
            intro s' rest' hok; subst hsub_init; simp [$mf:term, mergeOptMessage_ok hok, Bind.bind, Except.bind]
          have ⟨hsub_p, hsub_s, hsub_can, hcan_eq⟩ := sub_msg_need_le_u
            (subSc := $subSc) (subF0 := ()) (nextF := ()) (by decide : 1 ≤ 3) hgt hlt_dv hdk2
            herr_imp (fun s' rest' hok => ⟨($setFld) curM (some s'), hok_imp s' rest' hok⟩)
            (fun hcan f' p s hsc => by
              have hnone := hsub_can0 hcan; have hinit_eq : subInit = default := by rw [hsub_init, hnone]; rfl
              subst hcan; subst hinit_eq; dsimp only at hnone
              rcases hmc : mergeMsgCanon $subMf $subSc wt_f () default rest 98 with _ | ⟨rf, p0, s0⟩
              · simp [$sc:term, hnone, hmc] at hsc
              · simp [$sc:term, hnone, hmc] at hsc; rcases hsc with ⟨hp0, hs0⟩; cases f'; subst hp0 hs0; exact ⟨rfl, rf, rfl⟩) hb
          have hspec_s := fnSpecAt_atom_add_zero (fnSpecAt_subMessageMerge (sub_message_merge_u_ok ($subCallTerm)))
          rw [show pl.atomAddr ($subAtom).id + 0#64 = ($cfgName pl ($mcsName deps)).symAddr 5 from rfl] at hspec_s
          iStart as [#hctx ha48 hsub_fl huc_r hcur hdata hh]
          pm_call_submsg hctx, hspec_s,
            (subMessageMergeV2Spec (fun b p _ u => $subFlex (mode == .canon) b p u) $subPb $subMf
              heap block wt_f 98 1 msgPtr bufPtrPtr slicePtr dataPtr dq subInit bs rest curPhys curSlots
              (msgPhysNeedU mode $subMf $subSc deps.stepPhys deps.errPhys 1 wt_f () subInit rest 98)
              (msgSlotsNeedU mode $subMf $subSc deps.stepSlots deps.errSlots 1 wt_f () subInit rest 98)
              (deps.stackNeedU 0 5424)),
            [hsub_fl hcur hdata hh], ⟨pm_wt_tr32_tr8 _ hwt_tr8, rfl, rfl, by decide, by omega, hsub_p, hsub_s⟩ => retS hpostS
          rcases hsub : mergeMessage $subMf wt_f subInit rest 98 with esub | ⟨s', rest'⟩
          · dsimp only; iDestruct hpostS as ⟨%mErrS, %pa', %sa', %hpe, hsub', hb', hs', hd', herr, hh'⟩
            iDestruct (pm_err_ptr_ne_zero (block := block) (errPtr := retS) (k := 1)) with [herr] as [%hne0 herr]
            obtain ⟨hlin, e, hmm, _, _⟩ := loopU_err_of_field $hpre hdv0 hlen_le hgt hdk2 (herr_imp esub hsub) hloop_eq hb
            subst hlin; obtain ⟨hbp, hbs⟩ := hb
            dsimp only [msgPhysNeedU, msgSlotsNeedU, mergeSlotsNeed] at hpe
            have ⟨hep_rem, hpa_rem⟩ := sub_msg_err_rem (by decide : 1 < 3) hgt hdk2 hsub (herr_imp esub hsub) hpe.1 hbp
            have ⟨hes_rem, hsa_rem⟩ := sub_msg_err_rem (by decide : 1 < 3) hgt hdk2 hsub (herr_imp esub hsub) hpe.2 hbs
            wp_steps; wp_branch hnz
            · iDestruct (Entails.of_eq (uninit_split_8 (ab 0) 48 (by decide) (by decide))) with [ha48] as [ha8 ha40]
              wp_steps; wp_jump
              iApply ($errOutPushName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
                rfl .lengthDelimited (($setFld) curM (some mErrS)) retS _ _ _ _ 1 (by decide) pa' sa' e hmm
                (by omega) (by omega)
                (by dsimp only [msgPhysNeedU] at hpa_rem ⊢; omega)
                (by dsimp only [msgSlotsNeedU, mergeSlotsNeed] at hsa_rem ⊢; omega))
              iFrame; unfold $Own $subOpt; (try dsimp only); iSplit; { exact hb_m }; iFrame
            · exfalso; exact hne0 (by simpa using hnz)
          · dsimp only; iDestruct hpostS as ⟨%pa', %sa', %hpe, hsub', hcur', hd', hh'⟩
            have ⟨hlt_s, _⟩ := mergeMessage_suffix hsub
            have hvec' : $vecLen (($setFld) curM (some s')) + rest'.length ≤ deps.maxVecCap := by skip; $vecOkTac
            have ⟨hloop', hb'⟩ := sub_msg_ok_loopU $hpre hgt hlt_dv hdk2 hsub (hok_imp s' rest' hsub) hcan_eq hpe.2.1 hpe.2.2 hloop_eq hb
            wp_steps; wp_branch hnz
            · exfalso; simp [hpe.1] at hnz
            · wp_steps; wp_branch hzr
              · iApply (hih_next (($setFld) curM (some s')) rest' pa' sa' (by omega) (by omega) hvec' hloop' hb')
                iFrame; unfold $Own $subOpt; (try dsimp only); iSplit; { exact hb_m }; iFrame
              · exfalso; simp [hpe.1] at hzr
        rcases hopt : ($getFld) curM with _ | v0
        · dsimp only at hopt; rw [hopt]; dsimp only [$subOpt:term]
          iDestruct hsub_o as ⟨%tail, %ht_p, hniche, htail⟩
          iDestruct (ptsToU64_to_raw msgPtr vecNoneNicheWord) with [hniche] as hniche
          wp_steps; wp_branch hne
          · exfalso; simp [vecNoneNicheWord, ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry] at hne
          · $destructSubNone:tactic
            wp_steps; wp_jump
            iApply (hcall_poly default (by dsimp only; rw [hopt]; rfl) (fun _ => by dsimp only; exact hopt))
            iFrame; try dsimp only
            iApply ($subDef (mode == .canon) block msgPtr (tail.drop $padDrop) ht_p.1 (by simp [ht_p.2])); iFrame
        · dsimp only at hopt
          have hlin := loopU_step_not_canon hgt hdk2 (by simp [$sc:term, hopt]) hb
          subst hlin; rw [hopt]; dsimp only [$subOpt:term]
          iDestruct ($subOpen block msgPtr v0) with [hsub_o] as ⟨%cap, %R, %hcap_r, hcap_r, hR⟩
          wp_steps; wp_branch hne
          · iDestruct (hcap_r.2) with [hcap_r hR] as hsub_fl
            iApply (hcall_poly v0 (by dsimp only; rw [hopt]; rfl) (fun h => nomatch h)); iFrame
          · exfalso; rw [add_flags_niche_eq cap hcap_r.1] at hne; cases hne
    )

set_option linter.unusedVariables false in
local macro "def_v2_inlined128_out_tag1"
    kind:num cfgName:ident mcsName:ident wpName:ident outerIHName:ident innerLoopName:ident outTag1Name:ident
    errOutPushUcName:ident errInFromName:ident errInStoreName:ident machCFG:ident hints:ident : command => do
  let p := kind.getNat; let hasPoly := p != 0
  let ⟨M, U, Own, UOwn, UOpt, mf, umf, sc, usc, hpre, hupre, ucPtr, epPtr, vecOk, szM, assocOrRfl, restPolyOwn, _, _, _, _, _, _, _⟩ ← mkInfo128 p
  let openOuterForTag1 ← if !hasPoly then `(tactic| (unfold $Own; have _hrest_emp : AtomSep.emp ⊢ AtomSep.emp := Entails.rfl))
                         else `(tactic| (unfold $Own; iDestruct hmsg as ⟨%hb_m, hpoly, hmsg⟩))
  let packOuterFromUcIn ← if !hasPoly then `(tactic| (try (unfold $Own $UOpt; dsimp only; iFrame)))
                          else `(tactic| (unfold $Own $UOpt; (try dsimp only); iFrame))
  let hbMNone ← if !hasPoly then `(term| htU.1) else `(term| hb_m)
  let hbMSome ← if !hasPoly then `(term| hb_uc) else `(term| hb_m)
  let bOutTag1 := Lean.Syntax.mkNumLit (if hasPoly then "21" else "16")
  let bOutTag1Args ← if hasPoly then
    `(term| [.i64 msgPtr, .i64 (keyVal &&& 7#64), .i64 vecNoneNicheWord, .i64 bufPtrPtr, .i64 slicePtr,
             .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 1#64, .i64 8#64])
  else
    `(term| [.i64 msgPtr, .i64 (keyVal &&& 7#64), .i64 vecNoneNicheWord, .i64 bufPtrPtr, .i64 slicePtr,
             .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 1#64])
  let bInStart := Lean.Syntax.mkNumLit (if hasPoly then "23" else "18")
  let bInStartArgs ← if hasPoly then
    `(term| [.i64 (keyVal &&& 7#64), .i64 bufPtrPtr, .i64 slicePtr,
             .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 msgPtr, .i64 1#64, .i64 vecNoneNicheWord, .i64 8#64])
  else
    `(term| [.i64 (keyVal &&& 7#64), .i64 bufPtrPtr, .i64 slicePtr,
             .i64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .i64 msgPtr, .i64 1#64, .i64 vecNoneNicheWord])
  `(
    private theorem $outTag1Name {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
        {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs rest0 : List (BitVec 8)) (len : BitVec 64)
        (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}
        (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64) (hbs_max : bs.length ≤ deps.maxWireLen)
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
        (ctx ∗ ptsToUninit (ab 0) 48 ∗ $Own block msgPtr .full curM ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
        $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
          .lengthDelimited $bOutTag1 $bOutTag1Args := by
      have hmax_lt := deps.h_maxWireLen_lt; have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
      have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds; have hstk := deps.baseCalleeStack_bounds
      have hchk_dv : ($cfgName pl ($mcsName deps)).checkCall (some 3) 1 2 (CallSig.c 1 2 deps.varintStack .sysv) false 0 0 = true :=
        checkCall_ofFn_c pl $machCFG $hints ($mcsName deps) 3 1 2 deps.varintStack
          (hstk := stackNeedU_varint_le deps 2 5600 128 (by decide) (by decide))
      have hep_addr : $ucPtr + 0x30#64 = $epPtr := by $assocOrRfl:tactic
      iStart as [#hctx ha48 hmsg hcur hdata hh]
      $openOuterForTag1:tactic
      have h_in_start : ∀ (u0 : $U) (hb_m_in : msgPtr.toNat + $szM ≤ 2 ^ 64),
          u0 = curM.uc.getD default → (mode = .canon → curM.uc = none) →
          (ctx ∗ ptsToUninit (ab 0) 48 ∗ $UOwn block $ucPtr .full u0 ∗ $restPolyOwn ∗
            ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
          $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
            .lengthDelimited $bInStart $bInStartArgs := by
        intro u0 hb_m_in hu0_eq hu0_can
        have herr_out : ∀ e, mergeMessage $umf wt_f u0 rest 98 = .error e → $mf curM 1#32 wt_f rest 98 = .error e := by
          intro e he; subst hu0_eq; simp [$mf:term, mergeOptMessage_err he, Bind.bind, Except.bind]
        have hok_out : ∀ u' rest', mergeMessage $umf wt_f u0 rest 98 = .ok (u', rest') →
            $mf curM 1#32 wt_f rest 98 = .ok ({ curM with uc := some u' }, rest') := by
          intro u' rest' hok; subst hu0_eq; simp [$mf:term, mergeOptMessage_ok hok, Bind.bind, Except.bind]
        iStart as [#hctx ha48 hu_o hpoly_o hcur hdata hh]
        wp_steps; wp_branch hwt_in
        · have hwt_ne2 := pm_wt_ne2_of_sub64 (keyVal &&& 7#64) hwt_tr8 hwt_lt (by simpa using hwt_in)
          have herr_in : mergeMessage $umf wt_f u0 rest 98 = .error (.unexpectedWireType .lengthDelimited wt_f) := by
            simp [mergeMessage, CryptoVerification.LibsignalSpqrV1.Proto.checkWireType, Bind.bind, Except.bind, Ne.symm hwt_ne2]
          obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field $hpre hdv0 hlen_le hgt hdk1 (herr_out _ herr_in) hloop_eq hb
          subst hlin
          iMod (forget_subCursor_v2 bufPtrPtr slicePtr dataPtr bs rest) with [hcur] as [hbp' hsp']
          iDestruct (Entails.of_eq (uninit_48_for_err10 (ab 0))) with [ha48] as [ha8 [ha1a [ha1b ha38]]]
          wp_steps; wp_jump
          iDestruct (pm_join2_b8 (ab 0) ((keyVal &&& 7#64).truncate 8) 2#8) with [ha1a ha1b] as htail2
          iApply ($errInFromName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
            rfl { curM with uc := some u0 } 6 (by decide) [((keyVal &&& 7#64).truncate 8), 2#8] (by simp)
            curPhys curSlots e hab0 hmm (by omega) (by omega)
            (by dsimp only [msgPhysNeedU] at hbp_err ⊢; omega)
            (by dsimp only [msgSlotsNeedU, mergeSlotsNeed] at hbs_err ⊢; omega))
          rw [show BitVec.ofNat 64 (8 + [((keyVal &&& 7#64).truncate 8), 2#8].length) = 10#64 from rfl,
              show 40 - [((keyVal &&& 7#64).truncate 8), 2#8].length = 38 from rfl]
          iFrame; $packOuterFromUcIn:tactic
        have hwt_eq2 := pm_wt_eq2_of_sub64 (keyVal &&& 7#64) hwt_tr8 (by simpa using hwt_in); subst hwt_eq2
        have ⟨hp_dv_in, hs_dv_in⟩ : deps.varintPhys ≤ curPhys ∧ deps.varintSlots ≤ curSlots := by
          cases mode with
          | linear => have ⟨hp_s, hs_s⟩ := loopBudgetU_has_step_lin hgt rfl hb; omega
          | canon => have ⟨hvp, hvs⟩ := deps.h_canon_varint rfl; omega
        have hdv_in_ok_or_lin : mode = .canon → (decodeVarint rest).isOk = true := by
          intro hcm; subst hcm; have hnone := hu0_can rfl
          have ⟨_, _, _, _, _, hsc_eq, _, _, _⟩ := AutoArm64W1S3Base.loopU_step_canon_info hgt hdk1 hb
          rcases hdv_c : decodeVarint rest with _ | ⟨_, _⟩
          · simp [$sc:term, hnone, mergeMsgCanon, hdv_c, Except.toOption] at hsc_eq
          · rfl
        have hspec_dv_in := fnSpecAt_atom_add_zero (fnSpecAt_subDecodeVarint
          (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots (by omega) (dv_ok_or_lin_of_canon hdv_in_ok_or_lin)))
        rw [show pl.atomAddr decodeVarintAtom.id + 0#64 = ($cfgName pl ($mcsName deps)).symAddr 3 from rfl] at hspec_dv_in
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
            · iApply ($errOutPushUcName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
                rfl .lengthDelimited { curM with uc := some u0 } ret1_in 0 (by decide) pa' sa' e hmm
                (by omega) (by omega)
                (by dsimp only [msgPhysNeedU] at hbp_err ⊢; omega)
                (by dsimp only [msgSlotsNeedU, mergeSlotsNeed] at hbs_err ⊢; omega))
              iFrame; $packOuterFromUcIn:tactic
            · exfalso; exact hne0 (by simpa using hnz)
        dsimp only; iDestruct hpostDvIn as ⟨%hpok_in, hcur, hdata, hh⟩
        have ⟨hlt_in0, _⟩ := decodeVarint_suffix hdv_in
        have hir_lt64 : innerRest0.length < 2 ^ 64 := by omega
        wp_steps; wp_branch hbz
        swap; · exfalso; simp [hpok_in.1] at hbz
        rw [hpok_in.2]
        pm_step_subcur bufPtrPtr, slicePtr, dataPtr, bs, innerRest0, hcur
        wp_branch hcs_in
        rotate_left
        · have hlt_len_in := pm_lt_of_not_cs hir_lt64 (by simpa using hcs_in)
          obtain ⟨e_in, herr_in⟩ := mergeMessage_of_bin_none $hupre
            (show mergeMessageBin $umf .lengthDelimited u0 rest 97 = none by unfold mergeMessageBin; simp [hdv_in, Except.toOption, hlt_len_in])
          obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field $hpre hdv0 hlen_le hgt hdk1 (herr_out _ herr_in) hloop_eq hb
          subst hlin
          iMod (forget_subCursor_v2 bufPtrPtr slicePtr dataPtr bs innerRest0) with [hcur] as [hbp' hsp']
          iDestruct (Entails.of_eq (uninit_48_for_err8 (ab 0))) with [ha48] as [ha8 ha40]
          wp_steps; wp_jump; wp_steps; wp_jump
          iApply ($errInStoreName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
            rfl { curM with uc := some u0 } 7 (by decide) [] (by decide) curPhys curSlots e hab0 hmm
            (by omega) (by omega)
            (by dsimp only [msgPhysNeedU] at hbp_err ⊢; omega)
            (by dsimp only [msgSlotsNeedU, mergeSlotsNeed] at hbs_err ⊢; omega))
          dsimp only [List.length_nil, Nat.add_zero, Nat.sub_zero]; iFrame
          iSplitL []; { iApply (ptsTo_nil_intro _); iFrame }; $packOuterFromUcIn:tactic
        have hlen_in := pm_le_of_sub_cs hir_lt64 (by simpa using hcs_in)
        rw [pm_sub_len_eq hir_lt64 hlen_in]
        have hout_split : ∀ nextM rest', $mf curM 1#32 .lengthDelimited rest 98 = .ok (nextM, rest') →
            ∃ uFin, mergeMessage $umf .lengthDelimited u0 rest 98 = .ok (uFin, rest') := by
          intro nextM rest' hm; subst hu0_eq
          rcases hmr : mergeMessage $umf .lengthDelimited (curM.uc.getD default) rest 98 with e | ⟨uFin, r'⟩
          · simp [$mf:term, mergeOptMessage_err hmr, Bind.bind, Except.bind] at hm
          · simp [$mf:term, mergeOptMessage_ok hmr, Bind.bind, Except.bind] at hm; rcases hm with ⟨_, hre⟩; subst hre; exact ⟨uFin, rfl⟩
        have hcan_sc : mode = .canon → ∀ f' p s, $sc () curM 1#32 .lengthDelimited rest = some (f', p, s) →
            f' = () ∧ ∃ rf, mergeMsgCanon $umf $usc .lengthDelimited () u0 rest 98 = some (rf, p, s) := by
          intro hcm f' p s hsc_eq
          have hnone := hu0_can hcm; have hinit : u0 = default := by rw [hu0_eq, hnone]; rfl
          subst hcm; subst hinit
          rcases hmc : mergeMsgCanon $umf $usc .lengthDelimited () default rest 98 with _ | ⟨rf, p0, s0⟩
          · simp [$sc:term, hnone, hmc] at hsc_eq
          · simp [$sc:term, hnone, hmc] at hsc_eq; rcases hsc_eq with ⟨hp0, hs0⟩; cases f'; subst hp0 hs0; exact ⟨rfl, rf, rfl⟩
        have hb_in0 := innerBudgetU_init hgt hdk1 hdv_in hlen_in (nextFOut := ()) hcan_sc hb
        iDestruct (LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.subCursor_expose_raw bufPtrPtr slicePtr dataPtr bs innerRest0)
          with [hcur] as [%hcb_ir hbp_ir hsp_ir hlp_ir]
        iDestruct (LibsignalBinary.Proofs.Spqr.ProtoMergeV2Defs.subCursor_reclose_raw bufPtrPtr slicePtr dataPtr bs innerRest0
          hcb_ir.1 hcb_ir.2.1 hcb_ir.2.2.1 hcb_ir.2.2.2.1 hcb_ir.2.2.2.2) with [hbp_ir hsp_ir hlp_ir] as hcur
        iApply ($innerLoopName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab
          hab0 hbs_max hcode_auth h_ro_cst8_48 hven_auth hdv0 hr0_le hlen_le curM cur rest curPhys curSlots
          hcur_le hvec_cur hgt hdk1 hloop_eq hb u0 innerLen innerRest0 hdv_in (Nat.le_of_lt hlt_in0) hlt_dv
          hcb_ir.2.1 hlen_in herr_out hok_out hout_split hcan_sc hb_m_in hih_next
          innerRest0.length u0 innerRest0 curPhys curSlots (Nat.le_refl _) (Nat.le_refl _) hcb_ir.2.1 rfl hb_in0)
        iFrame
      rcases hopt_uc : curM.uc with _ | u0
      · dsimp only [$UOpt:term]; iDestruct hmsg as ⟨%tailU, %htU, hnicheU, htailU⟩
        iDestruct (ptsToU64_to_raw $ucPtr nicheMinus2Word) with [hnicheU] as hnicheU
        wp_steps; wp_branch hne_uc
        · exfalso; simp [nicheMinus2Word, ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry] at hne_uc
        · have hn_uc := uc56_none_to_init_slots $ucPtr $epPtr hep_addr tailU htU.2
          (try rw [bv64_add_nat_add] at hn_uc)
          iMod (hn_uc) with [hnicheU htailU] as [u0 [ht40 u30]]
          wp_steps; wp_jump
          iApply (h_in_start ({ auth := none, epoch := 0#64 } : $U) $hbMNone (by rw [hopt_uc]; rfl) (fun _ => hopt_uc)); iFrame
          unfold $UOwn OptProtoAuthenticatorOwn; dsimp only; iSplit; · exact htU.1
          · iDestruct (raw_to_ptsToU64 $ucPtr vecNoneNicheWord) with [u0] as hn_a
            iDestruct (raw_to_ptsToU64 $epPtr 0#64) with [u30] as hep0
            iDestruct (Entails.of_eq (congrArg (fun a => ptsToU64 a .full 0#64) hep_addr.symm)) with [hep0] as hep0
            iFrame; iExists (tailU.take 40); iSplit; · exact ⟨by omega, by simp [htU.2]⟩
            · (try rw [bv64_add_nat_add]); iFrame
      · have hlin := loopU_step_not_canon hgt hdk1 (by simp [$sc:term, hopt_uc]) hb
        subst hlin; dsimp only [$UOpt:term]
        unfold $UOwn; iDestruct hmsg as ⟨%hb_uc, hauth_o, hepoch_o⟩
        iDestruct (optAuth_open_word0_ne_minus2 block $ucPtr u0.auth) with [hauth_o] as ⟨%w0, %R0, %hw0, hw0_r, hR0⟩
        wp_steps; wp_branch hne_uc
        · iDestruct (hw0.2) with [hw0_r hR0] as hauth_o'
          iApply (h_in_start u0 $hbMSome (by rw [hopt_uc]; rfl) (fun h => nomatch h)); iFrame
          unfold $UOwn; iSplit; · exact hb_uc
          · (try rw [bv64_add_nat_add]); iFrame
        · exfalso; rw [hw0.1] at hne_uc; cases hne_uc
  )

set_option linter.unusedVariables false in
local macro "def_v2_inlined128_outer"
    kind:num cfgName:ident mcsName:ident wpName:ident outerIHName:ident
    outTag1Name:ident outTag2Name:ident outerLoopName:ident
    errRetName:ident errFromName:ident errStoreName:ident okRetName:ident
    machCFG:ident hints:ident : command => do
  let p := kind.getNat; let hasPoly := p != 0
  let ⟨M, _, Own, _, _, mf, _, sc, _, hpre, _, _, _, vecOk, _, _, _, growTy, codeSubTy, venSubTy, bOutLoop, _, _, bOutLoopArgs⟩ ← mkInfo128 p
  let hvecOuterArg ← if !hasPoly then `(term| trivial) else `(term| by (try dsimp only at hvec_cur ⊢); omega)
  let rotIfKu ← if hasPoly then `(tactic| skip) else `(tactic| rotate_left)
  let mkSkipArm (extraNe : Option Lean.Ident) (useEq : Bool) : Lean.MacroM (Lean.TSyntax `tactic) := do
    let notCan ← match extraNe with
      | none => `(term| by simp [$sc:term, beq_iff_eq, ht1_ne])
      | some h2 => `(term| by simp [$sc:term, beq_iff_eq, ht1_ne, $h2:ident])
    let stepErrT ← match extraNe with
      | none => `(term| fun (e_sk : DecodeErr) (hsk : skipField wt_f (keyVal.truncate 32 >>> 3) rest 98 = .error e_sk) =>
          (by simp [$mf:term, beq_iff_eq, ht1_ne, hsk, Bind.bind, Except.bind] : $mf curM (keyVal.truncate 32 >>> 3) wt_f rest 98 = .error e_sk))
      | some h2 => `(term| fun (e_sk : DecodeErr) (hsk : skipField wt_f (keyVal.truncate 32 >>> 3) rest 98 = .error e_sk) =>
          (by simp [$mf:term, beq_iff_eq, ht1_ne, $h2:ident, hsk, Bind.bind, Except.bind] : $mf curM (keyVal.truncate 32 >>> 3) wt_f rest 98 = .error e_sk))
    let stepOkT ← match extraNe with
      | none => `(term| fun rest' hsk => by simp [$mf:term, beq_iff_eq, ht1_ne, hsk, Bind.bind, Except.bind])
      | some h2 => `(term| fun rest' hsk => by simp [$mf:term, beq_iff_eq, ht1_ne, $h2:ident, hsk, Bind.bind, Except.bind])
    let skipMac ← if useEq then
      `(tactic| pm_skip_arm_eq hctx, hspec_sk,
        (subSkipFieldV2Spec heap block wt_f (keyVal.truncate 32 >>> 3) 98 bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots deps.skipPhys deps.skipSlots deps.skipStack),
        [hmsg hcur hdata hh], ⟨pm_wt_tr32_tr8 _ hwt_tr8, pm_tag_trunc32_zext64 _, rfl, rfl, by omega, by omega, by omega⟩,
        (), curM, $hpre, hdv0, hlen_le, hgt, hdk, hloop_eq, hb,
        flexToOwn := Entails.rfl, stepErr := ($stepErrT), stepOk := ($stepOkT),
        errRet := (fun hlin bp pa sa e hmm hpa hsa =>
          $errRetName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
            hlin .lengthDelimited curM bp 1 (by decide) pa sa e hmm hpa hsa)
        => rest' hlt_sk hloop' hb')
    else
      `(tactic| pm_skip_arm_ne hctx, hspec_sk,
        (subSkipFieldV2Spec heap block wt_f (keyVal.truncate 32 >>> 3) 98 bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots deps.skipPhys deps.skipSlots deps.skipStack),
        [hmsg hcur hdata hh], ⟨pm_wt_tr32_tr8 _ hwt_tr8, pm_tag_trunc32_zext64 _, rfl, rfl, by omega, by omega, by omega⟩,
        (), curM, $hpre, hdv0, hlen_le, hgt, hdk, hloop_eq, hb,
        flexToOwn := Entails.rfl, stepErr := ($stepErrT), stepOk := ($stepOkT),
        errRet := (fun hlin bp pa sa e hmm hpa hsa =>
          $errRetName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
            hlin .lengthDelimited curM bp 1 (by decide) pa sa e hmm hpa hsa)
        => rest' hlt_sk hloop' hb')
    `(tactic| (
      have hlin := loopU_step_not_canon hgt hdk ($notCan) hb
      subst hlin; have ⟨hc_p, hc_s⟩ := loopBudgetU_has_step_lin hgt rfl hb
      have hchk_sk : ($cfgName pl ($mcsName deps)).checkCall (some 2) 4 1 (CallSig.c 4 1 deps.skipStack .sysv) false 0 0 = true :=
        checkCall_ofFn_c pl $machCFG $hints ($mcsName deps) 2 4 1 deps.skipStack (hstk := by
          dsimp only [$mcsName:term, $hints:term, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
      have hspec_sk := fnSpecAt_atom_add_zero (fnSpecAt_subSkipField
        (sub_skip_field_u_ok deps rfl wt_f (keyVal.truncate 32 >>> 3) 98 bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots (by omega)))
      rw [show pl.atomAddr skipFieldAtom.id + 0#64 = ($cfgName pl ($mcsName deps)).symAddr 2 from rfl] at hspec_sk
      $skipMac:tactic
      iApply (hih_next curM rest' curPhys curSlots (by omega) (by omega) $hvecOuterArg hloop' hb'); iFrame))
  let nonTag1 ← if !hasPoly then mkSkipArm none false
  else do
    let ht2ne := Lean.mkIdent `ht2_ne
    let sk2 ← mkSkipArm (some ht2ne) true
    `(tactic| (
      wp_steps; wp_branch ht2
      · have $ht2ne:ident : keyVal.truncate 32 >>> 3 ≠ 2#32 := pm_tag_ne (by simpa using ht2)
        $sk2:tactic
      · have ht2_eq : keyVal.truncate 32 >>> 3 = 2#32 := pm_tag_eq (by simpa using ht2)
        iApply ($outTag2Name deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab
          hbs_max hgrow_min hcode_sub hven_sub hdv0 hr0_le hlen_le curM cur rest curPhys curSlots keyVal wt_f
          hcur_le hvec_cur hgt hlt_dv hwt_tr8 (by rwa [← ht2_eq]) hloop_eq hb hih_next); iFrame))
  `(
    private theorem $outerLoopName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
        {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs rest0 : List (BitVec 8)) (len : BitVec 64)
        (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}
        (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64) (hbs_max : bs.length ≤ deps.maxWireLen)
        (hgrow_min : $growTy) (hcode_sub : $codeSubTy)
        (hcode_auth : ctx ⊢ CodeAtomLoaded mergeAuthenticatorAtom pl)
        (h_ro_cst8_48 : ctx ⊢ RODataAtomLoaded cst8_off48Atom pl)
        (hven_sub : $venSubTy)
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
        (ctx ∗ ptsToUninit (ab 0) 48 ∗ $Own block msgPtr .full curM ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
        $wpName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab tailPost
          .lengthDelimited $bOutLoop $bOutLoopArgs := by
      have hmax_lt := deps.h_maxWireLen_lt; have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
      have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds; have hstk := deps.baseCalleeStack_bounds
      have hchk_dv : ($cfgName pl ($mcsName deps)).checkCall (some 3) 1 2 (CallSig.c 1 2 deps.varintStack .sysv) false 0 0 = true :=
        checkCall_ofFn_c pl $machCFG $hints ($mcsName deps) 3 1 2 deps.varintStack
          (hstk := stackNeedU_varint_le deps 2 5600 128 (by decide) (by decide))
      revert curM cur curPhys curSlots hfuel hcur_le hvec_cur hloop_eq hb
      refine Nat.strongRecOn fuel fun fuel ih curM cur curPhys curSlots hfuel hcur_le hvec_cur hloop_eq hb => ?_
      have hcur_lt64 : cur.length < 2 ^ 64 := by omega
      have hlim_lt64 : rest0.length - len.toNat < 2 ^ 64 := by omega
      have hih_next : $outerIHName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab tailPost cur :=
        fun nm nc np ns hlt hle => ih nc.length (by omega) nm nc np ns (Nat.le_refl _) hle
      iStart as [#hctx ha48 hmsg hcur hdata hh]
      pm_step_subcur bufPtrPtr, slicePtr, dataPtr, bs, cur, hcur
      wp_branch hls
      · have hle_lim := pm_ofNat_le_of_ls hcur_lt64 hlim_lt64 hls
        wp_steps; wp_branch hne
        · have hne_lim := pm_ofNat_ne_of_subPState hcur_lt64 hlim_lt64 hne
          obtain ⟨hlin, e, hmm, hp_e, hpa_rem, hs_e, hsa_rem⟩ := loopU_err_of_eof $hpre hdv0 hlen_le hle_lim hne_lim hloop_eq hb
          iMod (forget_subCursor_v2 bufPtrPtr slicePtr dataPtr bs cur) with [hcur] as [hbp' hsp']
          iDestruct (Entails.of_eq (uninit_48_for_err8 (ab 0))) with [ha48] as [ha8 ha40]
          wp_steps; wp_jump
          iApply ($errStoreName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
            hlin .lengthDelimited curM 8 (by decide) [] (by decide) curPhys curSlots e hab0 hmm hp_e hs_e hpa_rem hsa_rem)
          dsimp only [List.length_nil, Nat.add_zero, Nat.sub_zero]; iFrame
          iApply (ptsTo_nil_intro _); iFrame
        · have heq_lim := pm_ofNat_eq_of_subPState hcur_lt64 hlim_lt64 hne
          have ⟨hmm, hpa_ok, hsa_ok⟩ := loopU_exit_ok $hpre hdv0 hlen_le heq_lim hloop_eq hb
          iDestruct (prostSubCursorOwn_finish_ok bufPtrPtr slicePtr dataPtr bs rest0 cur len.toNat hr0_sub hr0_le hlen_le heq_lim)
            with [hcur] as [%hfin hbuf_end]
          rw [← hfin] at hmm ⊢
          iApply ($okRetName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
            curM cur curPhys curSlots hmm hpa_ok hsa_ok); iFrame
      have hgt := pm_ofNat_gt_of_ls hcur_lt64 hlim_lt64 hls
      have ⟨hp_dv, hs_dv⟩ := loopBudgetU_varint_le deps hgt hb
      have hspec_dv := fnSpecAt_atom_add_zero (fnSpecAt_subDecodeVarint
        (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs cur curPhys curSlots (by omega)
          (AutoArm64W1S3Base.loopBudgetU_decode_varint_ok_or_lin hgt hb)))
      rw [show pl.atomAddr decodeVarintAtom.id + 0#64 = ($cfgName pl ($mcsName deps)).symAddr 3 from rfl] at hspec_dv
      pm_call_dv hctx, hspec_dv,
        (subDecodeVarintV2Spec heap block bufPtrPtr slicePtr dataPtr dq bs cur curPhys curSlots deps.varintPhys deps.varintSlots deps.varintStack),
        [hcur hdata hh], ⟨rfl, hp_dv, hs_dv⟩ => ret0 ret1 hpostDv
      rcases hdv_k : decodeVarint cur with edv | ⟨keyVal, rest⟩
      · dsimp only; iDestruct hpostDv as ⟨%pa', %sa', %hpe, hb', hs', hd', herr, hh'⟩
        obtain ⟨hlin, e, hmm, _, hpa_rem, _, hsa_rem⟩ := loopU_err_of_dk $hpre hdv0 hlen_le hgt
          (by simp [decodeKey, hdv_k, Bind.bind, Except.bind, Except.toOption]) hloop_eq hb
        wp_steps; wp_branch hbit
        · iApply ($errRetName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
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
        iDestruct (Entails.of_eq (uninit_48_for_err16 (ab 0))) with [ha48] as [ha8 [ha8b ha32]]
        wp_steps; wp_jump
        iApply ($errStoreName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
          hlin .lengthDelimited curM 4 (by decide) (leBytes64 keyVal) (by simp) curPhys curSlots e hab0 hmm hp_e hs_e hpa_rem hsa_rem)
        rw [length_leBytes64]; iFrame
      have hhi_eq : keyVal >>> 32 = 0#64 := bne_eq_false_iff_eq.mp hhi
      wp_steps; wp_branch hwt6
      · have hwt_ge : 6 ≤ (keyVal &&& 7#64).toNat := by
          have hcs : 6#64 ≤ (keyVal &&& 7#64) := by simpa using hwt6
          rw [BitVec.le_def] at hcs; exact hcs
        obtain ⟨hlin, e, hmm, hp_e, hpa_rem, hs_e, hsa_rem⟩ := loopU_err_of_dk $hpre hdv0 hlen_le hgt
          (decodeKey_err_of_wt_ge6 hdv_k hhi_eq (by omega)) hloop_eq hb
        iMod (forget_subCursor_v2 bufPtrPtr slicePtr dataPtr bs rest) with [hcur] as [hbp' hsp']
        iDestruct (Entails.of_eq (uninit_48_for_err16 (ab 0))) with [ha48] as [ha8 [ha8b ha32]]
        wp_steps; wp_jump
        iApply ($errFromName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
          hlin .lengthDelimited curM 3 (by decide) (leBytes64 (keyVal &&& 7#64)) (by simp) curPhys curSlots e hab0 hmm hp_e hs_e hpa_rem hsa_rem)
        rw [length_leBytes64]; iFrame
      have hwt_lt : (keyVal &&& 7#64).toNat < 6 := by
        have hcs : ¬ (6#64 ≤ (keyVal &&& 7#64)) := by simpa using hwt6
        rw [BitVec.le_def] at hcs; change ¬ (6 ≤ (keyVal &&& 7#64).toNat) at hcs; omega
      wp_steps; wp_branch htag0
      · obtain ⟨hlin, e, hmm, hp_e, hpa_rem, hs_e, hsa_rem⟩ := loopU_err_of_dk $hpre hdv0 hlen_le hgt
          (decodeKey_err_of_zero_tag hdv_k hhi_eq hwt_lt (by simpa using htag0)) hloop_eq hb
        iMod (forget_subCursor_v2 bufPtrPtr slicePtr dataPtr bs rest) with [hcur] as [hbp' hsp']
        iDestruct (Entails.of_eq (uninit_48_for_err8 (ab 0))) with [ha48] as [ha8 ha40]
        wp_steps; wp_jump
        iApply ($errStoreName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
          hlin .lengthDelimited curM 5 (by decide) [] (by decide) curPhys curSlots e hab0 hmm hp_e hs_e hpa_rem hsa_rem)
        dsimp only [List.length_nil, Nat.add_zero, Nat.sub_zero]; iFrame
        iApply (ptsTo_nil_intro _); iFrame
      have htag_ne0 : keyVal.truncate 32 >>> 3 ≠ 0#32 := by simpa using htag0
      obtain ⟨wt_f, hwt_tr8, _, _, hdk⟩ := decodeKey_ok_of_checks hdv_k hhi_eq hwt_lt htag_ne0
      wp_steps; wp_branch ht1
      $rotIfKu:tactic
      · have ht1_eq : keyVal.truncate 32 >>> 3 = 1#32 := pm_tag_eq (by simpa using ht1)
        iApply ($outTag1Name deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab
          hab0 hbs_max hcode_auth h_ro_cst8_48 hven_auth hdv0 hr0_le hlen_le curM cur rest curPhys curSlots keyVal wt_f
          hcur_le hvec_cur hgt hlt_dv hwt_tr8 hwt_lt (by rwa [← ht1_eq]) hloop_eq hb hih_next); iFrame
      · have ht1_ne : keyVal.truncate 32 >>> 3 ≠ 1#32 := pm_tag_ne (by simpa using ht1)
        $nonTag1:tactic
  )

set_option linter.unusedVariables false in
local macro "def_v2_inlined128_top"
    kind:num topName:ident
    cfgName:ident mcsName:ident wpName:ident outerIHName:ident innerLoopName:ident outerLoopName:ident
    errRetName:ident errFromName:ident errStoreName:ident okRetName:ident
    errOutPushName:ident errOutPushUcName:ident errInFromName:ident errInStoreName:ident errInPushName:ident
    machCFG:ident hints:ident ir:ident decomp:ident atom:ident callOffs:ident : command => do
  let p := kind.getNat; let hasPoly := p != 0
  let ⟨M, _, Own, _, _, mf, _, sc, _, hpre, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ ← mkInfo128 p
  let argGrow ← if hasPoly then `(term| hgrow_min) else `(term| trivial)
  let argCodeSub ← if hasPoly then `(term| hcode_sub) else `(term| trivial)
  let argVenSub ← if hasPoly then `(term| hven_sub) else `(term| trivial)
  let abiRet ← `(term|
    (hven_auth : AtomNoVeneers pl mergeAuthenticatorAtom.id authenticatorCallOffs) →
    AbiCallOk onExit (pl.atomAddr ($atom).id) ctx
      (prostMessageMergeUnifiedSpec $Own $Own $mf
        heap block wt 99 3 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (msgPhysNeedU mode $mf $sc deps.stepPhys deps.errPhys 3 wt () msg bs 99)
        (msgSlotsNeedU mode $mf $sc deps.stepSlots deps.errSlots 3 wt () msg bs 99)
        (deps.stackNeedU 2 5600)))
  let topSig ← if !hasPoly then
    `(term|
      (hcan : mode = .canon → (mergeMsgCanon $mf $sc wt () msg bs 99).isSome = true) →
      (hcode : ctx ⊢ CodeAtomLoaded $atom pl) →
      (hcode_auth : ctx ⊢ CodeAtomLoaded mergeAuthenticatorAtom pl) →
      (h_ro_cst8_48 : ctx ⊢ RODataAtomLoaded cst8_off48Atom pl) →
      (hven : AtomNoVeneers pl ($atom).id $callOffs) → $abiRet)
  else do
    let vecTy ← if p == 1 then `(term| optDecMax msg.receivingHdr + bs.length ≤ deps.maxVecCap)
                else `(term| optEncMax msg.sendingCt2 + bs.length ≤ deps.maxVecCap)
    let subAtom ← if p == 1 then `(ident| mergePolyDecoderAtom) else `(ident| mergePolyEncoderAtom)
    let subOffs ← if p == 1 then `(ident| polyDecoderCallOffs) else `(ident| polyEncoderCallOffs)
    `(term|
      (hvec_max : $vecTy) →
      (hgrow_min : mode = .linear → 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots) →
      (hcan : mode = .canon → (mergeMsgCanon $mf $sc wt () msg bs 99).isSome = true) →
      (hcode : ctx ⊢ CodeAtomLoaded $atom pl) →
      (hcode_sub : ctx ⊢ CodeAtomLoaded $subAtom pl) →
      (hcode_auth : ctx ⊢ CodeAtomLoaded mergeAuthenticatorAtom pl) →
      (h_ro_cst8_48 : ctx ⊢ RODataAtomLoaded cst8_off48Atom pl) →
      (hven : AtomNoVeneers pl ($atom).id $callOffs) →
      (hven_sub : AtomNoVeneers pl ($subAtom).id $subOffs) → $abiRet)
  let introRest ← if !hasPoly then `(tactic| intro hcan hcode hcode_auth h_ro_cst8_48 hven hven_auth)
    else `(tactic| intro hvec_max hgrow_min hcan hcode hcode_sub hcode_auth h_ro_cst8_48 hven hven_sub hven_auth)
  let hvecInit ← if !hasPoly then `(tactic| trivial) else `(tactic| ((try dsimp only); omega))
  `(
    theorem $topName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
        {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
        {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (wt : WireType)
        (hbs_max : bs.length ≤ deps.maxWireLen) : $topSig := by
      $introRest:tactic
      have hmax_lt := deps.h_maxWireLen_lt; have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
      have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds; have hstk := deps.baseCalleeStack_bounds
      have hframe : ($hints).layout.frameSize < deps.stackNeedU 2 5600 := by
        cases mode <;> dsimp only [$hints:term, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed] <;> omega
      have hchkShape : VDec.V2.checkFnCallSpecShape $machCFG $hints $ir
          (CallSig.c 3 1 0 .sysv).argLocs (CallSig.c 3 1 0 .sysv).retLocs = true := by
        dsimp only [CallSig.c]; decide
      refine liftFn_prostMerge_abiCallOk $atom $machCFG $hints $ir $callOffs 48
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (hcode := hcode) (hven_no := hven) (hdec := $decomp) (hframe := hframe)
        (hchkShape := hchkShape) (hbody := ?_)
      intro ab wtVal tailPost hab0 hwt_tr _hdep hbs_lt62 hphys hslots
      have hchk_dv : ($cfgName pl ($mcsName deps)).checkCall (some 3) 1 2 (CallSig.c 1 2 deps.varintStack .sysv) false 0 0 = true :=
        checkCall_ofFn_c pl $machCFG $hints ($mcsName deps) 3 1 2 deps.varintStack
          (hstk := stackNeedU_varint_le deps 2 5600 128 (by decide) (by decide))
      iStart as [#hctx ha48 hmsg hbuf hdata hh]
      pm_entry_styleB $mf, msg, 99, 98,
        bufPtrPtr, slicePtr, dataPtr, bs, wt, wtVal, hwt_tr, (ab 0),
        [hctx ha48 hmsg hbuf hdata hh], $hpre, hcan, hphys, hslots, deps,
        (by
          have h := fnSpecAt_atom_add_zero (fnSpecAt_subDecodeVarint
            (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs bs physAvail slotsAvail hbs_max (entry_dv_ok_or_lin hcan)))
          rw [show pl.atomAddr decodeVarintAtom.id + 0#64 = ($cfgName pl ($mcsName deps)).symAddr 3 from rfl] at h; exact h),
        (subDecodeVarintV2Spec heap block bufPtrPtr slicePtr dataPtr dq bs bs physAvail slotsAvail deps.varintPhys deps.varintSlots deps.varintStack),
        flexToOwn := Entails.rfl,
        errRet := (fun hlin bp pa sa e hmm hpa hsa =>
          $errRetName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
            hlin .lengthDelimited msg bp 1 (by decide) pa sa e hmm hpa hsa),
        errStore := (fun hlin wt' k hk tbs ht e hmm hp hs hpa hsa =>
          $errStoreName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
            hlin wt' msg k hk tbs ht physAvail slotsAvail e hab0 hmm hp hs hpa hsa),
        errFrom := (fun hlin wt' k hk tbs ht e hmm hp hs hpa hsa =>
          $errFromName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
            hlin wt' msg k hk tbs ht physAvail slotsAvail e hab0 hmm hp hs hpa hsa)
        => len rest0 hdv0 hlt0 hr0_sub hr0_lt64 hlen_le hb0 hcur
      wp_steps; wp_jump
      iApply ($outerLoopName deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab
        hab0 hbs_max $argGrow
        $argCodeSub
        hcode_auth h_ro_cst8_48
        $argVenSub
        hven_auth hdv0 hr0_sub (Nat.le_of_lt hlt0) hlen_le
        rest0.length msg rest0 physAvail slotsAvail (Nat.le_refl _) (Nat.le_refl _) (by skip; $hvecInit) rfl hb0)
      iFrame
  )

/-! ## 3. `Chunked.KeysUnsampled` (`KU`) -/

def_v2_inlined128_base 0 merge_chunked_keys_unsampled_unified_atom_ok
  kuCfg kuMcs KuWp KuOuterIH ku_inner_loop ku_outer_loop
  ku_err7 ku_err6 ku_err4 ku_ok ku_err53_unused ku_err53 ku_err52 ku_err51 ku_err60
  spqrMergeChKeysUnsampMachCFG spqrMergeChKeysUnsampHints spqrMergeChKeysUnsampIR spqrMergeChKeysUnsamp_decompiled
  mergeChunkedKeysUnsampledAtom chunkedKeysUnsampledCallOffs
def_v2_inlined128_in_epoch 0 kuCfg kuMcs KuWp KuInIH ku_in_epoch ku_err60
  spqrMergeChKeysUnsampMachCFG spqrMergeChKeysUnsampHints
def_v2_inlined128_in_auth 0 kuCfg kuMcs KuWp KuInIH ku_in_auth ku_err60
  spqrMergeChKeysUnsampMachCFG spqrMergeChKeysUnsampHints
def_v2_inlined128_inner 0 kuCfg kuMcs KuWp KuOuterIH KuInIH ku_in_epoch ku_in_auth ku_inner_loop
  ku_err53 ku_err51 spqrMergeChKeysUnsampMachCFG spqrMergeChKeysUnsampHints
def_v2_inlined128_out_tag2 0 kuCfg kuMcs KuWp KuOuterIH ku_out_tag2 ku_err53_unused
  spqrMergeChKeysUnsampMachCFG spqrMergeChKeysUnsampHints
def_v2_inlined128_out_tag1 0 kuCfg kuMcs KuWp KuOuterIH ku_inner_loop ku_out_tag1
  ku_err53 ku_err52 ku_err51 spqrMergeChKeysUnsampMachCFG spqrMergeChKeysUnsampHints
def_v2_inlined128_outer 0 kuCfg kuMcs KuWp KuOuterIH ku_out_tag1 ku_out_tag2 ku_outer_loop
  ku_err7 ku_err6 ku_err4 ku_ok spqrMergeChKeysUnsampMachCFG spqrMergeChKeysUnsampHints
def_v2_inlined128_top 0 merge_chunked_keys_unsampled_unified_atom_ok
  kuCfg kuMcs KuWp KuOuterIH ku_inner_loop ku_outer_loop
  ku_err7 ku_err6 ku_err4 ku_ok ku_err53_unused ku_err53 ku_err52 ku_err51 ku_err60
  spqrMergeChKeysUnsampMachCFG spqrMergeChKeysUnsampHints spqrMergeChKeysUnsampIR spqrMergeChKeysUnsamp_decompiled
  mergeChunkedKeysUnsampledAtom chunkedKeysUnsampledCallOffs

/-! ## 4. `Chunked.NoHeaderReceived` (`NHR`) -/

def_v2_inlined128_base 1 merge_chunked_no_header_received_unified_atom_ok
  nhrCfg nhrMcs NhrWp NhrOuterIH nhr_inner_loop nhr_outer_loop
  nhr_err7 nhr_err6 nhr_err4 nhr_ok nhr_err62 nhr_err61 nhr_err60 nhr_err59 nhr_err69
  spqrMergeChNoHdrRecvMachCFG spqrMergeChNoHdrRecvHints spqrMergeChNoHdrRecvIR spqrMergeChNoHdrRecv_decompiled
  mergeChunkedNoHeaderReceivedAtom chunkedNoHeaderReceivedCallOffs
def_v2_inlined128_in_epoch 1 nhrCfg nhrMcs NhrWp NhrInIH nhr_in_epoch nhr_err69
  spqrMergeChNoHdrRecvMachCFG spqrMergeChNoHdrRecvHints
def_v2_inlined128_in_auth 1 nhrCfg nhrMcs NhrWp NhrInIH nhr_in_auth nhr_err69
  spqrMergeChNoHdrRecvMachCFG spqrMergeChNoHdrRecvHints
def_v2_inlined128_inner 1 nhrCfg nhrMcs NhrWp NhrOuterIH NhrInIH nhr_in_epoch nhr_in_auth nhr_inner_loop
  nhr_err61 nhr_err59 spqrMergeChNoHdrRecvMachCFG spqrMergeChNoHdrRecvHints
def_v2_inlined128_out_tag2 1 nhrCfg nhrMcs NhrWp NhrOuterIH nhr_out_tag2 nhr_err62
  spqrMergeChNoHdrRecvMachCFG spqrMergeChNoHdrRecvHints
def_v2_inlined128_out_tag1 1 nhrCfg nhrMcs NhrWp NhrOuterIH nhr_inner_loop nhr_out_tag1
  nhr_err61 nhr_err60 nhr_err59 spqrMergeChNoHdrRecvMachCFG spqrMergeChNoHdrRecvHints
def_v2_inlined128_outer 1 nhrCfg nhrMcs NhrWp NhrOuterIH nhr_out_tag1 nhr_out_tag2 nhr_outer_loop
  nhr_err7 nhr_err6 nhr_err4 nhr_ok spqrMergeChNoHdrRecvMachCFG spqrMergeChNoHdrRecvHints
def_v2_inlined128_top 1 merge_chunked_no_header_received_unified_atom_ok
  nhrCfg nhrMcs NhrWp NhrOuterIH nhr_inner_loop nhr_outer_loop
  nhr_err7 nhr_err6 nhr_err4 nhr_ok nhr_err62 nhr_err61 nhr_err60 nhr_err59 nhr_err69
  spqrMergeChNoHdrRecvMachCFG spqrMergeChNoHdrRecvHints spqrMergeChNoHdrRecvIR spqrMergeChNoHdrRecv_decompiled
  mergeChunkedNoHeaderReceivedAtom chunkedNoHeaderReceivedCallOffs

/-! ## 5. `Chunked.Ct2Sampled` (`C2S`) -/

def_v2_inlined128_base 2 merge_chunked_ct2_sampled_unified_atom_ok
  c2sCfg c2sMcs C2sWp C2sOuterIH c2s_inner_loop c2s_outer_loop
  c2s_err7 c2s_err6 c2s_err4 c2s_ok c2s_err62 c2s_err61 c2s_err60 c2s_err59 c2s_err69
  spqrMergeChCt2SampMachCFG spqrMergeChCt2SampHints spqrMergeChCt2SampIR spqrMergeChCt2Samp_decompiled
  mergeChunkedCt2SampledAtom chunkedCt2SampledCallOffs
def_v2_inlined128_in_epoch 2 c2sCfg c2sMcs C2sWp C2sInIH c2s_in_epoch c2s_err69
  spqrMergeChCt2SampMachCFG spqrMergeChCt2SampHints
def_v2_inlined128_in_auth 2 c2sCfg c2sMcs C2sWp C2sInIH c2s_in_auth c2s_err69
  spqrMergeChCt2SampMachCFG spqrMergeChCt2SampHints
def_v2_inlined128_inner 2 c2sCfg c2sMcs C2sWp C2sOuterIH C2sInIH c2s_in_epoch c2s_in_auth c2s_inner_loop
  c2s_err61 c2s_err59 spqrMergeChCt2SampMachCFG spqrMergeChCt2SampHints
def_v2_inlined128_out_tag2 2 c2sCfg c2sMcs C2sWp C2sOuterIH c2s_out_tag2 c2s_err62
  spqrMergeChCt2SampMachCFG spqrMergeChCt2SampHints
def_v2_inlined128_out_tag1 2 c2sCfg c2sMcs C2sWp C2sOuterIH c2s_inner_loop c2s_out_tag1
  c2s_err61 c2s_err60 c2s_err59 spqrMergeChCt2SampMachCFG spqrMergeChCt2SampHints
def_v2_inlined128_outer 2 c2sCfg c2sMcs C2sWp C2sOuterIH c2s_out_tag1 c2s_out_tag2 c2s_outer_loop
  c2s_err7 c2s_err6 c2s_err4 c2s_ok spqrMergeChCt2SampMachCFG spqrMergeChCt2SampHints
def_v2_inlined128_top 2 merge_chunked_ct2_sampled_unified_atom_ok
  c2sCfg c2sMcs C2sWp C2sOuterIH c2s_inner_loop c2s_outer_loop
  c2s_err7 c2s_err6 c2s_err4 c2s_ok c2s_err62 c2s_err61 c2s_err60 c2s_err59 c2s_err69
  spqrMergeChCt2SampMachCFG spqrMergeChCt2SampHints spqrMergeChCt2SampIR spqrMergeChCt2Samp_decompiled
  mergeChunkedCt2SampledAtom chunkedCt2SampledCallOffs

end LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedInlined128
