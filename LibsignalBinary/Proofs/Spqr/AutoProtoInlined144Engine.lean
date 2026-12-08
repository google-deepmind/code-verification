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
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeLoop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergePolyDec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergePolyEnc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Chunked -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoProtoChunkedEngine -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# Verified 144-Byte Frame Inlined Chunked Merge Engine (`AutoProtoInlined144Engine`)

Shared separation-logic helpers, call-offset tables, and parametric theorem-generation macros
for the four 144-byte-frame inlined-`uc` SPQR `V1State.Chunked.*` protobuf merge contracts
(`KeysSampled`, `HeaderSent`, `HeaderReceived`, `EkReceivedCt1Sampled`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.AutoProtoInlined144Engine

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs ptsTo ptsToU8 ptsToU32 ptsToU64
  ptsToUninit regsOwn StackBelow Reaches sepExists_intro sepExists_elim pure_sepConj_intro_left
  pure_sepConj_elim_left sepConj_elim_left sepConj_mono_left sepConj_mono_right bupd_mono
  bupd_frame_r ptsTo_append ptsTo_uninit_of_full ptsToUninit_add length_leBytes64 emp)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded ObjDataAtom RODataAtomLoaded
  roDataAtomLoaded_bounds roDataAtomLoaded_noRelocs)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator PolynomialEncoder PolynomialDecoder
  pbToProtoPolyEncoder pbToProtoPolyDecoder V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr decodeVarint decodeKey
  checkWireType skipField mergeBytes mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (ProtoPrefixStep decodeVarint_length_lt
  decodeKey_length_lt mergeLoopBin mergeMessageBin)
open LibsignalBinary.Proofs.Wire.Prost (ProstStackEntry)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn SpqrByteVecSliceOwn
  SpqrNestedByteVecOwn ProtoAuthenticatorOwn ProtoPolyEncoderOwn ProtoPolyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptProtoAuthenticatorOwn PolynomialEncoderPBOwn
  OptPolyEncoderPBOwn PolynomialDecoderPBOwn OptPolyDecoderPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn ProstDecodeErrOwn prostMessageMergeSpec)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (mergeAuthenticatorAtom mergePolyDecoderAtom
  mergePolyEncoderAtom decodeVarint_suffix skipField_suffix mergeBytes_suffix mergeMessage_suffix
  decodeKey_err_of_hi32 decodeKey_err_of_wt_ge6 decodeKey_err_of_zero_tag decodeKey_ok_of_checks
  ProstSubCursorOwn prostSubCursorOwn_init prostErrStepPhys prostErrStepSlots
  prostDecodeErrOwn_mono mergePhysNeed mergeSlotsNeed)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (AtomNoVeneers veneerAt_of_all SpqrProtoCodecDeps
  mergeMessage_of_bin_none mergeMessage_of_bin_some prostSubCursorOwn_finish_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (CsAboveX25 SavedFrame144X25 regs_x24_norm
  regs_x25_norm regs_with_x0 regs_with_x0_x1 wt_ne2_of_branch wt_eq2_of_branch subs_hs_iff_le
  ofNat_le_iff ofNat_lt_iff ofNat_eq_iff wt_not_lt6 wt_lt6 w_lsr3_eq w_lsr3_trunc_eq
  err_ptr_ne_zero reaches_forget_sub_cursor reaches_forget_buf_cursor refold_sub_cursor
  join_pts_8_8 join_pts_8_1_1 uninit_8_eq uninit_8_8_eq uninit_9_1_eq nonown_init_8
  nonown_init_append cap_add_one_ne_zero mergeMessageBin_of_loop)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLoop (mergeUint64_ne mergeUint64_err mergeUint64_ok
  mergeOptMessage_err mergeOptMessage_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch (authenticatorCallOffs
  merge_authenticator_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyDec (polyDecoderCallOffs
  polyDec_mergeMessage_pts_le merge_polynomial_decoder_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyEnc (polyEncoderCallOffs
  polyEnc_mergeMessage_pts_polys_le merge_polynomial_encoder_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (optEncMax optDecMax)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeMsgCanon
  msgPhysNeedU msgSlotsNeedU LoopBudgetU prostMessageMergeUnifiedSpec
  MaybeZeroCapByteVecOwn maybeZeroCapByteVec_to_spqrByteVecOwn
  AuthFlexOwn PolyEncFlexOwn PolyDecFlexOwn bytesCostP bytesCostS SpqrProtoCodecDepsU
  err_from_uninit_u_ok err_push_wrap_u_ok sub_decode_varint_u_ok sub_skip_field_u_ok
  sub_bytes_merge_u_ok sub_message_merge_u_ok
  loopBudgetU_init loopBudgetU_has_step_lin
  loopU_err_of_eof loopU_exit_ok loopU_err_of_dk loopU_err_of_field
  loopU_ok_of_field loopU_step_not_canon)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (spqrProtoCodecDepsToU
  stackNeedU_frame_le stackNeedU_varint_le stackNeedU_bytes_le stackNeedU_sub_le
  need_ge_varint_u loopBudgetU_varint_le
  entry_err_wt_is_linear entry_err_dv_is_linear entry_err_len_is_linear
  entry_dv_ok_or_lin sub_len_bv_u authStepCanon polyEncStepCanon polyDecStepCanon)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit (sub_msg_need_le_u sub_msg_ok_loopU
  authFlexOwn_default_of_stps)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Chunked (InnerBudgetU
  polyEncFlexOwn_default_of_stps polyDecFlexOwn_default_of_stps
  innerBudgetU_init inner_none_of_field_err_gen inner_none_of_dk_err_gen inner_none_of_eof_gen
  inner_has_step_lin innerBudgetU_varint_le innerBudgetU_err_of_none
  innerBudgetU_step_not_canon innerBudgetU_step_ok innerBudgetU_bytes_budget
  innerBudgetU_sub_msg_budget innerBudgetU_exit_loopU)
open LibsignalBinary.Proofs.Spqr.AutoProtoChunkedEngine (spFrame144_bounds errOff_uninit_tail
  reaches_forget_err_u64 reaches_optAuth_to_uninit protoAuth_open protoAuth_close MergePost)

/-! ## 1. Call-Offset Tables & Shared 16-Byte Niche Constant -/

export LibsignalBinary.Proofs.Spqr.AutoProtoChunkedEngine (
  chunkedKeysSampledCallOffs chunkedHeaderSentCallOffs
  chunkedHeaderReceivedCallOffs chunkedEkRecvCt1SampledCallOffs)

abbrev niche16Bytes : List (BitVec 8) := leBytes64 0#64 ++ leBytes64 vecNoneNicheWord

theorem niche16_w128_eq : leBytes128 (word128OfBytesLE niche16Bytes 0) = niche16Bytes := by decide
theorem niche16_concat_eq : leBytes128 (vecNoneNicheWord ++ 0#64) = niche16Bytes := by decide

/-! ## 2. Shared 144-Byte Frame & Separation-Logic Combinators -/

theorem uninit64_split16 (spFrame : BitVec 64) :
    ptsToUninit spFrame 64 = (ptsToUninit spFrame 16 ∗ ptsToUninit (spFrame + 16#64) 48) :=
  ptsToUninit_add (addr := spFrame) (m := 16) (n := 48) (by decide)

theorem uninit64_join16 (spFrame : BitVec 64) :
    (ptsToUninit spFrame 16 ∗ ptsToUninit (spFrame + 16#64) 48) = ptsToUninit spFrame 64 :=
  (uninit64_split16 spFrame).symm

theorem reaches_forget_sp16 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (spFrame : BitVec 64)
    (hsplit : P ⊢ ptsTo spFrame .full niche16Bytes ∗ R)
    (hk : Reaches onExit pc (ptsToUninit spFrame 16 ∗ R) post) :
    Reaches onExit pc P post := by
  have hu : ptsTo spFrame .full niche16Bytes ⊢ |==> ptsToUninit spFrame 16 := by
    simpa [niche16Bytes, List.length_append, length_leBytes64] using ptsTo_uninit_of_full spFrame niche16Bytes
  exact Reaches.bupd_left (Entails.trans hsplit (Entails.trans (sepConj_mono_left _ hu) (bupd_frame_r _ _))) hk

theorem reaches_with_cst16_niche {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {pc : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (atom : ObjDataAtom) (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hbytes : atom.bytes = niche16Bytes) (halign : atom.align.max 1 = 16)
    (hsize : atom.size = 16) (hnorel : atom.relocs = [])
    (hk : (pl.atomAddr atom.id).toNat % 16 = 0 → (pl.atomAddr atom.id).toNat + 16 ≤ 2 ^ 48 →
      Reaches onExit pc (ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded niche16Bytes ∗ R) post) :
    Reaches onExit pc (ctx ∗ R) post := by
  have hb := roDataAtomLoaded_bounds atom pl
  have hr := roDataAtomLoaded_noRelocs (atom := atom) (pl := pl) (hnorel := hnorel) (hlen := by rw [hbytes, hsize]; decide)
  rw [hbytes] at hr; rw [halign, hsize] at hb
  have hro' := Entails.trans (Entails.of_eq (AtomSep.pers_dup _)) (AtomSep.sepConj_mono hb hr)
  have hdup : (ctx ∗ R) ⊢ (⌜(pl.atomAddr atom.id).toNat % 16 = 0 ∧ (pl.atomAddr atom.id).toNat + 16 ≤ 2 ^ 48⌝ ∗
      (ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded niche16Bytes ∗ R)) :=
    Entails.trans (sepConj_mono_left R (Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx))
      (sepConj_mono_right ctx (Entails.trans hro hro')))) (by sep_perm)
  exact Reaches.mono_pre hdup (Reaches.pure_left fun ⟨hal, hbnd⟩ => hk hal hbnd)

theorem reaches_drop_ro16 {onExit : ProcessOutcome → Prop} {pc roPtr : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (hsplit : P ⊢ R ∗ ptsTo roPtr .discarded niche16Bytes)
    (hreach : Reaches onExit pc R post) : Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hsplit (sepConj_elim_left _ _)) hreach

theorem reaches_optPrefix_to_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (ptr : BitVec 64) {tail : List (BitVec 8)}
    (prefLen tailLen : Nat) (htail : tail.length = tailLen) (h8 : 8 ≤ prefLen)
    (hsub : prefLen - 8 ≤ tailLen) (hpref64 : prefLen < 2 ^ 64) (htail64 : tailLen < 2 ^ 64) (hsplit8 : 8 + (prefLen - 8) = prefLen)
    (hsplit : P ⊢ (ptsTo ptr .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (ptr + 8#64) .full tail) ∗ R)
    (hk : Reaches onExit pc ((ptsToUninit ptr prefLen ∗
        ptsTo (ptr + BitVec.ofNat 64 prefLen) .full (tail.drop (prefLen - 8))) ∗ R) post) :
    Reaches onExit pc P post := by
  have htk : (tail.take (prefLen - 8)).length = prefLen - 8 := by simp [htail, hsub]
  have hp_tail : ptsTo (ptr + 8#64) .full tail =
      (ptsTo (ptr + 8#64) .full (tail.take (prefLen - 8)) ∗
        ptsTo (ptr + BitVec.ofNat 64 prefLen) .full (tail.drop (prefLen - 8))) := by
    conv_lhs => rw [(List.take_append_drop (prefLen - 8) tail).symm]
    rw [ptsTo_append (addr := ptr + 8#64) (dq := .full) (bs1 := tail.take (prefLen - 8)) (by simp [htail]; omega), htk]
    have haddr : (ptr + 8#64) + BitVec.ofNat 64 (prefLen - 8) = ptr + BitVec.ofNat 64 prefLen := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
    rw [haddr]
  have hjoin := (ptsTo_append (addr := ptr) (dq := .full) (bs1 := leBytes64 vecNoneNicheWord)
    (bs2 := tail.take (prefLen - 8)) (by rw [length_leBytes64, htk]; omega)).symm
  rw [length_leBytes64] at hjoin
  have hu : ptsTo ptr .full (leBytes64 vecNoneNicheWord ++ tail.take (prefLen - 8)) ⊢ |==> ptsToUninit ptr prefLen := by
    simpa [List.length_append, length_leBytes64, htk, hsplit8] using
      ptsTo_uninit_of_full ptr (leBytes64 vecNoneNicheWord ++ tail.take (prefLen - 8))
  have h1 : (ptsTo ptr .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (ptr + 8#64) .full tail) ⊢
      |==> (ptsToUninit ptr prefLen ∗ ptsTo (ptr + BitVec.ofNat 64 prefLen) .full (tail.drop (prefLen - 8))) := by
    rw [hp_tail, ← AtomSep.sepConj_assoc, hjoin]
    exact Entails.trans (sepConj_mono_left _ hu) (bupd_frame_r _ _)
  exact Reaches.bupd_left (Entails.trans hsplit (Entails.trans (sepConj_mono_left _ h1) (bupd_frame_r _ _))) hk

theorem reaches_optUc_to_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (ptr : BitVec 64) {tail : List (BitVec 8)}
    (prefLen tailLen : Nat) (htail : tail.length = tailLen) (h8 : 8 ≤ prefLen)
    (hsum : prefLen + 40 = tailLen) (hpref64 : prefLen + 48 < 2 ^ 64)
    (hsplit : P ⊢ (ptsTo ptr .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (ptr + 8#64) .full tail) ∗ R)
    (hk : Reaches onExit pc ((ptsToUninit ptr prefLen ∗
        ptsTo (ptr + BitVec.ofNat 64 prefLen) .full ((tail.drop (prefLen - 8)).take 40) ∗
        ptsToUninit (ptr + BitVec.ofNat 64 (prefLen + 40)) 8) ∗ R) post) :
    Reaches onExit pc P post := by
  have h1 : (tail.take (prefLen - 8)).length = prefLen - 8 := by simp [htail]; omega
  have h2 : ((tail.drop (prefLen - 8)).take 40).length = 40 := by simp [htail]; omega
  have h3 : ((tail.drop (prefLen - 8)).drop 40).length = 8 := by simp [htail]; omega
  have ha1 : (ptr + 8#64) + BitVec.ofNat 64 (prefLen - 8) = ptr + BitVec.ofNat 64 prefLen := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  have ha2 : (ptr + BitVec.ofNat 64 prefLen) + 40#64 = ptr + BitVec.ofNat 64 (prefLen + 40) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
  have hp1 : ptsTo (ptr + 8#64) .full tail =
      (ptsTo (ptr + 8#64) .full (tail.take (prefLen - 8)) ∗
        ptsTo (ptr + BitVec.ofNat 64 prefLen) .full ((tail.drop (prefLen - 8)).take 40) ∗
        ptsTo (ptr + BitVec.ofNat 64 (prefLen + 40)) .full ((tail.drop (prefLen - 8)).drop 40)) := by
    conv_lhs => rw [(List.take_append_drop (prefLen - 8) tail).symm,
                    (List.take_append_drop 40 (tail.drop (prefLen - 8))).symm]
    rw [ptsTo_append (addr := ptr + 8#64) (dq := .full) (bs1 := tail.take (prefLen - 8)) (by simp [htail]; omega), h1, ha1,
        ptsTo_append (addr := ptr + BitVec.ofNat 64 prefLen) (dq := .full)
          (bs1 := (tail.drop (prefLen - 8)).take 40) (by simp [htail]; omega), h2, ha2]
  have hjoin := (ptsTo_append (addr := ptr) (dq := .full) (bs1 := leBytes64 vecNoneNicheWord)
    (bs2 := tail.take (prefLen - 8)) (by rw [length_leBytes64, h1]; omega)).symm
  rw [length_leBytes64] at hjoin
  have hu1 : ptsTo ptr .full (leBytes64 vecNoneNicheWord ++ tail.take (prefLen - 8)) ⊢ |==> ptsToUninit ptr prefLen := by
    simpa [List.length_append, length_leBytes64, h1, show 8 + (prefLen - 8) = prefLen by omega] using
      ptsTo_uninit_of_full ptr (leBytes64 vecNoneNicheWord ++ tail.take (prefLen - 8))
  have hu2 : ptsTo (ptr + BitVec.ofNat 64 (prefLen + 40)) .full ((tail.drop (prefLen - 8)).drop 40) ⊢
      |==> ptsToUninit (ptr + BitVec.ofNat 64 (prefLen + 40)) 8 := by
    have h := ptsTo_uninit_of_full (ptr + BitVec.ofNat 64 (prefLen + 40)) ((tail.drop (prefLen - 8)).drop 40)
    rwa [h3] at h
  have hstep1 : P ⊢ |==> (ptsTo (ptr + BitVec.ofNat 64 (prefLen + 40)) .full ((tail.drop (prefLen - 8)).drop 40) ∗
      (ptsToUninit ptr prefLen ∗
        ptsTo (ptr + BitVec.ofNat 64 prefLen) .full ((tail.drop (prefLen - 8)).take 40) ∗ R)) := by
    refine Entails.trans hsplit ?_; rw [hp1, ← AtomSep.sepConj_assoc, hjoin]
    exact Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono_left _ hu1) (bupd_frame_r _ _)))
      (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm)))
  exact Reaches.bupd_left hstep1 (Reaches.bupd_left (Entails.trans (sepConj_mono_left _ hu2) (bupd_frame_r _ _))
    (Reaches.mono_pre (by sep_perm) hk))

@[expose] def ByteVecTail (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) : SepProp :=
  ∃ₛ bufPtr : BitVec 64, ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
    ptsToU64 (ptr + 8#64) .full bufPtr ∗ ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
    (if cap = 0 then emp else ptsTo bufPtr .full bs ∗ (if (Dfrac.full : Dfrac) = .full then
      ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp))

theorem byteVec_open (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (bs : List (BitVec 8)) :
    SpqrByteVecOwn block ptr .full bs ⊢
      ∃ₛ cap : Nat, ⌜cap < 2 ^ 63⌝ ∗ ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ByteVecTail block ptr bs cap := by
  unfold SpqrByteVecOwn; apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; rintro ⟨hb24, hle, hcap, hbnz, hbc⟩
  refine Entails.trans ?_ (sepExists_intro _ cap); refine pure_sepConj_intro_left hcap ?_
  refine sepConj_mono_right _ (Entails.trans ?_ (sepExists_intro _ bufPtr))
  exact pure_sepConj_intro_left ⟨hb24, hle, hbnz, hbc⟩ (by sep_perm)

theorem byteVec_close (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (bs : List (BitVec 8))
    (cap : Nat) (hcap : cap < 2 ^ 63) :
    (ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ ByteVecTail block ptr bs cap) ⊢
      SpqrByteVecOwn block ptr .full bs := by
  unfold ByteVecTail SpqrByteVecOwn; rw [AtomSep.sepExists_sepConj_right]; apply sepExists_elim; intro bufPtr
  rw [AtomSep.sepConj_comm]; try simp only [AtomSep.sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨hb24, hle, hbnz, hbc⟩
  refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  try simp only [AtomSep.sepConj_assoc]
  refine pure_sepConj_intro_left ⟨hb24, hle, hcap, hbnz, hbc⟩ ?_; unfold ptsToU64; sep_perm

@[expose] def NestedVecTail (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (vecs : List (List (BitVec 8))) (cap : Nat) : SepProp :=
  ∃ₛ bufPtr : BitVec 64, ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ vecs.length ≤ cap ∧ cap * 24 < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + cap * 24 ≤ 2 ^ 64⌝ ∗
    ptsToU64 (ptr + 8#64) .full bufPtr ∗ ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 vecs.length) ∗
    (if cap = 0 then emp else SpqrByteVecSliceOwn block bufPtr .full vecs ∗ (if (Dfrac.full : Dfrac) = .full then
      ptsToUninit (bufPtr + BitVec.ofNat 64 (vecs.length * 24)) ((cap - vecs.length) * 24) ∗ block bufPtr (cap * 24) else emp))

theorem nestedVec_open (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (vecs : List (List (BitVec 8))) :
    SpqrNestedByteVecOwn block ptr .full vecs ⊢
      ∃ₛ cap : Nat, ⌜cap < 2 ^ 63⌝ ∗ ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ NestedVecTail block ptr vecs cap := by
  unfold SpqrNestedByteVecOwn; apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; rintro ⟨hb24, hle, hcap24, hbnz, hal, hbc⟩
  refine Entails.trans ?_ (sepExists_intro _ cap); refine pure_sepConj_intro_left (by omega) ?_
  refine sepConj_mono_right _ (Entails.trans ?_ (sepExists_intro _ bufPtr))
  exact pure_sepConj_intro_left ⟨hb24, hle, hcap24, hbnz, hal, hbc⟩ (by sep_perm)

theorem nestedVec_close (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (vecs : List (List (BitVec 8))) (cap : Nat) :
    (ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ NestedVecTail block ptr vecs cap) ⊢
      SpqrNestedByteVecOwn block ptr .full vecs := by
  unfold NestedVecTail SpqrNestedByteVecOwn; rw [AtomSep.sepExists_sepConj_right]; apply sepExists_elim; intro bufPtr
  rw [AtomSep.sepConj_comm]; try simp only [AtomSep.sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨hb24, hle, hcap24, hbnz, hal, hbc⟩
  refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  try simp only [AtomSep.sepConj_assoc]
  refine pure_sepConj_intro_left ⟨hb24, hle, hcap24, hbnz, hal, hbc⟩ ?_; unfold ptsToU64; sep_perm

theorem polyEnc_close (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (e : PolynomialEncoder) (pad4 : List (BitVec 8)) (hb56 : ptr.toNat + 0x38 ≤ 2 ^ 64) (hpad4 : pad4.length = 4) :
    (SpqrNestedByteVecOwn block ptr .full (pbToProtoPolyEncoder e).pts ∗
      SpqrNestedByteVecOwn block (ptr + 0x18#64) .full (pbToProtoPolyEncoder e).polys ∗
      ptsToU32 (ptr + 0x30#64) .full (pbToProtoPolyEncoder e).idx ∗
      ptsTo (ptr + 0x34#64) .full pad4) ⊢ PolynomialEncoderPBOwn block ptr .full e := by
  unfold PolynomialEncoderPBOwn ProtoPolyEncoderOwn
  refine Entails.trans ?_ (sepExists_intro _ pad4); exact pure_sepConj_intro_left ⟨hb56, hpad4⟩ Entails.rfl

theorem polyDec_close (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (d : PolynomialDecoder) (pad7 : List (BitVec 8)) (hb40 : ptr.toNat + 0x28 ≤ 2 ^ 64) (hpad7 : pad7.length = 7) :
    (SpqrNestedByteVecOwn block ptr .full (pbToProtoPolyDecoder d).pts ∗
      ptsToU32 (ptr + 0x18#64) .full (pbToProtoPolyDecoder d).ptsNeeded ∗
      ptsToU32 (ptr + 0x1c#64) .full (pbToProtoPolyDecoder d).polys ∗
      ptsToU8 (ptr + 0x20#64) .full (if (pbToProtoPolyDecoder d).isComplete then 1#8 else 0#8) ∗
      ptsTo (ptr + 0x21#64) .full pad7) ⊢ PolynomialDecoderPBOwn block ptr .full d := by
  unfold PolynomialDecoderPBOwn ProtoPolyDecoderOwn
  refine Entails.trans ?_ (sepExists_intro _ pad7); exact pure_sepConj_intro_left ⟨hb40, hpad7⟩ Entails.rfl

theorem w_tag_trunc (t : BitVec 32) : BitVec.setWidth 32 (BitVec.zeroExtend 64 t) = t := by bv_omega

theorem w0_orr_from_x8 {wt_f : WireType} {keyVal : BitVec 64}
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
       BitVec.zeroExtend 64 (BitVec.truncate 32 (keyVal &&& 7#64))))) = wt_f.toU32.truncate 8 := by
  rw [hwt_tr8]; apply BitVec.eq_of_toNat_eq; simp

theorem w0_tr8_of_x8 {wt_f : WireType} {keyVal : BitVec 64}
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (keyVal &&& 7#64))) =
      BitVec.truncate 8 wt_f.toU32 := by
  rw [hwt_tr8]; bv_omega

theorem optEnc_getD_bounds (opt : Option PolynomialEncoder) :
    (opt.getD default).pts.length ≤ optEncMax opt ∧ (opt.getD default).polys.length ≤ optEncMax opt := by
  cases opt with
  | none => simp [optEncMax]; exact ⟨by decide, by decide⟩
  | some e => simp [optEncMax]

theorem optDec_getD_pts_le (opt : Option PolynomialDecoder) :
    (opt.getD default).pts.length ≤ optDecMax opt := by
  cases opt with
  | none => simp [optDecMax]; decide
  | some d => simp [optDecMax]

theorem inner_exit_ok_gen {U : Type} [Inhabited U]
    {inMf : U → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (U × List (BitVec 8))}
    (hpref : ∀ m tag wt d, ProtoPrefixStep (fun bs => inMf m tag wt bs d))
    {bs rest innerRest0 cur_in : List (BitVec 8)} {innerLen : BitVec 64} {u0 curU : U}
    (hdv_in : decodeVarint rest = .ok (innerLen, innerRest0))
    (hir_sub : innerRest0 = bs.drop (bs.length - innerRest0.length)) (hir_le : innerRest0.length ≤ bs.length)
    (hcur_sub : cur_in = bs.drop (bs.length - cur_in.length))
    (hlen_in : innerLen.toNat ≤ innerRest0.length) (heq_in : cur_in.length = innerRest0.length - innerLen.toNat)
    (hloop_in : mergeLoopBin inMf (innerRest0.length - (innerRest0.length - innerLen.toNat))
        u0 innerRest0 (innerRest0.length - innerLen.toNat) 97 =
      mergeLoopBin inMf (cur_in.length - (innerRest0.length - innerLen.toNat))
        curU cur_in (innerRest0.length - innerLen.toNat) 97) :
    mergeMessage inMf .lengthDelimited u0 rest 98 = .ok (curU, cur_in) := by
  have hsome_cur : mergeLoopBin inMf (cur_in.length - (innerRest0.length - innerLen.toNat))
      curU cur_in (innerRest0.length - innerLen.toNat) 97 = some curU := by
    rw [mergeLoopBin.eq_def]; simp [heq_in]
  have hsome_bin : mergeMessageBin inMf .lengthDelimited u0 rest 97 = some (curU, innerRest0.drop innerLen.toNat) := by
    rw [mergeMessageBin_of_loop hdv_in hlen_in, hloop_in, hsome_cur]; rfl
  have hmm_in := mergeMessage_of_bin_some hpref hsome_bin
  have hdrop_eq : innerRest0.drop innerLen.toNat = cur_in := by rw [hir_sub, List.drop_drop, hcur_sub]; congr 1; omega
  rwa [hdrop_eq] at hmm_in

/-! ## 3. Shared 144-Byte Frame Abbrevs & Register Bundles -/

abbrev in144Frame {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (rb0 rb : MachineRegs) (P : SepProp) : SepProp :=
  ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 144#64) (deps.stackNeedU 2 5600 - 144) ∗
    ptsTo (rb0.sp - 144#64) .full niche16Bytes ∗ ptsToUninit ((rb0.sp - 144#64) + 16#64) 48 ∗
    SavedFrame144X25 (rb0.sp - 144#64) rb0 ∗ P

abbrev in144ErrPre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (rb0 rb : MachineRegs) (initBytes : List (BitVec 8)) (P : SepProp) : SepProp :=
  ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 144#64) (deps.stackNeedU 2 5600 - 144) ∗
    ptsTo (rb0.sp - 144#64) .full niche16Bytes ∗ ptsTo ((rb0.sp - 144#64) + 16#64) .full initBytes ∗
    ptsToUninit (((rb0.sp - 144#64) + 16#64) + BitVec.ofNat 64 initBytes.length) (48 - initBytes.length) ∗
    SavedFrame144X25 (rb0.sp - 144#64) rb0 ∗ P

structure OuterRegs144 (msgPtr bufPtrPtr slicePtr : BitVec 64)
    (rest0 : List (BitVec 8)) (len : BitVec 64) (rb0 rb : MachineRegs) : Prop where
  hrb_sp : rb.sp = rb0.sp - 144#64
  hx19 : rb.x19 = bufPtrPtr
  hx20 : rb.x20 = msgPtr
  hx21 : rb.x21 = slicePtr
  hx22 : rb.x22 = BitVec.ofNat 64 (rest0.length - len.toNat)
  hx23 : rb.x23 = 1#64
  hx24 : rb.x24 = 8#64
  hcs0 : CsAboveX25 rb0 rb

theorem OuterRegs144.rb_x8_eq {msgPtr bufPtrPtr slicePtr : BitVec 64}
    {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 rb : MachineRegs} {v8 : BitVec 64}
    (r : OuterRegs144 msgPtr bufPtrPtr slicePtr rest0 len rb0 rb) (hx8 : rb.x8 = v8) :
    rb = { rb with
      sp := rb0.sp - 144#64, x8 := v8, x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr,
      x22 := BitVec.ofNat 64 (rest0.length - len.toNat), x23 := 1#64, x24 := 8#64 } := by
  rcases r with ⟨hsp, h19, h20, h21, h22, h23, h24, _⟩; cases rb; subst hsp hx8 h19 h20 h21 h22 h23 h24; rfl

theorem OuterRegs144.rb_x0_eq {msgPtr bufPtrPtr slicePtr : BitVec 64}
    {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 rb : MachineRegs} {v0 : BitVec 64}
    (r : OuterRegs144 msgPtr bufPtrPtr slicePtr rest0 len rb0 rb) (hx0 : rb.x0 = v0) :
    rb = { rb with
      sp := rb0.sp - 144#64, x0 := v0, x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr,
      x22 := BitVec.ofNat 64 (rest0.length - len.toNat), x23 := 1#64, x24 := 8#64 } := by
  rcases r with ⟨hsp, h19, h20, h21, h22, h23, h24, _⟩; cases rb; subst hsp hx0 h19 h20 h21 h22 h23 h24; rfl

theorem OuterRegs144.rb_x0_x1_eq {msgPtr bufPtrPtr slicePtr : BitVec 64}
    {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 rb : MachineRegs} {v0 v1 : BitVec 64}
    (r : OuterRegs144 msgPtr bufPtrPtr slicePtr rest0 len rb0 rb) (hx0 : rb.x0 = v0) (hx1 : rb.x1 = v1) :
    rb = { rb with
      sp := rb0.sp - 144#64, x0 := v0, x1 := v1, x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr,
      x22 := BitVec.ofNat 64 (rest0.length - len.toNat), x23 := 1#64, x24 := 8#64 } := by
  rcases r with ⟨hsp, h19, h20, h21, h22, h23, h24, _⟩; cases rb; subst hsp hx0 hx1 h19 h20 h21 h22 h23 h24; rfl

theorem OuterRegs144.rb_x1_x8_eq {msgPtr bufPtrPtr slicePtr : BitVec 64}
    {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 rb : MachineRegs} {v1 v8 : BitVec 64}
    (r : OuterRegs144 msgPtr bufPtrPtr slicePtr rest0 len rb0 rb) (hx1 : rb.x1 = v1) (hx8 : rb.x8 = v8) :
    rb = { rb with
      sp := rb0.sp - 144#64, x1 := v1, x8 := v8, x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr,
      x22 := BitVec.ofNat 64 (rest0.length - len.toNat), x23 := 1#64, x24 := 8#64 } := by
  rcases r with ⟨hsp, h19, h20, h21, h22, h23, h24, _⟩; cases rb; subst hsp hx1 hx8 h19 h20 h21 h22 h23 h24; rfl

structure InnerRegs144 (msgPtr bufPtrPtr slicePtr : BitVec 64)
    (rest0 : List (BitVec 8)) (len : BitVec 64)
    (innerRest0 : List (BitVec 8)) (innerLen : BitVec 64) (rb0 rb : MachineRegs) : Prop where
  hrb_sp : rb.sp = rb0.sp - 144#64
  hx19 : rb.x19 = bufPtrPtr
  hx20 : rb.x20 = msgPtr
  hx21 : rb.x21 = slicePtr
  hx22 : rb.x22 = BitVec.ofNat 64 (rest0.length - len.toNat)
  hx23 : rb.x23 = 1#64
  hx24 : rb.x24 = 8#64
  hx25 : rb.x25 = BitVec.ofNat 64 (innerRest0.length - innerLen.toNat)
  hcs0 : CsAboveX25 rb0 rb

theorem InnerRegs144.rb_x0_eq {msgPtr bufPtrPtr slicePtr : BitVec 64}
    {rest0 : List (BitVec 8)} {len : BitVec 64} {innerRest0 : List (BitVec 8)} {innerLen : BitVec 64}
    {rb0 rb : MachineRegs} {v0 : BitVec 64}
    (r : InnerRegs144 msgPtr bufPtrPtr slicePtr rest0 len innerRest0 innerLen rb0 rb) (hx0 : rb.x0 = v0) :
    rb = { rb with
      sp := rb0.sp - 144#64, x0 := v0, x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr,
      x22 := BitVec.ofNat 64 (rest0.length - len.toNat), x23 := 1#64, x24 := 8#64,
      x25 := BitVec.ofNat 64 (innerRest0.length - innerLen.toNat) } := by
  rcases r with ⟨hsp, h19, h20, h21, h22, h23, h24, h25, _⟩; cases rb; subst hsp hx0 h19 h20 h21 h22 h23 h24 h25; rfl

theorem InnerRegs144.rb_x0_x1_eq {msgPtr bufPtrPtr slicePtr : BitVec 64}
    {rest0 : List (BitVec 8)} {len : BitVec 64} {innerRest0 : List (BitVec 8)} {innerLen : BitVec 64}
    {rb0 rb : MachineRegs} {v0 v1 : BitVec 64}
    (r : InnerRegs144 msgPtr bufPtrPtr slicePtr rest0 len innerRest0 innerLen rb0 rb) (hx0 : rb.x0 = v0) (hx1 : rb.x1 = v1) :
    rb = { rb with
      sp := rb0.sp - 144#64, x0 := v0, x1 := v1, x19 := bufPtrPtr, x20 := msgPtr, x21 := slicePtr,
      x22 := BitVec.ofNat 64 (rest0.length - len.toNat), x23 := 1#64, x24 := 8#64,
      x25 := BitVec.ofNat 64 (innerRest0.length - innerLen.toNat) } := by
  rcases r with ⟨hsp, h19, h20, h21, h22, h23, h24, h25, _⟩; cases rb; subst hsp hx0 hx1 h19 h20 h21 h22 h23 h24 h25; rfl

/-! ## 4. Parametric Theorem-Generation Macros for 144-Byte Frame Inlined Structs -/

/-- Generate all 6 error exit theorems (`errRet`, `errWrap1`, `errPushX1`, `errWrap2`, `errPushIn`,
`errPushOut`) for a 144-byte-frame inlined chunked merge function. -/
macro "def_in144_exits_a"
    errRet:ident errWrap1:ident errPushX1:ident
    M:term:max MOwn:ident MMf:ident MSc:ident Atom:ident CallOffs:ident
    errRetOff:num errWrap1Off:num errWrap1Call:num
    errPushX1Off:num pushCallOff:num retRegMode:num : command => do
  let errRetPtr : Lean.TSyntax `term ← if retRegMode.getNat == 0 then `(rb.x0) else `(rb.x1)
  let wrap1After : Lean.TSyntax `tactic ←
    if retRegMode.getNat == 0 then `(tactic| ( sym_bind_regs rbRet))
    else `(tactic| ( sym_steps to $errRetOff; sym_bind_regs rbRet))
  let c1 ← `(command|
    set_option linter.unusedSectionVars false in
    private theorem $errRet
        {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
        {mode : BudgetMode} {heap : Nat → Nat → SepProp} (block : BitVec 64 → Nat → SepProp)
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
        (_hlin : mode = .linear) (wt : WireType) (mErr : $M) (pa' sa' : Nat) (e : DecodeErr)
        (rb0 rb : MachineRegs) (hcode : ctx ⊢ CodeAtomLoaded $Atom pl)
        (hmm : mergeMessage $MMf wt msg bs 99 = .error e)
        (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 144 ≤ rb0.sp.toNat)
        (hrb_sp : rb.sp = rb0.sp - 144#64) (hcs0 : CsAboveX25 rb0 rb)
        (hpa' : physAvail - msgPhysNeedU mode $MMf $MSc deps.stepPhys deps.errPhys 3 wt () msg bs 99 ≤ pa')
        (hsa' : slotsAvail - msgSlotsNeedU mode $MMf $MSc deps.stepSlots deps.errSlots 3 wt () msg bs 99 ≤ sa') :
        Reaches onExit (pl.atomAddr ($Atom).id + BitVec.ofNat 64 $errRetOff)
          (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 144#64) (deps.stackNeedU 2 5600 - 144) ∗
            ptsToUninit (rb0.sp - 144#64) 16 ∗ ptsToUninit ((rb0.sp - 144#64) + 16#64) 48 ∗
            SavedFrame144X25 (rb0.sp - 144#64) rb0 ∗ $MOwn block msgPtr .full mErr ∗
            ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
            ProstDecodeErrOwn block $errRetPtr 3 ∗ heap pa' sa')
          (MergePost $MOwn $MMf $MSc deps 99 3 2 5600 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail wt rb0) := by
      have ⟨hsp_al, _, _, _, _, _, _, _⟩ := spFrame144_bounds hsp0 hsp_bound
      sep_rw [Entails.of_eq (uninit64_join16 (rb0.sp - 144#64))]
      unfold MergePost prostMessageMergeUnifiedSpec; rw [hmm]
      rcases hcs0 with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
      conv in regsOwn _ => rw [show rb = { rb with sp := rb0.sp - 144#64 } by cases rb; subst hrb_sp; rfl]
      dsimp only [SavedFrame144X25]; sym_steps; sym_stack_free; sym_ret
      refine Entails.trans ?_ (bupd_mono (sepExists_intro _ mErr))
      refine Entails.trans ?_ (bupd_mono (sepExists_intro _ pa'))
      refine Entails.trans ?_ (bupd_mono (sepExists_intro _ sa'))
      have hp := And.intro hpa' hsa'; sep_frame)
  let c2 ← `(command|
    set_option linter.unusedSectionVars false in
    private theorem $errWrap1
        {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
        {mode : BudgetMode} {heap : Nat → Nat → SepProp} (block : BitVec 64 → Nat → SepProp)
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
        (hlin : mode = .linear) (wt : WireType) (mErr : $M) (initBytes : List (BitVec 8))
        (pa sa : Nat) (e : DecodeErr) (rb0 rb : MachineRegs)
        (hcode : ctx ⊢ CodeAtomLoaded $Atom pl) (hven : AtomNoVeneers pl ($Atom).id $CallOffs)
        (hmm : mergeMessage $MMf wt msg bs 99 = .error e)
        (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 144 ≤ rb0.sp.toNat)
        (hrb_sp : rb.sp = rb0.sp - 144#64) (hcs0 : CsAboveX25 rb0 rb)
        (hinit : initBytes.length ≤ 48 ∧ 8 ≤ initBytes.length ∧
          ∃ k : Nat, k < 11 ∧ initBytes.take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k))
        (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
        (hpa' : physAvail - msgPhysNeedU mode $MMf $MSc deps.stepPhys deps.errPhys 3 wt () msg bs 99 ≤ pa - prostErrStepPhys)
        (hsa' : slotsAvail - msgSlotsNeedU mode $MMf $MSc deps.stepSlots deps.errSlots 3 wt () msg bs 99 ≤ sa - prostErrStepSlots) :
        Reaches onExit (pl.atomAddr ($Atom).id + BitVec.ofNat 64 $errWrap1Off)
          (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 144#64) (deps.stackNeedU 2 5600 - 144) ∗
            ptsToUninit (rb0.sp - 144#64) 16 ∗ ptsTo ((rb0.sp - 144#64) + 16#64) .full initBytes ∗
            ptsToUninit (((rb0.sp - 144#64) + 16#64) + BitVec.ofNat 64 initBytes.length) (48 - initBytes.length) ∗
            SavedFrame144X25 (rb0.sp - 144#64) rb0 ∗ $MOwn block msgPtr .full mErr ∗
            ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ heap pa sa)
          (MergePost $MOwn $MMf $MSc deps 99 3 2 5600 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail wt rb0) := by
      subst hlin; have hvW1 := veneerAt_of_all hven (off := $errWrap1Call); have hstk := deps.baseCalleeStack_bounds
      have ⟨hsp_al, _, _, herr_al, herr48, _, _, _⟩ := spFrame144_bounds hsp0 hsp_bound; obtain ⟨hl48, hl8, hkind⟩ := hinit
      have hneed_le : 32 + deps.allocStack ≤ deps.stackNeedU 2 5600 - 144 := by dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
      conv in regsOwn _ => rw [show rb = { rb with sp := rb0.sp - 144#64 } by cases rb; subst hrb_sp; rfl]
      sym_steps to $errWrap1Call; sep_rw [Entails.of_eq (errOff_uninit_tail (rb0.sp - 144#64) 16 initBytes.length)]
      sym_call (err_from_uninit_u_ok deps rfl ((rb0.sp - 144#64) + 16#64) initBytes 3 pa sa)
      skip; skip; $wrap1After
      exact Reaches.mono_pre (by sep_perm) ($errRet block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
        physAvail slotsAvail rfl wt mErr (pa - prostErrStepPhys) (sa - prostErrStepSlots) e rb0 rbRet
        hcode hmm hsp0 hsp_bound rfl (hcs0.of_sym_call rbRet ‹AtomSep.CalleeSavedPreserved _ _›) hpa' hsa'))
  let c3 ← `(command|
    set_option linter.unusedSectionVars false in
    private theorem $errPushX1
        {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
        {mode : BudgetMode} {heap : Nat → Nat → SepProp} (block : BitVec 64 → Nat → SepProp)
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
        (hlin : mode = .linear) (wt : WireType) (mErr : $M) (pa sa : Nat) (e : DecodeErr)
        (rb0 rb : MachineRegs) (hcode : ctx ⊢ CodeAtomLoaded $Atom pl) (hven : AtomNoVeneers pl ($Atom).id $CallOffs)
        (hmm : mergeMessage $MMf wt msg bs 99 = .error e)
        (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 144 ≤ rb0.sp.toNat)
        (hrb_sp : rb.sp = rb0.sp - 144#64) (hcs0 : CsAboveX25 rb0 rb)
        (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
        (hpa' : physAvail - msgPhysNeedU mode $MMf $MSc deps.stepPhys deps.errPhys 3 wt () msg bs 99 ≤ pa - prostErrStepPhys)
        (hsa' : slotsAvail - msgSlotsNeedU mode $MMf $MSc deps.stepSlots deps.errSlots 3 wt () msg bs 99 ≤ sa - prostErrStepSlots) :
        Reaches onExit (pl.atomAddr ($Atom).id + BitVec.ofNat 64 $errPushX1Off)
          (in144Frame deps rb0 rb ($MOwn block msgPtr .full mErr ∗
            ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
            ProstDecodeErrOwn block rb.x1 2 ∗ heap pa sa))
          (MergePost $MOwn $MMf $MSc deps 99 3 2 5600 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail wt rb0) := by
      subst hlin; have hvP := veneerAt_of_all hven (off := $pushCallOff); have hstk := deps.baseCalleeStack_bounds
      have ⟨hsp_al, _, _, herr_al, _, _, _, _⟩ := spFrame144_bounds hsp0 hsp_bound
      have hneed_le : 176 + Nat.max deps.allocStack deps.reallocStack ≤ deps.stackNeedU 2 5600 - 144 := by dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
      dsimp only [in144Frame]
      conv in regsOwn _ => rw [show rb = { rb with sp := rb0.sp - 144#64 } by cases rb; subst hrb_sp; rfl]
      sym_steps to $pushCallOff; sym_bind_regs rbPush
      let entry : ProstStackEntry := ⟨rbPush.x1, rbPush.x2, rbPush.x3, rbPush.x4⟩
      have hpure_push : rbPush.x0 = (rb0.sp - 144#64) + 16#64 ∧ rbPush.x1 = entry.msgPtr ∧ rbPush.x2 = entry.msgLen ∧
          rbPush.x3 = entry.fieldPtr ∧ rbPush.x4 = entry.fieldLen ∧ (2 : Nat) ≤ 5 ∧ prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa :=
        ⟨rfl, rfl, rfl, rfl, rfl, by decide, hp_step, hs_step⟩
      have h24 : (rb0.sp - 144#64) + 16#64 + 8#64 = (rb0.sp - 144#64) + 24#64 := by rw [BitVec.add_assoc]; rfl
      try rw [h24]
      sym_call (err_push_wrap_u_ok deps rfl ((rb0.sp - 144#64) + 16#64) rb.x1 entry 2 pa sa)
      sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩
      sym_steps to $errRetOff; sym_bind_regs rbRet
      refine reaches_forget_err_u64 ((rb0.sp - 144#64) + 16#64) rb.x1 (by (try rw [h24]); unfold ptsToU64 at *; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_sp16 (rb0.sp - 144#64) (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_perm)
        ($errRet block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl wt mErr
          pa' sa' e rb0 rbRet hcode hmm hsp0 hsp_bound rfl (hcs0.of_sym_call rbRet ‹AtomSep.CalleeSavedPreserved _ _›) (by omega) (by omega))))
  return ⟨Lean.mkNullNode #[c1, c2, c3]⟩

macro "def_in144_exits_b"
    errRet:ident errPushX1:ident errWrap2:ident errPushIn:ident errPushOut:ident
    M:term:max MOwn:ident MMf:ident MSc:ident Atom:ident CallOffs:ident
    errRetOff:num errPushX1Off:num pushCallOff:num errWrap2Off:num errWrap2Call:num
    errPushInOff:num errPushOutOff:num pushOutMode:num : command => do
  let c4 ← `(command|
    set_option linter.unusedSectionVars false in
    private theorem $errWrap2
        {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
        {mode : BudgetMode} {heap : Nat → Nat → SepProp} (block : BitVec 64 → Nat → SepProp)
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
        (hlin : mode = .linear) (wt : WireType) (mErr : $M) (initBytes : List (BitVec 8))
        (pa sa : Nat) (e : DecodeErr) (rb0 rb : MachineRegs)
        (hcode : ctx ⊢ CodeAtomLoaded $Atom pl) (hven : AtomNoVeneers pl ($Atom).id $CallOffs)
        (hmm : mergeMessage $MMf wt msg bs 99 = .error e)
        (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 144 ≤ rb0.sp.toNat)
        (hrb_sp : rb.sp = rb0.sp - 144#64) (hcs0 : CsAboveX25 rb0 rb)
        (hinit : initBytes.length ≤ 48 ∧ 8 ≤ initBytes.length ∧
          ∃ k : Nat, k < 11 ∧ initBytes.take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k))
        (hp_step : 2 * prostErrStepPhys ≤ pa) (hs_step : 2 * prostErrStepSlots ≤ sa)
        (hpa' : physAvail - msgPhysNeedU mode $MMf $MSc deps.stepPhys deps.errPhys 3 wt () msg bs 99 ≤ pa - 2 * prostErrStepPhys)
        (hsa' : slotsAvail - msgSlotsNeedU mode $MMf $MSc deps.stepSlots deps.errSlots 3 wt () msg bs 99 ≤ sa - 2 * prostErrStepSlots) :
        Reaches onExit (pl.atomAddr ($Atom).id + BitVec.ofNat 64 $errWrap2Off)
          (in144ErrPre deps rb0 rb initBytes ($MOwn block msgPtr .full mErr ∗
            ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ heap pa sa))
          (MergePost $MOwn $MMf $MSc deps 99 3 2 5600 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail wt rb0) := by
      subst hlin; have hvW2 := veneerAt_of_all hven (off := $errWrap2Call); have hstk := deps.baseCalleeStack_bounds
      have ⟨hsp_al, _, _, herr_al, herr48, _, _, _⟩ := spFrame144_bounds hsp0 hsp_bound; obtain ⟨hl48, hl8, hkind⟩ := hinit
      have hneed_le : 32 + deps.allocStack ≤ deps.stackNeedU 2 5600 - 144 := by dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
      have ⟨hp1, hs1⟩ : prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa := by omega
      dsimp only [in144ErrPre]
      conv in regsOwn _ => rw [show rb = { rb with sp := rb0.sp - 144#64 } by cases rb; subst hrb_sp; rfl]
      sym_steps to $errWrap2Call; sep_rw [Entails.of_eq (errOff_uninit_tail (rb0.sp - 144#64) 16 initBytes.length)]
      sym_call (err_from_uninit_u_ok deps rfl ((rb0.sp - 144#64) + 16#64) initBytes 2 pa sa)
      sym_steps to $errPushX1Off; sym_bind_regs rbP
      exact Reaches.mono_pre (by dsimp only [in144Frame]; sep_perm)
        ($errPushX1 block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
          physAvail slotsAvail rfl wt mErr (pa - prostErrStepPhys) (sa - prostErrStepSlots) e rb0 rbP
          hcode hven hmm hsp0 hsp_bound rfl (hcs0.of_sym_call rbP ‹AtomSep.CalleeSavedPreserved _ _›) (by omega) (by omega) (by omega) (by omega)))
  let c5 ← `(command|
    set_option linter.unusedSectionVars false in
    private theorem $errPushIn
        {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
        {mode : BudgetMode} {heap : Nat → Nat → SepProp} (block : BitVec 64 → Nat → SepProp)
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
        (hlin : mode = .linear) (wt : WireType) (mErr : $M) (boxPtr : BitVec 64)
        (pa sa : Nat) (e : DecodeErr) (rb0 rb : MachineRegs)
        (hcode : ctx ⊢ CodeAtomLoaded $Atom pl) (hven : AtomNoVeneers pl ($Atom).id $CallOffs)
        (hmm : mergeMessage $MMf wt msg bs 99 = .error e)
        (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 144 ≤ rb0.sp.toNat)
        (hrb_sp : rb.sp = rb0.sp - 144#64) (hx0 : rb.x0 = (rb0.sp - 144#64) + 16#64) (hcs0 : CsAboveX25 rb0 rb)
        (hp_step : 2 * prostErrStepPhys ≤ pa) (hs_step : 2 * prostErrStepSlots ≤ sa)
        (hpa' : physAvail - msgPhysNeedU mode $MMf $MSc deps.stepPhys deps.errPhys 3 wt () msg bs 99 ≤ pa - 2 * prostErrStepPhys)
        (hsa' : slotsAvail - msgSlotsNeedU mode $MMf $MSc deps.stepSlots deps.errSlots 3 wt () msg bs 99 ≤ sa - 2 * prostErrStepSlots) :
        Reaches onExit (pl.atomAddr ($Atom).id + BitVec.ofNat 64 $errPushInOff)
          (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 144#64) (deps.stackNeedU 2 5600 - 144) ∗
            ptsTo (rb0.sp - 144#64) .full niche16Bytes ∗ ptsToU64 ((rb0.sp - 144#64) + 16#64) .full boxPtr ∗
            ptsToUninit ((rb0.sp - 144#64) + 24#64) 40 ∗ SavedFrame144X25 (rb0.sp - 144#64) rb0 ∗
            $MOwn block msgPtr .full mErr ∗ ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
            ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block boxPtr 1 ∗ heap pa sa)
          (MergePost $MOwn $MMf $MSc deps 99 3 2 5600 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail wt rb0) := by
      subst hlin; have hvIn := veneerAt_of_all hven (off := $errPushInOff); have hstk := deps.baseCalleeStack_bounds
      have ⟨hsp_al, _, _, herr_al, _, _, _, _⟩ := spFrame144_bounds hsp0 hsp_bound
      have hneed_le : 176 + Nat.max deps.allocStack deps.reallocStack ≤ deps.stackNeedU 2 5600 - 144 := by dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
      let entry : ProstStackEntry := ⟨rb.x1, rb.x2, rb.x3, rb.x4⟩
      have hpure_push : rb.x0 = (rb0.sp - 144#64) + 16#64 ∧ rb.x1 = entry.msgPtr ∧ rb.x2 = entry.msgLen ∧
          rb.x3 = entry.fieldPtr ∧ rb.x4 = entry.fieldLen ∧ (1 : Nat) ≤ 5 ∧ prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa :=
        ⟨hx0, rfl, rfl, rfl, rfl, by decide, by omega, by omega⟩
      conv in regsOwn _ => rw [show rb = { rb with sp := rb0.sp - 144#64 } by cases rb; subst hrb_sp; rfl]
      have h24 : (rb0.sp - 144#64) + 24#64 = ((rb0.sp - 144#64) + 16#64) + 8#64 := by rw [BitVec.add_assoc]; rfl
      rw [h24]
      sym_call (err_push_wrap_u_ok deps rfl ((rb0.sp - 144#64) + 16#64) boxPtr entry 1 pa sa)
      sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩
      sym_steps to $errPushX1Off; sym_bind_regs rbP
      refine reaches_forget_err_u64 ((rb0.sp - 144#64) + 16#64) boxPtr (by rw [← h24]; unfold ptsToU64 at *; sep_frame; exact Entails.rfl)
        (Reaches.mono_pre (by dsimp only [in144Frame]; sep_perm)
          ($errPushX1 block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
            physAvail slotsAvail rfl wt mErr pa' sa' e rb0 rbP
            hcode hven hmm hsp0 hsp_bound rfl (hcs0.of_sym_call rbP ‹AtomSep.CalleeSavedPreserved _ _›)
            (by omega) (by omega) (by omega) (by omega))))
  let c6 ←
    if pushOutMode.getNat == 0 then
      `(command|
        set_option linter.unusedSectionVars false in
        private theorem $errPushOut
            {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
            {mode : BudgetMode} {heap : Nat → Nat → SepProp} (block : BitVec 64 → Nat → SepProp)
            (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
            (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
            (msg : $M) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
            (hlin : mode = .linear) (wt : WireType) (mErr : $M) (pa sa : Nat) (e : DecodeErr)
            (rb0 rb : MachineRegs) (hcode : ctx ⊢ CodeAtomLoaded $Atom pl) (hven : AtomNoVeneers pl ($Atom).id $CallOffs)
            (hmm : mergeMessage $MMf wt msg bs 99 = .error e)
            (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 144 ≤ rb0.sp.toNat)
            (hrb_sp : rb.sp = rb0.sp - 144#64) (hcs0 : CsAboveX25 rb0 rb)
            (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
            (hpa' : physAvail - msgPhysNeedU mode $MMf $MSc deps.stepPhys deps.errPhys 3 wt () msg bs 99 ≤ pa - prostErrStepPhys)
            (hsa' : slotsAvail - msgSlotsNeedU mode $MMf $MSc deps.stepSlots deps.errSlots 3 wt () msg bs 99 ≤ sa - prostErrStepSlots) :
            Reaches onExit (pl.atomAddr ($Atom).id + BitVec.ofNat 64 $errPushOutOff)
              (in144Frame deps rb0 rb ($MOwn block msgPtr .full mErr ∗
                ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
                ProstDecodeErrOwn block rb.x0 2 ∗ heap pa sa))
              (MergePost $MOwn $MMf $MSc deps 99 3 2 5600 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail wt rb0) := by
          subst hlin; have hvP := veneerAt_of_all hven (off := $pushCallOff); have hstk := deps.baseCalleeStack_bounds
          have ⟨hsp_al, _, _, _, _, _, _, _⟩ := spFrame144_bounds hsp0 hsp_bound
          have hneed_le : 176 + Nat.max deps.allocStack deps.reallocStack ≤ deps.stackNeedU 2 5600 - 144 := by dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
          dsimp only [in144Frame]
          conv in regsOwn _ => rw [show rb = { rb with sp := rb0.sp - 144#64 } by cases rb; subst hrb_sp; rfl]
          sym_steps to $pushCallOff; sym_bind_regs rbPush
          let entry : ProstStackEntry := ⟨rbPush.x1, rbPush.x2, rbPush.x3, rbPush.x4⟩
          have hpure_push : rbPush.x0 = (rb0.sp - 144#64) + 16#64 ∧ rbPush.x1 = entry.msgPtr ∧ rbPush.x2 = entry.msgLen ∧
              rbPush.x3 = entry.fieldPtr ∧ rbPush.x4 = entry.fieldLen ∧ (2 : Nat) ≤ 5 ∧ prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa :=
            ⟨rfl, rfl, rfl, rfl, rfl, by decide, hp_step, hs_step⟩
          sym_call (err_push_wrap_u_ok deps rfl ((rb0.sp - 144#64) + 16#64) rb.x0 entry 2 pa sa)
          sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩; sym_steps to $errRetOff; sym_bind_regs rbRet
          refine reaches_forget_err_u64 ((rb0.sp - 144#64) + 16#64) rb.x0 (by unfold ptsToU64 at *; sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_sp16 (rb0.sp - 144#64) (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_perm)
            ($errRet block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl wt mErr
              pa' sa' e rb0 rbRet hcode hmm hsp0 hsp_bound rfl (hcs0.of_sym_call rbRet ‹AtomSep.CalleeSavedPreserved _ _›) (by omega) (by omega))))
    else
      `(command|
        set_option linter.unusedSectionVars false in
        private theorem $errPushOut
            {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
            {mode : BudgetMode} {heap : Nat → Nat → SepProp} (block : BitVec 64 → Nat → SepProp)
            (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
            (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
            (msg : $M) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
            (hlin : mode = .linear) (wt : WireType) (mErr : $M) (boxPtr : BitVec 64) (pa sa : Nat) (e : DecodeErr)
            (rb0 rb : MachineRegs) (hcode : ctx ⊢ CodeAtomLoaded $Atom pl) (hven : AtomNoVeneers pl ($Atom).id $CallOffs)
            (hmm : mergeMessage $MMf wt msg bs 99 = .error e)
            (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 144 ≤ rb0.sp.toNat)
            (hrb_sp : rb.sp = rb0.sp - 144#64) (hx0 : rb.x0 = (rb0.sp - 144#64) + 16#64) (hcs0 : CsAboveX25 rb0 rb)
            (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
            (hpa' : physAvail - msgPhysNeedU mode $MMf $MSc deps.stepPhys deps.errPhys 3 wt () msg bs 99 ≤ pa - prostErrStepPhys)
            (hsa' : slotsAvail - msgSlotsNeedU mode $MMf $MSc deps.stepSlots deps.errSlots 3 wt () msg bs 99 ≤ sa - prostErrStepSlots) :
            Reaches onExit (pl.atomAddr ($Atom).id + BitVec.ofNat 64 $errPushOutOff)
              (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 144#64) (deps.stackNeedU 2 5600 - 144) ∗
                ptsTo (rb0.sp - 144#64) .full niche16Bytes ∗ ptsToU64 ((rb0.sp - 144#64) + 16#64) .full boxPtr ∗
                ptsToUninit (((rb0.sp - 144#64) + 16#64) + 8#64) 40 ∗ SavedFrame144X25 (rb0.sp - 144#64) rb0 ∗
                $MOwn block msgPtr .full mErr ∗ ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
                ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block boxPtr 2 ∗ heap pa sa)
              (MergePost $MOwn $MMf $MSc deps 99 3 2 5600 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail wt rb0) := by
          subst hlin; have hvP := veneerAt_of_all hven (off := $pushCallOff); have hstk := deps.baseCalleeStack_bounds
          have ⟨hsp_al, _, _, _, _, _, _, _⟩ := spFrame144_bounds hsp0 hsp_bound
          have hneed_le : 176 + Nat.max deps.allocStack deps.reallocStack ≤ deps.stackNeedU 2 5600 - 144 := by dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
          let entry : ProstStackEntry := ⟨rb.x1, rb.x2, rb.x3, rb.x4⟩
          have hpure_push : rb.x0 = (rb0.sp - 144#64) + 16#64 ∧ rb.x1 = entry.msgPtr ∧ rb.x2 = entry.msgLen ∧
              rb.x3 = entry.fieldPtr ∧ rb.x4 = entry.fieldLen ∧ (2 : Nat) ≤ 5 ∧ prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa :=
            ⟨hx0, rfl, rfl, rfl, rfl, by decide, hp_step, hs_step⟩
          conv in regsOwn _ => rw [show rb = { rb with sp := rb0.sp - 144#64 } by cases rb; subst hrb_sp; rfl]
          sym_call (err_push_wrap_u_ok deps rfl ((rb0.sp - 144#64) + 16#64) boxPtr entry 2 pa sa)
          sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩; sym_steps to $errRetOff; sym_bind_regs rbRet
          have h24 : (rb0.sp - 144#64) + 16#64 + 8#64 = (rb0.sp - 144#64) + 24#64 := by rw [BitVec.add_assoc]; rfl
          refine reaches_forget_err_u64 ((rb0.sp - 144#64) + 16#64) boxPtr (by rw [h24]; unfold ptsToU64 at *; sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_sp16 (rb0.sp - 144#64) (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_perm)
            ($errRet block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl wt mErr
              pa' sa' e rb0 rbRet hcode hmm hsp0 hsp_bound rfl (hcs0.of_sym_call rbRet ‹AtomSep.CalleeSavedPreserved _ _›) (by omega) (by omega))))
  return ⟨Lean.mkNullNode #[c4, c5, c6]⟩

/-- Generate inner Tag 1 (`epoch`) handler. `dvErrPol`: `0` = `hcbz` (err on 2nd branch), `1` = `hcbnz` (err on 1st branch). -/
macro "def_in144_inner_tag1"
    thmName:ident
    M:term:max MOwn:ident MMf:ident MSc:ident MPref:ident
    U:term:max UFlexOwn:ident UFlexToOwn:ident UMf:ident USc:ident UPref:ident
    FType:term:max Atom:ident OuterCtx:ident InnerCtx:ident InnerIH:ident
    errPushIn:ident ownOfUc:ident houtErr:ident houtSplit:ident
    tag1Off:num wtErrCallOff:num dvCallOff:num dvBrOff:num errInOff:num inLoopOff:num
    ucSize:term:max ucSetEpoch:term:max ucSetM:term:max extraRest:term:max dvErrPol:num : command => do
  let dvErrBr : Lean.TSyntax `tactic ←
    if dvErrPol.getNat == 0 then
      `(tactic| (
        sym_steps to $dvBrOff; sym_branch hcbz
        · exfalso; exact hbox_ne (by simpa using hcbz)
        · sym_steps to $errInOff; simp only [BitVec.add_assoc]; sym_bind_regs rbErr
          refine Reaches.mono_pre ?_ ($errPushIn block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl .lengthDelimited
            ($ucSetM curM curU) rDv.x1 pa' sa' e rb0 rbErr hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl rfl (hcs0.of_sym_call rbErr ‹AtomSep.CalleeSavedPreserved _ _›) (by omega) (by omega) (by omega) (by omega))
          unfold ptsToU64; sep_rw [$UFlexToOwn curF block msgPtr curU, $ownOfUc block msgPtr curM curU hbM]; sep_perm))
    else
      `(tactic| (
        sym_steps to $dvBrOff; sym_branch hcbnz
        · sym_steps to $errInOff; simp only [BitVec.add_assoc]; sym_bind_regs rbErr
          refine Reaches.mono_pre ?_ ($errPushIn block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl .lengthDelimited
            ($ucSetM curM curU) rDv.x1 pa' sa' e rb0 rbErr hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl rfl (hcs0.of_sym_call rbErr ‹AtomSep.CalleeSavedPreserved _ _›) (by omega) (by omega) (by omega) (by omega))
          unfold ptsToU64; sep_rw [$UFlexToOwn curF block msgPtr curU, $ownOfUc block msgPtr curM curU hbM]; sep_perm
        · exfalso; exact hbox_ne (by simpa using hcbnz)))
  `(command|
    set_option linter.unusedSectionVars false in
    set_option maxHeartbeats 380000 in
    private theorem $thmName
        {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
        {mode : BudgetMode} {heap : Nat → Nat → SepProp} (block : BitVec 64 → Nat → SepProp)
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
        {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs} (oc : $OuterCtx deps bs rest0 len rb0)
        {curM : $M} {cur rest innerRest0 : List (BitVec 8)} {innerLen : BitVec 64} {inF0 : $FType} {curPhys curSlots : Nat}
        (ic : $InnerCtx deps msg bs physAvail slotsAvail oc curM cur rest innerRest0 innerLen inF0 curPhys curSlots)
        {fuel_in : Nat}
        (ih_in : $InnerIH block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len curM innerRest0 innerLen inF0 curPhys curSlots rb0 fuel_in)
        {curF : $FType} {curU : $U} {cur_in rest_in : List (BitVec 8)} {keyVal_in : BitVec 64} {wt_in : WireType} {pa_in sa_in : Nat} {rb : MachineRegs}
        (hbM : msgPtr.toNat + $ucSize ≤ 2 ^ 64)
        (hfuel_in : cur_in.length - (innerRest0.length - innerLen.toNat) ≤ fuel_in + 1)
        (hcur_in_le : cur_in.length ≤ innerRest0.length) (hgt_in : innerRest0.length - innerLen.toNat < cur_in.length)
        (hloop_in : mergeLoopBin $UMf (innerRest0.length - (innerRest0.length - innerLen.toNat)) (curM.uc.getD default) innerRest0 (innerRest0.length - innerLen.toNat) 97 =
          mergeLoopBin $UMf (cur_in.length - (innerRest0.length - innerLen.toNat)) curU cur_in (innerRest0.length - innerLen.toNat) 97)
        (hb_in : InnerBudgetU mode $UMf $USc deps.stepPhys deps.stepSlots curPhys curSlots inF0 (curM.uc.getD default) innerRest0 (innerRest0.length - innerLen.toNat) 97 curF curU cur_in pa_in sa_in)
        (ir : InnerRegs144 msgPtr bufPtrPtr slicePtr rest0 len innerRest0 innerLen rb0 rb)
        (hlt_dvk : rest_in.length < cur_in.length) (hwt0 : ((keyVal_in &&& 7#64) == 0#64) = true ↔ wt_in = .varint)
        (hdk_in : decodeKey cur_in = .ok ((1#32, wt_in), rest_in)) (hx0 : rb.x0 = keyVal_in &&& 7#64) :
        Reaches onExit (pl.atomAddr ($Atom).id + BitVec.ofNat 64 $tag1Off)
          (in144Frame deps rb0 rb ($UFlexOwn curF block msgPtr curU ∗ $extraRest block msgPtr curM ∗
            ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest_in ∗ ptsTo dataPtr dq bs ∗ heap pa_in sa_in))
          (MergePost $MOwn $MMf $MSc deps 99 3 2 5600 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
      have hcode := oc.hcode; have hbs_max := oc.hbs_max; have hr0_le := oc.hr0_le; have hcur_le := ic.hcur_le
      have ⟨hsp_al, _, _, herr_al, hsp48, _, hsp10, _⟩ := spFrame144_bounds oc.hsp0 oc.hsp_bound
      have hvDv := veneerAt_of_all oc.hven (off := $dvCallOff); have hvWt := veneerAt_of_all oc.hven (off := $wtErrCallOff)
      have hstk := deps.baseCalleeStack_bounds; have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
      have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
      have hlt_out := decodeKey_length_lt ic.hdk_out; have hlt_dvin := decodeVarint_length_lt ic.hdv_in; have hcs0 := ir.hcs0
      dsimp only [in144Frame]; (conv in regsOwn _ => rw [ir.rb_x0_eq hx0]); sym_branch hwt_nz
      · have hwt_ne : wt_in ≠ .varint := fun heq => (by simpa using hwt_nz : keyVal_in &&& 7#64 ≠ 0#64) (beq_iff_eq.mp (hwt0.mpr heq))
        have hmf_in : $UMf curU 1#32 wt_in rest_in 97 = .error (.unexpectedWireType .varint wt_in) := by
          simp only [$UMf:term, beq_self_eq_true, ↓reduceIte, mergeUint64_ne rest_in hwt_ne, Bind.bind, Except.bind]
        obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none $MPref $UPref oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in
          ($houtErr curM rest) (inner_none_of_field_err_gen hgt_in hdk_in hmf_in) hloop_in ic.hloop_out ic.hb hb_in
        subst hlin; have ⟨hpa_in, hsa_in⟩ := hb_in
        have hmul_p := Nat.mul_le_mul_left deps.stepPhys (show innerRest0.length - cur_in.length ≤ rest.length by omega)
        have hmul_s := Nat.mul_le_mul_left deps.stepSlots (show innerRest0.length - cur_in.length ≤ rest.length by omega)
        have hneed_le : 32 + deps.allocStack ≤ deps.stackNeedU 2 5600 - 144 := by dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
        sym_steps to $wtErrCallOff; simp only [BitVec.add_assoc]
        rw [show (rb0.sp - 144#64) + 24#64 = ((rb0.sp - 144#64) + 16#64) + 8#64 by rw [BitVec.add_assoc]; rfl,
            show (rb0.sp - 144#64) + (16#64 + 9#64) = ((rb0.sp - 144#64) + 16#64) + 9#64 by rw [BitVec.add_assoc],
            show (rb0.sp - 144#64) + (16#64 + (9#64 + 1#64)) = (rb0.sp - 144#64) + 26#64 by rfl]
        sep_rw [Entails.of_eq (join_pts_8_1_1 ((rb0.sp - 144#64) + 16#64) 0x8000000000000006#64 ((keyVal_in &&& 7#64).truncate 8) 0#8 hsp10)]
        obtain ⟨hl48, hl8, hkind⟩ := nonown_init_append 0x8000000000000006#64 [(keyVal_in &&& 7#64).truncate 8, 0#8] 6 (by simp)
        have ⟨hp_f, hs_f⟩ : prostErrStepPhys ≤ pa_in ∧ prostErrStepSlots ≤ sa_in := by omega
        sym_call (err_from_uninit_u_ok deps rfl ((rb0.sp - 144#64) + 16#64) (leBytes64 0x8000000000000006#64 ++ [(keyVal_in &&& 7#64).truncate 8, 0#8]) 1 pa_in sa_in)
        sym_bind_regs rErr; sym_steps to $errInOff; simp only [BitVec.add_assoc]; sym_bind_regs rbErr
        refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre ?_
          ($errPushIn block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl .lengthDelimited
            ($ucSetM curM curU) rErr.x0 (pa_in - prostErrStepPhys) (sa_in - prostErrStepSlots) e rb0 rbErr
            hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl rfl (hcs0.of_sym_call rbErr ‹AtomSep.CalleeSavedPreserved _ _›)
            (by omega) (by omega) (by omega) (by omega)))
        unfold ptsToU64; sep_rw [$UFlexToOwn curF block msgPtr curU, $ownOfUc block msgPtr curM curU hbM]; sep_perm
      · have hwt_eq : wt_in = .varint := hwt0.mp (beq_iff_eq.mpr (by simpa using hwt_nz))
        subst hwt_eq; sym_steps to $dvCallOff
        have ⟨hdv_p, hdv_s⟩ := innerBudgetU_varint_le deps $UPref ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in hcur_in_le hgt_in ($houtSplit curM rest) ic.hb hb_in
        have hneed_dv : deps.varintStack ≤ deps.stackNeedU 2 5600 - 144 := stackNeedU_varint_le deps 2 5600 144 (by omega) (by omega)
        have hdv_ok : mode = .linear ∨ ∃ v r, decodeVarint rest_in = .ok (v, r) := by
          cases mode
          · exact Or.inl rfl
          · rcases hdv_c : decodeVarint rest_in with edv | ⟨v, r⟩
            · exfalso
              have hmf_c : $UMf curU 1#32 .varint rest_in 97 = .error edv := by
                simp only [$UMf:term, beq_self_eq_true, ↓reduceIte, mergeUint64_err hdv_c, Bind.bind, Except.bind]
              exact nomatch (innerBudgetU_err_of_none $MPref $UPref oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in
                ($houtErr curM rest) (inner_none_of_field_err_gen hgt_in hdk_in hmf_c) hloop_in ic.hloop_out ic.hb hb_in).1
            · exact Or.inr ⟨v, r, rfl⟩
        sym_call (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs rest_in pa_in sa_in (by omega) hdv_ok)
        sym_bind_regs rDv
        rcases hdv_ep : decodeVarint rest_in with eep | ⟨epVal, rest_in'⟩
        · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ep, hpa_sub, hsa_sub⟩
          have hmf_in : $UMf curU 1#32 .varint rest_in 97 = .error eep := by
            simp only [$UMf:term, beq_self_eq_true, ↓reduceIte, mergeUint64_err hdv_ep, Bind.bind, Except.bind]
          obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none $MPref $UPref oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in
            ($houtErr curM rest) (inner_none_of_field_err_gen hgt_in hdk_in hmf_in) hloop_in ic.hloop_out ic.hb hb_in
          subst hlin; have ⟨hpa_in, hsa_in⟩ := hb_in
          sep_rw [err_ptr_ne_zero (block := block) (errPtr := rDv.x1) (k := 0)]; sym_open_inv as ⟨hbox_ne⟩
          sep_rw [prostDecodeErrOwn_mono block rDv.x1 (by decide : 0 ≤ 1)]
          have hmul_p := Nat.mul_le_mul_left deps.stepPhys (show innerRest0.length - cur_in.length ≤ rest.length by omega)
          have hmul_s := Nat.mul_le_mul_left deps.stepSlots (show innerRest0.length - cur_in.length ≤ rest.length by omega)
          (conv in regsOwn _ => dsimp only [rDv]; rw [regs_with_x0 hx0_ep])
          skip; skip; $dvErrBr
        · dsimp only; sym_open_inv as ⟨hx0_ep, hx1_ep⟩; have hlt_ep := decodeVarint_length_lt hdv_ep
          have hmf_in : $UMf curU 1#32 .varint rest_in 97 = .ok ($ucSetEpoch curU epVal, rest_in') := by
            simp only [$UMf:term, beq_self_eq_true, ↓reduceIte, mergeUint64_ok hdv_ep, Bind.bind, Except.bind]
          have ⟨hloop_in', hb_in'⟩ := innerBudgetU_step_ok $UPref hcur_in_le hgt_in hdk_in hmf_in (costP := 0) (costS := 0) (nextF := curF)
            (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩) (fun _ => by simp [$USc:term]) (Nat.sub_le _ _) (Nat.sub_le _ _) hloop_in hb_in
          sym_open_inv [$UFlexOwn] as ⟨hbU⟩
          (conv in regsOwn _ => dsimp only [rDv]; rw [regs_with_x0_x1 hx0_ep hx1_ep]); sym_steps to $inLoopOff; sym_bind_regs rbNext
          refine Reaches.mono_pre ?_ (ih_in curF ($ucSetEpoch curU epVal) rest_in' pa_in sa_in rbNext (by omega) (by omega)
            rfl rfl rfl rfl rfl rfl rfl rfl (hcs0.of_sym_call rbNext ‹AtomSep.CalleeSavedPreserved _ _›) hloop_in' hb_in')
          dsimp only [in144Frame, $UFlexOwn:term]; have hp := hbM; have hp2 := hbU; sep_frame)

/-- Generate inner Tag 2 (`auth`) handler. -/
macro "def_in144_inner_tag2"
    thmName:ident
    M:term:max MOwn:ident MMf:ident MSc:ident MPref:ident
    U:term:max UFlexToOwn:ident UMf:ident USc:ident UPref:ident
    FType:term:max Atom:ident OuterCtx:ident InnerCtx:ident InnerIH:ident
    errPushIn:ident ownOfUc:ident ucFlexAuthSome:ident houtErr:ident houtSplit:ident
    tag2Off:num authCallOff:num errInOff:num inLoopOff:num
    ucSize:term:max ucSubSize:term:max authOff:term:max ucSetAuth:term:max ucSetM:term:max
    ucWithoutAuth:term:max extraRest:term:max : command =>
  `(command|
    set_option linter.unusedSectionVars false in
    set_option maxHeartbeats 380000 in
    private theorem $thmName
        {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
        {mode : BudgetMode} {heap : Nat → Nat → SepProp} (block : BitVec 64 → Nat → SepProp)
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
        {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs} (oc : $OuterCtx deps bs rest0 len rb0)
        {curM : $M} {cur rest innerRest0 : List (BitVec 8)} {innerLen : BitVec 64} {inF0 : $FType} {curPhys curSlots : Nat}
        (ic : $InnerCtx deps msg bs physAvail slotsAvail oc curM cur rest innerRest0 innerLen inF0 curPhys curSlots)
        {fuel_in : Nat}
        (ih_in : $InnerIH block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len curM innerRest0 innerLen inF0 curPhys curSlots rb0 fuel_in)
        {curF : $FType} {curU : $U} {cur_in rest_in : List (BitVec 8)} {keyVal_in : BitVec 64} {wt_in : WireType} {pa_in sa_in : Nat} {rb : MachineRegs}
        (hbM : msgPtr.toNat + $ucSize ≤ 2 ^ 64) (hbU : msgPtr.toNat + $ucSubSize ≤ 2 ^ 64)
        (hfuel_in : cur_in.length - (innerRest0.length - innerLen.toNat) ≤ fuel_in + 1)
        (hcur_in_le : cur_in.length ≤ innerRest0.length) (hgt_in : innerRest0.length - innerLen.toNat < cur_in.length)
        (hloop_in : mergeLoopBin $UMf (innerRest0.length - (innerRest0.length - innerLen.toNat)) (curM.uc.getD default) innerRest0 (innerRest0.length - innerLen.toNat) 97 =
          mergeLoopBin $UMf (cur_in.length - (innerRest0.length - innerLen.toNat)) curU cur_in (innerRest0.length - innerLen.toNat) 97)
        (hb_in : InnerBudgetU mode $UMf $USc deps.stepPhys deps.stepSlots curPhys curSlots inF0 (curM.uc.getD default) innerRest0 (innerRest0.length - innerLen.toNat) 97 curF curU cur_in pa_in sa_in)
        (ir : InnerRegs144 msgPtr bufPtrPtr slicePtr rest0 len innerRest0 innerLen rb0 rb)
        (hlt_dvk : rest_in.length < cur_in.length) (hauth_can : mode = .canon → curU.auth = none)
        (hwt_tr8 : wt_in.toU32.truncate 8 = (keyVal_in &&& 7#64).truncate 8)
        (hdk_in : decodeKey cur_in = .ok ((2#32, wt_in), rest_in)) (hx0 : rb.x0 = keyVal_in &&& 7#64) :
        Reaches onExit (pl.atomAddr ($Atom).id + BitVec.ofNat 64 $tag2Off)
          (in144Frame deps rb0 rb ($ucWithoutAuth block msgPtr curF curU ∗
            AuthFlexOwn (mode == .canon, mode == .canon) block (msgPtr + $authOff) (curU.auth.getD default) ∗
            $extraRest block msgPtr curM ∗
            ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest_in ∗ ptsTo dataPtr dq bs ∗ heap pa_in sa_in))
          (MergePost $MOwn $MMf $MSc deps 99 3 2 5600 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
      have hcode := oc.hcode; have hbs_max := oc.hbs_max; have hr0_le := oc.hr0_le; have hcur_le := ic.hcur_le
      have hmax_lt := deps.h_maxWireLen_lt; have ⟨hsp_al, _, _, _, _, _, _, _⟩ := spFrame144_bounds oc.hsp0 oc.hsp_bound
      have hvAuth := veneerAt_of_all oc.hven (off := $authCallOff)
      have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds; have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
      have hlt_out := decodeKey_length_lt ic.hdk_out; have hlt_dvin := decodeVarint_length_lt ic.hdv_in; have hcs0 := ir.hcs0
      have hin_err : ∀ es, mergeMessage ProtoAuthenticator.mergeField wt_in (curU.auth.getD default) rest_in 97 = .error es →
          $UMf curU 2#32 wt_in rest_in 97 = .error es := by
        intro es he; simp only [$UMf:term, show (2#32 == 1#32) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, mergeOptMessage_err he, Bind.bind, Except.bind]
      have hin_ok : ∀ a' r', mergeMessage ProtoAuthenticator.mergeField wt_in (curU.auth.getD default) rest_in 97 = .ok (a', r') →
          ∃ nextU, $UMf curU 2#32 wt_in rest_in 97 = .ok (nextU, r') := by
        intro a' r' hok; exact ⟨$ucSetAuth curU a', by simp only [$UMf:term, show (2#32 == 1#32) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, mergeOptMessage_ok hok, Bind.bind, Except.bind]⟩
      have ⟨hp_auth, hs_auth, hauth_sub_can, hcan_eq⟩ := innerBudgetU_sub_msg_budget
        (subSc := authStepCanon) (subF0 := (mode == .canon, mode == .canon)) (nextF := curF)
        $UPref (by decide : 1 ≤ 3) ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in hcur_in_le hgt_in hdk_in
        ($houtErr curM rest) ($houtSplit curM rest) hin_err hin_ok
        (fun hcan f' p s hsc => by
          have hnone := hauth_can hcan; subst hcan
          simp only [$USc:term, show (2#32 == 1#32) = false from rfl, beq_self_eq_true, Bool.false_eq_true, hnone, Option.isNone_none, ↓reduceIte] at hsc
          rw [hnone]; dsimp only [Option.getD]
          rcases hmc : mergeMsgCanon ProtoAuthenticator.mergeField authStepCanon wt_in (true, true) default rest_in 97 with _ | ⟨rf, p0, s0⟩
          · simp [hmc] at hsc
          · rw [hmc] at hsc; injection hsc with hsc'; cases hsc'; exact ⟨rfl, rf, by simpa using hmc⟩)
        hloop_in ic.hb hb_in
      have hneed_auth : deps.stackNeedU 0 5360 ≤ deps.stackNeedU 2 5600 - 144 := stackNeedU_sub_le deps 0 2 5360 5600 144 (by omega) (by omega) (by omega)
      have htr_wt := hwt_tr8.symm; have hlen_lt62 : rest_in.length < 2 ^ 62 := by omega
      dsimp only [in144Frame]; (conv in regsOwn _ => rw [ir.rb_x0_eq hx0]); sym_steps to $authCallOff
      generalize ha0 : curU.auth.getD default = a0 at hp_auth hs_auth hauth_sub_can hcan_eq ⊢
      sym_call (sub_message_merge_u_ok (merge_authenticator_unified_atom_ok deps (msgPtr + $authOff) bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - rest_in.length)) dq (mode == .canon, mode == .canon) a0 rest_in pa_in sa_in wt_in (by omega) hauth_sub_can oc.hcode_auth oc.h_ro oc.hven_auth))
      sym_bind_regs rAuth
      rcases hma0 : mergeMessage ProtoAuthenticator.mergeField wt_in a0 rest_in 97 with ea | ⟨a', rest_in'⟩ <;> (have hma := ha0 ▸ hma0; dsimp only)
      · sym_open_inv as ⟨aErr, pa', sa', hpa_sub, hsa_sub⟩
        sep_rw [err_ptr_ne_zero (block := block) (errPtr := rAuth.x0) (k := 1)]; sym_open_inv as ⟨hbox_ne⟩
        obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none $MPref $UPref oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in
          ($houtErr curM rest) (inner_none_of_field_err_gen hgt_in hdk_in (hin_err ea hma)) hloop_in ic.hloop_out ic.hb hb_in
        subst hlin; have ⟨hpa_in, hsa_in⟩ := hb_in
        dsimp only [msgPhysNeedU, msgSlotsNeedU, ProtoMergeBase.mergeSlotsNeed, ProtoMergeBase.mergePhysNeed] at hpa_sub hsa_sub
        rw [hma0] at hpa_sub hsa_sub; dsimp only at hpa_sub hsa_sub
        have hmul_p : deps.stepPhys * (innerRest0.length - cur_in.length) + deps.stepPhys * rest_in.length ≤ deps.stepPhys * rest.length := by rw [← Nat.left_distrib]; exact Nat.mul_le_mul_left deps.stepPhys (by omega)
        have hmul_s : deps.stepSlots * (innerRest0.length - cur_in.length) + deps.stepSlots * rest_in.length ≤ deps.stepSlots * rest.length := by rw [← Nat.left_distrib]; exact Nat.mul_le_mul_left deps.stepSlots (by omega)
        sym_branch hcbz
        · exfalso; exact hbox_ne (by simpa using hcbz)
        · sym_steps to $errInOff; simp only [BitVec.add_assoc]; sym_bind_regs rbErr
          refine Reaches.mono_pre ?_ ($errPushIn block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl .lengthDelimited
            ($ucSetM curM ($ucSetAuth curU aErr)) rAuth.x0 pa' sa' e rb0 rbErr hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl rfl
            (hcs0.of_sym_call rbErr ‹AtomSep.CalleeSavedPreserved _ _›) (by omega) (by omega) (by omega) (by omega))
          unfold ptsToU64; sep_rw [$ucFlexAuthSome block msgPtr curF curU aErr hbU, $UFlexToOwn curF block msgPtr ($ucSetAuth curU aErr),
            $ownOfUc block msgPtr curM ($ucSetAuth curU aErr) hbM]; sep_perm
      · sym_open_inv as ⟨pa', sa', hx0_ok, hpa_sub, hsa_sub⟩; have ⟨hlt_a, _⟩ := mergeMessage_suffix hma0
        have hmf_in : $UMf curU 2#32 wt_in rest_in 97 = .ok ($ucSetAuth curU a', rest_in') := by
          simp only [$UMf:term, show (2#32 == 1#32) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, mergeOptMessage_ok hma, Bind.bind, Except.bind]
        have ⟨hloop_in', hb_in'⟩ := innerBudgetU_step_ok $UPref hcur_in_le hgt_in hdk_in hmf_in (nextF := curF)
          (costP := msgPhysNeedU mode ProtoAuthenticator.mergeField authStepCanon deps.stepPhys deps.errPhys 1 wt_in (mode == .canon, mode == .canon) a0 rest_in 97)
          (costS := msgSlotsNeedU mode ProtoAuthenticator.mergeField authStepCanon deps.stepSlots deps.errSlots 1 wt_in (mode == .canon, mode == .canon) a0 rest_in 97)
          (fun hlin => by subst hlin; dsimp only [msgPhysNeedU, msgSlotsNeedU, ProtoMergeBase.mergeSlotsNeed, ProtoMergeBase.mergePhysNeed]; rw [hma0]; dsimp only; exact ⟨Nat.mul_le_mul_left deps.stepPhys (by omega), Nat.mul_le_mul_left deps.stepSlots (by omega)⟩)
          hcan_eq hpa_sub hsa_sub hloop_in hb_in
        (conv in regsOwn _ => (try dsimp only [rAuth]); (try dsimp only [rBm]); (try dsimp only [rSub]); rw [regs_with_x0 hx0_ok]); sym_steps to $inLoopOff; sym_bind_regs rbNext
        refine Reaches.mono_pre ?_ (ih_in curF ($ucSetAuth curU a') rest_in' pa' sa' rbNext (by omega) (by omega)
          rfl rfl rfl rfl rfl rfl rfl rfl (hcs0.of_sym_call rbNext ‹AtomSep.CalleeSavedPreserved _ _›) hloop_in' hb_in')
        dsimp only [in144Frame]; sep_rw [$ucFlexAuthSome block msgPtr curF curU a' hbU]; have hp := hbM; sep_frame)

/-- Generate inner bytes-field Tag `k` handler. `brPol`: `0` = `hcbnz` (err on 1st branch), `1` = `hcbz` (err on 2nd branch). -/
macro "def_in144_inner_bytes"
    thmName:ident
    M:term:max MOwn:ident MMf:ident MSc:ident MPref:ident
    U:term:max UFlexOwn:ident UFlexToOwn:ident UMf:ident USc:ident UPref:ident
    FType:term:max Atom:ident OuterCtx:ident InnerCtx:ident InnerIH:ident
    errPushIn:ident ownOfUc:ident houtErr:ident houtSplit:ident
    tagVal:term:max tagOff:num callOff:num errInOff:num inLoopOff:num
    ucSize:term:max fieldPtrFn:term:max getFlag:term:max setFlagFalse:term:max getField:term:max setField:term:max ucSetM:term:max
    extraRest:term:max brPol:num : command => do
  let errBr : Lean.TSyntax `tactic ←
    if brPol.getNat == 0 then
      `(tactic| (
        sym_branch hcbnz
        · sym_steps to $errInOff; simp only [BitVec.add_assoc]; sym_bind_regs rbErr
          refine Reaches.mono_pre ?_ ($errPushIn block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl .lengthDelimited
            ($ucSetM curM curU) rBm.x0 pa' sa' e rb0 rbErr hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl rfl (hcs0.of_sym_call rbErr ‹AtomSep.CalleeSavedPreserved _ _›) (by omega) (by omega) (by omega) (by omega))
          have huf' := Entails.trans (pure_sepConj_intro_left hbU Entails.rfl) ($UFlexToOwn ($setFlagFalse curF) block msgPtr curU)
          have h0 : SpqrByteVecOwn block ($fieldPtrFn msgPtr) .full ($getField curU) = MaybeZeroCapByteVecOwn false block ($fieldPtrFn msgPtr) ($getField curU) := rfl
          unfold ptsToU64; rw [h0]; sep_rw [huf', $ownOfUc block msgPtr curM curU hbM]; sep_perm
        · exfalso; exact hbox_ne (by simpa using hcbnz)))
    else
      `(tactic| (
        sym_branch hcbz
        · exfalso; exact hbox_ne (by simpa using hcbz)
        · sym_steps to $errInOff; simp only [BitVec.add_assoc]; sym_bind_regs rbErr
          refine Reaches.mono_pre ?_ ($errPushIn block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl .lengthDelimited
            ($ucSetM curM curU) rBm.x0 pa' sa' e rb0 rbErr hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl rfl (hcs0.of_sym_call rbErr ‹AtomSep.CalleeSavedPreserved _ _›) (by omega) (by omega) (by omega) (by omega))
          have huf' := Entails.trans (pure_sepConj_intro_left hbU Entails.rfl) ($UFlexToOwn ($setFlagFalse curF) block msgPtr curU)
          have h0 : SpqrByteVecOwn block ($fieldPtrFn msgPtr) .full ($getField curU) = MaybeZeroCapByteVecOwn false block ($fieldPtrFn msgPtr) ($getField curU) := rfl
          unfold ptsToU64; rw [h0]; sep_rw [huf', $ownOfUc block msgPtr curM curU hbM]; sep_perm))
  `(command|
    set_option linter.unusedSectionVars false in
    set_option maxHeartbeats 380000 in
    private theorem $thmName
        {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
        {mode : BudgetMode} {heap : Nat → Nat → SepProp} (block : BitVec 64 → Nat → SepProp)
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
        {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs} (oc : $OuterCtx deps bs rest0 len rb0)
        {curM : $M} {cur rest innerRest0 : List (BitVec 8)} {innerLen : BitVec 64} {inF0 : $FType} {curPhys curSlots : Nat}
        (ic : $InnerCtx deps msg bs physAvail slotsAvail oc curM cur rest innerRest0 innerLen inF0 curPhys curSlots)
        {fuel_in : Nat}
        (ih_in : $InnerIH block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len curM innerRest0 innerLen inF0 curPhys curSlots rb0 fuel_in)
        {curF : $FType} {curU : $U} {cur_in rest_in : List (BitVec 8)} {keyVal_in : BitVec 64} {wt_in : WireType} {pa_in sa_in : Nat} {rb : MachineRegs}
        (hbM : msgPtr.toNat + $ucSize ≤ 2 ^ 64)
        (hfuel_in : cur_in.length - (innerRest0.length - innerLen.toNat) ≤ fuel_in + 1)
        (hcur_in_le : cur_in.length ≤ innerRest0.length) (hgt_in : innerRest0.length - innerLen.toNat < cur_in.length)
        (hloop_in : mergeLoopBin $UMf (innerRest0.length - (innerRest0.length - innerLen.toNat)) (curM.uc.getD default) innerRest0 (innerRest0.length - innerLen.toNat) 97 =
          mergeLoopBin $UMf (cur_in.length - (innerRest0.length - innerLen.toNat)) curU cur_in (innerRest0.length - innerLen.toNat) 97)
        (hb_in : InnerBudgetU mode $UMf $USc deps.stepPhys deps.stepSlots curPhys curSlots inF0 (curM.uc.getD default) innerRest0 (innerRest0.length - innerLen.toNat) 97 curF curU cur_in pa_in sa_in)
        (ir : InnerRegs144 msgPtr bufPtrPtr slicePtr rest0 len innerRest0 innerLen rb0 rb)
        (hlt_dvk : rest_in.length < cur_in.length) (hwt_tr8 : wt_in.toU32.truncate 8 = (keyVal_in &&& 7#64).truncate 8)
        (hdk_in : decodeKey cur_in = .ok (($tagVal, wt_in), rest_in)) (hx0 : rb.x0 = keyVal_in &&& 7#64) :
        Reaches onExit (pl.atomAddr ($Atom).id + BitVec.ofNat 64 $tagOff)
          (in144Frame deps rb0 rb ($UFlexOwn curF block msgPtr curU ∗ $extraRest block msgPtr curM ∗
            ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest_in ∗ ptsTo dataPtr dq bs ∗ heap pa_in sa_in))
          (MergePost $MOwn $MMf $MSc deps 99 3 2 5600 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
      have hcode := oc.hcode; have hbs_max := oc.hbs_max; have hr0_le := oc.hr0_le; have hcur_le := ic.hcur_le
      have hmax_lt := deps.h_maxWireLen_lt; have ⟨hsp_al, _, _, _, _, _, _, _⟩ := spFrame144_bounds oc.hsp0 oc.hsp_bound
      have hvBm := veneerAt_of_all oc.hven (off := $callOff); have hstk := deps.baseCalleeStack_bounds
      have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds; have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
      have hlt_out := decodeKey_length_lt ic.hdk_out; have hlt_dvin := decodeVarint_length_lt ic.hdv_in; have hcs0 := ir.hcs0
      have ⟨hbm_p, hbm_s, hbm_can, hcan_eq⟩ := innerBudgetU_bytes_budget deps $UPref
        (nextF := $setFlagFalse curF) ($getFlag curF) ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in hcur_in_le hgt_in hdk_in
        ($houtSplit curM rest) (by simp [$USc:term]) ic.hb hb_in
      have htr_wt := hwt_tr8.symm
      have hneed_bm : deps.bytesStack ≤ deps.stackNeedU 2 5600 - 144 := stackNeedU_bytes_le deps 2 5600 144 (by omega) (by omega)
      dsimp only [in144Frame]; (conv in regsOwn _ => rw [ir.rb_x0_eq hx0])
      sym_open_inv [$UFlexOwn] as ⟨hbU⟩; sym_steps to $callOff
      sym_call (sub_bytes_merge_u_ok deps ($getFlag curF) wt_in ($fieldPtrFn msgPtr) bufPtrPtr slicePtr dataPtr dq ($getField curU) bs rest_in pa_in sa_in (by omega) hbm_can)
      sym_bind_regs rBm
      rcases hmb : mergeBytes wt_in rest_in with emb | ⟨newBs, rest_in'⟩
      · dsimp only; sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩
        sep_rw [err_ptr_ne_zero (block := block) (errPtr := rBm.x0) (k := 0)]; sym_open_inv as ⟨hbox_ne⟩
        sep_rw [prostDecodeErrOwn_mono block rBm.x0 (by decide : 0 ≤ 1)]
        have hmf_in : $UMf curU $tagVal wt_in rest_in 97 = .error emb := by simp [$UMf:term, hmb, Bind.bind, Except.bind]
        obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none $MPref $UPref oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in
          ($houtErr curM rest) (inner_none_of_field_err_gen hgt_in hdk_in hmf_in) hloop_in ic.hloop_out ic.hb hb_in
        subst hlin; have ⟨hpa_in, hsa_in⟩ := hb_in; dsimp only [bytesCostP, bytesCostS] at hpa_sub hsa_sub
        have hmul_p := Nat.mul_le_mul_left deps.stepPhys (show innerRest0.length - cur_in.length ≤ rest.length by omega)
        have hmul_s := Nat.mul_le_mul_left deps.stepSlots (show innerRest0.length - cur_in.length ≤ rest.length by omega)
        skip; skip; $errBr
      · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ok, hpa_sub, hsa_sub⟩; have ⟨hlt_mb, _⟩ := mergeBytes_suffix hmb
        have hmf_in : $UMf curU $tagVal wt_in rest_in 97 = .ok ($setField curU newBs, rest_in') := by simp [$UMf:term, hmb, Bind.bind, Except.bind]
        have ⟨hloop_in', hb_in'⟩ := innerBudgetU_step_ok $UPref hcur_in_le hgt_in hdk_in hmf_in (nextF := $setFlagFalse curF)
          (costP := bytesCostP mode deps.bytesPhys wt_in rest_in) (costS := bytesCostS mode deps.bytesSlots wt_in rest_in)
          (fun hlin => by subst hlin; dsimp only [bytesCostP, bytesCostS]; have h1 := Nat.mul_le_mul_left deps.stepPhys (show 1 ≤ cur_in.length - rest_in'.length by omega); have h2 := Nat.mul_le_mul_left deps.stepSlots (show 1 ≤ cur_in.length - rest_in'.length by omega); rw [Nat.mul_one] at h1 h2; exact ⟨by omega, by omega⟩)
          hcan_eq hpa_sub hsa_sub hloop_in hb_in
        (conv in regsOwn _ => (try dsimp only [rAuth]); (try dsimp only [rBm]); (try dsimp only [rSub]); rw [regs_with_x0 hx0_ok]); sym_steps to $inLoopOff; sym_bind_regs rbNext
        refine Reaches.mono_pre ?_ (ih_in ($setFlagFalse curF) ($setField curU newBs) rest_in' pa' sa' rbNext (by omega) (by omega)
          rfl rfl rfl rfl rfl rfl rfl rfl (hcs0.of_sym_call rbNext ‹AtomSep.CalleeSavedPreserved _ _›) hloop_in' hb_in')
        dsimp only [in144Frame, $UFlexOwn:term]
        rw [show MaybeZeroCapByteVecOwn false block ($fieldPtrFn msgPtr) newBs = SpqrByteVecOwn block ($fieldPtrFn msgPtr) .full newBs from rfl]
        have hp := hbM; have hp2 := hbU; sep_frame)

/-- Generate inner skip handler. `errBrPol`: `0` = `hcbnz` (err on 1st branch), `1` = `hcbz` (err on 2nd branch). -/
macro "def_in144_inner_skip"
    thmName:ident
    M:term:max MOwn:ident MMf:ident MSc:ident MPref:ident
    U:term:max UFlexOwn:ident UFlexToOwn:ident UMf:ident USc:ident UPref:ident
    FType:term:max Atom:ident OuterCtx:ident InnerCtx:ident InnerIH:ident
    errPushX1:ident ownOfUc:ident houtErr:ident houtSplit:ident
    skipOff:num callOff:num brOff:num errPushX1Off:num inLoopOff:num
    ucSize:term:max ucSetM:term:max extraRest:term:max errBrPol:num : command => do
  let errBr : Lean.TSyntax `tactic ←
    if errBrPol.getNat == 0 then
      `(tactic| (
        sym_steps to $brOff; sym_branch hcbnz
        · sym_bind_regs rbErr
          refine Reaches.mono_pre ?_ ($errPushX1 block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl .lengthDelimited
            ($ucSetM curM curU) pa' sa' e rb0 rbErr hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl (hcs0.of_sym_call rbErr ‹AtomSep.CalleeSavedPreserved _ _›) (by omega) (by omega) (by omega) (by omega))
          dsimp only [in144Frame]; sep_rw [$UFlexToOwn curF block msgPtr curU, $ownOfUc block msgPtr curM curU hbM]; sep_perm
        · exfalso; exact hbox_ne (by simpa using hcbnz)))
    else
      `(tactic| (
        sym_steps to $brOff; sym_branch hcbz
        · exfalso; exact hbox_ne (by simpa using hcbz)
        · sym_steps to $errPushX1Off; sym_bind_regs rbErr
          refine Reaches.mono_pre ?_ ($errPushX1 block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl .lengthDelimited
            ($ucSetM curM curU) pa' sa' e rb0 rbErr hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl (hcs0.of_sym_call rbErr ‹AtomSep.CalleeSavedPreserved _ _›) (by omega) (by omega) (by omega) (by omega))
          dsimp only [in144Frame]; sep_rw [$UFlexToOwn curF block msgPtr curU, $ownOfUc block msgPtr curM curU hbM]; sep_perm))
  `(command|
    set_option linter.unusedSectionVars false in
    set_option maxHeartbeats 380000 in
    private theorem $thmName
        {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
        {mode : BudgetMode} {heap : Nat → Nat → SepProp} (block : BitVec 64 → Nat → SepProp)
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
        {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs} (oc : $OuterCtx deps bs rest0 len rb0)
        {curM : $M} {cur rest innerRest0 : List (BitVec 8)} {innerLen : BitVec 64} {inF0 : $FType} {curPhys curSlots : Nat}
        (ic : $InnerCtx deps msg bs physAvail slotsAvail oc curM cur rest innerRest0 innerLen inF0 curPhys curSlots)
        {fuel_in : Nat}
        (ih_in : $InnerIH block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len curM innerRest0 innerLen inF0 curPhys curSlots rb0 fuel_in)
        {curF : $FType} {curU : $U} {cur_in rest_in : List (BitVec 8)} {keyVal_in : BitVec 64} {wt_in : WireType} {pa_in sa_in : Nat} {rb : MachineRegs}
        (hbM : msgPtr.toNat + $ucSize ≤ 2 ^ 64)
        (hfuel_in : cur_in.length - (innerRest0.length - innerLen.toNat) ≤ fuel_in + 1)
        (hcur_in_le : cur_in.length ≤ innerRest0.length) (hgt_in : innerRest0.length - innerLen.toNat < cur_in.length)
        (hloop_in : mergeLoopBin $UMf (innerRest0.length - (innerRest0.length - innerLen.toNat)) (curM.uc.getD default) innerRest0 (innerRest0.length - innerLen.toNat) 97 =
          mergeLoopBin $UMf (cur_in.length - (innerRest0.length - innerLen.toNat)) curU cur_in (innerRest0.length - innerLen.toNat) 97)
        (hb_in : InnerBudgetU mode $UMf $USc deps.stepPhys deps.stepSlots curPhys curSlots inF0 (curM.uc.getD default) innerRest0 (innerRest0.length - innerLen.toNat) 97 curF curU cur_in pa_in sa_in)
        (ir : InnerRegs144 msgPtr bufPtrPtr slicePtr rest0 len innerRest0 innerLen rb0 rb)
        (hlt_dvk : rest_in.length < cur_in.length) (hwt_tr8 : wt_in.toU32.truncate 8 = (keyVal_in &&& 7#64).truncate 8)
        (hnot_can : $USc curF curU ((keyVal_in.truncate 32) >>> 3) wt_in rest_in = none)
        (hmf_err : ∀ esk, skipField wt_in ((keyVal_in.truncate 32) >>> 3) rest_in 97 = .error esk → $UMf curU ((keyVal_in.truncate 32) >>> 3) wt_in rest_in 97 = .error esk)
        (hmf_ok : ∀ r', skipField wt_in ((keyVal_in.truncate 32) >>> 3) rest_in 97 = .ok r' → $UMf curU ((keyVal_in.truncate 32) >>> 3) wt_in rest_in 97 = .ok (curU, r'))
        (hdk_in : decodeKey cur_in = .ok (((keyVal_in.truncate 32) >>> 3, wt_in), rest_in))
        (hx0 : rb.x0 = keyVal_in &&& 7#64) (hx1 : rb.x1 = BitVec.zeroExtend 64 ((keyVal_in.truncate 32) >>> 3)) :
        Reaches onExit (pl.atomAddr ($Atom).id + BitVec.ofNat 64 $skipOff)
          (in144Frame deps rb0 rb ($UFlexOwn curF block msgPtr curU ∗ $extraRest block msgPtr curM ∗
            ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest_in ∗ ptsTo dataPtr dq bs ∗ heap pa_in sa_in))
          (MergePost $MOwn $MMf $MSc deps 99 3 2 5600 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
      have hcode := oc.hcode; have hbs_max := oc.hbs_max; have hr0_le := oc.hr0_le; have hcur_le := ic.hcur_le
      have ⟨hsp_al, _, _, _, _, _, _, _⟩ := spFrame144_bounds oc.hsp0 oc.hsp_bound
      have hvSk := veneerAt_of_all oc.hven (off := $callOff); have hstk := deps.baseCalleeStack_bounds
      have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds; have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
      have hlt_out := decodeKey_length_lt ic.hdk_out; have hlt_dvin := decodeVarint_length_lt ic.hdv_in; have hcs0 := ir.hcs0
      have hlin := innerBudgetU_step_not_canon hgt_in hdk_in hnot_can hb_in; subst hlin
      have ⟨hbp, hbs⟩ := ic.hb; have ⟨hpa_in, hsa_in⟩ := hb_in
      have hc_p := inner_has_step_lin $UPref ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in hcur_in_le hgt_in ($houtSplit curM rest) hbp hpa_in
      have hc_s := inner_has_step_lin $UPref ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in hcur_in_le hgt_in ($houtSplit curM rest) hbs hsa_in
      have htr_wt := hwt_tr8.symm
      have htr_tag : (BitVec.zeroExtend 64 ((keyVal_in.truncate 32) >>> 3)).truncate 32 = (keyVal_in.truncate 32) >>> 3 := w_tag_trunc _
      have ⟨hsk_p, hsk_s⟩ : deps.skipPhys ≤ pa_in ∧ deps.skipSlots ≤ sa_in := by omega
      have hneed_sk : deps.skipStack ≤ deps.stackNeedU 2 5600 - 144 := by dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega
      dsimp only [in144Frame]; (conv in regsOwn _ => rw [ir.rb_x0_x1_eq hx0 hx1]); sym_steps to $callOff
      sym_call (sub_skip_field_u_ok deps rfl wt_in ((keyVal_in.truncate 32) >>> 3) 97 bufPtrPtr slicePtr dataPtr dq bs rest_in pa_in sa_in (by omega))
      sym_bind_regs rSk
      rcases hsk : skipField wt_in ((keyVal_in.truncate 32) >>> 3) rest_in 97 with esk | rest_in'
      · dsimp only; sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩
        sep_rw [err_ptr_ne_zero (block := block) (errPtr := rSk.x0) (k := 0)]; sym_open_inv as ⟨hbox_ne⟩
        sep_rw [prostDecodeErrOwn_mono block rSk.x0 (by decide : 0 ≤ 2)]
        obtain ⟨_, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none $MPref $UPref oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in
          ($houtErr curM rest) (inner_none_of_field_err_gen hgt_in hdk_in (hmf_err esk hsk)) hloop_in ic.hloop_out ic.hb hb_in
        have hmul_p := Nat.mul_le_mul_left deps.stepPhys (show innerRest0.length - cur_in.length ≤ rest.length by omega)
        have hmul_s := Nat.mul_le_mul_left deps.stepSlots (show innerRest0.length - cur_in.length ≤ rest.length by omega)
        skip; skip; $errBr
      · dsimp only; sym_open_inv as ⟨hx0_sk⟩; have ⟨hle_sk, _⟩ := skipField_suffix hsk
        have ⟨hloop_in', hb_in'⟩ := innerBudgetU_step_ok (mode := .linear) $UPref hcur_in_le hgt_in hdk_in (hmf_ok rest_in' hsk)
          (costP := 0) (costS := 0) (nextF := curF) (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩) (fun h => nomatch h) (Nat.sub_le _ _) (Nat.sub_le _ _) hloop_in hb_in
        (conv in regsOwn _ => dsimp only [rSk]; rw [regs_with_x0 hx0_sk]); sym_steps to $inLoopOff; sym_bind_regs rbNext
        refine Reaches.mono_pre ?_ (ih_in curF curU rest_in' pa_in sa_in rbNext (by omega) (by omega)
          rfl rfl rfl rfl rfl rfl rfl rfl (hcs0.of_sym_call rbNext ‹AtomSep.CalleeSavedPreserved _ _›) hloop_in' hb_in')
        dsimp only [in144Frame]; have hp := hbM; sep_frame)

/-- Generate inner key-checks + inner `Nat.strongRecOn` loop. `kcStepMode`: `0` = `sym_steps to kcOff`, `1` = direct jump. -/
macro "def_in144_inner_loop"
    kcName:ident loopName:ident
    M:term:max MOwn:ident MMf:ident MSc:ident MPref:ident
    U:term:max UFlexOwn:ident UFlexToOwn:ident UMf:ident USc:ident UPref:ident
    FType:term:max Atom:ident OuterCtx:ident InnerCtx:ident OuterIH:ident InnerIH:ident
    errWrap2:ident errPushX1:ident ownOfUc:ident houtErr:ident houtSplit:ident hcanSc:ident
    innerDispatch:ident maxVecLen:ident
    _inLoopOff:num inCmpOff:num inDvOff:num kcOff:num hiOff:num wtOff:num tag0Off:num
    errWrap2Off:num errPushX1Off:num
    ucSize:term:max ucSetM:term:max extraRest:term:max kcStepMode:num : command => do
  let afterDvOk : Lean.TSyntax `tactic ←
    if kcStepMode.getNat == 0 then
      `(tactic| ( (conv in regsOwn _ => dsimp only [rDv]; rw [regs_with_x0_x1 hx0_ret hx1_ret]); sym_steps to $kcOff; sym_bind_regs rbKc))
    else
      `(tactic| ( (conv in regsOwn _ => dsimp only [rDv]; rw [regs_with_x0_x1 hx0_ret hx1_ret]); sym_bind_regs rbKc))
  let cKc ← `(command|
    set_option linter.unusedSectionVars false in
    private theorem $kcName
        {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
        {mode : BudgetMode} {heap : Nat → Nat → SepProp} (block : BitVec 64 → Nat → SepProp)
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
        {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs} (oc : $OuterCtx deps bs rest0 len rb0)
        {curM : $M} {cur rest innerRest0 : List (BitVec 8)} {innerLen : BitVec 64} {inF0 : $FType} {curPhys curSlots : Nat}
        (ic : $InnerCtx deps msg bs physAvail slotsAvail oc curM cur rest innerRest0 innerLen inF0 curPhys curSlots)
        {fuel_in : Nat}
        (ih_in : $InnerIH block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len curM innerRest0 innerLen inF0 curPhys curSlots rb0 fuel_in)
        {curF : $FType} {curU : $U} {cur_in rest_in : List (BitVec 8)} {keyVal_in : BitVec 64} {pa_in sa_in : Nat} {rb : MachineRegs}
        (hbM : msgPtr.toNat + $ucSize ≤ 2 ^ 64)
        (hfuel_in : cur_in.length - (innerRest0.length - innerLen.toNat) ≤ fuel_in + 1)
        (hcur_in_le : cur_in.length ≤ innerRest0.length) (hgt_in : innerRest0.length - innerLen.toNat < cur_in.length)
        (hloop_in : mergeLoopBin $UMf (innerRest0.length - (innerRest0.length - innerLen.toNat)) (curM.uc.getD default) innerRest0 (innerRest0.length - innerLen.toNat) 97 =
          mergeLoopBin $UMf (cur_in.length - (innerRest0.length - innerLen.toNat)) curU cur_in (innerRest0.length - innerLen.toNat) 97)
        (hb_in : InnerBudgetU mode $UMf $USc deps.stepPhys deps.stepSlots curPhys curSlots inF0 (curM.uc.getD default) innerRest0 (innerRest0.length - innerLen.toNat) 97 curF curU cur_in pa_in sa_in)
        (ir : InnerRegs144 msgPtr bufPtrPtr slicePtr rest0 len innerRest0 innerLen rb0 rb)
        (hdv_k : decodeVarint cur_in = .ok (keyVal_in, rest_in)) (hx0 : rb.x0 = 0#64) (hx1 : rb.x1 = keyVal_in) :
        Reaches onExit (pl.atomAddr ($Atom).id + BitVec.ofNat 64 $kcOff)
          (in144Frame deps rb0 rb ($UFlexOwn curF block msgPtr curU ∗ $extraRest block msgPtr curM ∗
            ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest_in ∗ ptsTo dataPtr dq bs ∗ heap pa_in sa_in))
          (MergePost $MOwn $MMf $MSc deps 99 3 2 5600 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
      have hcode := oc.hcode; have ⟨_, _, _, _, _, hsp16, _, _⟩ := spFrame144_bounds oc.hsp0 oc.hsp_bound
      have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
      have hlt_out := decodeKey_length_lt ic.hdk_out; have hlt_dvin := decodeVarint_length_lt ic.hdv_in
      have hlt_dvk := decodeVarint_length_lt hdv_k; have hcs0 := ir.hcs0
      have hmul_p := Nat.mul_le_mul_left deps.stepPhys (show innerRest0.length - cur_in.length ≤ rest.length by omega)
      have hmul_s := Nat.mul_le_mul_left deps.stepSlots (show innerRest0.length - cur_in.length ≤ rest.length by omega)
      dsimp only [in144Frame]; (conv in regsOwn _ => rw [ir.rb_x0_x1_eq hx0 hx1]); sym_steps to $hiOff; sym_branch hhi32
      · obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none $MPref $UPref oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in
          ($houtErr curM rest) (inner_none_of_dk_err_gen hgt_in (decodeKey_err_of_hi32 hdv_k (by simpa using hhi32))) hloop_in ic.hloop_out ic.hb hb_in
        subst hlin; have ⟨hpa_in, hsa_in⟩ := hb_in; sym_steps to $errWrap2Off
        sep_rw [Entails.of_eq (join_pts_8_8 ((rb0.sp - 144#64) + 16#64) 0x8000000000000004#64 keyVal_in hsp16),
                Entails.of_eq (uninit_8_8_eq ((rb0.sp - 144#64) + 16#64) 0x8000000000000004#64 keyVal_in)]; sym_bind_regs rbErr
        refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre ?_
          ($errWrap2 block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl .lengthDelimited
            ($ucSetM curM curU) (leBytes64 0x8000000000000004#64 ++ leBytes64 keyVal_in) pa_in sa_in e rb0 rbErr
            hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl (hcs0.of_step rbErr)
            (nonown_init_append 0x8000000000000004#64 (leBytes64 keyVal_in) 4 (by rw [length_leBytes64]; decide)) (by omega) (by omega) (by omega) (by omega)))
        dsimp only [in144ErrPre]; sep_rw [$UFlexToOwn curF block msgPtr curU, $ownOfUc block msgPtr curM curU hbM]; sep_perm
      · have hhi_eq : keyVal_in >>> 32 = 0#64 := by simpa using hhi32
        sym_steps to $wtOff; sym_branch hwt6
        · obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none $MPref $UPref oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in
            ($houtErr curM rest) (inner_none_of_dk_err_gen hgt_in (decodeKey_err_of_wt_ge6 hdv_k hhi_eq (wt_not_lt6 (by simpa using hwt6)))) hloop_in ic.hloop_out ic.hb hb_in
          subst hlin; have ⟨hpa_in, hsa_in⟩ := hb_in; sym_steps to $errWrap2Off
          try sep_rw [Entails.of_eq (join_pts_8_8 ((rb0.sp - 144#64) + 16#64) 0x8000000000000003#64 (keyVal_in &&& 7#64) hsp16)]
          sep_rw [Entails.of_eq (uninit_8_8_eq ((rb0.sp - 144#64) + 16#64) 0x8000000000000003#64 (keyVal_in &&& 7#64))]; sym_bind_regs rbErr
          refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre ?_
            ($errWrap2 block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl .lengthDelimited
              ($ucSetM curM curU) (leBytes64 0x8000000000000003#64 ++ leBytes64 (keyVal_in &&& 7#64)) pa_in sa_in e rb0 rbErr
              hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl (hcs0.of_step rbErr)
              (nonown_init_append 0x8000000000000003#64 (leBytes64 (keyVal_in &&& 7#64)) 3 (by rw [length_leBytes64]; decide)) (by omega) (by omega) (by omega) (by omega)))
          dsimp only [in144ErrPre]; sep_rw [$UFlexToOwn curF block msgPtr curU, $ownOfUc block msgPtr curM curU hbM]; sep_perm
        · have hwt_lt : (keyVal_in &&& 7#64).toNat < 6 := wt_lt6 (by simpa using hwt6)
          sym_steps to $tag0Off; sym_branch htag0
          · have ht0 : (keyVal_in.truncate 32) >>> 3 = 0#32 := by rw [← w_lsr3_eq]; simpa using htag0
            obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none $MPref $UPref oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in
              ($houtErr curM rest) (inner_none_of_dk_err_gen hgt_in (decodeKey_err_of_zero_tag hdv_k hhi_eq hwt_lt ht0)) hloop_in ic.hloop_out ic.hb hb_in
            subst hlin; have ⟨hpa_in, hsa_in⟩ := hb_in; sym_steps to $errWrap2Off
            sep_rw [Entails.of_eq (uninit_8_eq ((rb0.sp - 144#64) + 16#64) 0x8000000000000005#64)]; sym_bind_regs rbErr
            refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre ?_
              ($errWrap2 block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl .lengthDelimited
                ($ucSetM curM curU) (leBytes64 0x8000000000000005#64) pa_in sa_in e rb0 rbErr
                hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl (hcs0.of_step rbErr)
                (nonown_init_8 0x8000000000000005#64 5) (by omega) (by omega) (by omega) (by omega)))
            dsimp only [in144ErrPre]; sep_rw [$UFlexToOwn curF block msgPtr curU, $ownOfUc block msgPtr curM curU hbM]; sep_perm
          · have htag_ne0 : (keyVal_in.truncate 32) >>> 3 ≠ 0#32 := by rw [← w_lsr3_eq]; simpa using htag0
            obtain ⟨wt_in, hwt_tr8, hwt0, _hwt2, hdk_in⟩ := decodeKey_ok_of_checks hdv_k hhi_eq hwt_lt htag_ne0
            sym_bind_regs rbDisp
            exact Reaches.mono_pre (by dsimp only [in144Frame]; sep_perm)
              ($innerDispatch block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc ic ih_in
                hbM hfuel_in hcur_in_le hgt_in hloop_in hb_in ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcs0.of_step rbDisp⟩ hlt_dvk hwt_tr8 hwt0 hdk_in rfl rfl))
  let cLoop ← `(command|
    set_option linter.unusedSectionVars false in
    set_option maxHeartbeats 400000 in
    private theorem $loopName
        {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
        {mode : BudgetMode} {heap : Nat → Nat → SepProp} (block : BitVec 64 → Nat → SepProp)
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
        {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs} (oc : $OuterCtx deps bs rest0 len rb0)
        (fuel_out : Nat)
        (ih_out : $OuterIH block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel_out)
        {curM : $M} {cur rest innerRest0 : List (BitVec 8)} {innerLen : BitVec 64} {inF0 : $FType} {curPhys curSlots : Nat}
        (ic : $InnerCtx deps msg bs physAvail slotsAvail oc curM cur rest innerRest0 innerLen inF0 curPhys curSlots)
        (hfuel_out : cur.length - (rest0.length - len.toNat) ≤ fuel_out + 1) (fuel_in : Nat) :
        $InnerIH block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len curM innerRest0 innerLen inF0 curPhys curSlots rb0 fuel_in := by
      refine Nat.strongRecOn fuel_in (fun fuel_in ih_in_strong curF curU cur_in pa_in sa_in rb
        hfuel_in hcur_in_le hrb_sp hx19 hx20 hx21 hx22 hx23 hx24 hx25 hcs0 hloop_in hb_in => ?_)
      have hcode := oc.hcode; have hbs_max := oc.hbs_max; have hr0_le := oc.hr0_le; have hcur_le := ic.hcur_le
      have hvec_cur := ic.hvec_cur; have hmax_lt := deps.h_maxWireLen_lt
      have ⟨hsp_al, _, _, _, _, _, _, _⟩ := spFrame144_bounds oc.hsp0 oc.hsp_bound
      have hvDv := veneerAt_of_all oc.hven (off := $inDvOff); have hstk := deps.baseCalleeStack_bounds
      have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds; have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
      have hlt_out := decodeKey_length_lt ic.hdk_out; have hlt_dvin := decodeVarint_length_lt ic.hdv_in
      have ⟨hcur_lt64, hlim_lt64⟩ : cur_in.length < 2 ^ 64 ∧ innerRest0.length - innerLen.toNat < 2 ^ 64 := by omega
      dsimp only [in144Frame]
      sym_open_inv as ⟨hbM⟩; sym_open_inv [ProstSubCursorOwn, ProstBufCursorOwn] as ⟨h1a, h1b, hcur_sub, h2a, h2b, h2c⟩
      (conv in regsOwn _ => rw [regs_x25_norm hrb_sp hx19 hx20 hx21 hx22 hx23 hx24 hx25]); sym_steps to $inCmpOff
      sep_rw [refold_sub_cursor bufPtrPtr slicePtr dataPtr bs cur_in ⟨h1a, h1b, hcur_sub⟩ ⟨h2a, h2b, h2c⟩]; sym_branch hls
      · sym_branch hne
        · have hle_lim : cur_in.length ≤ innerRest0.length - innerLen.toNat := by simpa [ofNat_le_iff hcur_lt64 hlim_lt64] using hls
          have hne_lim : cur_in.length ≠ innerRest0.length - innerLen.toNat := by simpa [ofNat_eq_iff hcur_lt64 hlim_lt64] using hne
          obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none $MPref $UPref oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in
            ($houtErr curM rest) (inner_none_of_eof_gen hle_lim hne_lim) hloop_in ic.hloop_out ic.hb hb_in
          subst hlin; have ⟨hpa_in, hsa_in⟩ := hb_in
          have hmul_p := Nat.mul_le_mul_left deps.stepPhys (show innerRest0.length - cur_in.length ≤ rest.length by omega)
          have hmul_s := Nat.mul_le_mul_left deps.stepSlots (show innerRest0.length - cur_in.length ≤ rest.length by omega)
          sym_steps to $errWrap2Off; sep_rw [Entails.of_eq (uninit_8_eq ((rb0.sp - 144#64) + 16#64) 0x8000000000000008#64)]; sym_bind_regs rbErr
          refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre ?_
            ($errWrap2 block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl .lengthDelimited
              ($ucSetM curM curU) (leBytes64 0x8000000000000008#64) pa_in sa_in e rb0 rbErr
              hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl (hcs0.of_step rbErr)
              (nonown_init_8 0x8000000000000008#64 8) (by omega) (by omega) (by omega) (by omega)))
          dsimp only [in144ErrPre]; sep_rw [$UFlexToOwn curF block msgPtr curU, $ownOfUc block msgPtr curM curU hbM]; sep_perm
        · have heq_lim : cur_in.length = innerRest0.length - innerLen.toNat := by simpa [ofNat_eq_iff hcur_lt64 hlim_lt64] using hne
          have hmm_in := inner_exit_ok_gen $UPref ic.hdv_in ic.hir_sub ic.hir_le hcur_sub ic.hlen_in heq_lim hloop_in
          have hmf_ok : $MMf curM 1#32 .lengthDelimited rest 98 = .ok ($ucSetM curM curU, cur_in) := by
            simp only [$MMf:term, beq_self_eq_true, ↓reduceIte, mergeOptMessage_ok hmm_in, Bind.bind, Except.bind]
          have ⟨hloop_out', hb'⟩ := innerBudgetU_exit_loopU $MPref ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in heq_lim hmf_ok ($hcanSc ic.huc_can) ic.hloop_out ic.hb hb_in
          have hvc_out' : $maxVecLen ($ucSetM curM curU) + cur_in.length ≤ deps.maxVecCap := by (try dsimp only [$maxVecLen:term] at hvec_cur ⊢); omega
          sym_steps to 0xb0; sym_bind_regs rbOut
          refine Reaches.mono_pre ?_ (ih_out ($ucSetM curM curU) cur_in pa_in sa_in rbOut (by omega) (by omega) hvc_out'
            rfl rfl rfl rfl rfl rfl rfl (hcs0.of_step rbOut) hloop_out' hb')
          dsimp only [in144Frame]; sep_rw [$UFlexToOwn curF block msgPtr curU, $ownOfUc block msgPtr curM curU hbM]; sep_perm
      · have hgt_in : innerRest0.length - innerLen.toNat < cur_in.length := by
          have : ¬ (cur_in.length ≤ innerRest0.length - innerLen.toNat) := by simpa [ofNat_le_iff hcur_lt64 hlim_lt64, ofNat_lt_iff hlim_lt64 hcur_lt64] using hls
          omega
        have ⟨hdv_p, hdv_s⟩ := innerBudgetU_varint_le deps $UPref ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in hcur_in_le hgt_in ($houtSplit curM rest) ic.hb hb_in
        sym_steps to $inDvOff
        have hneed_dv : deps.varintStack ≤ deps.stackNeedU 2 5600 - 144 := stackNeedU_varint_le deps 2 5600 144 (by omega) (by omega)
        have hdv_ok : mode = .linear ∨ ∃ v r, decodeVarint cur_in = .ok (v, r) := by
          cases mode
          · exact Or.inl rfl
          · rcases hdv_c : decodeVarint cur_in with edv | ⟨kv, r⟩
            · exfalso; exact nomatch (innerBudgetU_err_of_none $MPref $UPref oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in
                ($houtErr curM rest) (inner_none_of_dk_err_gen hgt_in (by simp [decodeKey, hdv_c, Bind.bind, Except.bind, Except.toOption])) hloop_in ic.hloop_out ic.hb hb_in).1
            · exact Or.inr ⟨kv, r, rfl⟩
        sym_call (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs cur_in pa_in sa_in (by omega) hdv_ok)
        sym_bind_regs rDv
        rcases hdv_k : decodeVarint cur_in with edv | ⟨keyVal_in, rest_in⟩
        · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ret, hpa_sub, hsa_sub⟩
          obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none $MPref $UPref oc.hdv0 oc.hlen_le ic.hgt_out ic.hdk_out ic.hdv_in ic.hlen_in
            ($houtErr curM rest) (inner_none_of_dk_err_gen hgt_in (by simp [decodeKey, hdv_k, Bind.bind, Except.bind, Except.toOption])) hloop_in ic.hloop_out ic.hb hb_in
          subst hlin; have ⟨hpa_in, hsa_in⟩ := hb_in
          sep_rw [prostDecodeErrOwn_mono block rDv.x1 (by decide : 0 ≤ 2)]
          have hmul_p := Nat.mul_le_mul_left deps.stepPhys (show innerRest0.length - cur_in.length ≤ rest.length by omega)
          have hmul_s := Nat.mul_le_mul_left deps.stepSlots (show innerRest0.length - cur_in.length ≤ rest.length by omega)
          (conv in regsOwn _ => dsimp only [rDv]; rw [regs_with_x0 hx0_ret]); sym_steps to $errPushX1Off; sym_bind_regs rbErr
          refine Reaches.mono_pre ?_ ($errPushX1 block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
            .lengthDelimited ($ucSetM curM curU) pa' sa' e rb0 rbErr hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl (hcs0.of_sym_call rbErr ‹AtomSep.CalleeSavedPreserved _ _›) (by omega) (by omega) (by omega) (by omega))
          dsimp only [in144Frame, rbErr]; sep_rw [$UFlexToOwn curF block msgPtr curU, $ownOfUc block msgPtr curM curU hbM]; sep_perm
        · dsimp only; sym_open_inv as ⟨hx0_ret, hx1_ret⟩
          have hf_in' : cur_in.length - (innerRest0.length - innerLen.toNat) ≤ (fuel_in - 1) + 1 := by omega
          skip; skip; $afterDvOk
          exact Reaches.mono_pre (by dsimp only [in144Frame]; sep_perm)
            ($kcName block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc ic
              (fun f' u' c' p' s' r' hf => ih_in_strong (fuel_in - 1) (by omega) f' u' c' p' s' r' hf)
              hbM hf_in' hcur_in_le hgt_in hloop_in hb_in ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcs0.of_sym_call rbKc ‹AtomSep.CalleeSavedPreserved _ _›⟩ hdv_k rfl rfl))
  return ⟨Lean.mkNullNode #[cKc, cLoop]⟩

/-- Generate outer PolyEnc (`polyKind = 0`) or PolyDec (`polyKind = 1`) handler.
`wtReg`: `0` = `x8`, `1` = `x0`. `pushOutMode`: `0` = `stepX0`, `1` = `directBox`. -/
macro "def_in144_outer_poly"
    thmName:ident
    M:term:max MOwn:ident MMf:ident MSc:ident MPref:ident Atom:ident
    OuterCtx:ident OuterIH:ident
    errPushOut:ident ownOfSub:ident maxVecLen:ident
    tagVal:term:max entryOff:num callOff:num errOutOff:num
    ucSize:term:max subOff:term:max getSub:term:max setSub:term:max otherOwn:term:max
    polyKind:num wtReg:num pushOutMode:num : command => do
  let subMf : Lean.TSyntax `term ← if polyKind.getNat == 0 then `(PolynomialEncoder.mergeField) else `(PolynomialDecoder.mergeField)
  let subSc : Lean.TSyntax `term ← if polyKind.getNat == 0 then `(polyEncStepCanon) else `(polyDecStepCanon)
  let subFlex : Lean.TSyntax `term ← if polyKind.getNat == 0 then `(PolyEncFlexOwn) else `(PolyDecFlexOwn)
  let rbEqTerm : Lean.TSyntax `term ← if wtReg.getNat == 0 then `(or_.rb_x8_eq hwtReg) else `(or_.rb_x0_eq hwtReg)
  let wtRegPred : Lean.TSyntax `term ← if wtReg.getNat == 0 then `(rb.x8 = keyVal &&& 7#64) else `(rb.x0 = keyVal &&& 7#64)
  let polyCall : Lean.TSyntax `tactic ←
    if polyKind.getNat == 0 then
      `(tactic| (
        have ⟨he_pts, he_polys⟩ := optEnc_getD_bounds ($getSub curM)
        have hsub_le_max : optEncMax ($getSub curM) ≤ $maxVecLen curM := by
          (try dsimp only [$maxVecLen:term]); (try simp only [Nat.max_def]); (try split_ifs) <;> omega
        have ⟨hpts_max, hpolys_max⟩ : (($getSub curM).getD default).pts.length + rest.length ≤ deps.maxVecCap ∧
            (($getSub curM).getD default).polys.length + rest.length ≤ deps.maxVecCap := by omega
        dsimp only [in144Frame]; (conv in regsOwn _ => rw [$rbEqTerm:term]); sym_steps to $callOff
        generalize hs0 : ($getSub curM).getD default = s0 at hp_sub hs_sub hsub_can hcan_eq hpts_max hpolys_max ⊢
        sym_call (sub_message_merge_u_ok (merge_polynomial_encoder_unified_atom_ok deps (msgPtr + $subOff) bufPtrPtr slicePtr
          (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) dq s0 rest curPhys curSlots wt_f (by omega) hpts_max hpolys_max oc.hgrow_min hsub_can oc.hcode_pe oc.hven_pe))))
    else
      `(tactic| (
        have hd_pts := optDec_getD_pts_le ($getSub curM)
        have hsub_le_max : optDecMax ($getSub curM) ≤ $maxVecLen curM := by
          (try dsimp only [$maxVecLen:term]); (try simp only [Nat.max_def]); (try split_ifs) <;> omega
        have hpts_max : (($getSub curM).getD default).pts.length + rest.length ≤ deps.maxVecCap := by omega
        dsimp only [in144Frame]; (conv in regsOwn _ => rw [$rbEqTerm:term]); sym_steps to $callOff
        generalize hs0 : ($getSub curM).getD default = s0 at hp_sub hs_sub hsub_can hcan_eq hpts_max ⊢
        sym_call (sub_message_merge_u_ok (merge_polynomial_decoder_unified_atom_ok deps (msgPtr + $subOff) bufPtrPtr slicePtr
          (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) dq s0 rest curPhys curSlots wt_f (by omega) hpts_max oc.hgrow_min hsub_can oc.hcode_pd oc.hven_pd))))
  let vecStepTac : Lean.TSyntax `tactic ←
    if polyKind.getNat == 0 then
      `(tactic| (
        have ⟨hpts_le, hpolys_le⟩ := polyEnc_mergeMessage_pts_polys_le hms0
        have hvc' : $maxVecLen ($setSub curM s') + rest'.length ≤ deps.maxVecCap := by
          have ⟨h1, h2⟩ := optEnc_getD_bounds ($getSub curM)
          have hsub_le_max : optEncMax ($getSub curM) ≤ $maxVecLen curM := by
            (try dsimp only [$maxVecLen:term]); (try simp only [Nat.max_def]); (try split_ifs) <;> omega
          (try dsimp only [$maxVecLen:term, optEncMax, optDecMax] at hvec_cur ⊢)
          (try simp only [Nat.max_def] at hvec_cur ⊢); (try split_ifs at hvec_cur ⊢) <;> omega))
    else
      `(tactic| (
        have hpts_le := polyDec_mergeMessage_pts_le hms0
        have hvc' : $maxVecLen ($setSub curM s') + rest'.length ≤ deps.maxVecCap := by
          have h1 := optDec_getD_pts_le ($getSub curM)
          have hsub_le_max : optDecMax ($getSub curM) ≤ $maxVecLen curM := by
            (try dsimp only [$maxVecLen:term]); (try simp only [Nat.max_def]); (try split_ifs) <;> omega
          (try dsimp only [$maxVecLen:term, optEncMax, optDecMax] at hvec_cur ⊢)
          (try simp only [Nat.max_def] at hvec_cur ⊢); (try split_ifs at hvec_cur ⊢) <;> omega))
  let errBrTac : Lean.TSyntax `tactic ←
    if pushOutMode.getNat == 0 then
      `(tactic| (
        sym_branch hcbnz
        · sym_bind_regs rbErr
          refine Reaches.mono_pre ?_ ($errPushOut block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl .lengthDelimited
            ($setSub curM sErr) pa' sa' e rb0 rbErr hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl (hcs0.of_sym_call rbErr ‹AtomSep.CalleeSavedPreserved _ _›) (by omega) (by omega) (by omega) (by omega))
          dsimp only [in144Frame]; sep_rw [$ownOfSub block msgPtr curM sErr hbM]; sep_perm
        · exfalso; exact hbox_ne (by simpa using hcbnz)))
    else
      `(tactic| (
        sym_branch hcbnz
        · sym_steps to $errOutOff; sym_bind_regs rbErr
          refine Reaches.mono_pre ?_ ($errPushOut block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl .lengthDelimited
            ($setSub curM sErr) rSub.x0 pa' sa' e rb0 rbErr hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl rfl (hcs0.of_sym_call rbErr ‹AtomSep.CalleeSavedPreserved _ _›) (by omega) (by omega) (by omega) (by omega))
          unfold ptsToU64; sep_rw [$ownOfSub block msgPtr curM sErr hbM]; sep_perm
        · exfalso; exact hbox_ne (by simpa using hcbnz)))
  `(command|
    set_option linter.unusedSectionVars false in
    set_option maxHeartbeats 380000 in
    private theorem $thmName
        {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
        {mode : BudgetMode} {heap : Nat → Nat → SepProp} (block : BitVec 64 → Nat → SepProp)
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
        {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs} (oc : $OuterCtx deps bs rest0 len rb0) {fuel : Nat}
        (ih : $OuterIH block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
        {curM : $M} {cur rest : List (BitVec 8)} {keyVal : BitVec 64} {wt_f : WireType} {curPhys curSlots : Nat} {rb : MachineRegs}
        (hfuel : cur.length - (rest0.length - len.toNat) ≤ fuel + 1)
        (hcur_le : cur.length ≤ rest0.length) (hvec_cur : $maxVecLen curM + cur.length ≤ deps.maxVecCap)
        (hgt : rest0.length - len.toNat < cur.length)
        (hloop_eq : mergeLoopBin $MMf (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 98 =
          mergeLoopBin $MMf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 98)
        (hb : LoopBudgetU mode $MMf $MSc deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 3 physAvail slotsAvail () msg bs 99 () curM cur (rest0.length - len.toNat) 98 curPhys curSlots)
        (or_ : OuterRegs144 msgPtr bufPtrPtr slicePtr rest0 len rb0 rb) (hbM : msgPtr.toNat + $ucSize ≤ 2 ^ 64)
        (hlt_dv : rest.length < cur.length) (hsub_none : mode = .canon → $getSub curM = none)
        (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
        (hdk : decodeKey cur = .ok (($tagVal, wt_f), rest)) (hwtReg : $wtRegPred) :
        Reaches onExit (pl.atomAddr ($Atom).id + BitVec.ofNat 64 $entryOff)
          (in144Frame deps rb0 rb ($otherOwn block msgPtr curM ∗
            $subFlex (mode == .canon) block (msgPtr + $subOff) (($getSub curM).getD default) ∗
            ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots))
          (MergePost $MOwn $MMf $MSc deps 99 3 2 5600 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
      have hcode := oc.hcode; have hbs_max := oc.hbs_max; have hr0_le := oc.hr0_le; have hmax_lt := deps.h_maxWireLen_lt
      have ⟨hsp_al, _, _, _, _, _, _, _⟩ := spFrame144_bounds oc.hsp0 oc.hsp_bound; have hvCall := veneerAt_of_all oc.hven (off := $callOff)
      have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds; have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
      have herr_imp : ∀ ed, mergeMessage $subMf wt_f (($getSub curM).getD default) rest 98 = .error ed → $MMf curM $tagVal wt_f rest 98 = .error ed := by
        intro ed he; simp [$MMf:term, mergeOptMessage_err he, Bind.bind, Except.bind]
      have hok_imp : ∀ s' r', mergeMessage $subMf wt_f (($getSub curM).getD default) rest 98 = .ok (s', r') → ∃ nextM, $MMf curM $tagVal wt_f rest 98 = .ok (nextM, r') := by
        intro s' r' hok; exact ⟨$setSub curM s', by simp [$MMf:term, mergeOptMessage_ok hok, Bind.bind, Except.bind]⟩
      have ⟨hp_sub, hs_sub, hsub_can, hcan_eq⟩ := sub_msg_need_le_u
        (subSc := $subSc) (subF0 := ()) (nextF := ()) (by decide : 1 ≤ 3) hgt hlt_dv hdk herr_imp hok_imp
        (fun hcan f' p s hsc => by
          have hnone := hsub_none hcan
          simp only [$MSc:term, hnone, Option.isNone_none, beq_self_eq_true, Bool.false_and, Bool.false_eq_true, Bool.and_self, ↓reduceIte] at hsc
          (try simp only [show ($tagVal == 1#32) = false by decide, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hsc)
          (try simp only [show ($tagVal == 2#32) = false by decide, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hsc)
          rw [hnone]; dsimp only [Option.getD]
          rcases hmc : mergeMsgCanon $subMf $subSc wt_f () default rest 98 with _ | ⟨rf, p0, s0⟩
          · simp [hmc] at hsc
          · rw [hmc] at hsc; injection hsc with hsc'; cases hsc'; exact ⟨rfl, rf, rfl⟩) hb
      have hneed_sub : deps.stackNeedU 0 5424 ≤ deps.stackNeedU 2 5600 - 144 := stackNeedU_sub_le deps 0 2 5424 5600 144 (by omega) (by omega) (by omega)
      have htr_wt1 := w0_orr_from_x8 hwt_tr8; have htr_wt2 := w0_tr8_of_x8 hwt_tr8; have htr_wt3 := hwt_tr8.symm
      have hlen_lt62 : rest.length < 2 ^ 62 := by omega
      have hcs0 := or_.hcs0
      skip; skip; $polyCall
      sym_bind_regs rSub
      rcases hms0 : mergeMessage $subMf wt_f s0 rest 98 with ed | ⟨s', rest'⟩ <;> (have hms := hs0 ▸ hms0; dsimp only)
      · sym_open_inv as ⟨sErr, pa', sa', hpa_sub, hsa_sub⟩
        sep_rw [err_ptr_ne_zero (block := block) (errPtr := rSub.x0) (k := 1)]; sym_open_inv as ⟨hbox_ne⟩
        sep_rw [prostDecodeErrOwn_mono block rSub.x0 (by decide : 1 ≤ 2)]
        obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field $MPref oc.hdv0 oc.hlen_le hgt hdk (herr_imp ed hms) hloop_eq hb
        subst hlin
        dsimp only [msgPhysNeedU, msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed] at hpa_sub hsa_sub
        rw [hms0] at hpa_sub hsa_sub; dsimp only at hpa_sub hsa_sub
        skip; skip; skip; $errBrTac
      · sym_open_inv as ⟨pa', sa', hx0_ok, hpa_sub, hsa_sub⟩; have ⟨hlt2, _⟩ := mergeMessage_suffix hms0
        have hmf : $MMf curM $tagVal wt_f rest 98 = .ok ($setSub curM s', rest') := by simp [$MMf:term, mergeOptMessage_ok hms, Bind.bind, Except.bind]
        have ⟨hloop', hb'⟩ := sub_msg_ok_loopU $MPref hgt hlt_dv hdk hms0 hmf hcan_eq hpa_sub hsa_sub hloop_eq hb
        skip; skip; $vecStepTac
        (conv in regsOwn _ => (try dsimp only [rAuth]); (try dsimp only [rBm]); (try dsimp only [rSub]); rw [regs_with_x0 hx0_ok]); sym_steps to 0xb0; sym_bind_regs rbNext
        refine Reaches.mono_pre ?_ (ih ($setSub curM s') rest' pa' sa' rbNext (by omega) (by omega) hvc'
          rfl rfl rfl rfl rfl rfl rfl (hcs0.of_sym_call rbNext ‹AtomSep.CalleeSavedPreserved _ _›) hloop' hb')
        dsimp only [in144Frame]; sep_rw [$ownOfSub block msgPtr curM s' hbM]; sep_perm)

/-- Generate outer Tag 1 (`uc` length-delimited -> `innerLoop`) handler.
`wtReg`: `0` = `x8`, `1` = `x0`. `lenBrPol`: `0` = `hhs_in`, `1` = `hlo_in`. -/
macro "def_in144_outer_tag1"
    thmName:ident
    M:term:max MOwn:ident MMf:ident MSc:ident MPref:ident
    _U:term:max UFlexOwn:ident UFlexToOwn:ident UMf:ident USc:ident UPref:ident
    FType:term:max initFCan:term:max Atom:ident OuterCtx:ident InnerCtx:ident OuterIH:ident
    errWrap2:ident errPushX1:ident ownOfUc:ident hcanSc:ident innerLoop:ident maxVecLen:ident
    entryOff:num wtBrOff:num dvCallOff:num dvBrOff:num lenBrOff:num errWrap2Off:num _errPushX1Off:num
    ucSize:term:max ucSetM:term:max extraRest:term:max wtReg:num lenBrPol:num : command => do
  let rbEqTerm : Lean.TSyntax `term ← if wtReg.getNat == 0 then `(or_.rb_x8_eq hwtReg) else `(or_.rb_x0_eq hwtReg)
  let wtRegPred : Lean.TSyntax `term ← if wtReg.getNat == 0 then `(rb.x8 = keyVal &&& 7#64) else `(rb.x0 = keyVal &&& 7#64)
  let okInnerTac ← `(tactic| (
    let ic : $InnerCtx deps msg bs physAvail slotsAvail oc curM cur rest innerRest0 innerLen inF0 curPhys curSlots :=
      ⟨hcur_le, hvec_cur, hgt, hdk, hdv_in, hir_sub, hir_le, hlen_in, huc_can, hloop_eq, hb⟩
    have hb_in0 := innerBudgetU_init (inMf := $UMf) (inSc := $USc) (nextFOut := ()) (inF0 := inF0) (inM0 := curM.uc.getD default) hgt hdk hdv_in hlen_in ($hcanSc huc_can) hb
    sym_bind_regs rbIn
    refine Reaches.mono_pre ?_ ($innerLoop block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      oc fuel ih ic hfuel (innerRest0.length - (innerRest0.length - innerLen.toNat)) inF0 (curM.uc.getD default) innerRest0
      curPhys curSlots rbIn (Nat.le_refl _) (Nat.le_refl _) rfl rfl rfl rfl rfl rfl rfl
      (sub_len_bv_u hir_lt64 hlen_in) (hcs0.of_sym_call rbIn ‹AtomSep.CalleeSavedPreserved _ _›) rfl hb_in0)
    dsimp only [in144Frame]; have hp := hbM; sep_frame))
  let errLenTac ← `(tactic| (
    obtain ⟨ef, hmm_in⟩ := mergeMessage_of_bin_none $UPref
      (show mergeMessageBin $UMf .lengthDelimited (curM.uc.getD default) rest 97 = none by unfold mergeMessageBin; simp [hdv_in, Except.toOption, hlt_len_in])
    have hmf : $MMf curM 1#32 .lengthDelimited rest 98 = .error ef := by simp only [$MMf:term, beq_self_eq_true, ↓reduceIte, mergeOptMessage_err hmm_in, Bind.bind, Except.bind]
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field $MPref oc.hdv0 oc.hlen_le hgt hdk hmf hloop_eq hb
    subst hlin; sym_steps to $errWrap2Off; sep_rw [Entails.of_eq (uninit_8_eq ((rb0.sp - 144#64) + 16#64) 0x8000000000000007#64)]; sym_bind_regs rbErr
    refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre ?_
      ($errWrap2 block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl .lengthDelimited
        ($ucSetM curM (curM.uc.getD default)) (leBytes64 0x8000000000000007#64) curPhys curSlots e rb0 rbErr
        hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl (hcs0.of_sym_call rbErr ‹AtomSep.CalleeSavedPreserved _ _›) (nonown_init_8 0x8000000000000007#64 7) (by omega) (by omega) (by omega) (by omega)))
    dsimp only [in144ErrPre]; sep_rw [$UFlexToOwn inF0 block msgPtr (curM.uc.getD default), $ownOfUc block msgPtr curM (curM.uc.getD default) hbM]; sep_perm))
  let lenBranchTac : Lean.TSyntax `tactic ←
    if lenBrPol.getNat == 0 then
      `(tactic| (
        sym_branch hhs_in
        · have hlen_in : innerLen.toNat ≤ innerRest0.length := (subs_hs_iff_le hir_lt64).mp (by simpa using hhs_in)
          skip; skip; $okInnerTac
        · have hlt_len_in : innerRest0.length < innerLen.toNat := by
            have : ¬ (innerLen.toNat ≤ innerRest0.length) := fun hle => by have := (subs_hs_iff_le hir_lt64).mpr hle; simp [this] at hhs_in
            omega
          skip; skip; $errLenTac))
    else
      `(tactic| (
        sym_branch hlo_in
        · simp only [decide_eq_true_eq, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hir_lt64] at hlo_in
          have hlt_len_in : innerRest0.length < innerLen.toNat := by omega
          skip; skip; $errLenTac
        · simp only [decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hir_lt64] at hlo_in
          have hlen_in : innerLen.toNat ≤ innerRest0.length := by omega
          skip; skip; $okInnerTac))
  `(command|
    set_option linter.unusedSectionVars false in
    set_option maxHeartbeats 380000 in
    private theorem $thmName
        {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
        {mode : BudgetMode} {heap : Nat → Nat → SepProp} (block : BitVec 64 → Nat → SepProp)
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
        {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs} (oc : $OuterCtx deps bs rest0 len rb0) {fuel : Nat}
        (ih : $OuterIH block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
        {curM : $M} {cur rest : List (BitVec 8)} (inF0 : $FType) {keyVal : BitVec 64} {wt_f : WireType} {curPhys curSlots : Nat} {rb : MachineRegs}
        (hfuel : cur.length - (rest0.length - len.toNat) ≤ fuel + 1)
        (hcur_le : cur.length ≤ rest0.length) (hvec_cur : $maxVecLen curM + cur.length ≤ deps.maxVecCap)
        (hgt : rest0.length - len.toNat < cur.length)
        (hloop_eq : mergeLoopBin $MMf (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 98 =
          mergeLoopBin $MMf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 98)
        (hb : LoopBudgetU mode $MMf $MSc deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 3 physAvail slotsAvail () msg bs 99 () curM cur (rest0.length - len.toNat) 98 curPhys curSlots)
        (or_ : OuterRegs144 msgPtr bufPtrPtr slicePtr rest0 len rb0 rb) (hbM : msgPtr.toNat + $ucSize ≤ 2 ^ 64)
        (hlt_dv : rest.length < cur.length) (huc_can : mode = .canon → curM.uc = none ∧ inF0 = $initFCan)
        (hwt2 : ((keyVal &&& 7#64) == 2#64) = true ↔ wt_f = .lengthDelimited)
        (hdk : decodeKey cur = .ok ((1#32, wt_f), rest)) (hwtReg : $wtRegPred) :
        Reaches onExit (pl.atomAddr ($Atom).id + BitVec.ofNat 64 $entryOff)
          (in144Frame deps rb0 rb ($UFlexOwn inF0 block msgPtr (curM.uc.getD default) ∗ $extraRest block msgPtr curM ∗
            ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots))
          (MergePost $MOwn $MMf $MSc deps 99 3 2 5600 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
      have hcode := oc.hcode; have hbs_max := oc.hbs_max; have hr0_le := oc.hr0_le; have hmax_lt := deps.h_maxWireLen_lt
      have ⟨hsp_al, _, _, herr_al, _, _, hsp10, _⟩ := spFrame144_bounds oc.hsp0 oc.hsp_bound
      have hvDv := veneerAt_of_all oc.hven (off := $dvCallOff); have hstk := deps.baseCalleeStack_bounds
      have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds; have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
      have hcs0 := or_.hcs0
      dsimp only [in144Frame]; (conv in regsOwn _ => rw [$rbEqTerm:term]); sym_steps to $wtBrOff; sym_branch hwt_ne2
      · have hwt_ne : wt_f ≠ .lengthDelimited := fun heq => (by simpa using hwt_ne2 : keyVal &&& 7#64 ≠ 2#64) (beq_iff_eq.mp (hwt2.mpr heq))
        have hmm_in : mergeMessage $UMf wt_f (curM.uc.getD default) rest 98 = .error (.unexpectedWireType .lengthDelimited wt_f) := by simp [mergeMessage, checkWireType, Bind.bind, Except.bind, Ne.symm hwt_ne]
        have hmf : $MMf curM 1#32 wt_f rest 98 = .error (.unexpectedWireType .lengthDelimited wt_f) := by simp only [$MMf:term, beq_self_eq_true, ↓reduceIte, mergeOptMessage_err hmm_in, Bind.bind, Except.bind]
        obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field $MPref oc.hdv0 oc.hlen_le hgt hdk hmf hloop_eq hb
        subst hlin; sym_steps to $errWrap2Off; simp only [BitVec.add_assoc]
        (try rw [show (rb0.sp - 144#64) + 24#64 = ((rb0.sp - 144#64) + 16#64) + 8#64 by rw [BitVec.add_assoc]; rfl])
        (try rw [show (rb0.sp - 144#64) + (16#64 + 9#64) = ((rb0.sp - 144#64) + 16#64) + 9#64 by rw [BitVec.add_assoc]])
        (try rw [show (rb0.sp - 144#64) + (16#64 + (9#64 + 1#64)) = ((rb0.sp - 144#64) + 16#64) + 10#64 by rw [BitVec.add_assoc]; rfl])
        sep_rw [Entails.of_eq (join_pts_8_1_1 ((rb0.sp - 144#64) + 16#64) 0x8000000000000006#64 ((keyVal &&& 7#64).truncate 8) 2#8 hsp10),
                Entails.of_eq (uninit_9_1_eq ((rb0.sp - 144#64) + 16#64) 0x8000000000000006#64 ((keyVal &&& 7#64).truncate 8) 2#8)]
        sym_bind_regs rbErr
        refine reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre ?_
          ($errWrap2 block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl .lengthDelimited
            ($ucSetM curM (curM.uc.getD default)) (leBytes64 0x8000000000000006#64 ++ [(keyVal &&& 7#64).truncate 8, 2#8])
            curPhys curSlots e rb0 rbErr hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl (hcs0.of_step rbErr)
            (nonown_init_append 0x8000000000000006#64 [(keyVal &&& 7#64).truncate 8, 2#8] 6 (by simp)) (by omega) (by omega) (by omega) (by omega)))
        dsimp only [in144ErrPre]; sep_rw [$UFlexToOwn inF0 block msgPtr (curM.uc.getD default), $ownOfUc block msgPtr curM (curM.uc.getD default) hbM]; sep_perm
      · have hwt_eq : wt_f = .lengthDelimited := hwt2.mp (beq_iff_eq.mpr (by simpa using hwt_ne2))
        subst hwt_eq; sym_steps to $dvCallOff
        have ⟨hdv_p, hdv_s⟩ := loopBudgetU_varint_le deps hgt hb
        have hneed_dv : deps.varintStack ≤ deps.stackNeedU 2 5600 - 144 := stackNeedU_varint_le deps 2 5600 144 (by omega) (by omega)
        have hdv_in_ok : mode = .linear ∨ ∃ v r, decodeVarint rest = .ok (v, r) := by
          cases mode
          · exact Or.inl rfl
          · rcases hdv_c : decodeVarint rest with edv | ⟨v, r⟩
            · exfalso
              have hmm_c : mergeMessage $UMf .lengthDelimited (curM.uc.getD default) rest 98 = .error edv := by simp [mergeMessage, checkWireType, Bind.bind, Except.bind, hdv_c]
              have hmf_c : $MMf curM 1#32 .lengthDelimited rest 98 = .error edv := by simp only [$MMf:term, beq_self_eq_true, ↓reduceIte, mergeOptMessage_err hmm_c, Bind.bind, Except.bind]
              exact nomatch (loopU_err_of_field $MPref oc.hdv0 oc.hlen_le hgt hdk hmf_c hloop_eq hb).1
            · exact Or.inr ⟨v, r, rfl⟩
        sym_call (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs rest curPhys curSlots (by omega) hdv_in_ok)
        sym_bind_regs rDv
        rcases hdv_in : decodeVarint rest with edv | ⟨innerLen, innerRest0⟩
        · dsimp only; sym_open_inv as ⟨pa', sa', hx0_in, hpa_sub, hsa_sub⟩
          have hmm_in : mergeMessage $UMf .lengthDelimited (curM.uc.getD default) rest 98 = .error edv := by simp [mergeMessage, checkWireType, Bind.bind, Except.bind, hdv_in]
          have hmf : $MMf curM 1#32 .lengthDelimited rest 98 = .error edv := by simp only [$MMf:term, beq_self_eq_true, ↓reduceIte, mergeOptMessage_err hmm_in, Bind.bind, Except.bind]
          obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field $MPref oc.hdv0 oc.hlen_le hgt hdk hmf hloop_eq hb
          subst hlin
          sep_rw [err_ptr_ne_zero (block := block) (errPtr := rDv.x1) (k := 0)]; sym_open_inv as ⟨hbox_ne⟩
          sep_rw [prostDecodeErrOwn_mono block rDv.x1 (by decide : 0 ≤ 2)]
          (conv in regsOwn _ => dsimp only [rDv]; rw [regs_with_x0 hx0_in]); sym_steps to $dvBrOff; sym_branch hcbnz
          · sym_bind_regs rbErr
            refine Reaches.mono_pre ?_ ($errPushX1 block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl .lengthDelimited
              ($ucSetM curM (curM.uc.getD default)) pa' sa' e rb0 rbErr hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl (hcs0.of_sym_call rbErr ‹AtomSep.CalleeSavedPreserved _ _›) (by omega) (by omega) (by omega) (by omega))
            dsimp only [in144Frame, rbErr]; sep_rw [$UFlexToOwn inF0 block msgPtr (curM.uc.getD default), $ownOfUc block msgPtr curM (curM.uc.getD default) hbM]; sep_perm
          · exfalso; exact hbox_ne (by simpa using hcbnz)
        · dsimp only; sym_open_inv as ⟨hx0_in, hx1_in⟩; have hlt_dvin := decodeVarint_length_lt hdv_in
          have hir_lt64 : innerRest0.length < 2 ^ 64 := by omega
          sym_open_inv [ProstSubCursorOwn, ProstBufCursorOwn] as ⟨hir_le, h1b, hir_sub, h2a, h2b, h2c⟩
          (conv in regsOwn _ => dsimp only [rDv]; rw [regs_with_x0_x1 hx0_in hx1_in]); sym_steps to $lenBrOff
          sep_rw [refold_sub_cursor bufPtrPtr slicePtr dataPtr bs innerRest0 ⟨hir_le, h1b, hir_sub⟩ ⟨h2a, h2b, h2c⟩]
          skip; skip; $lenBranchTac)

/-- Generate outer key-checks -> `outerDispatch`, plus outer `Nat.strongRecOn` loop.
`kcMode`: `0` = `sym_steps to kcOff` + `x0=keyVal` + 1 reg to dispatch (KS/HR);
`1` = direct jump to `kcOff` + `x0=0, x1=keyVal` + 2 regs to dispatch (HS/ERCS). -/
macro "def_in144_outer_loop"
    kcName:ident loopName:ident
    M:term:max MOwn:ident MMf:ident MSc:ident MPref:ident Atom:ident
    OuterCtx:ident OuterIH:ident
    errRet:ident errWrap1:ident outerDispatch:ident maxVecLen:ident
    errRetOff:num errWrap1Off:num kcOff:num hiOff:num wtOff:num tag0Off:num kcMode:num : command => do
  let kcSigRegs : Lean.TSyntax `term ← if kcMode.getNat == 0 then `(rb.x0 = keyVal) else `(rb.x0 = 0#64 ∧ rb.x1 = keyVal)
  let kcRbEq : Lean.TSyntax `tactic ←
    if kcMode.getNat == 0 then `(tactic| ( conv in regsOwn _ => rw [or_.rb_x0_eq hkcRegs]))
    else `(tactic| ( conv in regsOwn _ => rw [or_.rb_x0_x1_eq hkcRegs.1 hkcRegs.2]))
  let dispCall : Lean.TSyntax `tactic ←
    `(tactic| (
      exact Reaches.mono_pre (by dsimp only [in144Frame]; sep_perm)
        ($outerDispatch block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc ih
          hfuel hcur_le hvec_cur hgt hloop_eq hb ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcs0.of_step rbDisp⟩ hlt_dv hwt_tr8 hwt2 hdk rfl rfl)))
  let loopAfterDvOk : Lean.TSyntax `tactic ←
    if kcMode.getNat == 0 then
      `(tactic| (
        (conv in regsOwn _ => dsimp only [rDv]; rw [regs_with_x0_x1 hx0_ret hx1_ret]); sym_steps to $kcOff; sym_bind_regs rbKc
        exact Reaches.mono_pre (by dsimp only [in144Frame]; sep_perm)
          ($kcName block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc
            (fun m' c' p' s' r' hf => ih_strong (fuel - 1) (by omega) m' c' p' s' r' hf)
            hf' hcur_le hvec_cur hgt hloop_eq hb ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcs0.of_sym_call rbKc ‹AtomSep.CalleeSavedPreserved _ _›⟩ hdv_k rfl)))
    else
      `(tactic| (
        (conv in regsOwn _ => dsimp only [rDv]; rw [regs_with_x0_x1 hx0_ret hx1_ret]); sym_bind_regs rbKc
        exact Reaches.mono_pre (by dsimp only [in144Frame]; sep_perm)
          ($kcName block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail oc
            (fun m' c' p' s' r' hf => ih_strong (fuel - 1) (by omega) m' c' p' s' r' hf)
            hf' hcur_le hvec_cur hgt hloop_eq hb ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcs0.of_sym_call rbKc ‹AtomSep.CalleeSavedPreserved _ _›⟩ hdv_k ⟨rfl, rfl⟩)))
  let cKc ← `(command|
    set_option linter.unusedSectionVars false in
    private theorem $kcName
        {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
        {mode : BudgetMode} {heap : Nat → Nat → SepProp} (block : BitVec 64 → Nat → SepProp)
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
        {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs} (oc : $OuterCtx deps bs rest0 len rb0) {fuel : Nat}
        (ih : $OuterIH block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel)
        {curM : $M} {cur rest : List (BitVec 8)} {keyVal : BitVec 64} {curPhys curSlots : Nat} {rb : MachineRegs}
        (hfuel : cur.length - (rest0.length - len.toNat) ≤ fuel + 1)
        (hcur_le : cur.length ≤ rest0.length) (hvec_cur : $maxVecLen curM + cur.length ≤ deps.maxVecCap)
        (hgt : rest0.length - len.toNat < cur.length)
        (hloop_eq : mergeLoopBin $MMf (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 98 =
          mergeLoopBin $MMf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 98)
        (hb : LoopBudgetU mode $MMf $MSc deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 3 physAvail slotsAvail () msg bs 99 () curM cur (rest0.length - len.toNat) 98 curPhys curSlots)
        (or_ : OuterRegs144 msgPtr bufPtrPtr slicePtr rest0 len rb0 rb)
        (hdv_k : decodeVarint cur = .ok (keyVal, rest)) (hkcRegs : $kcSigRegs) :
        Reaches onExit (pl.atomAddr ($Atom).id + BitVec.ofNat 64 $kcOff)
          (in144Frame deps rb0 rb ($MOwn block msgPtr .full curM ∗
            ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots))
          (MergePost $MOwn $MMf $MSc deps 99 3 2 5600 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail .lengthDelimited rb0) := by
      have hcode := oc.hcode; have ⟨_, _, _, _, _, hsp16, _, _⟩ := spFrame144_bounds oc.hsp0 oc.hsp_bound
      have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
      have hlt_dv := decodeVarint_length_lt hdv_k; have hcs0 := or_.hcs0
      dsimp only [in144Frame]; skip; $kcRbEq; sym_steps to $hiOff; sym_branch hhi32
      · obtain ⟨hlin, e, hmm, hep, hpa_rem, hes, hsa_rem⟩ := loopU_err_of_dk $MPref oc.hdv0 oc.hlen_le hgt (decodeKey_err_of_hi32 hdv_k (by simpa using hhi32)) hloop_eq hb
        subst hlin; sym_steps to $errWrap1Off
        sep_rw [Entails.of_eq (join_pts_8_8 ((rb0.sp - 144#64) + 16#64) 0x8000000000000004#64 keyVal hsp16),
                Entails.of_eq (uninit_8_8_eq ((rb0.sp - 144#64) + 16#64) 0x8000000000000004#64 keyVal)]; sym_bind_regs rbErr
        exact reaches_forget_sp16 (rb0.sp - 144#64) (by sep_frame; exact Entails.rfl)
          (reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_perm)
            ($errWrap1 block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl .lengthDelimited
              curM (leBytes64 0x8000000000000004#64 ++ leBytes64 keyVal) curPhys curSlots e rb0 rbErr
              hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl (hcs0.of_step rbErr)
              (nonown_init_append 0x8000000000000004#64 (leBytes64 keyVal) 4 (by rw [length_leBytes64]; decide)) (by omega) (by omega) (by omega) (by omega))))
      · have hhi_eq : keyVal >>> 32 = 0#64 := by simpa using hhi32
        sym_steps to $wtOff; sym_branch hwt6
        · obtain ⟨hlin, e, hmm, hep, hpa_rem, hes, hsa_rem⟩ := loopU_err_of_dk $MPref oc.hdv0 oc.hlen_le hgt (decodeKey_err_of_wt_ge6 hdv_k hhi_eq (wt_not_lt6 (by simpa using hwt6))) hloop_eq hb
          subst hlin; sym_steps to $errWrap1Off
          try sep_rw [Entails.of_eq (join_pts_8_8 ((rb0.sp - 144#64) + 16#64) 0x8000000000000003#64 (keyVal &&& 7#64) hsp16)]
          sep_rw [Entails.of_eq (uninit_8_8_eq ((rb0.sp - 144#64) + 16#64) 0x8000000000000003#64 (keyVal &&& 7#64))]; sym_bind_regs rbErr
          exact reaches_forget_sp16 (rb0.sp - 144#64) (by sep_frame; exact Entails.rfl)
            (reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_perm)
              ($errWrap1 block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl .lengthDelimited
                curM (leBytes64 0x8000000000000003#64 ++ leBytes64 (keyVal &&& 7#64)) curPhys curSlots e rb0 rbErr
                hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl (hcs0.of_step rbErr)
                (nonown_init_append 0x8000000000000003#64 (leBytes64 (keyVal &&& 7#64)) 3 (by rw [length_leBytes64]; decide)) (by omega) (by omega) (by omega) (by omega))))
        · have hwt_lt : (keyVal &&& 7#64).toNat < 6 := wt_lt6 (by simpa using hwt6)
          sym_steps to $tag0Off; sym_branch htag0
          · have ht0 : (keyVal.truncate 32) >>> 3 = 0#32 := by rw [← w_lsr3_eq]; simpa using htag0
            obtain ⟨hlin, e, hmm, hep, hpa_rem, hes, hsa_rem⟩ := loopU_err_of_dk $MPref oc.hdv0 oc.hlen_le hgt (decodeKey_err_of_zero_tag hdv_k hhi_eq hwt_lt ht0) hloop_eq hb
            subst hlin; sym_steps to $errWrap1Off
            sep_rw [Entails.of_eq (uninit_8_eq ((rb0.sp - 144#64) + 16#64) 0x8000000000000005#64)]; sym_bind_regs rbErr
            exact reaches_forget_sp16 (rb0.sp - 144#64) (by sep_frame; exact Entails.rfl)
              (reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_perm)
                ($errWrap1 block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl .lengthDelimited
                  curM (leBytes64 0x8000000000000005#64) curPhys curSlots e rb0 rbErr
                  hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl (hcs0.of_step rbErr) (nonown_init_8 0x8000000000000005#64 5) (by omega) (by omega) (by omega) (by omega))))
          · have htag_ne0 : (keyVal.truncate 32) >>> 3 ≠ 0#32 := by rw [← w_lsr3_eq]; simpa using htag0
            obtain ⟨wt_f, hwt_tr8, _hwt0, hwt2, hdk⟩ := decodeKey_ok_of_checks hdv_k hhi_eq hwt_lt htag_ne0
            sym_bind_regs rbDisp; skip; $dispCall)
  let cLoop ← `(command|
    set_option linter.unusedSectionVars false in
    set_option maxHeartbeats 380000 in
    private theorem $loopName
        {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
        {mode : BudgetMode} {heap : Nat → Nat → SepProp} (block : BitVec 64 → Nat → SepProp)
        (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
        (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $M) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
        {rest0 : List (BitVec 8)} {len : BitVec 64} {rb0 : MachineRegs} (oc : $OuterCtx deps bs rest0 len rb0) (fuel : Nat) :
        $OuterIH block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rest0 len rb0 fuel := by
      refine Nat.strongRecOn fuel (fun fuel ih_strong curM cur curPhys curSlots rb
        hfuel hcur_le hvec_cur hrb_sp hx19 hx20 hx21 hx22 hx23 hx24 hcs0 hloop_eq hb => ?_)
      have hcode := oc.hcode; have hbs_max := oc.hbs_max; have hr0_le := oc.hr0_le; have hmax_lt := deps.h_maxWireLen_lt
      have ⟨hsp_al, _, _, _, _, _, _, _⟩ := spFrame144_bounds oc.hsp0 oc.hsp_bound
      have hvc0 := veneerAt_of_all oc.hven (off := 0xc0); have hstk := deps.baseCalleeStack_bounds
      have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds; have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
      have ⟨hcur_lt64, hlim_lt64⟩ : cur.length < 2 ^ 64 ∧ rest0.length - len.toNat < 2 ^ 64 := by omega
      dsimp only [in144Frame]; sym_open_inv [ProstSubCursorOwn, ProstBufCursorOwn]
      (conv in regsOwn _ => rw [regs_x24_norm hrb_sp hx19 hx20 hx21 hx22 hx23 hx24]); sym_steps to 0xb8
      sep_rw [refold_sub_cursor bufPtrPtr slicePtr dataPtr bs cur ⟨‹_›, ‹_›, ‹_›⟩ ⟨‹_›, ‹_›, ‹_›⟩]; sym_branch hls
      · sym_branch hne
        · have hle_lim : cur.length ≤ rest0.length - len.toNat := by simpa [ofNat_le_iff hcur_lt64 hlim_lt64] using hls
          have hne_lim : cur.length ≠ rest0.length - len.toNat := by simpa [ofNat_eq_iff hcur_lt64 hlim_lt64] using hne
          obtain ⟨hlin, e, hmm, hep, hpa_rem, hes, hsa_rem⟩ := loopU_err_of_eof $MPref oc.hdv0 oc.hlen_le hle_lim hne_lim hloop_eq hb
          subst hlin; sym_steps to $errWrap1Off
          sep_rw [Entails.of_eq (uninit_8_eq ((rb0.sp - 144#64) + 16#64) 0x8000000000000008#64)]; sym_bind_regs rbErr
          exact reaches_forget_sp16 (rb0.sp - 144#64) (by sep_frame; exact Entails.rfl)
            (reaches_forget_sub_cursor (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_perm)
              ($errWrap1 block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl .lengthDelimited
                curM (leBytes64 0x8000000000000008#64) curPhys curSlots e rb0 rbErr
                hcode oc.hven hmm oc.hsp0 oc.hsp_bound rfl (hcs0.of_step rbErr) (nonown_init_8 0x8000000000000008#64 8) (by omega) (by omega) (by omega) (by omega))))
        · have heq_lim : cur.length = rest0.length - len.toNat := by simpa [ofNat_eq_iff hcur_lt64 hlim_lt64] using hne
          have ⟨hmm, hpa_ok, hsa_ok⟩ := loopU_exit_ok $MPref oc.hdv0 oc.hlen_le heq_lim hloop_eq hb
          sep_rw [prostSubCursorOwn_finish_ok bufPtrPtr slicePtr dataPtr bs rest0 cur len.toNat oc.hr0_sub oc.hr0_le oc.hlen_le heq_lim]
          sym_open_inv as ⟨_⟩; refine reaches_forget_sp16 (rb0.sp - 144#64) (by sep_frame; exact Entails.rfl) ?_
          sep_rw [Entails.of_eq (uninit64_join16 (rb0.sp - 144#64))]
          unfold MergePost prostMessageMergeUnifiedSpec; rw [hmm]
          rcases hcs0 with ⟨_, _, _, _, _, _, _, _, _, _, _⟩; dsimp only [SavedFrame144X25]; sym_steps; sym_stack_free; sym_ret
          refine Entails.trans ?_ (bupd_mono (sepExists_intro _ curPhys))
          refine Entails.trans ?_ (bupd_mono (sepExists_intro _ curSlots))
          have hp := And.intro (rfl : 0#64 = 0#64) (And.intro hpa_ok hsa_ok); sep_frame
      · have hgt : rest0.length - len.toNat < cur.length := by
          have : ¬ (cur.length ≤ rest0.length - len.toNat) := by simpa [ofNat_le_iff hcur_lt64 hlim_lt64, ofNat_lt_iff hlim_lt64 hcur_lt64] using hls
          omega
        have ⟨hdv_p, hdv_s⟩ := loopBudgetU_varint_le deps hgt hb; sym_steps to 0xc0
        have hneed_dv : deps.varintStack ≤ deps.stackNeedU 2 5600 - 144 := stackNeedU_varint_le deps 2 5600 144 (by omega) (by omega)
        have hdv_ok : mode = .linear ∨ ∃ v r, decodeVarint cur = .ok (v, r) := by
          cases mode
          · exact Or.inl rfl
          · rcases hdv_c : decodeVarint cur with edv | ⟨kv, r⟩
            · exfalso; exact nomatch (loopU_err_of_dk $MPref oc.hdv0 oc.hlen_le hgt (by simp [decodeKey, hdv_c, Bind.bind, Except.bind, Except.toOption]) hloop_eq hb).1
            · exact Or.inr ⟨kv, r, rfl⟩
        sym_call (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs cur curPhys curSlots (by omega) hdv_ok)
        sym_bind_regs rDv
        rcases hdv_k : decodeVarint cur with edv | ⟨keyVal, rest⟩
        · dsimp only; sym_open_inv as ⟨pa', sa', hx0_ret, hpa_sub, hsa_sub⟩
          obtain ⟨hlin, e, hmm, _, hpa_rem, _, hsa_rem⟩ := loopU_err_of_dk $MPref oc.hdv0 oc.hlen_le hgt (by simp [decodeKey, hdv_k, Bind.bind, Except.bind, Except.toOption]) hloop_eq hb
          subst hlin; sep_rw [prostDecodeErrOwn_mono block rDv.x1 (by decide : 0 ≤ 3)]
          (conv in regsOwn _ => dsimp only [rDv]; rw [regs_with_x0 hx0_ret]); sym_steps to $errRetOff; sym_bind_regs rbErr
          refine reaches_forget_sp16 (rb0.sp - 144#64) (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_perm)
            ($errRet block deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail rfl
              .lengthDelimited curM pa' sa' e rb0 rbErr hcode hmm oc.hsp0 oc.hsp_bound rfl (hcs0.of_sym_call rbErr ‹AtomSep.CalleeSavedPreserved _ _›) (by omega) (by omega)))
        · dsimp only; sym_open_inv as ⟨hx0_ret, hx1_ret⟩; have hf' : cur.length - (rest0.length - len.toNat) ≤ (fuel - 1) + 1 := by omega
          skip; skip; $loopAfterDvOk)
  return ⟨Lean.mkNullNode #[cKc, cLoop]⟩

end LibsignalBinary.Proofs.Spqr.AutoProtoInlined144Engine
