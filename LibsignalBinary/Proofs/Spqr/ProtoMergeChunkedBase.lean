/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public meta import ProofLib.Arm64.V5
public meta import ProofLib.Arm64.IPM
public import ProofLib.Arm64
public import ProofLib.Arm64.V5
public import ProofLib.Arm64.IPM
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeLoop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergePolyEnc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergePolyDec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs
public import LibsignalBinary.Proofs.Spqr.AutoProtoChunkedEngine -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.SpqrV1.Prost.MessageMerge.Append
import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit

/-!
# SPQR v1.6.0 Chunked Merge Shared V5 Framework & Generator (`ProtoMergeChunkedBase`)

Shared ProofLib V5 (`MidProg` / `MidBlockCtx` + `Arm64ProgLinked`) framework, generic outer/inner
loop theorems, and `def_v5_variant` generator for all eleven `v1_state::chunked::*` merge proofs.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedBase
open Arm64 (leBytes16 leBytes32 leBytes64 leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk AbiSpec SepProp SepPersistent Dfrac Entails emp ptsTo ptsToU64 ptsToU32 ptsToU8 ptsToUninit ptsTo_append ptsTo_uninit_of_full ptsToUninit_split length_leBytes64 length_leBytes128)
open AtomSep.ObjLink (LinkPlacement CodeAtom ObjDataAtom CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ABI.V2 (CallSig FnSpecAt AtomVeneersLoaded atomVeneersLoaded_of_relocs)
open ProofLib.V4 (Val AllocaId BlockId SymId CallConvId V4Fn V4CallSpec CallConv CallConvTable bvInsertBits)
open ProofLib.Arm64.V4 (Arm64Loc Arm64EnvCtx Arm64AtomHints Arm64AtomCalleeDesc Arm64AbiLowerSoundTermNoTpidrWith arm64V4Arch callConvToCallSig? readCallConvArgs readCallConvRets aapcs64CallConv)
open ProofLib.Core.V5 (MidProg MidFn MidBlockCtx wpProgCall wpProgCall_enter midAllocaRes)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked arm64ProgLinked_empty abiCallOk_of_wpProgCall_ctx abiCallOk_seam_fnSpecAt arm64NoTpidrWith_mono_stackNeed)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator PolynomialEncoder PolynomialDecoder V1State pbToProtoPolyEncoder pbToProtoPolyDecoder)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr RECURSION_LIMIT decodeVarint decodeKey skipField mergeBytes mergeMessage mergeOptMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (ProtoPrefixStep mergeLoopBin mergeMessageBin decodeKey_length_lt decodeVarint_length_lt mergeMessageBin_eq_proto_mergeMessage protoPrefixStep_unchunked_ekSent_mergeField protoPrefixStep_chunked_headerSent_mergeField protoPrefixStep_unchunked_ct1SentEkReceived_mergeField protoPrefixStep_chunked_ekReceivedCt1Sampled_mergeField
  protoPrefixStep_unchunked_headerSent_mergeField protoPrefixStep_chunked_keysSampled_mergeField protoPrefixStep_unchunked_headerReceived_mergeField protoPrefixStep_chunked_headerReceived_mergeField protoPrefixStep_unchunked_keysUnsampled_mergeField protoPrefixStep_chunked_keysUnsampled_mergeField protoPrefixStep_unchunked_noHeaderReceived_mergeField
  protoPrefixStep_chunked_noHeaderReceived_mergeField protoPrefixStep_unchunked_ct2Sent_mergeField protoPrefixStep_chunked_ct2Sampled_mergeField protoPrefixStep_chunked_ct1Received_mergeField protoPrefixStep_chunked_ekSentCt1Received_mergeField protoPrefixStep_chunked_ct1Acknowledged_mergeField protoPrefixStep_chunked_ct1Sampled_mergeField
  protoPrefixStep_unchunked_ekSentCt1Received_mergeField protoPrefixStep_unchunked_ct1Sent_mergeField)
open LibsignalBinary.Proofs.Wire.Prost (ProstStackEntry)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn ProtoAuthenticatorOwn ProtoPolyEncoderOwn ProtoPolyDecoderOwn extProstDecodeErrorFromSym extProstDecodeErrorPushSym)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (nicheMinus2Word OptProtoAuthenticatorOwn PolynomialEncoderPBOwn OptPolyEncoderPBOwn PolynomialDecoderPBOwn OptPolyDecoderPBOwn UnchunkedEkSentPBOwn OptUnchunkedEkSentPBOwn ChunkedHeaderSentPBOwn UnchunkedCt1SentEkReceivedPBOwn OptUnchunkedCt1SentEkReceivedPBOwn ChunkedEkReceivedCt1SampledPBOwn UnchunkedHeaderSentPBOwn
  OptUnchunkedHeaderSentPBOwn ChunkedKeysSampledPBOwn UnchunkedHeaderReceivedPBOwn OptUnchunkedHeaderReceivedPBOwn ChunkedHeaderReceivedPBOwn UnchunkedKeysUnsampledPBOwn OptUnchunkedKeysUnsampledPBOwn ChunkedKeysUnsampledPBOwn UnchunkedNoHeaderReceivedPBOwn OptUnchunkedNoHeaderReceivedPBOwn ChunkedNoHeaderReceivedPBOwn UnchunkedCt2SentPBOwn OptUnchunkedCt2SentPBOwn
  ChunkedCt2SampledPBOwn UnchunkedEkSentCt1ReceivedPBOwn OptUnchunkedEkSentCt1ReceivedPBOwn UnchunkedCt1SentPBOwn OptUnchunkedCt1SentPBOwn ChunkedCt1ReceivedPBOwn ChunkedEkSentCt1ReceivedPBOwn ChunkedCt1AcknowledgedPBOwn ChunkedCt1SampledPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn ProstDecodeErrOwn ProstKindNonOwning)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (decodeVarintAtom skipFieldAtom bytesMergeAtom mergeAuthenticatorAtom mergePolyDecoderAtom mergePolyEncoderAtom mergeUnchunkedEkSentCt1ReceivedAtom mergeUnchunkedCt1SentAtom mergeChunkedHeaderSentAtom mergeChunkedEkRecvCt1SampledAtom mergeChunkedKeysSampledAtom mergeChunkedHeaderReceivedAtom mergeChunkedKeysUnsampledAtom
  mergeChunkedNoHeaderReceivedAtom mergeChunkedCt2SampledAtom mergeChunkedCt1ReceivedAtom mergeChunkedEkSentCt1ReceivedAtom mergeChunkedCt1AcknowledgedAtom mergeChunkedCt1SampledAtom decodeVarint_suffix skipField_suffix mergeBytes_suffix mergeMessage_suffix decodeKey_err_of_hi32 decodeKey_err_of_wt_ge6 decodeKey_err_of_zero_tag decodeKey_ok_of_checks ProstSubCursorOwn
  prostSubCursorOwn_init prostErrStepPhys prostErrStepSlots prostDecodeErrOwn_mono mergePhysNeed mergeSlotsNeed)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (AtomNoVeneers veneerAt_of_all LoopBudget mergeMessage_of_bin_none mergeMessage_of_bin_some prostSubCursorOwn_finish_ok prostSubCursorOwn_forget_slice prostErrFromUninitSpec prostErrPushWrapSpec subDecodeVarintSpec subSkipFieldSpec)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLoop (mergeUint64_ne mergeUint64_err mergeUint64_ok mergeOptMessage_err mergeOptMessage_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch (authenticatorCallOffs merge_authenticator_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyEnc (polyEncoderCallOffs polyEnc_mergeMessage_pts_polys_le merge_polynomial_encoder_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyDec (polyDecoderCallOffs polyDec_mergeMessage_pts_le merge_polynomial_decoder_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (optEncMax optDecMax)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeMsgCanon mergeLoopCanon mergeLoopCanon_fuel mergeLoopCanon_to_bin msgPhysNeedU msgSlotsNeedU LoopBudgetU prostMessageMergeUnifiedSpec subBytesMergeUnifiedSpec subMessageMergeUnifiedSpec MaybeZeroCapByteVecOwn maybeZeroCapByteVec_of_words maybeZeroCapByteVec_open MaybeExactNestedByteVecOwn AuthFlexOwn
  PolyEncFlexOwn PolyDecFlexOwn UcEkSentCt1RecvFlexOwn UcCt1SentFlexOwn bytesCostP bytesCostS SpqrProtoCodecDepsU err_from_uninit_u_ok err_push_wrap_u_ok sub_decode_varint_u_ok sub_skip_field_u_ok sub_bytes_merge_u_ok sub_message_merge_u_ok loopBudgetU_has_step_lin loopU_err_of_eof loopU_exit_ok loopU_err_of_dk loopU_err_of_field loopU_ok_of_field loopU_step_not_canon
  loopBudgetU_decode_varint_ok_or_lin)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs ( stackNeedU_varint_le stackNeedU_bytes_le stackNeedU_sub_le loopBudgetU_varint_le entry_dv_ok_or_lin maybeExactNestedByteVec_open UcEkSentFlexOwn ucEkSentFlexOwn_to_own UcCt1SentEkRecvFlexOwn ucCt1SentEkRecvFlexOwn_to_own UcHdrSentFlexOwn ucHdrSentFlexOwn_to_own UcHdrRecvFlexOwn ucHdrRecvFlexOwn_to_own authStepCanon
  polyEncStepCanon polyDecStepCanon ucEkSentStepCanon chunkedHSStepCanon ucCt1SentEkRecvStepCanon chunkedERCSStepCanon ucHeaderSentStepCanon chunkedKSStepCanon ucHeaderRecvStepCanon chunkedHRStepCanon ucKeysUnsampledStepCanon chunkedKUStepCanon ucNoHeaderRecvStepCanon chunkedNHRStepCanon ucCt2SentStepCanon chunkedC2SStepCanon ucEkSentCt1RecvStepCanon ucCt1SentStepCanon
  chunkedCRStepCanon chunkedESCRStepCanon chunkedCAStepCanon chunkedCSStepCanon)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3FlexInit (sub_msg_need_le_u sub_msg_ok_loopU maybeExactNestedByteVec_of_empty_hdr)
open LibsignalBinary.Proofs.Spqr.AutoProtoChunkedEngine ( unchunkedEkSentCt1ReceivedCallOffs unchunkedCt1SentCallOffs chunkedHeaderSentCallOffs chunkedEkRecvCt1SampledCallOffs chunkedKeysSampledCallOffs chunkedHeaderReceivedCallOffs chunkedKeysUnsampledCallOffs chunkedNoHeaderReceivedCallOffs chunkedCt2SampledCallOffs chunkedCt1ReceivedCallOffs chunkedEkSentCt1ReceivedCallOffs
  chunkedCt1AcknowledgedCallOffs chunkedCt1SampledCallOffs)
open LibsignalBinary.Generated.Spqr ( cst16_off0Atom cst16_off10Atom cst16_off20Atom cst16_off30Atom cst16_off40Atom cst16_off50Atom cst16_off60Atom cst16_off70Atom cst8_off48Atom)

/-! ## 1. Shared Pure, Memory, Niche-Init, Callee-Spec, & Budget Helpers -/
theorem bv64_add_nat_add (p : BitVec 64) (a b : Nat) : (p + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
theorem add_bnd_v5 {p : BitVec 64} {off sz : Nat} (h : p.toNat + (off + sz) ≤ 2 ^ 64) : (p + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  by_cases hsz : sz = 0; { subst hsz; exact Nat.le_of_lt (BitVec.isLt _) }
  have hadd : (p + BitVec.ofNat 64 off).toNat = p.toNat + off := (by rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]); omega
theorem uninit_split_at (p : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64) : ptsToUninit p (m + n) = (ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n) := ptsToUninit_split p m n h
theorem uninit_rejoin_at (p : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64) : (ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n) ⊢ ptsToUninit p (m + n) := Entails.of_eq (ptsToUninit_split p m n h).symm
theorem uninit_split_8 (p : BitVec 64) (total : Nat) (h8 : 8 ≤ total) (h64 : total ≤ 2 ^ 64) : ptsToUninit p total = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) (total - 8)) := by
  have h := ptsToUninit_split p 8 (total - 8) (by omega)
  rwa [show 8 + (total - 8) = total by omega] at h
theorem uninit_48_for_err10_w16 (p : BitVec 64) : ptsToUninit p 48 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 2 ∗ ptsToUninit (p + 10#64) 38) := by rw [uninit_split_at p 10 38 (by decide), uninit_split_at p 8 2 (by decide), AtomSep.sepConj_assoc]
theorem uninit_48_for_err16 (p : BitVec 64) : ptsToUninit p 48 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 32) := by rw [uninit_split_at p 16 32 (by decide), uninit_split_at p 8 8 (by decide), AtomSep.sepConj_assoc]
theorem uninit_48_split_10_w8 (p : BitVec 64) : ptsToUninit p 48 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 1 ∗ ptsToUninit (p + 9#64) 1 ∗ ptsToUninit (p + 10#64) 38) := by rw [uninit_split_at p 10 38 (by decide), uninit_split_at p 9 1 (by decide), uninit_split_at p 8 1 (by decide)]; simp only [AtomSep.sepConj_assoc]
theorem ptsTo_zero128_split (p : BitVec 64) : ptsTo p .full (leBytes128 0#128) = (ptsTo p .full (leBytes64 0#64) ∗ ptsTo (p + 8#64) .full (leBytes64 0#64)) := by
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := leBytes64 0#64) (by decide)
  rw [show leBytes64 0#64 ++ leBytes64 0#64 = leBytes128 0#128 by decide, length_leBytes64] at h; exact h
theorem leBytes16_insert8_2 (b0 : BitVec 8) : leBytes16 (bvInsertBits 8 8 (BitVec.zeroExtend 16 b0) 2#16) = [b0, 2#8] := by simp only [leBytes16, bvInsertBits, List.cons.injEq, and_true]; constructor <;> bv_solve
theorem ptsTo_encodeLE_w16_insert8_2 (p : BitVec 64) (b0 : BitVec 8) : ptsTo p .full (Val.encodeLE .w16 (.int .w16 (bvInsertBits 8 8 (BitVec.zeroExtend 16 b0) 2#16))) ⊢ ptsTo p .full [b0, 2#8] := Entails.of_eq (congrArg (ptsTo p .full) (leBytes16_insert8_2 b0))
theorem ptsTo_wt_err10 (p : BitVec 64) (w : BitVec 8) : (ptsTo p .full (Val.encodeLE .w64 (.int .w64 0x8000000000000006#64)) ∗ ptsTo (p + 8#64) .full (Val.encodeLE .w16 (.int .w16 (bvInsertBits 8 8 (BitVec.zeroExtend 16 w) 2#16)))) ⊢ ptsTo p .full (leBytes64 0x8000000000000006#64 ++ [w, 2#8]) := by
  dsimp only [Val.encodeLE, Val.asInt]; have h2 := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 0x8000000000000006#64) (bs2 := [w, 2#8]) (by simp); rw [length_leBytes64] at h2; ipm enter as [h64, h16]; ipm have h2b consuming h16 by (ptsTo_encodeLE_w16_insert8_2 (p + 8#64) w); ipm goal apply by (Entails.of_eq h2.symm); ipm frame
theorem ptsTo_epoch_err10 (p : BitVec 64) (w : BitVec 8) : (ptsTo p .full (leBytes64 0x8000000000000006#64) ∗ ptsTo (p + 8#64) .full [w] ∗ ptsTo (p + 9#64) .full [0#8]) ⊢ ptsTo p .full (leBytes64 0x8000000000000006#64 ++ [w, 0#8]) := by
  have h1 := ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := [w]) (bs2 := [0#8]) (by simp)
  rw [show (p + 8#64) + BitVec.ofNat 64 [w].length = p + 9#64 by rw [BitVec.add_assoc]; rfl] at h1
  have h2 := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 0x8000000000000006#64) (bs2 := [w, 0#8]) (by simp); rw [length_leBytes64] at h2
  ipm enter as [h0, hw, hz]; ipm have hwz consuming [hw, hz] by (Entails.of_eq h1.symm)
  ipm goal apply by (Entails.of_eq h2.symm); ipm frame
theorem ptsTo_badwt_err16 (p w : BitVec 64) : (ptsTo p .full (leBytes64 0x8000000000000003#64) ∗ ptsTo (p + 8#64) .full (leBytes64 w)) ⊢ ptsTo p .full (leBytes64 0x8000000000000003#64 ++ leBytes64 w) := by
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 0x8000000000000003#64) (bs2 := leBytes64 w) (by simp); rw [length_leBytes64] at h; exact Entails.of_eq h.symm
theorem bv64_add_ofInt_zero (x : BitVec 64) : x + BitVec.ofInt 64 0 = x := BitVec.add_zero x
theorem bv64_sub_ofInt_zero (x : BitVec 64) : x - BitVec.ofInt 64 0 = x := BitVec.sub_zero x
theorem wpOps_head_addr_eq {A : ProofLib.V4.V4Arch SepProp} {lm : ProofLib.V4.LeakModel} {ext : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop} {ops : List ProofLib.V4.Op} {a1 a2 : BitVec 64} {rest : List Val} {k : List Val → SepProp} {P : SepProp} (heq : a1 = a2)
    (h : P ⊢ ProofLib.V4.wpOps A lm ext cfg ab onExit ops (.int .w64 a2 :: rest) k) : P ⊢ ProofLib.V4.wpOps A lm ext cfg ab onExit ops (.int .w64 a1 :: rest) k := heq ▸ h
theorem fnSpecAt_addr_eq {onExit : ProcessOutcome → Prop} {ctx : SepProp} {a1 a2 : BitVec 64} {spec : AtomSep.ABI.V2.CallSpec} (heq : a1 = a2) (h : ctx ⊢ FnSpecAt onExit a1 spec) : ctx ⊢ FnSpecAt onExit a2 spec := heq ▸ h
theorem wpBlockTerm_args_eq {A : ProofLib.V4.V4Arch SepProp} {lm : ProofLib.V4.LeakModel} {ext : A.EnvCtx} {cfg : A.CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp} {onExit : ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop} {blk : BlockId} {args1 args2 : List Val} {P : SepProp} (heq : args1 = args2)
    (h : P ⊢ ProofLib.V4.wpBlockTerm A lm ext cfg fn ab post tailPost onExit blk args2) : P ⊢ ProofLib.V4.wpBlockTerm A lm ext cfg fn ab post tailPost onExit blk args1 := heq ▸ h
theorem stackNeedU_lin_base_le {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp} (deps : SpqrProtoCodecDepsU onExit pl ctx .linear heap block) (lvl canonStk frame : Nat) (hframe : frame ≤ 160 + 256 * lvl) : deps.baseCalleeStack ≤ deps.stackNeedU lvl canonStk - frame := by
  dsimp only [SpqrProtoCodecDepsU.stackNeedU]
  have hge : 160 + 256 * lvl + deps.baseCalleeStack ≤ deps.levelStackNeed lvl := by
    clear hframe; induction lvl with
    | zero => dsimp only [SpqrProtoCodecDepsU.levelStackNeed]; omega
    | succ k ih => dsimp only [SpqrProtoCodecDepsU.levelStackNeed]; omega
  omega
theorem ptsTo_u64_to_uninit (p w : BitVec 64) : ptsTo p .full (leBytes64 w) ⊢ |==> ptsToUninit p 8 := by have h := ptsTo_uninit_of_full p (leBytes64 w); rwa [length_leBytes64] at h
theorem ptsToU64_to_uninit (p w : BitVec 64) : ptsToU64 p .full w ⊢ |==> ptsToUninit p 8 := ptsTo_u64_to_uninit p w
theorem ptsTo_nil_intro (p : BitVec 64) : emp ⊢ ptsTo p .full [] := by rw [AtomSep.ptsTo_nil]; exact Entails.rfl
theorem pm_errKind_tail_ok (k : Nat) (hk : k < 11) (tailBs : List (BitVec 8)) (ht : tailBs.length ≤ 40) : let init := leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) ++ tailBs
    init.length ≤ 48 ∧ 8 ≤ init.length ∧ (∃ k' : Nat, k' < 11 ∧ init.take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k')) :=
  ⟨by simp; omega, by simp, ⟨k, hk, by rw [List.take_left' (by simp)]⟩⟩
theorem pm_err_ptr_ne_zero (block : BitVec 64 → Nat → SepProp) (errPtr : BitVec 64) (k : Nat) : ProstDecodeErrOwn block errPtr k ⊢ (⌜errPtr ≠ 0#64⌝ ∗ ProstDecodeErrOwn block errPtr k) := by
  ipm enter as h; unfold ProstDecodeErrOwn; ipm have ⟨pure kb, pure sc, pure es, pure hp, hinner⟩ from hyp h; ipm goal split; { exact hp.1 }; ipm goal exists kb, sc, es; ipm goal split; { exact hp }; ipm frame
theorem pm_wt_ne2_of_tr32 {wt : WireType} {wtVal : BitVec 64} (hwt : wtVal.truncate 8 = wt.toU32.truncate 8) (hne : (wtVal.truncate 32 &&& 0xff#32) ≠ 2#32) : wt ≠ .lengthDelimited := by
  intro heq; subst heq; apply hne; have h8 : wtVal.truncate 8 = 2#8 := by simpa [WireType.toU32] using hwt
  bv_solve
theorem pm_wt_eq2_of_tr32 {wt : WireType} {wtVal : BitVec 64} (hwt : wtVal.truncate 8 = wt.toU32.truncate 8) (heq : (wtVal.truncate 32 &&& 0xff#32) = 2#32) : wt = .lengthDelimited := by
  have h8 : wt.toU32.truncate 8 = 2#8 := by rw [← hwt]; bv_solve
  cases wt <;> simp [WireType.toU32] at h8 ⊢
theorem pm_add1_ne0_of_cap {cap : Nat} (hcap : cap < 2 ^ 63) : BitVec.ofNat 64 cap + 1#64 ≠ 0#64 := by intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
theorem pm_sub_len_eq {n : Nat} {m : BitVec 64} (hn : n < 2 ^ 64) (hle : m.toNat ≤ n) : BitVec.ofNat 64 n - m = BitVec.ofNat 64 (n - m.toNat) := by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; have hm := m.isLt; omega
theorem pm_tr32_zext64_eq (x : BitVec 32) : (BitVec.zeroExtend 64 x).truncate 32 = x := by bv_omega
theorem pm_zext64_tr32_and7 (x : BitVec 64) : BitVec.zeroExtend 64 ((x &&& 7#64).truncate 32) = x &&& 7#64 := by have hlt : (x &&& 7#64).toNat < 8 := (by rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)); apply BitVec.eq_of_toNat_eq; simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]; omega
theorem pm_and7_lt6_of_tr8 (x : BitVec 64) (w : WireType) (h : w.toU32.truncate 8 = (x &&& 7#64).truncate 8) : (x &&& 7#64).toNat < 6 := by
  have hlt : (x &&& 7#64).toNat < 8 := (by rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)); have h8 : (w.toU32.truncate 8).toNat = ((x &&& 7#64).truncate 8).toNat := congrArg BitVec.toNat h; simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth] at h8
  cases w <;> (simp only [WireType.toU32, BitVec.toNat_ofNat] at h8; omega)
theorem pm_le_of_ule {n m : Nat} (hn : n < 2 ^ 64) (hm : m < 2 ^ 64) (h : BitVec.ule (BitVec.ofNat 64 n) (BitVec.ofNat 64 m) = true) : n ≤ m := by simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_true_eq] at h; omega
theorem pm_gt_of_not_ule {n m : Nat} (hn : n < 2 ^ 64) (hm : m < 2 ^ 64) (h : BitVec.ule (BitVec.ofNat 64 n) (BitVec.ofNat 64 m) = false) : m < n := by simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_false_iff_not] at h; omega
theorem pm_eq_of_beq64 {n m : Nat} (hn : n < 2 ^ 64) (hm : m < 2 ^ 64) (h : (BitVec.ofNat 64 n == BitVec.ofNat 64 m) = true) : n = m := by have := congrArg BitVec.toNat (eq_of_beq h); simp only [BitVec.toNat_ofNat] at this; omega
theorem pm_ne_of_not_beq64 {n m : Nat} (_hn : n < 2 ^ 64) (_hm : m < 2 ^ 64) (h : (BitVec.ofNat 64 n == BitVec.ofNat 64 m) = false) : n ≠ m := by intro heq; subst heq; simp at h
theorem pm_le_of_uge {n : Nat} {m : BitVec 64} (hn : n < 2 ^ 64) (h : BitVec.ule m (BitVec.ofNat 64 n) = true) : m.toNat ≤ n := by simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_true_eq] at h; omega
theorem pm_lt_of_not_uge {n : Nat} {m : BitVec 64} (hn : n < 2 ^ 64) (h : BitVec.ule m (BitVec.ofNat 64 n) = false) : n < m.toNat := by simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_false_iff_not] at h; omega
theorem pm_lt_of_ult {n : Nat} {m : BitVec 64} (hn : n < 2 ^ 64) (h : BitVec.ult (BitVec.ofNat 64 n) m = true) : n < m.toNat := by simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at h; omega
theorem pm_le_of_not_ult {n : Nat} {m : BitVec 64} (hn : n < 2 ^ 64) (h : BitVec.ult (BitVec.ofNat 64 n) m = false) : m.toNat ≤ n := by simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at h; omega
theorem pm_tag_sle_2_le (k : BitVec 64) (_hhi : k >>> 32 = 0#64) (h : BitVec.sle ((k.truncate 32) >>> 3) 2#32 = true) : ((k.truncate 32) >>> 3).toNat ≤ 2 := by bv_solve
theorem pm_tag_not_sle_2_gt (k : BitVec 64) (_hhi : k >>> 32 = 0#64) (h : BitVec.sle ((k.truncate 32) >>> 3) 2#32 = false) : 2 < ((k.truncate 32) >>> 3).toNat := by bv_solve
theorem pm_tag_sgt_2_gt (k : BitVec 64) (_hhi : k >>> 32 = 0#64) (h : BitVec.slt 2#32 ((k.truncate 32) >>> 3) = true) : 2 < ((k.truncate 32) >>> 3).toNat := by bv_solve
theorem pm_tag_not_sgt_2_le (k : BitVec 64) (_hhi : k >>> 32 = 0#64) (h : BitVec.slt 2#32 ((k.truncate 32) >>> 3) = false) : ((k.truncate 32) >>> 3).toNat ≤ 2 := by bv_solve
theorem decodeKey_suffix {bs bs' : List (BitVec 8)} {tag : BitVec 32} {wt : WireType} (h : decodeKey bs = .ok ((tag, wt), bs')) : bs'.length < bs.length ∧ bs' = bs.drop (bs.length - bs'.length) := by
  refine ⟨decodeKey_length_lt h, ?_⟩
  unfold decodeKey at h
  rcases hdv : decodeVarint bs with _ | ⟨v, r⟩
  · simp [hdv, Bind.bind, Except.bind] at h
  · simp only [hdv, Bind.bind, Except.bind] at h
    split at h; · cases h
    split at h
    · split at h
      · cases h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩; exact (decodeVarint_suffix hdv).2
    · cases h
theorem atomVeneersLoaded_of_atomNoVeneers {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {offs : List Nat} (hven : AtomNoVeneers pl atom.id offs) (hall : (atom.relocs.all fun r => !(r.kind == .call26 || r.kind == .jump26) || offs.contains r.offset) = true) : ctx ⊢ AtomVeneersLoaded atom pl := by
  refine Entails.trans (by ipm enter as pers _h; ipm goal pure : ctx ⊢ emp)
    (atomVeneersLoaded_of_relocs fun r hr hkind => ?_)
  have hall' := List.all_eq_true.mp hall r hr
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
    rcases hkind with h1 | h2
    · simp [h1]
    · simp [h2]
  simp only [hk, Bool.not_true, Bool.false_or, List.contains_eq_mem, decide_eq_true_eq] at hall'; exact veneerAt_of_all hven hall'

/-! ### 1.1 Niche-Init, Open-Cap, & V5-Store Helpers -/
@[expose] def cst16NicheBytes : List (BitVec 8) := leBytes64 0#64 ++ leBytes64 vecNoneNicheWord
@[expose] def cst16Word : BitVec 128 := word128OfBytesLE cst16NicheBytes 0
theorem leBytes128_cst16NicheBytes : leBytes128 (word128OfBytesLE cst16NicheBytes 0) = cst16NicheBytes := by decide +kernel
theorem ro_cst16_ptsTo (atom : ObjDataAtom) (pl : LinkPlacement) (hnorel : atom.relocs = [] := by decide) (hlen : atom.bytes.length = atom.size := by decide)
    (hsz : 16 ≤ atom.size := by decide) (hbytes : atom.bytes = cst16NicheBytes := by decide) :
    RODataAtomLoaded atom pl ⊢ ptsTo (pl.atomAddr atom.id) .discarded (leBytes128 cst16Word) := by
  have h := AtomSep.ObjLink.RODataAtomLoaded.to_ptsTo_slice (atom := atom) (pl := pl) (off := 0) (len := 16) hnorel hlen (by omega); have htake : (cst16NicheBytes.drop 0).take 16 = cst16NicheBytes := (by decide); rw [show cst16Word = word128OfBytesLE cst16NicheBytes 0 from rfl, leBytes128_cst16NicheBytes]; simpa only [BitVec.add_zero, hbytes, htake] using h
theorem ptsTo_16_to_uninit (p : BitVec 64) (w : BitVec 128) : ptsTo p .full (leBytes128 w) ⊢ |==> ptsToUninit p 16 := by have h := ptsTo_uninit_of_full p (leBytes128 w); rwa [length_leBytes128] at h
theorem dv_ok_or_lin_of_canon {mode : BudgetMode} {r : List (BitVec 8)} (h : mode = .canon → (decodeVarint r).isOk = true) : mode = .linear ∨ ∃ v r', decodeVarint r = .ok (v, r') := by
  cases mode with
  | linear => exact Or.inl rfl
  | canon =>
    have hok := h rfl; cases hdv : decodeVarint r with
    | ok p => exact Or.inr ⟨p.1, p.2, rfl⟩
    | error e => simp [hdv, Except.isOk, Except.toBool] at hok
theorem sub_msg_err_rem {M SubM : Type} {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))} {subMf : SubM → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (SubM × List (BitVec 8))} {C E k k_sub pa curPhys pa' limit depth depth' : Nat} {m0 curM : M} {subInit : SubM} {bs0 cur rest : List (BitVec 8)}
    {tag : BitVec 32} {wt_f : WireType} {esub : DecodeErr} (hk : k_sub < k) (hgt : limit < cur.length) (hdk : decodeKey cur = .ok ((tag, wt_f), rest)) (hsub : mergeMessage subMf wt_f subInit rest depth' = .error esub) (herr_f : mf curM tag wt_f rest depth' = .error esub) (hpa_sub : curPhys - mergePhysNeed subMf C E k_sub wt_f subInit rest depth' ≤ pa')
    (hb : LoopBudget mf C E k pa m0 bs0 depth curM cur limit depth' curPhys) : E ≤ pa' ∧ pa - mergePhysNeed mf C E k .lengthDelimited m0 bs0 depth ≤ pa' - E := by
  have hstep := LibsignalBinary.Proofs.Spqr.ProtoMergeStep.loopBudget_step_err hgt hdk herr_f hb; have hneed_sub : mergePhysNeed subMf C E k_sub wt_f subInit rest depth' = C * rest.length + (k_sub + 1) * E := (by unfold mergePhysNeed; rw [hsub]); rw [hneed_sub] at hpa_sub
  have hkE : (k_sub + 1) * E + E ≤ (k + 1) * E := by
    calc (k_sub + 1) * E + E = (k_sub + 2) * E := (Nat.succ_mul (k_sub + 1) E).symm
      _ ≤ (k + 1) * E := Nat.mul_le_mul_right E (by omega)
  omega
@[expose] def SpqrByteVecCapRest (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) (bufPtr : BitVec 64) : SepProp := ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗ ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
  (if cap = 0 then emp else ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap)
theorem spqrByteVecOwn_open (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64) (bs : List (BitVec 8)) : SpqrByteVecOwn block hdrPtr .full bs ⊢ ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64, ⌜cap < 2 ^ 63⌝ ∗ ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ SpqrByteVecCapRest block hdrPtr bs cap bufPtr := by
  unfold SpqrByteVecOwn SpqrByteVecCapRest; ipm enter as [exists cap, [exists bufPtr, [pure hp, hc, hp', hl, hr]]]
  ipm goal exists cap, bufPtr; ipm goal split; · exact hp.2.2.1
  ipm frame [hc]; ipm goal split; · exact ⟨hp.1, hp.2.1, hp.2.2.2.1, hp.2.2.2.2⟩
  ipm frame [hp', hl]; by_cases h0 : cap = 0 <;> simp only [h0, ite_true, ite_false] <;> ipm frame
theorem spqrByteVecOwn_close (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) (bufPtr : BitVec 64) (hcap : cap < 2 ^ 63) : (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ SpqrByteVecCapRest block hdrPtr bs cap bufPtr) ⊢ SpqrByteVecOwn block hdrPtr .full bs := by
  unfold SpqrByteVecOwn SpqrByteVecCapRest; ipm enter as [hc, [pure hp, hp', hl, hr]]
  ipm goal exists cap, bufPtr; ipm goal split; · exact ⟨hp.1, hp.2.1, hcap, hp.2.2.1, hp.2.2.2⟩
  ipm frame [hc, hp', hl]; by_cases h0 : cap = 0 <;> simp only [h0, ite_true, ite_false] <;> ipm frame
theorem polyEncPBOwn_open_cap (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (e : PolynomialEncoder) : PolynomialEncoderPBOwn block ptr .full e ⊢ ∃ₛ cap : Nat, ∃ₛ R : SepProp, ⌜cap < 2 ^ 63 ∧ ((ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ R) ⊢ PolynomialEncoderPBOwn block ptr .full e)⌝ ∗ ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ R := by
  rw [← AutoArm64W1S3Base.polyEncFlexOwn_false]; unfold PolyEncFlexOwn; ipm enter as [exists pad, [pure hp, hpts, hpol, hidx, hpad]]
  ipm have [exists cap, [exists bp, [pure hcp, hcap, hbp, hlen, hrest]]] consuming hpts by
    maybeExactNestedByteVec_open false block ptr (pbToProtoPolyEncoder e).pts
  ipm goal exists cap, (ptsToU64 (ptr + 8#64) .full bp ∗ ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 (pbToProtoPolyEncoder e).pts.length) ∗ (if cap = 0 then emp else LibsignalBinary.Proofs.Spqr.Defs.SpqrByteVecSliceOwn block bp .full (pbToProtoPolyEncoder e).pts ∗ (if (Dfrac.full : Dfrac) = .full then
        ptsToUninit (bp + BitVec.ofNat 64 ((pbToProtoPolyEncoder e).pts.length * 24))
          ((cap - (pbToProtoPolyEncoder e).pts.length) * 24) ∗ block bp (cap * 24) else emp)) ∗
    MaybeExactNestedByteVecOwn false block (ptr + 0x18#64) (pbToProtoPolyEncoder e).polys ∗
    ptsToU32 (ptr + 0x30#64) .full (pbToProtoPolyEncoder e).idx ∗ ptsTo (ptr + 0x34#64) .full pad)
  ipm goal split
  · refine ⟨by omega, ?_⟩
    ipm enter as [hc, [hb, [hl, [hr, [hpol', [hidx', hpad']]]]]]
    ipm goal exists pad; ipm goal split; · exact hp
    ipm goal split right [hpol', hidx', hpad']
    · unfold AutoArm64W1S3Base.MaybeExactNestedByteVecOwn; simp only [Bool.false_eq_true, ↓reduceIte]; unfold LibsignalBinary.Proofs.Spqr.Defs.SpqrNestedByteVecOwn
      ipm goal exists cap, bp; ipm goal split; · exact hcp.2
      ipm frame
    · ipm frame
  · ipm frame
theorem polyDecPBOwn_open_cap (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (d : PolynomialDecoder) : PolynomialDecoderPBOwn block ptr .full d ⊢ ∃ₛ cap : Nat, ∃ₛ R : SepProp, ⌜cap < 2 ^ 63 ∧ ((ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ R) ⊢ PolynomialDecoderPBOwn block ptr .full d)⌝ ∗ ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ R := by
  rw [← AutoArm64W1S3Base.polyDecFlexOwn_false]; unfold PolyDecFlexOwn; ipm enter as [exists pad, [pure hp, hpts, hpn, hpol, hcomp, hpad]]
  ipm have [exists cap, [exists bp, [pure hcp, hcap, hbp, hlen, hrest]]] consuming hpts by
    maybeExactNestedByteVec_open false block ptr (pbToProtoPolyDecoder d).pts
  ipm goal exists cap, (ptsToU64 (ptr + 8#64) .full bp ∗ ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 (pbToProtoPolyDecoder d).pts.length) ∗ (if cap = 0 then emp else LibsignalBinary.Proofs.Spqr.Defs.SpqrByteVecSliceOwn block bp .full (pbToProtoPolyDecoder d).pts ∗ (if (Dfrac.full : Dfrac) = .full then
        ptsToUninit (bp + BitVec.ofNat 64 ((pbToProtoPolyDecoder d).pts.length * 24))
          ((cap - (pbToProtoPolyDecoder d).pts.length) * 24) ∗ block bp (cap * 24) else emp)) ∗
    ptsToU32 (ptr + 0x18#64) .full (pbToProtoPolyDecoder d).ptsNeeded ∗
    ptsToU32 (ptr + 0x1c#64) .full (pbToProtoPolyDecoder d).polys ∗
    ptsToU8 (ptr + 0x20#64) .full (if (pbToProtoPolyDecoder d).isComplete then 1#8 else 0#8) ∗
    ptsTo (ptr + 0x21#64) .full pad)
  ipm goal split
  · refine ⟨by omega, ?_⟩
    ipm enter as [hc, [hb, [hl, [hr, [hpn', [hpol', [hcomp', hpad']]]]]]]
    ipm goal exists pad; ipm goal split; · exact hp
    ipm goal split right [hpn', hpol', hcomp', hpad']
    · unfold AutoArm64W1S3Base.MaybeExactNestedByteVecOwn; simp only [Bool.false_eq_true, ↓reduceIte]; unfold LibsignalBinary.Proofs.Spqr.Defs.SpqrNestedByteVecOwn
      ipm goal exists cap, bp; ipm goal split; · exact hcp.2
      ipm frame
    · ipm frame
  · ipm frame
theorem ptsTo_split_at (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (k : Nat) (hk : k ≤ bs.length) (hl : bs.length ≤ 2 ^ 64 := by omega) :
    ptsTo p dq bs = (ptsTo p dq (bs.take k) ∗ ptsTo (p + BitVec.ofNat 64 k) dq (bs.drop k)) := by
  have h := ptsTo_append (addr := p) (dq := dq) (bs1 := bs.take k) (bs2 := bs.drop k)
    (by rw [List.length_take, List.length_drop]; omega)
  rwa [List.take_append_drop, List.length_take, Nat.min_eq_left hk] at h
theorem tail_uc_split_core (p : BitVec 64) (tail : List (BitVec 8)) (preLen : Nat) (ht : tail.length = preLen + 48) (hp : preLen + 48 ≤ 2 ^ 64 := by omega) :
    ptsTo (p + 8#64) .full tail ⊢
      |==> (ptsToUninit (p + 8#64) preLen ∗ ptsTo (p + BitVec.ofNat 64 (8 + preLen)) .full ((tail.drop preLen).take 40) ∗ ptsToUninit (p + BitVec.ofNat 64 (48 + preLen)) 8) := by
  have h1 := ptsTo_split_at (p + 8#64) .full tail preLen (by omega) (by omega); rw [bv64_add_nat_add] at h1; have h2 := ptsTo_split_at (p + BitVec.ofNat 64 (8 + preLen)) .full (tail.drop preLen) 40 (by simp [ht]) (by simp [ht])
  rw [bv64_add_nat_add, show 8 + preLen + 40 = 48 + preLen by omega] at h2
  have hu1 : ptsTo (p + 8#64) .full (tail.take preLen) ⊢ |==> ptsToUninit (p + 8#64) preLen := by have h := ptsTo_uninit_of_full (p + 8#64) (tail.take preLen); rwa [List.length_take, ht, Nat.min_eq_left (by omega)] at h
  have hu8 : ptsTo (p + BitVec.ofNat 64 (48 + preLen)) .full ((tail.drop preLen).drop 40) ⊢
      |==> ptsToUninit (p + BitVec.ofNat 64 (48 + preLen)) 8 := by
    have h := ptsTo_uninit_of_full (p + BitVec.ofNat 64 (48 + preLen)) ((tail.drop preLen).drop 40)
    rwa [List.length_drop, List.length_drop, ht, show preLen + 48 - preLen - 40 = 8 by omega] at h
  ipm enter as htl; ipm have [hpre, hrem] consuming htl by (Entails.of_eq h1); ipm have [ht40, hlast] consuming hrem by (Entails.of_eq h2); ipm update u1 consuming hpre by hu1; ipm update u8 consuming hlast by hu8; ipm update intro; ipm frame
theorem tail72_ucEkSent_to_uninit_v5 (p : BitVec 64) (tail : List (BitVec 8)) (ht : tail.length = 72) : ptsTo (p + 8#64) .full tail ⊢
      |==> (ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 0x10#64) 16 ∗ ptsTo (p + 0x20#64) .full ((tail.drop 24).take 40) ∗ ptsToUninit (p + 0x48#64) 8) := by
  have h := tail_uc_split_core p tail 24 ht
  rw [uninit_split_at (p + 8#64) 8 16 (by decide), show (p + 8#64) + 8#64 = p + 0x10#64 by rw [BitVec.add_assoc]; rfl] at h
  simpa only [AtomSep.sepConj_assoc] using h
theorem tail96_ucHdrSent_to_uninit_v5 (p : BitVec 64) (tail : List (BitVec 8)) (ht : tail.length = 96) : ptsTo (p + 8#64) .full tail ⊢
      |==> (ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 0x10#64) 16 ∗ ptsToUninit (p + 0x20#64) 8 ∗ ptsToUninit (p + 0x28#64) 16 ∗ ptsTo (p + 0x38#64) .full ((tail.drop 48).take 40) ∗ ptsToUninit (p + 0x60#64) 8) := by
  have h := tail_uc_split_core p tail 48 ht; have hsp : ptsToUninit (p + 8#64) 48 = (ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 0x10#64) 16 ∗ ptsToUninit (p + 0x20#64) 8 ∗ ptsToUninit (p + 0x28#64) 16) := by rw [uninit_split_at _ 32 16 (by decide), uninit_split_at _ 24 8 (by decide), uninit_split_at _ 8 16 (by decide)]; simp only [BitVec.add_assoc, AtomSep.sepConj_assoc]; rfl
  rw [hsp] at h; simpa only [AtomSep.sepConj_assoc] using h
theorem tail120_ucCt1SentEkRecv_to_uninit_v5 (p : BitVec 64) (tail : List (BitVec 8)) (ht : tail.length = 120) : ptsTo (p + 8#64) .full tail ⊢
      |==> (ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 0x10#64) 16 ∗ ptsToUninit (p + 0x20#64) 8 ∗ ptsToUninit (p + 0x28#64) 16 ∗ ptsToUninit (p + 0x38#64) 8 ∗ ptsToUninit (p + 0x40#64) 16 ∗ ptsTo (p + 0x50#64) .full ((tail.drop 72).take 40) ∗ ptsToUninit (p + 0x78#64) 8) := by
  have h := tail_uc_split_core p tail 72 ht
  have hsp : ptsToUninit (p + 8#64) 72 = (ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 0x10#64) 16 ∗ ptsToUninit (p + 0x20#64) 8 ∗ ptsToUninit (p + 0x28#64) 16 ∗ ptsToUninit (p + 0x38#64) 8 ∗ ptsToUninit (p + 0x40#64) 16) := by
    rw [uninit_split_at _ 56 16 (by decide), uninit_split_at _ 48 8 (by decide), uninit_split_at _ 32 16 (by decide), uninit_split_at _ 24 8 (by decide), uninit_split_at _ 8 16 (by decide)]; simp only [BitVec.add_assoc, AtomSep.sepConj_assoc]; rfl
  rw [hsp] at h; simpa only [AtomSep.sepConj_assoc] using h
theorem tail120_ucCt1SentEkRecv_to_uninit_v5_20_30 (p : BitVec 64) (tail : List (BitVec 8)) (ht : tail.length = 120) : ptsTo (p + 8#64) .full tail ⊢
      |==> (ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 0x10#64) 16 ∗ ptsToUninit (p + 0x20#64) 8 ∗ ptsToUninit ((p + 0x20#64) + 8#64) 16 ∗ ptsToUninit ((p + 0x30#64) + 8#64) 8 ∗ ptsToUninit (p + 0x40#64) 16 ∗ ptsTo (p + 0x50#64) .full ((tail.drop 72).take 40) ∗ ptsToUninit (p + 0x78#64) 8) := by
  have h := tail120_ucCt1SentEkRecv_to_uninit_v5 p tail ht
  rwa [show (p + 0x20#64) + 8#64 = p + 0x28#64 by rw [BitVec.add_assoc]; rfl, show (p + 0x30#64) + 8#64 = p + 0x38#64 by rw [BitVec.add_assoc]; rfl]
theorem tail48_polyEnc_to_uninit_v5 (base : BitVec 64) (off : Nat) (tail : List (BitVec 8)) (htail : tail.length = 48) : ptsTo ((base + BitVec.ofNat 64 off) + 8#64) .full tail ⊢
      |==> (ptsToUninit ((base + BitVec.ofNat 64 off) + 8#64) 8 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 16)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 32)) 8 ∗ ptsToUninit ((base + BitVec.ofNat 64 (off + 32)) + 8#64) 8 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 48)) 4 ∗ ptsTo (base + BitVec.ofNat 64 (off + 52)) .full (tail.drop 44)) := by
  have h1 := ptsTo_split_at ((base + BitVec.ofNat 64 off) + 8#64) .full tail 44 (by omega) (by omega)
  rw [show ((base + BitVec.ofNat 64 off) + 8#64) + BitVec.ofNat 64 44 = base + BitVec.ofNat 64 (off + 52) by
    rw [bv64_add_nat_add, bv64_add_nat_add]] at h1
  have hu44 : ptsTo ((base + BitVec.ofNat 64 off) + 8#64) .full (tail.take 44) ⊢
      |==> ptsToUninit ((base + BitVec.ofNat 64 off) + 8#64) 44 := by
    have h := ptsTo_uninit_of_full ((base + BitVec.ofNat 64 off) + 8#64) (tail.take 44); rwa [List.length_take, htail] at h
  have hsp : ptsToUninit ((base + BitVec.ofNat 64 off) + 8#64) 44 = (ptsToUninit ((base + BitVec.ofNat 64 off) + 8#64) 8 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 16)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 32)) 8 ∗ ptsToUninit ((base + BitVec.ofNat 64 (off + 32)) + 8#64) 8 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 48)) 4) := by
    rw [uninit_split_at _ 40 4 (by decide), uninit_split_at _ 32 8 (by decide), uninit_split_at _ 24 8 (by decide), uninit_split_at _ 8 16 (by decide)]; simp only [bv64_add_nat_add, Nat.add_assoc, AtomSep.sepConj_assoc]
  rw [hsp] at hu44; ipm enter as htl; ipm have [hpre, hpad] consuming htl by (Entails.of_eq h1)
  ipm update [u8, [u16, [u32, [u40, u48]]]] consuming hpre by hu44; ipm update intro; ipm frame
theorem tail32_polyDec_to_uninit_v5 (base : BitVec 64) (off : Nat) (tail : List (BitVec 8)) (htail : tail.length = 32) : ptsTo ((base + BitVec.ofNat 64 off) + 8#64) .full tail ⊢
      |==> (ptsToUninit ((base + BitVec.ofNat 64 off) + 8#64) 8 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 16)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 32)) 1 ∗ ptsTo (base + BitVec.ofNat 64 (off + 33)) .full (tail.drop 25)) := by
  have h1 := ptsTo_split_at ((base + BitVec.ofNat 64 off) + 8#64) .full tail 25 (by omega) (by omega)
  rw [show ((base + BitVec.ofNat 64 off) + 8#64) + BitVec.ofNat 64 25 = base + BitVec.ofNat 64 (off + 33) by
    rw [bv64_add_nat_add, bv64_add_nat_add]] at h1
  have hu25 : ptsTo ((base + BitVec.ofNat 64 off) + 8#64) .full (tail.take 25) ⊢
      |==> ptsToUninit ((base + BitVec.ofNat 64 off) + 8#64) 25 := by
    have h := ptsTo_uninit_of_full ((base + BitVec.ofNat 64 off) + 8#64) (tail.take 25); rwa [List.length_take, htail] at h
  have hsp : ptsToUninit ((base + BitVec.ofNat 64 off) + 8#64) 25 = (ptsToUninit ((base + BitVec.ofNat 64 off) + 8#64) 8 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 16)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 32)) 1) := by rw [uninit_split_at _ 24 1 (by decide), uninit_split_at _ 8 16 (by decide)]; simp only [bv64_add_nat_add, Nat.add_assoc, AtomSep.sepConj_assoc]
  rw [hsp] at hu25; ipm enter as htl; ipm have [hpre, hpad] consuming htl by (Entails.of_eq h1)
  ipm update [u8, [u16, u32]] consuming hpre by hu25; ipm update intro; ipm frame
theorem polyEncFlexOwn_of_v5_stps_off (fresh : Bool) (block : BitVec 64 → Nat → SepProp) (base : BitVec 64) (off : Nat) (pad : List (BitVec 8)) (hb : (base + BitVec.ofNat 64 off).toNat + 0x38 ≤ 2 ^ 64) (hpad : pad.length = 4) : (ptsTo (base + BitVec.ofNat 64 off) .full (leBytes64 0#64) ∗ ptsTo ((base + BitVec.ofNat 64 off) + 8#64) .full (leBytes64 8#64) ∗
    ptsTo (base + BitVec.ofNat 64 (off + 16)) .full (leBytes128 0#128) ∗ ptsTo (base + BitVec.ofNat 64 (off + 32)) .full (leBytes64 8#64) ∗ ptsTo ((base + BitVec.ofNat 64 (off + 32)) + 8#64) .full (leBytes64 0#64) ∗ ptsTo (base + BitVec.ofNat 64 (off + 48)) .full (leBytes32 0#32) ∗ ptsTo (base + BitVec.ofNat 64 (off + 52)) .full pad) ⊢
    PolyEncFlexOwn fresh block (base + BitVec.ofNat 64 off) default := by
  set p := base + BitVec.ofNat 64 off
  have hsp := ptsTo_zero128_split (p + 16#64)
  rw [show (p + 16#64) + 8#64 = p + 0x18#64 by rw [BitVec.add_assoc]; rfl] at hsp
  have h1 := maybeExactNestedByteVec_of_empty_hdr fresh block p 8#64 (by omega) (by decide) (by decide); have h2 := maybeExactNestedByteVec_of_empty_hdr fresh block (p + 0x18#64) 8#64 (add_bnd_v5 (by omega)) (by decide) (by decide)
  rw [show base + BitVec.ofNat 64 (off + 16) = p + 16#64 from (bv64_add_nat_add base off 16).symm, show base + BitVec.ofNat 64 (off + 32) = (p + 0x18#64) + 8#64 by rw [bv64_add_nat_add, bv64_add_nat_add], show ((p + 0x18#64) + 8#64) + 8#64 = (p + 0x18#64) + 16#64 by rw [BitVec.add_assoc]; rfl,
      show base + BitVec.ofNat 64 (off + 48) = p + 0x30#64 from (bv64_add_nat_add base off 48).symm,
      show base + BitVec.ofNat 64 (off + 52) = p + 0x34#64 from (bv64_add_nat_add base off 52).symm]
  unfold PolyEncFlexOwn; ipm enter as [a0, a8, a16, a32, a40, a48, apad]; ipm have [a16a, a24] consuming a16 by hsp; ipm have hv1 consuming [a0, a8, a16a] by h1; ipm have hv2 consuming [a24, a32, a40] by h2
  ipm goal exists pad; ipm goal split; · exact ⟨hb, hpad⟩
  ipm frame
theorem polyDecFlexOwn_of_v5_stps_off (fresh : Bool) (block : BitVec 64 → Nat → SepProp) (base : BitVec 64) (off : Nat) (pad : List (BitVec 8)) (hb : (base + BitVec.ofNat 64 off).toNat + 0x28 ≤ 2 ^ 64) (hpad : pad.length = 7) : (ptsTo (base + BitVec.ofNat 64 off) .full (leBytes64 0#64) ∗ ptsTo ((base + BitVec.ofNat 64 off) + 8#64) .full (leBytes64 8#64) ∗
    ptsTo (base + BitVec.ofNat 64 (off + 16)) .full (leBytes128 0#128) ∗ ptsTo (base + BitVec.ofNat 64 (off + 32)) .full [0#8] ∗ ptsTo (base + BitVec.ofNat 64 (off + 33)) .full pad) ⊢ PolyDecFlexOwn fresh block (base + BitVec.ofNat 64 off) default := by
  set p := base + BitVec.ofNat 64 off
  have hsp := ptsTo_zero128_split (p + 16#64)
  rw [show (p + 16#64) + 8#64 = p + 0x18#64 by rw [BitVec.add_assoc]; rfl] at hsp
  have hsp32 : ptsTo (p + 0x18#64) .full (leBytes64 0#64) = (ptsToU32 (p + 0x18#64) .full 0#32 ∗ ptsToU32 (p + 0x1c#64) .full 0#32) := by
    have h := ptsTo_append (addr := p + 0x18#64) (dq := .full) (bs1 := leBytes32 0#32) (bs2 := leBytes32 0#32) (by decide)
    simpa only [AtomSep.ptsToU32, show leBytes64 0#64 = leBytes32 0#32 ++ leBytes32 0#32 by decide, show (leBytes32 0#32).length = 4 by decide, show (p + 0x18#64) + 4#64 = p + 0x1c#64 by rw [BitVec.add_assoc]; rfl] using h
  have h1 := maybeExactNestedByteVec_of_empty_hdr fresh block p 8#64 (by omega) (by decide) (by decide)
  rw [show base + BitVec.ofNat 64 (off + 16) = p + 16#64 from (bv64_add_nat_add base off 16).symm, show base + BitVec.ofNat 64 (off + 32) = p + 0x20#64 from (bv64_add_nat_add base off 32).symm, show base + BitVec.ofNat 64 (off + 33) = p + 0x21#64 from (bv64_add_nat_add base off 33).symm]
  unfold PolyDecFlexOwn; ipm enter as [a0, a8, a16, a32, apad]; ipm have [a16a, a24] consuming a16 by hsp; ipm have [a24a, a28] consuming a24 by hsp32; ipm have hv1 consuming [a0, a8, a16a] by h1
  ipm goal exists pad; ipm goal split; · exact ⟨hb, hpad⟩
  ipm frame
theorem optAuth_none_of_cst16_tail40 (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (tail40 : List (BitVec 8)) (hb : p.toNat + 0x30 ≤ 2 ^ 64) (ht40 : tail40.length = 40) : (ptsTo p .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (p + 8#64) .full tail40) ⊢ OptProtoAuthenticatorOwn block p .full none := by
  dsimp only [OptProtoAuthenticatorOwn]; ipm enter as [h0, htl]; ipm goal exists tail40; ipm goal split; · exact ⟨hb, ht40⟩
  ipm frame
theorem cst16_split (p : BitVec 64) : ptsTo p .full (leBytes128 cst16Word) = (ptsTo p .full (leBytes64 0#64) ∗ ptsTo (p + 8#64) .full (leBytes64 vecNoneNicheWord)) := by
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := leBytes64 vecNoneNicheWord) (by decide); simpa only [show leBytes128 cst16Word = leBytes64 0#64 ++ leBytes64 vecNoneNicheWord from leBytes128_cst16NicheBytes, length_leBytes64] using h
theorem ucEkSentFlexOwn_of_v5_stps (fresh : Bool) (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (tail40 : List (BitVec 8)) (hb : ptr.toNat + 0x50 ≤ 2 ^ 64) (ht40 : tail40.length = 40) : (ptsTo ptr .full (leBytes64 0#64) ∗ ptsTo (ptr + 8#64) .full (leBytes64 1#64) ∗ ptsTo (ptr + 0x10#64) .full (leBytes128 cst16Word) ∗ ptsTo (ptr + 0x20#64) .full tail40 ∗
    ptsTo (ptr + 0x48#64) .full (leBytes64 0#64)) ⊢ UcEkSentFlexOwn fresh block ptr default := by
  have h10 := cst16_split (ptr + 0x10#64); rw [show (ptr + 0x10#64) + 8#64 = ptr + 0x18#64 by rw [BitVec.add_assoc]; rfl] at h10
  have hv1 := maybeZeroCapByteVec_of_words fresh block ptr 1#64 (by omega) (by decide); have ha := optAuth_none_of_cst16_tail40 block (ptr + 0x18#64) tail40 (add_bnd_v5 (by omega)) ht40
  rw [show (ptr + 0x18#64) + 8#64 = ptr + 0x20#64 by rw [BitVec.add_assoc]; rfl] at ha
  unfold UcEkSentFlexOwn; ipm enter as [a0, a8, a10, a20, a48]; ipm have [a10a, a18] consuming a10 by h10; ipm have v1 consuming [a0, a8, a10a] by hv1
  ipm have au consuming [a18, a20] by ha; ipm goal split; · exact hb
  ipm frame
theorem ucHdrRecvFlexOwn_of_v5_stps (fresh : Bool) (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (tail40 : List (BitVec 8)) (hb : ptr.toNat + 0x50 ≤ 2 ^ 64) (ht40 : tail40.length = 40) : (ptsTo ptr .full (leBytes64 0#64) ∗ ptsTo (ptr + 8#64) .full (leBytes64 1#64) ∗ ptsTo (ptr + 0x10#64) .full (leBytes128 cst16Word) ∗ ptsTo (ptr + 0x20#64) .full tail40 ∗
    ptsTo (ptr + 0x48#64) .full (leBytes64 0#64)) ⊢ UcHdrRecvFlexOwn fresh block ptr default :=
  ucEkSentFlexOwn_of_v5_stps fresh block ptr tail40 hb ht40
theorem ucEkSentCt1RecvFlexOwn_of_v5_stps (fresh : Bool) (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (tail40 : List (BitVec 8)) (hb : ptr.toNat + 0x68 ≤ 2 ^ 64) (ht40 : tail40.length = 40) : (ptsTo ptr .full (leBytes64 0#64) ∗ ptsTo (ptr + 8#64) .full (leBytes64 1#64) ∗
    ptsTo (ptr + 0x10#64) .full (leBytes128 0#128) ∗ ptsTo (ptr + 0x20#64) .full (leBytes64 1#64) ∗ ptsTo (ptr + 0x28#64) .full (leBytes128 cst16Word) ∗ ptsTo (ptr + 0x38#64) .full tail40 ∗ ptsTo (ptr + 0x60#64) .full (leBytes64 0#64)) ⊢ UcEkSentCt1RecvFlexOwn (fresh, fresh) block ptr default := by
  have h10 := ptsTo_zero128_split (ptr + 0x10#64); rw [show (ptr + 0x10#64) + 8#64 = ptr + 0x18#64 by rw [BitVec.add_assoc]; rfl] at h10
  have h28 := cst16_split (ptr + 0x28#64); rw [show (ptr + 0x28#64) + 8#64 = ptr + 0x30#64 by rw [BitVec.add_assoc]; rfl] at h28
  have hv1 := maybeZeroCapByteVec_of_words fresh block ptr 1#64 (by omega) (by decide); have hv2 := maybeZeroCapByteVec_of_words fresh block (ptr + 0x18#64) 1#64 (add_bnd_v5 (by omega)) (by decide)
  rw [show (ptr + 0x18#64) + 8#64 = ptr + 0x20#64 by rw [BitVec.add_assoc]; rfl, show (ptr + 0x18#64) + 16#64 = ptr + 0x28#64 by rw [BitVec.add_assoc]; rfl] at hv2
  have ha := optAuth_none_of_cst16_tail40 block (ptr + 0x30#64) tail40 (add_bnd_v5 (by omega)) ht40
  rw [show (ptr + 0x30#64) + 8#64 = ptr + 0x38#64 by rw [BitVec.add_assoc]; rfl] at ha
  unfold UcEkSentCt1RecvFlexOwn; ipm enter as [a0, a8, a10, a20, a28, a38, a60]; ipm have [a10a, a18] consuming a10 by h10; ipm have [a28a, a30] consuming a28 by h28; ipm have v1 consuming [a0, a8, a10a] by hv1; ipm have v2 consuming [a18, a20, a28a] by hv2
  ipm have au consuming [a30, a38] by ha; ipm goal split; · exact hb
  ipm frame
theorem ucHdrSentFlexOwn_of_v5_stps (fresh : Bool) (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (tail40 : List (BitVec 8)) (hb : ptr.toNat + 0x68 ≤ 2 ^ 64) (ht40 : tail40.length = 40) : (ptsTo ptr .full (leBytes64 0#64) ∗ ptsTo (ptr + 8#64) .full (leBytes64 1#64) ∗ ptsTo (ptr + 0x10#64) .full (leBytes128 0#128) ∗ ptsTo (ptr + 0x20#64) .full (leBytes64 1#64) ∗
    ptsTo (ptr + 0x28#64) .full (leBytes128 cst16Word) ∗ ptsTo (ptr + 0x38#64) .full tail40 ∗ ptsTo (ptr + 0x60#64) .full (leBytes64 0#64)) ⊢ UcHdrSentFlexOwn (fresh, fresh) block ptr default :=
  ucEkSentCt1RecvFlexOwn_of_v5_stps fresh block ptr tail40 hb ht40
theorem ucCt1SentFlexOwn_of_v5_stps (fresh : Bool) (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (tail40 : List (BitVec 8)) (hb : ptr.toNat + 0x80 ≤ 2 ^ 64) (ht40 : tail40.length = 40) : (ptsTo ptr .full (leBytes64 0#64) ∗ ptsTo (ptr + 8#64) .full (leBytes64 1#64) ∗ ptsTo (ptr + 0x10#64) .full (leBytes128 0#128) ∗ ptsTo (ptr + 0x20#64) .full (leBytes64 1#64) ∗
    ptsTo (ptr + 0x28#64) .full (leBytes128 0#128) ∗ ptsTo (ptr + 0x38#64) .full (leBytes64 1#64) ∗ ptsTo (ptr + 0x40#64) .full (leBytes128 cst16Word) ∗ ptsTo (ptr + 0x50#64) .full tail40 ∗ ptsTo (ptr + 0x78#64) .full (leBytes64 0#64)) ⊢ UcCt1SentFlexOwn (fresh, fresh, fresh) block ptr default := by
  have h10 := ptsTo_zero128_split (ptr + 0x10#64); rw [show (ptr + 0x10#64) + 8#64 = ptr + 0x18#64 by rw [BitVec.add_assoc]; rfl] at h10
  have h28 := ptsTo_zero128_split (ptr + 0x28#64); rw [show (ptr + 0x28#64) + 8#64 = ptr + 0x30#64 by rw [BitVec.add_assoc]; rfl] at h28
  have h40 := cst16_split (ptr + 0x40#64); rw [show (ptr + 0x40#64) + 8#64 = ptr + 0x48#64 by rw [BitVec.add_assoc]; rfl] at h40
  have hv1 := maybeZeroCapByteVec_of_words fresh block ptr 1#64 (by omega) (by decide); have hv2 := maybeZeroCapByteVec_of_words fresh block (ptr + 0x18#64) 1#64 (add_bnd_v5 (by omega)) (by decide)
  rw [show (ptr + 0x18#64) + 8#64 = ptr + 0x20#64 by rw [BitVec.add_assoc]; rfl, show (ptr + 0x18#64) + 16#64 = ptr + 0x28#64 by rw [BitVec.add_assoc]; rfl] at hv2
  have hv3 := maybeZeroCapByteVec_of_words fresh block (ptr + 0x30#64) 1#64 (add_bnd_v5 (by omega)) (by decide)
  rw [show (ptr + 0x30#64) + 8#64 = ptr + 0x38#64 by rw [BitVec.add_assoc]; rfl, show (ptr + 0x30#64) + 16#64 = ptr + 0x40#64 by rw [BitVec.add_assoc]; rfl] at hv3
  have ha := optAuth_none_of_cst16_tail40 block (ptr + 0x48#64) tail40 (add_bnd_v5 (by omega)) ht40
  rw [show (ptr + 0x48#64) + 8#64 = ptr + 0x50#64 by rw [BitVec.add_assoc]; rfl] at ha
  unfold UcCt1SentFlexOwn; ipm enter as [a0, a8, a10, a20, a28, a38, a40, a50, a78]; ipm have [a10a, a18] consuming a10 by h10; ipm have [a28a, a30] consuming a28 by h28; ipm have [a40a, a48] consuming a40 by h40; ipm have v1 consuming [a0, a8, a10a] by hv1; ipm have v2 consuming [a18, a20, a28a] by hv2
  ipm have v3 consuming [a30, a38, a40a] by hv3; ipm have au consuming [a48, a50] by ha
  ipm goal split; · exact hb
  ipm frame
theorem ucCt1SentEkRecvFlexOwn_of_v5_stps_20_30 (fresh : Bool) (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (tail40 : List (BitVec 8)) (hb : ptr.toNat + 0x80 ≤ 2 ^ 64) (ht40 : tail40.length = 40) : (ptsTo ptr .full (leBytes64 0#64) ∗ ptsTo (ptr + 8#64) .full (leBytes64 1#64) ∗
    ptsTo (ptr + 0x10#64) .full (leBytes128 0#128) ∗ ptsTo (ptr + 0x20#64) .full (leBytes64 1#64) ∗ ptsTo ((ptr + 0x20#64) + 8#64) .full (leBytes128 0#128) ∗ ptsTo ((ptr + 0x30#64) + 8#64) .full (leBytes64 1#64) ∗ ptsTo (ptr + 0x40#64) .full (leBytes128 cst16Word) ∗ ptsTo (ptr + 0x50#64) .full tail40 ∗
    ptsTo (ptr + 0x78#64) .full (leBytes64 0#64)) ⊢ UcCt1SentEkRecvFlexOwn (fresh, fresh, fresh) block ptr default := by
  rw [show (ptr + 0x20#64) + 8#64 = ptr + 0x28#64 by rw [BitVec.add_assoc]; rfl, show (ptr + 0x30#64) + 8#64 = ptr + 0x38#64 by rw [BitVec.add_assoc]; rfl]
  exact ucCt1SentFlexOwn_of_v5_stps fresh block ptr tail40 hb ht40
theorem uc56_none_to_init_slots (p ep : BitVec 64) (hep : p + 0x30#64 = ep) (tail : List (BitVec 8)) (ht : tail.length = 48) : ptsTo (p + 8#64) .full tail ⊢ |==> (ptsTo (p + 8#64) .full (tail.take 40) ∗ ptsToUninit ep 8) := by
  subst hep; have hsp := ptsTo_split_at (p + 8#64) .full tail 40 (by omega) (by omega)
  rw [show (p + 8#64) + 40#64 = p + 0x30#64 by rw [BitVec.add_assoc]; rfl] at hsp
  have hu30 : ptsTo (p + 0x30#64) .full (tail.drop 40) ⊢ |==> ptsToUninit (p + 0x30#64) 8 := by have h := ptsTo_uninit_of_full (p + 0x30#64) (tail.drop 40); rwa [List.length_drop, ht] at h
  ipm enter as htl; ipm have [h40, h8] consuming htl by (Entails.of_eq hsp)
  ipm update u30 consuming h8 by hu30; ipm update intro; ipm frame
theorem open_vec0_cap (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (v : List (BitVec 8)) (P : Prop) (rest Q : SepProp) (hclose : (⌜P⌝ ∗ SpqrByteVecOwn block p .full v ∗ rest) ⊢ Q) : (⌜P⌝ ∗ SpqrByteVecOwn block p .full v ∗ rest) ⊢ ∃ₛ cap : Nat, ∃ₛ R : SepProp, ⌜cap < 2 ^ 63 ∧ ((ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ R) ⊢ Q)⌝ ∗
    ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ R := by
  ipm enter as [pure hp, hv, hrest]; ipm have [exists cap, [exists bptr, [pure hcap, hcap_u, hcr]]] consuming hv by spqrByteVecOwn_open block p v; ipm goal exists cap, (SpqrByteVecCapRest block p v cap bptr ∗ rest)
  ipm goal split
  · refine ⟨hcap, ?_⟩
    ipm enter as [hc, [hr, hre]]; ipm have hv' consuming [hc, hr] by spqrByteVecOwn_close block p v cap bptr hcap
    ipm goal apply by hclose; ipm goal split; · exact hp
    ipm frame
  · ipm frame
theorem protoAuth_open_cap (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (a : ProtoAuthenticator) : ProtoAuthenticatorOwn block p .full a ⊢ ∃ₛ cap : Nat, ∃ₛ R : SepProp, ⌜cap < 2 ^ 63 ∧ ((ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ R) ⊢ ProtoAuthenticatorOwn block p .full a)⌝ ∗ ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ R :=
  open_vec0_cap block p a.rootKey (p.toNat + 0x30 ≤ 2 ^ 64) (SpqrByteVecOwn block (p + 0x18#64) .full a.macKey)
    (ProtoAuthenticatorOwn block p .full a) Entails.rfl
theorem optAuth_open_word0_ne_minus2 (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (opt : Option ProtoAuthenticator) : OptProtoAuthenticatorOwn block p .full opt ⊢ ∃ₛ w : BitVec 64, ∃ₛ R : SepProp, ⌜w + 2#64 ≠ 0#64 ∧ ((ptsTo p .full (leBytes64 w) ∗ R) ⊢ OptProtoAuthenticatorOwn block p .full opt)⌝ ∗ ptsTo p .full (leBytes64 w) ∗ R := by
  rcases opt with _ | a
  · unfold OptProtoAuthenticatorOwn; dsimp only; ipm enter as [exists tail, [pure ht, hniche, htail]]; ipm goal exists vecNoneNicheWord, (ptsTo (p + 8#64) .full tail)
    ipm goal split
    · refine ⟨by decide, ?_⟩; ipm enter as [hw, htl]; ipm goal exists tail; ipm goal split; · exact ht
      ipm frame
    · ipm frame
  · unfold OptProtoAuthenticatorOwn; dsimp only; ipm enter as ha; ipm have [exists cap, [exists R, [pure hcr, hw, hR]]] consuming ha by protoAuth_open_cap block p a; ipm goal exists (BitVec.ofNat 64 cap), R
    ipm goal split; { exact ⟨by intro h; have := congrArg BitVec.toNat h; simp at this; omega, hcr.2⟩ }
    ipm frame
theorem tail40_auth_to_uninit_v5 (base : BitVec 64) (off : Nat) (tail : List (BitVec 8)) (htail : tail.length = 40) : ptsTo ((base + BitVec.ofNat 64 off) + 8#64) .full tail ⊢
      |==> (ptsToUninit ((base + BitVec.ofNat 64 off) + 8#64) 8 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 16)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 32)) 8 ∗ ptsToUninit ((base + BitVec.ofNat 64 (off + 32)) + 8#64) 8) := by
  have hu40 : ptsTo ((base + BitVec.ofNat 64 off) + 8#64) .full tail ⊢
      |==> ptsToUninit ((base + BitVec.ofNat 64 off) + 8#64) 40 := by
    have h := ptsTo_uninit_of_full ((base + BitVec.ofNat 64 off) + 8#64) tail; rwa [htail] at h
  have hsp : ptsToUninit ((base + BitVec.ofNat 64 off) + 8#64) 40 = (ptsToUninit ((base + BitVec.ofNat 64 off) + 8#64) 8 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 16)) 16 ∗ ptsToUninit (base + BitVec.ofNat 64 (off + 32)) 8 ∗ ptsToUninit ((base + BitVec.ofNat 64 (off + 32)) + 8#64) 8) := by
    rw [uninit_split_at _ 32 8 (by decide), uninit_split_at _ 24 8 (by decide), uninit_split_at _ 8 16 (by decide)]; simp only [bv64_add_nat_add, Nat.add_assoc, AtomSep.sepConj_assoc]
  rwa [hsp] at hu40
theorem authFlexOwn_of_v5_stps_off (fresh : Bool) (block : BitVec 64 → Nat → SepProp) (base : BitVec 64) (off : Nat) (hb : (base + BitVec.ofNat 64 off).toNat + 0x30 ≤ 2 ^ 64) : (ptsTo (base + BitVec.ofNat 64 off) .full (leBytes64 0#64) ∗ ptsTo ((base + BitVec.ofNat 64 off) + 8#64) .full (leBytes64 1#64) ∗
    ptsTo (base + BitVec.ofNat 64 (off + 16)) .full (leBytes128 0#128) ∗ ptsTo (base + BitVec.ofNat 64 (off + 32)) .full (leBytes64 1#64) ∗ ptsTo ((base + BitVec.ofNat 64 (off + 32)) + 8#64) .full (leBytes64 0#64)) ⊢ AuthFlexOwn (fresh, fresh) block (base + BitVec.ofNat 64 off) default := by
  set p := base + BitVec.ofNat 64 off
  have hsp := ptsTo_zero128_split (p + 16#64)
  rw [show (p + 16#64) + 8#64 = p + 0x18#64 by rw [BitVec.add_assoc]; rfl] at hsp
  have h1 := maybeZeroCapByteVec_of_words fresh block p 1#64 (by omega) (by decide); have h2 := maybeZeroCapByteVec_of_words fresh block (p + 0x18#64) 1#64 (add_bnd_v5 (by omega)) (by decide)
  rw [show base + BitVec.ofNat 64 (off + 16) = p + 16#64 from (bv64_add_nat_add base off 16).symm, show base + BitVec.ofNat 64 (off + 32) = (p + 0x18#64) + 8#64 by rw [bv64_add_nat_add, bv64_add_nat_add], show ((p + 0x18#64) + 8#64) + 8#64 = (p + 0x18#64) + 16#64 by rw [BitVec.add_assoc]; rfl]
  unfold AuthFlexOwn; ipm enter as [a0, a8, a16, a32, a40]; ipm have [a16a, a24] consuming a16 by hsp; ipm have v1 consuming [a0, a8, a16a] by h1; ipm have v2 consuming [a24, a32, a40] by h2
  ipm goal split; · exact hb
  ipm frame

/-! ### 1.2 Shared V5 Callee `V4CallSpec`s & Soundness Bridges -/

local macro "ch_v5_seam_dsimp" "[" ids:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| dsimp [$ids,*, readCallConvArgs, readCallConvRets, aapcs64CallConv,
    ProofLib.Arm64.V4.mkArm64CallConv, ProofLib.Arm64.V4.aapcs64GprLocs,
    ProofLib.Arm64.V4.aapcs64VecLocs])
@[expose] def chDvV5Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (bufPtrPtr slicePtr basePtr : BitVec 64) (dq : Dfrac) (baseBs cur : List (BitVec 8)) (pa sa physNeed slotsNeed : Nat) : V4CallSpec SepProp where
  cc := 1
  pre := fun args => ⌜args = [.int .w64 bufPtrPtr] ∧ physNeed ≤ pa ∧ slotsNeed ≤ sa⌝ ∗ ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur ∗ ptsTo basePtr dq baseBs ∗ heap pa sa
  post := fun _ rets =>
    match decodeVarint cur with
    | .ok (val, cur') =>
      ⌜rets = [.int .w64 0#64, .int .w64 val]⌝ ∗
      ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur' ∗ ptsTo basePtr dq baseBs ∗ heap pa sa
    | .error _ =>
      ∃ₛ errPtr : BitVec 64, ∃ₛ pa' sa' : Nat,
        ⌜rets = [.int .w64 1#64, .int .w64 errPtr] ∧ pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa'⌝ ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo basePtr dq baseBs ∗
        ProstDecodeErrOwn block errPtr 0 ∗ heap pa' sa'
theorem chDvV5Spec_sound {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {sig : CallSig} {stackNeed : Nat} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp} {bufPtrPtr slicePtr basePtr : BitVec 64} {dq : Dfrac} {baseBs cur : List (BitVec 8)} {pa sa physNeed slotsNeed dvStack : Nat}
    (hSig : callConvToCallSig? (aapcs64CallConv 1 2 0 0 false) stackNeed .sysv = some sig) (hStk : dvStack ≤ stackNeed) (hok : AbiCallOk onExit entry ctx (subDecodeVarintSpec heap block bufPtrPtr slicePtr basePtr dq baseBs cur pa sa physNeed slotsNeed dvStack) .sysv) : ctx ⊢ FnSpecAt onExit entry
    (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig (chDvV5Spec heap block bufPtrPtr slicePtr basePtr dq baseBs cur pa sa physNeed slotsNeed)) := by
  refine abiCallOk_seam_fnSpecAt hSig hStk (fun rb => ?_) (fun rb rb' => ?_) hok
  · ch_v5_seam_dsimp [chDvV5Spec, subDecodeVarintSpec]; ipm enter as [[pure h1, pure h2, pure h3], hcur, hd, hh]; simp only [List.map, Arm64Loc.readMachineRegs, AtomSep.MachineRegs.readGpr, List.cons.injEq, Val.int.injEq, true_and, and_true, heq_eq_eq] at h1; ipm goal split; { exact ⟨h1, h2, h3⟩ }; ipm frame
  · ch_v5_seam_dsimp [chDvV5Spec, subDecodeVarintSpec]
    rcases decodeVarint cur with _ | ⟨val, cur'⟩
    · dsimp only; ipm enter as ⟨pure pa', pure sa', [pure hx0, pure hp, pure hs], h1, h2, h3, h4, h5⟩; ipm goal exists rb'.x1, pa', sa'
      ipm goal split; { exact ⟨by simp [Arm64Loc.readMachineRegs, AtomSep.MachineRegs.readGpr, hx0], hp, hs⟩ }; ipm frame
    · dsimp only; ipm enter as [[pure hx0, pure hx1], h1, h2, h3]; ipm goal split; { simp [Arm64Loc.readMachineRegs, AtomSep.MachineRegs.readGpr, hx0, hx1] }; ipm frame
@[expose] def chErrFromV5Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (kindPtr : BitVec 64) (initBytes : List (BitVec 8)) (maxStack pa sa : Nat) : V4CallSpec SepProp where
  cc := 2
  pre := fun args => ⌜args = [.int .w64 kindPtr] ∧ kindPtr.toNat + 48 ≤ 2 ^ 64 ∧ initBytes.length ≤ 48 ∧ 8 ≤ initBytes.length ∧ (∃ k : Nat, k < 11 ∧ initBytes.take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k)) ∧ prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa⌝ ∗
    ptsTo kindPtr .full initBytes ∗ ptsToUninit (kindPtr + BitVec.ofNat 64 initBytes.length) (48 - initBytes.length) ∗ heap pa sa
  post := fun _ rets => ∃ₛ errPtr : BitVec 64, ⌜rets = [.int .w64 errPtr]⌝ ∗ ptsToUninit kindPtr 48 ∗ ProstDecodeErrOwn block errPtr maxStack ∗ heap (pa - prostErrStepPhys) (sa - prostErrStepSlots)
theorem chErrFromV5Spec_sound {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {sig : CallSig} {stackNeed : Nat} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp} {kindPtr : BitVec 64} {initBytes : List (BitVec 8)} {maxStack pa sa allocStack : Nat}
    (hSig : callConvToCallSig? (aapcs64CallConv 1 1 0 0 false) stackNeed .sysv = some sig) (hStk : 32 + allocStack ≤ stackNeed) (hok : AbiCallOk onExit entry ctx (prostErrFromUninitSpec heap block kindPtr initBytes maxStack pa sa allocStack) .sysv) : ctx ⊢ FnSpecAt onExit entry
    (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig (chErrFromV5Spec heap block kindPtr initBytes maxStack pa sa)) := by
  refine abiCallOk_seam_fnSpecAt hSig hStk (fun rb => ?_) (fun rb rb' => ?_) hok
  · ch_v5_seam_dsimp [chErrFromV5Spec, prostErrFromUninitSpec]; ipm enter as [[pure h1, pure h2, pure h3, pure h4, pure h5, pure h6, pure h7], hi, hu, hh]; simp only [List.map, Arm64Loc.readMachineRegs, AtomSep.MachineRegs.readGpr, List.cons.injEq, Val.int.injEq, true_and, and_true, heq_eq_eq] at h1; ipm goal split; { exact ⟨h1, h2, h3, h4, h5, h6, h7⟩ }; ipm frame
  · ch_v5_seam_dsimp [chErrFromV5Spec, prostErrFromUninitSpec]; ipm enter as [hu, herr, hh]; ipm goal exists rb'.x0; ipm goal split; { simp [Arm64Loc.readMachineRegs, AtomSep.MachineRegs.readGpr] }; ipm frame
@[expose] def chErrPushV5Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr boxPtr : BitVec 64) (entry : ProstStackEntry) (k pa sa : Nat) : V4CallSpec SepProp where
  cc := 5
  pre := fun args => ⌜args = [.int .w64 selfPtr, .int .w64 entry.msgPtr, .int .w64 entry.msgLen, .int .w64 entry.fieldPtr, .int .w64 entry.fieldLen] ∧ k ≤ 5 ∧ prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa⌝ ∗ ptsTo selfPtr .full (leBytes64 boxPtr) ∗ ProstDecodeErrOwn block boxPtr k ∗ heap pa sa
  post := fun _ rets => ∃ₛ pa' sa' : Nat, ⌜rets = [] ∧ pa - prostErrStepPhys ≤ pa' ∧ sa - prostErrStepSlots ≤ sa'⌝ ∗ ptsTo selfPtr .full (leBytes64 boxPtr) ∗ ProstDecodeErrOwn block boxPtr (k + 1) ∗ heap pa' sa'
theorem chErrPushV5Spec_sound {onExit : ProcessOutcome → Prop} {entryAddr : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {sig : CallSig} {stackNeed : Nat} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp} {selfPtr boxPtr : BitVec 64} {entry : ProstStackEntry} {k pa sa allocStack reallocStack : Nat}
    (hSig : callConvToCallSig? (aapcs64CallConv 5 0 0 0 false) stackNeed .sysv = some sig) (hStk : 176 + Nat.max allocStack reallocStack ≤ stackNeed) (hok : AbiCallOk onExit entryAddr ctx (prostErrPushWrapSpec heap block selfPtr boxPtr entry k pa sa allocStack reallocStack) .sysv) : ctx ⊢ FnSpecAt onExit entryAddr
    (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig (chErrPushV5Spec heap block selfPtr boxPtr entry k pa sa)) := by
  refine abiCallOk_seam_fnSpecAt hSig hStk (fun rb => ?_) (fun _ _ => ?_) hok
  · ch_v5_seam_dsimp [chErrPushV5Spec, prostErrPushWrapSpec, AtomSep.ptsToU64]; ipm enter as [[pure h1, pure h2, pure h3, pure h4], hb, herr, hh]; simp only [List.map, Arm64Loc.readMachineRegs, AtomSep.MachineRegs.readGpr, List.cons.injEq, Val.int.injEq, true_and, and_true, heq_eq_eq] at h1
    ipm goal split; { exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, h2, h3, h4⟩ }; ipm frame
  · ch_v5_seam_dsimp [chErrPushV5Spec, prostErrPushWrapSpec, AtomSep.ptsToU64]; ipm enter as ⟨pure pa', pure sa', [pure hp, pure hs], hb, herr, hh⟩; ipm goal exists pa', sa'; ipm goal split; { exact ⟨rfl, hp, hs⟩ }; ipm frame
@[expose] def chSkipV5Spec (ccId : CallConvId) (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (wt : WireType) (tag : BitVec 32) (depth : Nat) (bufPtrPtr slicePtr basePtr : BitVec 64) (dq : Dfrac) (baseBs cur : List (BitVec 8)) (pa sa physNeed slotsNeed : Nat) : V4CallSpec SepProp where
  cc := ccId
  pre := fun args =>
    match args with
    | [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3] =>
      ⌜a0.truncate 8 = wt.toU32.truncate 8 ∧ a1.truncate 32 = tag ∧ a2 = bufPtrPtr ∧ a3.truncate 32 = BitVec.ofNat 32 depth ∧ depth < 2 ^ 32 ∧ physNeed ≤ pa ∧ slotsNeed ≤ sa⌝ ∗
      ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur ∗ ptsTo basePtr dq baseBs ∗ heap pa sa
    | _ => ⌜False⌝
  post := fun _ rets =>
    match skipField wt tag cur depth with
    | .ok cur' =>
      ⌜rets = [.int .w64 0#64]⌝ ∗
      ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur' ∗ ptsTo basePtr dq baseBs ∗ heap pa sa
    | .error _ =>
      ∃ₛ errPtr : BitVec 64, ∃ₛ pa' sa' : Nat,
        ⌜rets = [.int .w64 errPtr] ∧ pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa'⌝ ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo basePtr dq baseBs ∗
        ProstDecodeErrOwn block errPtr 0 ∗ heap pa' sa'
theorem chSkipV5Spec_sound {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {ccId : CallConvId} {sig : CallSig} {stackNeed : Nat} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp} {wt : WireType} {tag : BitVec 32} {depth : Nat} {bufPtrPtr slicePtr basePtr : BitVec 64} {dq : Dfrac} {baseBs cur : List (BitVec 8)}
    {pa sa physNeed slotsNeed skipStack : Nat} (hSig : callConvToCallSig? (aapcs64CallConv 4 1 0 0 false) stackNeed .sysv = some sig) (hStk : skipStack ≤ stackNeed) (hok : AbiCallOk onExit entry ctx (subSkipFieldSpec heap block wt tag depth bufPtrPtr slicePtr basePtr dq baseBs cur pa sa physNeed slotsNeed skipStack) .sysv) : ctx ⊢ FnSpecAt onExit entry
    (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig (chSkipV5Spec ccId heap block wt tag depth bufPtrPtr slicePtr basePtr dq baseBs cur pa sa physNeed slotsNeed)) := by
  refine abiCallOk_seam_fnSpecAt hSig hStk (fun _ => Entails.rfl) (fun _ rb' => ?_) hok
  ch_v5_seam_dsimp [chSkipV5Spec, subSkipFieldSpec]
  rcases skipField wt tag cur depth with _ | cur'
  · dsimp only; ipm enter as ⟨pure pa', pure sa', [pure hp, pure hs], h1, h2, h3, h4, h5⟩; ipm goal exists rb'.x0, pa', sa'
    ipm goal split; { exact ⟨by simp [Arm64Loc.readMachineRegs, AtomSep.MachineRegs.readGpr], hp, hs⟩ }; ipm frame
  · dsimp only; ipm enter as [pure hx0, h1, h2, h3]; ipm goal split; { simp [Arm64Loc.readMachineRegs, AtomSep.MachineRegs.readGpr, hx0] }; ipm frame
@[expose] def chBytesV5Spec (ccId : CallConvId) (fresh : Bool) (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (wt : WireType) (vecPtr bufPtrPtr slicePtr basePtr : BitVec 64) (dq : Dfrac) (oldBs baseBs cur : List (BitVec 8)) (pa sa physNeed slotsNeed : Nat) : V4CallSpec SepProp where
  cc := ccId
  pre := fun args =>
    match args with
    | [.int .w64 a0, .int .w64 a1, .int .w64 a2] =>
      ⌜a0.truncate 8 = wt.toU32.truncate 8 ∧ a1 = vecPtr ∧ a2 = bufPtrPtr ∧ cur.length < 2 ^ 62 ∧ physNeed ≤ pa ∧ slotsNeed ≤ sa⌝ ∗
      MaybeZeroCapByteVecOwn fresh block vecPtr oldBs ∗
      ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur ∗ ptsTo basePtr dq baseBs ∗ heap pa sa
    | _ => ⌜False⌝
  post := fun _ rets =>
    match mergeBytes wt cur with
    | .ok (newBs, cur') =>
      ∃ₛ pa' sa' : Nat, ⌜rets = [.int .w64 0#64] ∧ pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa'⌝ ∗ SpqrByteVecOwn block vecPtr .full newBs ∗ ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur' ∗ ptsTo basePtr dq baseBs ∗ heap pa' sa'
    | .error _ =>
      ∃ₛ errPtr : BitVec 64, ∃ₛ pa' sa' : Nat,
        ⌜rets = [.int .w64 errPtr] ∧ pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa'⌝ ∗
        SpqrByteVecOwn block vecPtr .full oldBs ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo basePtr dq baseBs ∗
        ProstDecodeErrOwn block errPtr 0 ∗ heap pa' sa'
theorem chBytesV5Spec_sound {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {ccId : CallConvId} {sig : CallSig} {stackNeed : Nat} {fresh : Bool} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp} {wt : WireType} {vecPtr bufPtrPtr slicePtr basePtr : BitVec 64} {dq : Dfrac}
    {oldBs baseBs cur : List (BitVec 8)} {pa sa physNeed slotsNeed bytesStack : Nat} (hSig : callConvToCallSig? (aapcs64CallConv 3 1 0 0 false) stackNeed .sysv = some sig) (hStk : bytesStack ≤ stackNeed) (hok : AbiCallOk onExit entry ctx
    (subBytesMergeUnifiedSpec fresh heap block wt vecPtr bufPtrPtr slicePtr basePtr dq oldBs baseBs cur pa sa physNeed slotsNeed bytesStack) .sysv) : ctx ⊢ FnSpecAt onExit entry (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig (chBytesV5Spec ccId fresh heap block wt vecPtr bufPtrPtr slicePtr basePtr dq oldBs baseBs cur pa sa physNeed slotsNeed)) := by
  refine abiCallOk_seam_fnSpecAt hSig hStk (fun _ => Entails.rfl) (fun _ rb' => ?_) hok
  ch_v5_seam_dsimp [chBytesV5Spec, subBytesMergeUnifiedSpec]
  rcases mergeBytes wt cur with _ | ⟨newBs, cur'⟩
  · dsimp only; ipm enter as ⟨pure pa', pure sa', [pure hp, pure hs], h1, h2, h3, h4, h5, h6⟩; ipm goal exists rb'.x0, pa', sa'
    ipm goal split; { exact ⟨by simp [Arm64Loc.readMachineRegs, AtomSep.MachineRegs.readGpr], hp, hs⟩ }; ipm frame
  · dsimp only; ipm enter as ⟨pure pa', pure sa', [pure hx0, pure hp, pure hs], h1, h2, h3, h4⟩; ipm goal exists pa', sa'
    ipm goal split; { exact ⟨by simp [Arm64Loc.readMachineRegs, AtomSep.MachineRegs.readGpr, hx0], hp, hs⟩ }
    ipm frame
@[expose] def chSubMsgV5Spec {M : Type} (ccId : CallConvId) (msgOwnIn msgOwnOut : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → M → SepProp) (mergeField : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))) (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (depth maxStack : Nat) (msgPtr bufPtrPtr slicePtr basePtr : BitVec 64) (dq : Dfrac) (msg : M) (baseBs cur : List (BitVec 8)) (pa sa physNeed slotsNeed : Nat) : V4CallSpec SepProp where
  cc := ccId
  pre := fun args =>
    match args with
    | [.int .w64 a0, .int .w64 a1, .int .w64 a2] =>
      ⌜a0.truncate 8 = wt.toU32.truncate 8 ∧ a1 = msgPtr ∧ a2 = bufPtrPtr ∧ depth ≤ RECURSION_LIMIT ∧ cur.length < 2 ^ 62 ∧ physNeed ≤ pa ∧ slotsNeed ≤ sa⌝ ∗
      msgOwnIn block msgPtr .full msg ∗
      ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur ∗ ptsTo basePtr dq baseBs ∗ heap pa sa
    | _ => ⌜False⌝
  post := fun _ rets =>
    match mergeMessage mergeField wt msg cur depth with
    | .ok (msg', cur') =>
      ∃ₛ pa' sa' : Nat, ⌜rets = [.int .w64 0#64] ∧ pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa'⌝ ∗ msgOwnOut block msgPtr .full msg' ∗ ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur' ∗ ptsTo basePtr dq baseBs ∗ heap pa' sa'
    | .error _ =>
      ∃ₛ errPtr : BitVec 64, ∃ₛ mErr : M, ∃ₛ pa' sa' : Nat,
        ⌜rets = [.int .w64 errPtr] ∧ pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa'⌝ ∗
        msgOwnOut block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo basePtr dq baseBs ∗
        ProstDecodeErrOwn block errPtr maxStack ∗ heap pa' sa'
abbrev chSubV5 {M F : Type} (ccId : CallConvId) (mode : BudgetMode) (inOwn outOwn : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → M → SepProp) (mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))) (sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat))
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (sp ep ss es depth kOut : Nat) (wt : WireType) (fr0 : F) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (msg : M) (bs cur : List (BitVec 8)) (pa sa : Nat) : V4CallSpec SepProp :=
  chSubMsgV5Spec ccId inOwn outOwn mf heap block wt depth kOut msgPtr bufPtrPtr slicePtr dataPtr dq msg bs cur pa sa
    (msgPhysNeedU mode mf sc sp ep kOut wt fr0 msg cur depth) (msgSlotsNeedU mode mf sc ss es kOut wt fr0 msg cur depth)
theorem chSubMsgV5Spec_sound {M : Type} {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {ccId : CallConvId} {sig : CallSig} {stackNeed : Nat} {msgOwnIn msgOwnOut : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → M → SepProp} {mergeField : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp} {wt : WireType} {depth maxStack : Nat} {msgPtr bufPtrPtr slicePtr basePtr : BitVec 64} {dq : Dfrac} {msg : M} {baseBs cur : List (BitVec 8)} {pa sa physNeed slotsNeed subStack : Nat} (hSig : callConvToCallSig? (aapcs64CallConv 3 1 0 0 false) stackNeed .sysv = some sig) (hStk : subStack ≤ stackNeed)
    (hok : AbiCallOk onExit entry ctx (subMessageMergeUnifiedSpec msgOwnIn msgOwnOut mergeField heap block wt depth maxStack msgPtr bufPtrPtr slicePtr basePtr dq msg baseBs cur pa sa physNeed slotsNeed subStack) .sysv) : ctx ⊢ FnSpecAt onExit entry
    (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig (chSubMsgV5Spec ccId msgOwnIn msgOwnOut mergeField heap block wt depth maxStack msgPtr bufPtrPtr slicePtr basePtr dq msg baseBs cur pa sa physNeed slotsNeed)) := by
  refine abiCallOk_seam_fnSpecAt hSig hStk (fun _ => Entails.rfl) (fun _ rb' => ?_) hok
  ch_v5_seam_dsimp [chSubMsgV5Spec, subMessageMergeUnifiedSpec]
  rcases mergeMessage mergeField wt msg cur depth with _ | ⟨msg', cur'⟩
  · dsimp only; ipm enter as ⟨pure mErr, pure pa', pure sa', [pure hp, pure hs], h1, h2, h3, h4, h5, h6⟩; ipm goal exists rb'.x0, mErr, pa', sa'
    ipm goal split; { exact ⟨by simp [Arm64Loc.readMachineRegs, AtomSep.MachineRegs.readGpr], hp, hs⟩ }; ipm frame
  · dsimp only; ipm enter as ⟨pure pa', pure sa', [pure hx0, pure hp, pure hs], h1, h2, h3, h4⟩; ipm goal exists pa', sa'
    ipm goal split; { exact ⟨by simp [Arm64Loc.readMachineRegs, AtomSep.MachineRegs.readGpr, hx0], hp, hs⟩ }
    ipm frame

/-! ### 1.3 Generic V5 Postcondition & Single-Function `AbiCallOk` Bridge -/
@[expose] def chPost {M : Type} (msgOwnOut : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → M → SepProp) (mergeField : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))) (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (wt : WireType) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (msg : M) (bs : List (BitVec 8)) (physAvail slotsAvail physNeed slotsNeed : Nat) : List Val → SepProp :=
  fun rets =>
    match mergeMessage mergeField wt msg bs 99 with
    | .ok (msg', bs') =>
      ∃ₛ physAfter slotsAfter : Nat,
        ⌜rets = [.int .w64 0#64] ∧ physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
        msgOwnOut block msgPtr .full msg' ∗
        ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
        ptsTo dataPtr dq bs ∗ heap physAfter slotsAfter
    | .error _ =>
      ∃ₛ errPtr : BitVec 64, ∃ₛ mErr : M, ∃ₛ physAfter slotsAfter : Nat,
        ⌜rets = [.int .w64 errPtr] ∧ physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
        msgOwnOut block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block errPtr 3 ∗ heap physAfter slotsAfter
theorem ch_ret_ok {M : Type} {msgOwnOut : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → M → SepProp} {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp} {wt : WireType} {msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64} {dq : Dfrac}
    {msg msg' : M} {bs bs' : List (BitVec 8)} {physAvail slotsAvail physNeed slotsNeed pa sa : Nat} (hmm : mergeMessage mf wt msg bs 99 = .ok (msg', bs')) (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) : (msgOwnOut block msgPtr .full msg' ∗ ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
    ptsTo dataPtr dq bs ∗ heap pa sa) ⊢ chPost msgOwnOut mf heap block wt msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail physNeed slotsNeed [.int .w64 0#64] := by
  dsimp only [chPost]; rw [hmm]; dsimp only; ipm enter as [hm, hb, hd, hh]; ipm goal exists pa, sa; ipm goal split; { exact ⟨rfl, hpa, hsa⟩ }; ipm frame
theorem ch_ret_err {M : Type} {msgOwnOut : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → M → SepProp} {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp} {wt : WireType} {msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64} {dq : Dfrac}
    {msg : M} {bs : List (BitVec 8)} {physAvail slotsAvail physNeed slotsNeed pa sa : Nat} {errPtr : BitVec 64} {e : DecodeErr} (mErr : M) (hmm : mergeMessage mf wt msg bs 99 = .error e) (hpa : physAvail - physNeed ≤ pa) (hsa : slotsAvail - slotsNeed ≤ sa) : (msgOwnOut block msgPtr .full mErr ∗ ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
    ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block errPtr 3 ∗ heap pa sa) ⊢ chPost msgOwnOut mf heap block wt msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail physNeed slotsNeed [.int .w64 errPtr] := by
  dsimp only [chPost]; rw [hmm]; dsimp only; ipm enter as [hm, hb, hs, hd, herr, hh]; ipm goal exists errPtr, mErr, pa, sa; ipm goal split; { exact ⟨rfl, hpa, hsa⟩ }; ipm frame
abbrev chCtx {M : Type} (prog : MidProg) (ext : Arm64EnvCtx) (onExit : ProcessOutcome → Prop) (fn : V4Fn) (msgOwnOut : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → M → SepProp) (mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))) (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (msg : M) (bs : List (BitVec 8)) (physAvail slotsAvail physNeed slotsNeed : Nat) (ab : AllocaId → BitVec 64) : MidBlockCtx arm64V4Arch .erased where
  prog := prog; ext := ext; cfg := ({ tlsBase := 0#64 } : arm64V4Arch.CallCfg)
  onExit := fun o _ => onExit o; fn := fn; ab := ab
  post := fun rets =>
    |==> (midAllocaRes arm64V4Arch.logic fn.allocas ab ∗ chPost msgOwnOut mf heap block wt msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail physNeed slotsNeed rets)
theorem chCtx_elim_bupd_goal {M : Type} {onExit : ProcessOutcome → Prop} {prog : MidProg} {ext : Arm64EnvCtx} {fn : V4Fn} {msgOwnOut : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → M → SepProp} {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {wt : WireType} {msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64} {dq : Dfrac} {msg : M} {bs : List (BitVec 8)} {physAvail slotsAvail physNeed slotsNeed : Nat} {ab : AllocaId → BitVec 64} {blkId : BlockId} {args : List Val} {P : SepProp} (hAbs : ProofLib.Core.V5.blockAbsorbsBupd fn 16 blkId true = true)
    (h : AtomSep.IPM.ElimBupd ((chCtx prog ext onExit fn msgOwnOut mf heap block wt msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail physNeed slotsNeed ab).wpBlk blkId args) → P ⊢ (chCtx prog ext onExit fn msgOwnOut mf heap block wt msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail physNeed slotsNeed ab).wpBlk blkId args) :
    P ⊢ (chCtx prog ext onExit fn msgOwnOut mf heap block wt msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail physNeed slotsNeed ab).wpBlk blkId args :=
  h (@ProofLib.Arm64.V5.instElimBupdArm64WpBlockTermProgPost prog ext { tlsBase := 0#64 } fn ab (fun rets => |==> (midAllocaRes arm64V4Arch.logic fn.allocas ab ∗ chPost msgOwnOut mf heap block wt msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail physNeed slotsNeed rets)) (fun rets => |==> (midAllocaRes arm64V4Arch.logic fn.allocas ab ∗
      chPost msgOwnOut mf heap block wt msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
        physAvail slotsAvail physNeed slotsNeed rets))
    (fun o _ => onExit o) blkId args (fun _ => AtomSep.IPM.instElimBupdBupdAtomSep _) ⟨hAbs⟩)
@[expose] def chTargetBase (pl : LinkPlacement) : AtomSep.ObjLink.TargetRef → BitVec 64
  | .atom id off => if off == 0 then pl.atomAddr id else pl.atomAddr id + BitVec.ofNat 64 off
  | t => pl.targetBase t
@[expose] def chSymAddr (atom : CodeAtom) (hints : Arm64AtomHints) (pl : LinkPlacement) (selfSym : SymId) (s : SymId) : BitVec 64 :=
  if s == selfSym then pl.atomAddr atom.id
  else match hints.callees.find? (fun d => d.sym == s) with
  | some d => if d.addend == 0 then chTargetBase pl d.target else pl.resolveTarget d.target d.addend
  | none => match hints.dataRefs.find? (fun d => d.sym == s) with
    | some d => if d.addend == 0 && d.symAddend == 0 then chTargetBase pl d.target
      else pl.resolveTarget d.target d.addend - BitVec.ofInt 64 d.symAddend
    | none => match hints.syms.find? (fun d => d.sym == s) with
      | some d => if d.addend == 0 then chTargetBase pl d.target else pl.resolveTarget d.target d.addend
      | none => 0#64
theorem liftV5_prostMerge_abiCallOk {M : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {msgOwn : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → M → SepProp} {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {wt : WireType} {msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64} {dq : Dfrac} {msg : M} {bs : List (BitVec 8)} {physAvail slotsAvail physNeed slotsNeed stackNeed : Nat} (atom : CodeAtom) (fn : V4Fn) (ext : Arm64EnvCtx) (stackOf : SymId → Nat) (selfSym : SymId) (allocaSz : Nat) (hAllocas : fn.allocas = [{ size := allocaSz, align := 16 }])
    (hEntry : fn.entry = 0)
    (hSelfAddr : ext.symAddr selfSym = pl.atomAddr atom.id)
    (hSelfStack : stackOf selfSym = stackNeed)
    (hCc0 : ext.callConvs.lookup 0 = some (aapcs64CallConv 3 1 0 0 false))
    (hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv)
    (abPred : (AllocaId → BitVec 64) → Prop)
    (hLower : ∀ (envCtx : Arm64EnvCtx), envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs → (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp), ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf s) .sysv = some sig →
        envCtx.calls s cId sp → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermNoTpidrWith onExit (ext.symAddr selfSym) ctx envCtx
        (aapcs64CallConv 3 1 0 0 false) (stackOf selfSym) .sysv abPred fn)
    (hBody : ∀ (ab : AllocaId → BitVec 64) (wtVal : BitVec 64), (ab 0).toNat + allocaSz ≤ 2 ^ 64 → wtVal.truncate 8 = wt.toU32.truncate 8 → bs.length < 2 ^ 62 → physNeed ≤ physAvail → slotsNeed ≤ slotsAvail → (ctx ∗ ptsToUninit (ab 0) allocaSz ∗ msgOwn block msgPtr .full msg ∗ ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail) ⊢
      (chCtx (MidProg.add MidProg.empty selfSym { fn, cc := 0, abPred }) ext onExit fn msgOwn mf heap block wt msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail physNeed slotsNeed ab).wpBlk 0
        [.int .w64 wtVal, .int .w64 msgPtr, .int .w64 bufPtrPtr]) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (prostMessageMergeUnifiedSpec msgOwn msgOwn mf heap block wt 99 3 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail physNeed slotsNeed stackNeed) .sysv := by
  let prog := MidProg.add MidProg.empty selfSym { fn, cc := 0, abPred }; have hLinked : Arm64ProgLinked onExit ctx prog ext stackOf .sysv := (arm64ProgLinked_empty hExtSound).add hCc0 hLower; have hSig : callConvToCallSig? (aapcs64CallConv 3 1 0 0 false) (stackOf selfSym) .sysv = some (CallSig.c 3 1 (stackOf selfSym) .sysv) := rfl
  let v4Spec : V4CallSpec SepProp :=
    { cc := 0
      pre := fun args => ∃ₛ wtVal : BitVec 64,
          ⌜args = [.int .w64 wtVal, .int .w64 msgPtr, .int .w64 bufPtrPtr] ∧ wtVal.truncate 8 = wt.toU32.truncate 8 ∧ 99 ≤ RECURSION_LIMIT ∧ bs.length < 2 ^ 62 ∧ physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
          msgOwn block msgPtr .full msg ∗ ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
          ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail
      post := fun _ rets => chPost msgOwn mf heap block wt msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail physNeed slotsNeed rets }
  have hOk := abiCallOk_of_wpProgCall_ctx hLinked hCc0 hSig (spec := v4Spec) (tp := 0#64) fun args => by
    dsimp only [v4Spec]; ipm enter as [pers hctx, [exists wtVal, [[pure hargs, pure hwt, pure _, pure hbs, pure hp, pure hs], hmsg, hbuf, hdata, hh]]]; subst hargs; ipm exit; refine wpProgCall_enter (A := arm64V4Arch) (show prog.fns selfSym = some { fn, cc := 0, abPred } from MidProg.lookup_add_eq _ _ _) rfl fun ab _ => ?_
    change (_ ∗ midAllocaRes arm64V4Arch.logic fn.allocas ab) ⊢ _; have hAl : midAllocaRes arm64V4Arch.logic fn.allocas ab = (⌜(ab 0).toNat + allocaSz ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) allocaSz ∗ emp) := by rw [hAllocas]; rfl
    ipm enter as [[pers hctx, hrest], hal]; ipm have [pure hab0, ha, _] consuming hal by hAl; ipm ctx norm
    have hWp := hBody ab wtVal hab0 hwt hbs hp hs; unfold chCtx MidBlockCtx.wpBlk at hWp; unfold ProofLib.V4.wpFnTerm; rw [hEntry]; ipm goal apply by hWp; ipm frame
  rw [hSelfAddr, hSelfStack] at hOk
  refine hOk.conseq (by exact Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_)
  · ch_v5_seam_dsimp [prostMessageMergeUnifiedSpec, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, v4Spec]; ipm enter as [[pure hwt, pure hm1, pure hb2, pure h99, pure hbs, pure hp, pure hs], hmsg, hbuf, hdata, hh]
    ipm goal exists rb.x0; ipm goal split; { exact ⟨by simp [Arm64Loc.readMachineRegs, AtomSep.MachineRegs.readGpr, hm1, hb2], hwt, h99, hbs, hp, hs⟩ }; ipm frame
  · ch_v5_seam_dsimp [prostMessageMergeUnifiedSpec, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, v4Spec, chPost]
    rcases mergeMessage mf wt msg bs 99 with _ | ⟨msg', bs'⟩
    · dsimp only; ipm enter as [exists errPtr, [exists mErr, [exists pa', [exists sa', [[pure hr, pure hp, pure hs], h1, h2, h3, h4, h5, h6]]]]]; simp only [List.map, Arm64Loc.readMachineRegs, AtomSep.MachineRegs.readGpr, List.cons.injEq, Val.int.injEq, true_and, and_true, heq_eq_eq] at hr; subst hr; ipm goal exists mErr, pa', sa'; ipm goal split; { exact ⟨hp, hs⟩ }; ipm frame
    · dsimp only; ipm enter as [exists pa', [exists sa', [[pure hr, pure hp, pure hs], h1, h2, h3, h4]]]; simp only [List.map, Arm64Loc.readMachineRegs, AtomSep.MachineRegs.readGpr, List.cons.injEq, Val.int.injEq, true_and, and_true, heq_eq_eq] at hr; ipm goal exists pa', sa'; ipm goal split; { exact ⟨hr, hp, hs⟩ }; ipm frame
theorem subCursor_expose_v5 (bufPtrPtr slicePtr basePtr : BitVec 64) (baseBs cur : List (BitVec 8)) : ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur ⊢ ⌜cur.length ≤ baseBs.length ∧ basePtr.toNat + baseBs.length ≤ 2 ^ 64 ∧ cur = baseBs.drop (baseBs.length - cur.length) ∧ bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
    (basePtr + BitVec.ofNat 64 (baseBs.length - cur.length)).toNat + cur.length ≤ 2 ^ 64⌝ ∗ ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full (basePtr + BitVec.ofNat 64 (baseBs.length - cur.length)) ∗ ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 cur.length) := by
  unfold ProstSubCursorOwn ProstBufCursorOwn; ipm enter as [[pure h1, pure h2, pure h3], [[pure h4, pure h5, pure h6], hb, hs, hl]]; ipm goal split; { exact ⟨h1, h2, h3, h4, h5, h6⟩ }; ipm frame
theorem subCursor_reclose_v5 (bufPtrPtr slicePtr basePtr : BitVec 64) (baseBs cur : List (BitVec 8)) (h1 : cur.length ≤ baseBs.length) (h2 : basePtr.toNat + baseBs.length ≤ 2 ^ 64) (h3 : cur = baseBs.drop (baseBs.length - cur.length)) (h4 : bufPtrPtr.toNat + 8 ≤ 2 ^ 64)
    (h5 : slicePtr.toNat + 16 ≤ 2 ^ 64) (h6 : (basePtr + BitVec.ofNat 64 (baseBs.length - cur.length)).toNat + cur.length ≤ 2 ^ 64) : (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full (basePtr + BitVec.ofNat 64 (baseBs.length - cur.length)) ∗ ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 cur.length)) ⊢ ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur := by
  unfold ProstSubCursorOwn ProstBufCursorOwn; ipm enter as [hb, hs, hl]; ipm goal split; { exact ⟨h1, h2, h3⟩ }; ipm goal split; { exact ⟨h4, h5, h6⟩ }; ipm frame
theorem bufCursor_forget_slice (bufPtrPtr slicePtr dataPtr : BitVec 64) (bs : List (BitVec 8)) : ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ⊢
      |==> (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16) :=
  Entails.trans (prostSubCursorOwn_init bufPtrPtr slicePtr dataPtr bs)
    (prostSubCursorOwn_forget_slice bufPtrPtr slicePtr dataPtr bs bs)

/-! ### 1.4 Self-Contained `InnerBudgetU` Helpers -/

section InnerBudget
variable {MOut FOut MIn FIn SubM SubF : Type}
  {outMf : MOut → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (MOut × List (BitVec 8))}
  {outSc : FOut → MOut → BitVec 32 → WireType → List (BitVec 8) → Option (FOut × Nat × Nat)}
  {inMf : MIn → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (MIn × List (BitVec 8))}
  {inSc : FIn → MIn → BitVec 32 → WireType → List (BitVec 8) → Option (FIn × Nat × Nat)}
  {subMf : SubM → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (SubM × List (BitVec 8))}
  {subSc : SubF → SubM → BitVec 32 → WireType → List (BitVec 8) → Option (SubF × Nat × Nat)}
@[expose] def InnerBudgetU (mode : BudgetMode) (inMf : MIn → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (MIn × List (BitVec 8))) (inSc : FIn → MIn → BitVec 32 → WireType → List (BitVec 8) → Option (FIn × Nat × Nat)) (Cp Cs curP curS : Nat) (inF0 : FIn) (inM0 : MIn) (innerRest0 : List (BitVec 8))
    (innerLimit depthIn : Nat) (curF : FIn) (curU : MIn) (cur_in : List (BitVec 8)) (pa_in sa_in : Nat) : Prop :=
  match mode with
  | .linear => curP - Cp * (innerRest0.length - cur_in.length) ≤ pa_in ∧ curS - Cs * (innerRest0.length - cur_in.length) ≤ sa_in
  | .canon =>
    ∃ (finF : FIn) (totP totS remP remS : Nat),
      mergeLoopCanon inMf inSc (innerRest0.length - innerLimit) inF0 inM0 innerRest0 innerLimit depthIn = some (finF, totP, totS) ∧
      mergeLoopCanon inMf inSc (cur_in.length - innerLimit) curF curU cur_in innerLimit depthIn = some (finF, remP, remS) ∧
      remP ≤ pa_in ∧ remS ≤ sa_in ∧ curP - totP + remP ≤ pa_in ∧ curS - totS + remS ≤ sa_in
theorem inner_exit_ok_gen (hinMf : ∀ u tag wt d, ProtoPrefixStep (fun bs => inMf u tag wt bs d)) {inM0 curU : MIn} {rest innerRest0 cur_in : List (BitVec 8)} {innerLen : BitVec 64} {depthIn : Nat} (hdv_in : decodeVarint rest = .ok (innerLen, innerRest0)) (hcur_in_le : cur_in.length ≤ innerRest0.length)
    (hcur_in_sub : cur_in = innerRest0.drop (innerRest0.length - cur_in.length)) (hlen_in : innerLen.toNat ≤ innerRest0.length) (heq_lim_in : cur_in.length = innerRest0.length - innerLen.toNat) (hloop_in : mergeLoopBin inMf (innerRest0.length - (innerRest0.length - innerLen.toNat)) inM0 innerRest0 (innerRest0.length - innerLen.toNat) depthIn =
    mergeLoopBin inMf (cur_in.length - (innerRest0.length - innerLen.toNat)) curU cur_in (innerRest0.length - innerLen.toNat) depthIn) : mergeMessage inMf .lengthDelimited inM0 rest (depthIn + 1) = .ok (curU, cur_in) := by
  have hcur_eq : cur_in = innerRest0.drop innerLen.toNat := (by rw [hcur_in_sub]; congr 1; omega); have hnot_lt : ¬ (innerRest0.length < innerLen.toNat) := by omega
  have hbin : mergeMessageBin inMf .lengthDelimited inM0 rest depthIn = some (curU, cur_in) := by
    unfold mergeMessageBin
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hdv_in, Except.toOption, hnot_lt, hloop_in, hcur_eq]; rw [mergeLoopBin.eq_def]; simp
  exact mergeMessage_of_bin_some hinMf hbin
theorem inner_step_loop_gen (hinMf : ∀ u tag wt d, ProtoPrefixStep (fun bs => inMf u tag wt bs d)) {u0 curU nextU : MIn} {innerRest0 cur_in rest_in rest_in' : List (BitVec 8)} {innerLimit depthIn : Nat} {tag_in : BitVec 32} {wt_in : WireType} (hgt_in : innerLimit < cur_in.length) (hdk_in : decodeKey cur_in = .ok ((tag_in, wt_in), rest_in))
    (hok_in : inMf curU tag_in wt_in rest_in depthIn = .ok (nextU, rest_in')) (hloop_in : mergeLoopBin inMf (innerRest0.length - innerLimit) u0 innerRest0 innerLimit depthIn = mergeLoopBin inMf (cur_in.length - innerLimit) curU cur_in innerLimit depthIn) : mergeLoopBin inMf (innerRest0.length - innerLimit) u0 innerRest0 innerLimit depthIn =
    mergeLoopBin inMf (rest_in'.length - innerLimit) nextU rest_in' innerLimit depthIn := by
  have hlt := decodeKey_length_lt hdk_in
  have hle := ProtoPrefixStep.length_le (hinMf curU tag_in wt_in depthIn) hok_in
  refine hloop_in.trans ?_
  obtain ⟨f, hf⟩ : ∃ f, cur_in.length - innerLimit = f + 1 := ⟨cur_in.length - innerLimit - 1, by omega⟩
  rw [hf, mergeLoopBin.eq_def]; simp only [Nat.not_le_of_gt hgt_in, ↓reduceIte, hdk_in, hok_in, Except.toOption]; exact CryptoVerification.SpqrV1.Prost.MessageMerge.mergeLoopBin_fuel hinMf
    (rest_in'.length - innerLimit) rest_in' innerLimit f (rest_in'.length - innerLimit) nextU depthIn
    (Nat.le_refl _) (by omega) (Nat.le_refl _)
theorem inner_none_of_field_err_gen {curU : MIn} {cur_in rest_in : List (BitVec 8)} {innerLimit depthIn : Nat} {tag_in : BitVec 32} {wt_in : WireType} {ef : DecodeErr} (hgt_in : innerLimit < cur_in.length) (hdk_in : decodeKey cur_in = .ok ((tag_in, wt_in), rest_in)) (herr_in : inMf curU tag_in wt_in rest_in depthIn = .error ef) :
    mergeLoopBin inMf (cur_in.length - innerLimit) curU cur_in innerLimit depthIn = none := by
  obtain ⟨f, hf⟩ : ∃ f, cur_in.length - innerLimit = f + 1 := ⟨cur_in.length - innerLimit - 1, by omega⟩
  rw [hf, mergeLoopBin.eq_def]; simp [Nat.not_le_of_gt hgt_in, hdk_in, herr_in, Except.toOption]
theorem inner_none_of_dk_err_gen {curU : MIn} {cur_in : List (BitVec 8)} {innerLimit depthIn : Nat} (hgt_in : innerLimit < cur_in.length) (hdk_err : (decodeKey cur_in).toOption = none) : mergeLoopBin inMf (cur_in.length - innerLimit) curU cur_in innerLimit depthIn = none := by
  obtain ⟨f, hf⟩ : ∃ f, cur_in.length - innerLimit = f + 1 := ⟨cur_in.length - innerLimit - 1, by omega⟩
  rw [hf, mergeLoopBin.eq_def]; simp [Nat.not_le_of_gt hgt_in, hdk_err]
theorem inner_none_of_eof_gen {curU : MIn} {cur_in : List (BitVec 8)} {innerLimit depthIn : Nat} (hle_in : cur_in.length ≤ innerLimit) (hne_in : cur_in.length ≠ innerLimit) : mergeLoopBin inMf (cur_in.length - innerLimit) curU cur_in innerLimit depthIn = none := by rw [mergeLoopBin.eq_def]; simp [hle_in, hne_in]
theorem mergeLoopBin_limit_le_of_some : ∀ {fuel : Nat} {m mF : MOut} {cur : List (BitVec 8)} {limit depth : Nat}, mergeLoopBin outMf fuel m cur limit depth = some mF → limit ≤ cur.length
  | _, _, _, cur, limit, _, h => by
    rw [mergeLoopBin.eq_def] at h
    by_cases hle : cur.length ≤ limit
    · simp only [hle, ↓reduceIte] at h
      by_cases heq : cur.length = limit <;> [omega; simp [heq] at h]
    · omega
theorem inner_has_step_lin (hinMf : ∀ u tag wt d, ProtoPrefixStep (fun bs => inMf u tag wt bs d)) {C E kOut avail curP pa_in depthOut depthMid depthIn : Nat} {mOut0 curM : MOut} {inM0 : MIn} {bs rest0 cur rest innerRest0 cur_in : List (BitVec 8)} {len innerLen : BitVec 64} {tagOut : BitVec 32}
    (hgt_out : rest0.length - len.toNat < cur.length) (hdk_out : decodeKey cur = .ok ((tagOut, .lengthDelimited), rest)) (hdv_in : decodeVarint rest = .ok (innerLen, innerRest0)) (hlen_in : innerLen.toNat ≤ innerRest0.length) (hcur_in_le : cur_in.length ≤ innerRest0.length) (hgt_in : innerRest0.length - innerLen.toNat < cur_in.length) (hd : depthMid = depthIn + 1)
    (hout_split : ∀ nextM rest', outMf curM tagOut .lengthDelimited rest depthMid = .ok (nextM, rest') → ∃ u', mergeMessage inMf .lengthDelimited inM0 rest depthMid = .ok (u', rest')) (hb_out : LoopBudget outMf C E kOut avail mOut0 bs depthOut curM cur (rest0.length - len.toNat) depthMid curP) (hp_le : curP - C * (innerRest0.length - cur_in.length) ≤ pa_in) : C ≤ pa_in := by
  have hdk_lt := decodeKey_length_lt hdk_out; have hdv_lt := decodeVarint_length_lt hdv_in
  have hbound : C * (innerRest0.length - cur_in.length + 1) ≤ curP := by
    unfold LoopBudget at hb_out
    rcases hmlO : mergeLoopBin outMf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depthMid with _ | mF
    · simp only [hmlO] at hb_out; have hd_le : innerRest0.length - cur_in.length + 1 ≤ cur.length := (by omega); exact Nat.le_trans (Nat.mul_le_mul_left C hd_le) (by omega)
    · simp only [hmlO] at hb_out
      obtain ⟨f, hf⟩ : ∃ f, cur.length - (rest0.length - len.toNat) = f + 1 := ⟨cur.length - (rest0.length - len.toNat) - 1, by omega⟩
      rw [hf, mergeLoopBin.eq_def] at hmlO; simp only [Nat.not_le_of_gt hgt_out, ↓reduceIte, hdk_out, Except.toOption] at hmlO; cases hmf_eq : outMf curM tagOut .lengthDelimited rest depthMid with
      | error _ => simp [hmf_eq] at hmlO
      | ok p =>
        obtain ⟨nextM, rest'⟩ := p; simp only [hmf_eq] at hmlO; have ⟨u', hu'⟩ := hout_split nextM rest' hmf_eq; have hbin : mergeMessageBin inMf .lengthDelimited inM0 rest depthIn = some (u', rest') := (by rw [mergeMessageBin_eq_proto_mergeMessage hinMf, ← hd, hu']; rfl); have hnot_lt_in : ¬ (innerRest0.length < innerLen.toNat) := by omega
        unfold mergeMessageBin at hbin
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hdv_in, Except.toOption, hnot_lt_in] at hbin
        cases hml : mergeLoopBin inMf (innerRest0.length - (innerRest0.length - innerLen.toNat)) inM0 innerRest0 (innerRest0.length - innerLen.toNat) depthIn with
        | none => simp [hml] at hbin
        | some u'' =>
          simp only [hml, Option.some.injEq, Prod.mk.injEq] at hbin
          have hr'_len : rest'.length = innerRest0.length - innerLen.toNat := (by rw [← hbin.2]; simp [List.length_drop]); have hlim_le := mergeLoopBin_limit_le_of_some hmlO; have hd_le : innerRest0.length - cur_in.length + 1 ≤ cur.length - (rest0.length - len.toNat) := (by omega); exact Nat.le_trans (Nat.mul_le_mul_left C hd_le) (by omega)
  have hmul : C * (innerRest0.length - cur_in.length) + C = C * (innerRest0.length - cur_in.length + 1) := (Nat.mul_succ C _).symm; omega
theorem innerBudgetU_init {mode : BudgetMode} {Cp Ep Cs Es kOut pa sa curP curS depthOut depthMid depthIn : Nat} {fOut0 curFOut nextFOut : FOut} {mOut0 curM : MOut} {inF0 : FIn} {inM0 : MIn} {bs rest0 cur rest innerRest0 : List (BitVec 8)} {len innerLen : BitVec 64} {tagOut : BitVec 32}
    (hgt_out : rest0.length - len.toNat < cur.length) (hdk_out : decodeKey cur = .ok ((tagOut, .lengthDelimited), rest)) (_hdv_in : decodeVarint rest = .ok (innerLen, innerRest0)) (_hlen_in : innerLen.toNat ≤ innerRest0.length) (hcan_sc : mode = .canon → ∀ f' cp cs, outSc curFOut curM tagOut .lengthDelimited rest = some (f', cp, cs) →
    f' = nextFOut ∧ ∃ rf, mergeLoopCanon inMf inSc (innerRest0.length - (innerRest0.length - innerLen.toNat)) inF0 inM0 innerRest0 (innerRest0.length - innerLen.toNat) depthIn = some (rf, cp, cs)) (hb_out : LoopBudgetU mode outMf outSc Cp Ep Cs Es kOut pa sa fOut0 mOut0 bs depthOut curFOut curM cur (rest0.length - len.toNat) depthMid curP curS) :
    InnerBudgetU mode inMf inSc Cp Cs curP curS inF0 inM0 innerRest0 (innerRest0.length - innerLen.toNat) depthIn inF0 inM0 innerRest0 curP curS := by
  cases mode with
  | linear => dsimp only [InnerBudgetU]; simp
  | canon =>
    dsimp only [LoopBudgetU] at hb_out; obtain ⟨finOut, totOutP, totOutS, remOutP, remOutS, htotO, hremO, h1, h2⟩ := hb_out
    obtain ⟨f, hf⟩ : ∃ f, cur.length - (rest0.length - len.toNat) = f + 1 := ⟨cur.length - (rest0.length - len.toNat) - 1, by omega⟩
    rw [hf, mergeLoopCanon.eq_def] at hremO; simp only [Nat.not_le_of_gt hgt_out, ↓reduceIte, hdk_out, Except.toOption] at hremO
    rcases hsc : outSc curFOut curM tagOut .lengthDelimited rest with _ | ⟨f', cp, cs⟩
    · simp [hsc] at hremO
    · simp only [hsc] at hremO
      rcases hmf : outMf curM tagOut .lengthDelimited rest depthMid with _ | ⟨nextM, rest'⟩
      · simp [hmf] at hremO
      · simp only [hmf] at hremO
        rcases hrec : mergeLoopCanon outMf outSc f f' nextM rest' (rest0.length - len.toNat) depthMid with _ | ⟨f'', rp, rs⟩
        · simp [hrec] at hremO
        · simp only [hrec, Option.some.injEq, Prod.mk.injEq] at hremO; obtain ⟨_, hcp, hcs⟩ := hremO; obtain ⟨_, rf, hml⟩ := hcan_sc rfl f' cp cs hsc
          exact ⟨rf, cp, cs, cp, cs, hml, hml, by omega, by omega, by omega, by omega⟩
theorem innerBudgetU_varint_le {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp} (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block) (hinMf : ∀ u tag wt d, ProtoPrefixStep (fun bs => inMf u tag wt bs d))
    {kOut pa sa curP curS pa_in sa_in depthOut depthMid depthIn : Nat} {fOut0 curFOut : FOut} {mOut0 curM : MOut} {inF0 curF : FIn} {inM0 curU : MIn} {bs rest0 cur rest innerRest0 cur_in : List (BitVec 8)} {len innerLen : BitVec 64} {tagOut : BitVec 32} (hgt_out : rest0.length - len.toNat < cur.length) (hdk_out : decodeKey cur = .ok ((tagOut, .lengthDelimited), rest))
    (hdv_in : decodeVarint rest = .ok (innerLen, innerRest0)) (hlen_in : innerLen.toNat ≤ innerRest0.length) (hcur_in_le : cur_in.length ≤ innerRest0.length) (hgt_in : innerRest0.length - innerLen.toNat < cur_in.length) (hd : depthMid = depthIn + 1) (hout_split : ∀ nextM rest', outMf curM tagOut .lengthDelimited rest depthMid = .ok (nextM, rest') →
    ∃ u', mergeMessage inMf .lengthDelimited inM0 rest depthMid = .ok (u', rest')) (hb_out : LoopBudgetU mode outMf outSc deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots kOut pa sa fOut0 mOut0 bs depthOut curFOut curM cur (rest0.length - len.toNat) depthMid curP curS)
    (hb_in : InnerBudgetU mode inMf inSc deps.stepPhys deps.stepSlots curP curS inF0 inM0 innerRest0 (innerRest0.length - innerLen.toNat) depthIn curF curU cur_in pa_in sa_in) : deps.varintPhys ≤ pa_in ∧ deps.varintSlots ≤ sa_in := by
  cases mode with
  | canon => have hv := deps.h_canon_varint rfl; rw [hv.1, hv.2]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | linear =>
    have hstepP := inner_has_step_lin hinMf hgt_out hdk_out hdv_in hlen_in hcur_in_le hgt_in hd hout_split hb_out.1 hb_in.1; have hstepS := inner_has_step_lin hinMf hgt_out hdk_out hdv_in hlen_in hcur_in_le hgt_in hd hout_split hb_out.2 hb_in.2; have hep := deps.errPhys_bounds; have hes := deps.errSlots_bounds
    have hsp := deps.stepPhys_bounds; have hss := deps.stepSlots_bounds; omega
theorem innerBudgetU_err_of_none {mode : BudgetMode} (houtMf : ∀ m tag wt d, ProtoPrefixStep (fun bs => outMf m tag wt bs d)) (hinMf : ∀ u tag wt d, ProtoPrefixStep (fun bs => inMf u tag wt bs d)) {Cp Ep Cs Es kOut pa sa curP curS pa_in sa_in depthOut depthMid depthIn : Nat} {fOut0 curFOut : FOut} {mOut0 curM : MOut} {inF0 curF : FIn} {inM0 curU : MIn}
    {bs rest0 cur rest innerRest0 cur_in : List (BitVec 8)} {len innerLen : BitVec 64} {tagOut : BitVec 32} (hdv0 : decodeVarint bs = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length) (hgt_out : rest0.length - len.toNat < cur.length) (hdk_out : decodeKey cur = .ok ((tagOut, .lengthDelimited), rest))
    (hdv_in : decodeVarint rest = .ok (innerLen, innerRest0)) (hlen_in : innerLen.toNat ≤ innerRest0.length) (hd : depthOut = depthMid + 1) (hd2 : depthMid = depthIn + 1) (herr_out : ∀ e_in, mergeMessage inMf .lengthDelimited inM0 rest depthMid = .error e_in → outMf curM tagOut .lengthDelimited rest depthMid = .error e_in)
    (hnone_in : mergeLoopBin inMf (cur_in.length - (innerRest0.length - innerLen.toNat)) curU cur_in (innerRest0.length - innerLen.toNat) depthIn = none) (hloop_in : mergeLoopBin inMf (innerRest0.length - (innerRest0.length - innerLen.toNat)) inM0 innerRest0 (innerRest0.length - innerLen.toNat) depthIn =
    mergeLoopBin inMf (cur_in.length - (innerRest0.length - innerLen.toNat)) curU cur_in (innerRest0.length - innerLen.toNat) depthIn) (hloop_eq : mergeLoopBin outMf (rest0.length - (rest0.length - len.toNat)) mOut0 rest0 (rest0.length - len.toNat) depthMid = mergeLoopBin outMf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depthMid)
    (hb_out : LoopBudgetU mode outMf outSc Cp Ep Cs Es kOut pa sa fOut0 mOut0 bs depthOut curFOut curM cur (rest0.length - len.toNat) depthMid curP curS) (hb_in : InnerBudgetU mode inMf inSc Cp Cs curP curS inF0 inM0 innerRest0 (innerRest0.length - innerLen.toNat) depthIn curF curU cur_in pa_in sa_in) :
    mode = .linear ∧ ∃ e, mergeMessage outMf .lengthDelimited mOut0 bs depthOut = .error e ∧ pa - msgPhysNeedU mode outMf outSc Cp Ep kOut .lengthDelimited fOut0 mOut0 bs depthOut + Cp * rest.length + Cp + (kOut + 1) * Ep ≤ curP ∧ sa - msgSlotsNeedU mode outMf outSc Cs Es kOut .lengthDelimited fOut0 mOut0 bs depthOut + Cs * rest.length + Cs + (kOut + 1) * Es ≤ curS := by
  have hnot_lt_in : ¬ (innerRest0.length < innerLen.toNat) := (by omega); have hsub_bin_none : mergeMessageBin inMf .lengthDelimited inM0 rest depthIn = none := by unfold mergeMessageBin; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hdv_in, Except.toOption, hnot_lt_in, hloop_in, hnone_in]
  obtain ⟨e_in, he_in⟩ : ∃ e_in, mergeMessage inMf .lengthDelimited inM0 rest depthMid = .error e_in := by
    cases h : mergeMessage inMf .lengthDelimited inM0 rest depthMid with
    | error e => exact ⟨e, rfl⟩
    | ok p =>
      have hbin : mergeMessageBin inMf .lengthDelimited inM0 rest depthIn = some p := by rw [mergeMessageBin_eq_proto_mergeMessage hinMf, ← hd2, h]; rfl
      rw [hsub_bin_none] at hbin; exact nomatch hbin
  have hmf_err := herr_out e_in he_in
  cases mode with
  | canon =>
    dsimp only [InnerBudgetU] at hb_in; obtain ⟨_, _, _, _, _, _, hrem, _⟩ := hb_in
    obtain ⟨_, huF⟩ := mergeLoopCanon_to_bin _ _ _ _ _ _ _ _ _ hrem; rw [hnone_in] at huF; exact nomatch huF
  | linear =>
    refine ⟨rfl, ?_⟩
    have hnot_lt_out : ¬ (rest0.length < len.toNat) := by omega
    have hnone_out : mergeMessageBin outMf .lengthDelimited mOut0 bs depthMid = none := by
      unfold mergeMessageBin; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hdv0, Except.toOption, hnot_lt_out, hloop_eq]
      obtain ⟨f, hf⟩ : ∃ f, cur.length - (rest0.length - len.toNat) = f + 1 := ⟨cur.length - (rest0.length - len.toNat) - 1, by omega⟩
      rw [hf, mergeLoopBin.eq_def]; simp [Nat.not_le_of_gt hgt_out, hdk_out, hmf_err, Except.toOption]
    obtain ⟨e, he⟩ : ∃ e, mergeMessage outMf .lengthDelimited mOut0 bs depthOut = .error e := by
      cases h : mergeMessage outMf .lengthDelimited mOut0 bs depthOut with
      | error e => exact ⟨e, rfl⟩
      | ok p =>
        have hbin : mergeMessageBin outMf .lengthDelimited mOut0 bs depthMid = some p := by rw [mergeMessageBin_eq_proto_mergeMessage houtMf, ← hd, h]; rfl
        rw [hnone_out] at hbin; exact nomatch hbin
    exact ⟨e, he, LibsignalBinary.Proofs.Spqr.ProtoMergeStep.loopBudget_step_err hgt_out hdk_out hmf_err hb_out.1, LibsignalBinary.Proofs.Spqr.ProtoMergeStep.loopBudget_step_err hgt_out hdk_out hmf_err hb_out.2⟩
theorem innerBudgetU_step_not_canon {mode : BudgetMode} {Cp Cs curP curS pa_in sa_in innerLimit depthIn : Nat} {inF0 curF : FIn} {inM0 curU : MIn} {innerRest0 cur_in rest_in : List (BitVec 8)} {tag_in : BitVec 32} {wt_in : WireType} (hgt_in : innerLimit < cur_in.length) (hdk_in : decodeKey cur_in = .ok ((tag_in, wt_in), rest_in))
    (hsc_none : inSc curF curU tag_in wt_in rest_in = none) (hb_in : InnerBudgetU mode inMf inSc Cp Cs curP curS inF0 inM0 innerRest0 innerLimit depthIn curF curU cur_in pa_in sa_in) : mode = .linear := by
  cases mode with
  | linear => rfl
  | canon =>
    dsimp only [InnerBudgetU] at hb_in; obtain ⟨_, _, _, _, _, _, hrem, _⟩ := hb_in
    obtain ⟨f, hf⟩ : ∃ f, cur_in.length - innerLimit = f + 1 := ⟨cur_in.length - innerLimit - 1, by omega⟩
    rw [hf, mergeLoopCanon.eq_def] at hrem; simp [Nat.not_le_of_gt hgt_in, hdk_in, hsc_none, Except.toOption] at hrem
theorem innerBudgetU_step_ok {mode : BudgetMode} (hinMf : ∀ u tag wt d, ProtoPrefixStep (fun bs => inMf u tag wt bs d)) {Cp Cs curP curS pa_in sa_in pa_in' sa_in' costP costS innerLimit depthIn : Nat} {inF0 curF nextF : FIn} {inM0 curU nextU : MIn} {innerRest0 cur_in rest_in rest_in' : List (BitVec 8)}
    {tag_in : BitVec 32} {wt_in : WireType} (hcur_in_le : cur_in.length ≤ innerRest0.length) (hgt_in : innerLimit < cur_in.length) (hdk_in : decodeKey cur_in = .ok ((tag_in, wt_in), rest_in)) (hok_in : inMf curU tag_in wt_in rest_in depthIn = .ok (nextU, rest_in'))
    (hcost_lin : mode = .linear → costP ≤ Cp * (cur_in.length - rest_in'.length) ∧ costS ≤ Cs * (cur_in.length - rest_in'.length)) (hcost_can : mode = .canon → inSc curF curU tag_in wt_in rest_in = some (nextF, costP, costS)) (hpa_in' : pa_in - costP ≤ pa_in') (hsa_in' : sa_in - costS ≤ sa_in')
    (hloop_in : mergeLoopBin inMf (innerRest0.length - innerLimit) inM0 innerRest0 innerLimit depthIn = mergeLoopBin inMf (cur_in.length - innerLimit) curU cur_in innerLimit depthIn) (hb_in : InnerBudgetU mode inMf inSc Cp Cs curP curS inF0 inM0 innerRest0 innerLimit depthIn curF curU cur_in pa_in sa_in) :
    mergeLoopBin inMf (innerRest0.length - innerLimit) inM0 innerRest0 innerLimit depthIn = mergeLoopBin inMf (rest_in'.length - innerLimit) nextU rest_in' innerLimit depthIn ∧ InnerBudgetU mode inMf inSc Cp Cs curP curS inF0 inM0 innerRest0 innerLimit depthIn nextF nextU rest_in' pa_in' sa_in' := by
  refine ⟨inner_step_loop_gen hinMf hgt_in hdk_in hok_in hloop_in, ?_⟩
  have hlt := decodeKey_length_lt hdk_in; have hle := ProtoPrefixStep.length_le (hinMf curU tag_in wt_in depthIn) hok_in
  cases mode with
  | linear =>
    obtain ⟨hp, hs⟩ := hb_in; obtain ⟨hcp, hcs⟩ := hcost_lin rfl; have hmulP : Cp * (innerRest0.length - cur_in.length) + Cp * (cur_in.length - rest_in'.length) = Cp * (innerRest0.length - rest_in'.length) := by rw [← Nat.mul_add]; congr 1; omega
    have hmulS : Cs * (innerRest0.length - cur_in.length) + Cs * (cur_in.length - rest_in'.length) = Cs * (innerRest0.length - rest_in'.length) := by rw [← Nat.mul_add]; congr 1; omega
    exact ⟨by omega, by omega⟩
  | canon =>
    dsimp only [InnerBudgetU] at hb_in ⊢
    obtain ⟨finF, totP, totS, remP, remS, htot, hrem, h1, h2, h3, h4⟩ := hb_in
    obtain ⟨f, hf⟩ : ∃ f, cur_in.length - innerLimit = f + 1 := ⟨cur_in.length - innerLimit - 1, by omega⟩
    rw [hf, mergeLoopCanon.eq_def] at hrem; simp only [Nat.not_le_of_gt hgt_in, ↓reduceIte, hdk_in, hcost_can rfl, hok_in, Except.toOption] at hrem
    rcases hrec : mergeLoopCanon inMf inSc f nextF nextU rest_in' innerLimit depthIn with _ | ⟨f'', rp, rs⟩
    · simp [hrec] at hrem
    · simp only [hrec, Option.some.injEq, Prod.mk.injEq] at hrem; rcases hrem with ⟨rfl, rfl, rfl⟩
      have hrec' : mergeLoopCanon inMf inSc (rest_in'.length - innerLimit) nextF nextU rest_in' innerLimit depthIn = some (f'', rp, rs) := by rw [← mergeLoopCanon_fuel hinMf (rest_in'.length - innerLimit) rest_in' innerLimit f (rest_in'.length - innerLimit) nextF nextU depthIn (Nat.le_refl _) (by omega) (Nat.le_refl _)]; exact hrec
      exact ⟨f'', totP, totS, rp, rs, htot, hrec', by omega, by omega, by omega, by omega⟩
theorem innerBudgetU_bytes_budget {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp} (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block) (hinMf : ∀ u tag wt d, ProtoPrefixStep (fun bs => inMf u tag wt bs d))
    {kOut pa sa curP curS pa_in sa_in depthOut depthMid depthIn : Nat} {fOut0 curFOut : FOut} {mOut0 curM : MOut} {inF0 curF nextF : FIn} {inM0 curU : MIn} {bs rest0 cur rest innerRest0 cur_in rest_in : List (BitVec 8)} {len innerLen : BitVec 64} {tagOut tag_in : BitVec 32} {wt_in : WireType} {fresh : Bool}
    (hgt_out : rest0.length - len.toNat < cur.length) (hdk_out : decodeKey cur = .ok ((tagOut, .lengthDelimited), rest)) (hdv_in : decodeVarint rest = .ok (innerLen, innerRest0)) (hlen_in : innerLen.toNat ≤ innerRest0.length) (hcur_in_le : cur_in.length ≤ innerRest0.length) (hgt_in : innerRest0.length - innerLen.toNat < cur_in.length)
    (hdk_in : decodeKey cur_in = .ok ((tag_in, wt_in), rest_in)) (hd : depthMid = depthIn + 1) (hout_split : ∀ nextM rest', outMf curM tagOut .lengthDelimited rest depthMid = .ok (nextM, rest') → ∃ u', mergeMessage inMf .lengthDelimited inM0 rest depthMid = .ok (u', rest')) (hcan_b : mode = .canon → ∀ f' cp cs, inSc curF curU tag_in wt_in rest_in = some (f', cp, cs) →
    fresh = true ∧ f' = nextF ∧ (∃ newBs r', mergeBytes wt_in rest_in = .ok (newBs, r')) ∧ cp = bytesCostP .canon deps.bytesPhys wt_in rest_in ∧ cs = bytesCostS .canon deps.bytesSlots wt_in rest_in)
    (hb_out : LoopBudgetU mode outMf outSc deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots kOut pa sa fOut0 mOut0 bs depthOut curFOut curM cur (rest0.length - len.toNat) depthMid curP curS) (hb_in : InnerBudgetU mode inMf inSc deps.stepPhys deps.stepSlots curP curS inF0 inM0 innerRest0 (innerRest0.length - innerLen.toNat) depthIn curF curU cur_in pa_in sa_in) :
    bytesCostP mode deps.bytesPhys wt_in rest_in ≤ pa_in ∧ bytesCostS mode deps.bytesSlots wt_in rest_in ≤ sa_in ∧ (mode = .canon → fresh = true ∧ ∃ newBs r', mergeBytes wt_in rest_in = .ok (newBs, r')) ∧ (mode = .canon → inSc curF curU tag_in wt_in rest_in = some (nextF, bytesCostP mode deps.bytesPhys wt_in rest_in, bytesCostS mode deps.bytesSlots wt_in rest_in)) := by
  cases mode with
  | linear =>
    have hsp := inner_has_step_lin hinMf hgt_out hdk_out hdv_in hlen_in hcur_in_le hgt_in hd hout_split hb_out.1 hb_in.1; have hss := inner_has_step_lin hinMf hgt_out hdk_out hdv_in hlen_in hcur_in_le hgt_in hd hout_split hb_out.2 hb_in.2; have hsb := deps.stepPhys_bounds; have hssb := deps.stepSlots_bounds
    exact ⟨by dsimp only [bytesCostP]; omega, by dsimp only [bytesCostS]; omega, (fun h => nomatch h), (fun h => nomatch h)⟩
  | canon =>
    dsimp only [InnerBudgetU] at hb_in; obtain ⟨_, _, _, remP, remS, _, hrem, h1, h2, _⟩ := hb_in
    obtain ⟨f, hf⟩ : ∃ f, cur_in.length - (innerRest0.length - innerLen.toNat) = f + 1 := ⟨cur_in.length - (innerRest0.length - innerLen.toNat) - 1, by omega⟩
    rw [hf, mergeLoopCanon.eq_def] at hrem; simp only [Nat.not_le_of_gt hgt_in, ↓reduceIte, hdk_in, Except.toOption] at hrem
    rcases hsc : inSc curF curU tag_in wt_in rest_in with _ | ⟨f', cp, cs⟩
    · simp [hsc] at hrem
    · simp only [hsc] at hrem
      rcases hmf : inMf curU tag_in wt_in rest_in depthIn with _ | ⟨nextU, r'⟩
      · simp [hmf] at hrem
      · simp only [hmf] at hrem
        rcases hrec : mergeLoopCanon inMf inSc f f' nextU r' (innerRest0.length - innerLen.toNat) depthIn with _ | ⟨_, rp, rs⟩
        · simp [hrec] at hrem
        · simp only [hrec, Option.some.injEq, Prod.mk.injEq] at hrem; obtain ⟨_, hrp, hrs⟩ := hrem; obtain ⟨hfr, hf', hmb, hcp, hcs⟩ := hcan_b rfl f' cp cs hsc; subst hf' hcp hcs
          exact ⟨by omega, by omega, (fun _ => ⟨hfr, hmb⟩), (fun _ => rfl)⟩
theorem innerBudgetU_sub_msg_budget {mode : BudgetMode} (hinMf : ∀ u tag wt d, ProtoPrefixStep (fun bs => inMf u tag wt bs d)) {Cp Ep Cs Es kOut kSub pa sa curP curS pa_in sa_in depthOut depthMid depthIn : Nat} {fOut0 curFOut : FOut} {mOut0 curM : MOut} {inF0 curF nextF : FIn} {inM0 curU : MIn}
    {subF0 : SubF} {subInit : SubM} {bs rest0 cur rest innerRest0 cur_in rest_in : List (BitVec 8)} {len innerLen : BitVec 64} {tagOut tag_in : BitVec 32} {wt_in : WireType} (hk : kSub ≤ kOut) (hd : depthMid = depthIn + 1) (hgt_out : rest0.length - len.toNat < cur.length) (hdk_out : decodeKey cur = .ok ((tagOut, .lengthDelimited), rest))
    (hdv_in : decodeVarint rest = .ok (innerLen, innerRest0)) (hlen_in : innerLen.toNat ≤ innerRest0.length) (hcur_in_le : cur_in.length ≤ innerRest0.length) (hgt_in : innerRest0.length - innerLen.toNat < cur_in.length) (hdk_in : decodeKey cur_in = .ok ((tag_in, wt_in), rest_in))
    (hout_split : ∀ nextM rest', outMf curM tagOut .lengthDelimited rest depthMid = .ok (nextM, rest') → ∃ u', mergeMessage inMf .lengthDelimited inM0 rest depthMid = .ok (u', rest')) (hin_split : ∀ nextU rest_in', inMf curU tag_in wt_in rest_in depthIn = .ok (nextU, rest_in') → ∃ s', mergeMessage subMf wt_in subInit rest_in depthIn = .ok (s', rest_in'))
    (hcan_sub : mode = .canon → ∀ f' cp cs, inSc curF curU tag_in wt_in rest_in = some (f', cp, cs) → f' = nextF ∧ ∃ sf, mergeMsgCanon subMf subSc wt_in subF0 subInit rest_in depthIn = some (sf, cp, cs)) (hloop_in : mergeLoopBin inMf (innerRest0.length - (innerRest0.length - innerLen.toNat)) inM0 innerRest0 (innerRest0.length - innerLen.toNat) depthIn =
    mergeLoopBin inMf (cur_in.length - (innerRest0.length - innerLen.toNat)) curU cur_in (innerRest0.length - innerLen.toNat) depthIn) (hb_out : LoopBudgetU mode outMf outSc Cp Ep Cs Es kOut pa sa fOut0 mOut0 bs depthOut curFOut curM cur (rest0.length - len.toNat) depthMid curP curS)
    (hb_in : InnerBudgetU mode inMf inSc Cp Cs curP curS inF0 inM0 innerRest0 (innerRest0.length - innerLen.toNat) depthIn curF curU cur_in pa_in sa_in) : msgPhysNeedU mode subMf subSc Cp Ep kSub wt_in subF0 subInit rest_in depthIn ≤ pa_in ∧ msgSlotsNeedU mode subMf subSc Cs Es kSub wt_in subF0 subInit rest_in depthIn ≤ sa_in ∧
    (mode = .canon → (mergeMsgCanon subMf subSc wt_in subF0 subInit rest_in depthIn).isSome = true) ∧ (mode = .canon → inSc curF curU tag_in wt_in rest_in = some (nextF, msgPhysNeedU mode subMf subSc Cp Ep kSub wt_in subF0 subInit rest_in depthIn, msgSlotsNeedU mode subMf subSc Cs Es kSub wt_in subF0 subInit rest_in depthIn)) := by
  cases mode with
  | canon =>
    dsimp only [InnerBudgetU] at hb_in; obtain ⟨_, _, _, remP, remS, _, hrem, h1, h2, _⟩ := hb_in
    obtain ⟨f, hf⟩ : ∃ f, cur_in.length - (innerRest0.length - innerLen.toNat) = f + 1 := ⟨cur_in.length - (innerRest0.length - innerLen.toNat) - 1, by omega⟩
    rw [hf, mergeLoopCanon.eq_def] at hrem; simp only [Nat.not_le_of_gt hgt_in, ↓reduceIte, hdk_in, Except.toOption] at hrem
    rcases hsc : inSc curF curU tag_in wt_in rest_in with _ | ⟨f', cp, cs⟩
    · simp [hsc] at hrem
    · simp only [hsc] at hrem
      rcases hmf : inMf curU tag_in wt_in rest_in depthIn with _ | ⟨nextU, r'⟩
      · simp [hmf] at hrem
      · simp only [hmf] at hrem
        rcases hrec : mergeLoopCanon inMf inSc f f' nextU r' (innerRest0.length - innerLen.toNat) depthIn with _ | ⟨_, rp, rs⟩
        · simp [hrec] at hrem
        · simp only [hrec, Option.some.injEq, Prod.mk.injEq] at hrem; obtain ⟨_, hrp, hrs⟩ := hrem; obtain ⟨hf', sf, hmc⟩ := hcan_sub rfl f' cp cs hsc; subst hf'; have hmp : msgPhysNeedU .canon subMf subSc Cp Ep kSub wt_in subF0 subInit rest_in depthIn = cp := by simp [msgPhysNeedU, hmc]
          have hms : msgSlotsNeedU .canon subMf subSc Cs Es kSub wt_in subF0 subInit rest_in depthIn = cs := by simp [msgSlotsNeedU, hmc]
          rw [hmp, hms]; exact ⟨by omega, by omega, (fun _ => by simp [hmc]), (fun _ => rfl)⟩
  | linear =>
    have hdk_out_lt := decodeKey_length_lt hdk_out; have hdv_in_lt := decodeVarint_length_lt hdv_in; have hdk_in_lt := decodeKey_length_lt hdk_in
    have haux : ∀ (C E avail cP pIn : Nat), LoopBudget outMf C E kOut avail mOut0 bs depthOut curM cur (rest0.length - len.toNat) depthMid cP → cP - C * (innerRest0.length - cur_in.length) ≤ pIn → mergePhysNeed subMf C E kSub wt_in subInit rest_in depthIn ≤ pIn := by
      intro C E avail cP pIn hbo hle_in; unfold LoopBudget at hbo
      rcases hmlO : mergeLoopBin outMf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depthMid with _ | mF
      · simp only [hmlO] at hbo; unfold mergePhysNeed
        rcases hsub : mergeMessage subMf wt_in subInit rest_in depthIn with _ | ⟨s', rest_sub⟩
        · dsimp only; have h1 : C * (innerRest0.length - cur_in.length) + C * rest_in.length ≤ C * cur.length := (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left C (by omega)); have h2 : (kSub + 1) * E ≤ (kOut + 1) * E := Nat.mul_le_mul_right E (by omega); omega
        · dsimp only; have h1 : C * (innerRest0.length - cur_in.length) + C * (rest_in.length - rest_sub.length) ≤ C * cur.length := (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left C (by omega)); omega
      · simp only [hmlO] at hbo
        obtain ⟨fO, hfO⟩ : ∃ f, cur.length - (rest0.length - len.toNat) = f + 1 := ⟨cur.length - (rest0.length - len.toNat) - 1, by omega⟩
        rw [hfO, mergeLoopBin.eq_def] at hmlO; simp only [Nat.not_le_of_gt hgt_out, ↓reduceIte, hdk_out, Except.toOption] at hmlO; cases hmfO : outMf curM tagOut .lengthDelimited rest depthMid with
        | error _ => simp [hmfO] at hmlO
        | ok pO =>
          obtain ⟨nextM, rest'⟩ := pO; simp only [hmfO] at hmlO; have ⟨u', hu'⟩ := hout_split nextM rest' hmfO; have hbin : mergeMessageBin inMf .lengthDelimited inM0 rest depthIn = some (u', rest') := (by rw [mergeMessageBin_eq_proto_mergeMessage hinMf, ← hd, hu']; rfl); have hnot_lt_in : ¬ (innerRest0.length < innerLen.toNat) := by omega
          unfold mergeMessageBin at hbin; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hdv_in, Except.toOption, hnot_lt_in] at hbin
          cases hmlI : mergeLoopBin inMf (innerRest0.length - (innerRest0.length - innerLen.toNat)) inM0 innerRest0 (innerRest0.length - innerLen.toNat) depthIn with
          | none => simp [hmlI] at hbin
          | some u'' =>
            simp only [hmlI, Option.some.injEq, Prod.mk.injEq] at hbin
            have hr'_len : rest'.length = innerRest0.length - innerLen.toNat := (by rw [← hbin.2]; simp [List.length_drop]); have hlim_le := mergeLoopBin_limit_le_of_some hmlO; rw [hloop_in] at hmlI
            obtain ⟨fI, hfI⟩ : ∃ f, cur_in.length - (innerRest0.length - innerLen.toNat) = f + 1 := ⟨cur_in.length - (innerRest0.length - innerLen.toNat) - 1, by omega⟩
            rw [hfI, mergeLoopBin.eq_def] at hmlI; simp only [Nat.not_le_of_gt hgt_in, ↓reduceIte, hdk_in, Except.toOption] at hmlI; cases hmfI : inMf curU tag_in wt_in rest_in depthIn with
            | error _ => simp [hmfI] at hmlI
            | ok pI =>
              obtain ⟨nextU, rest_in'⟩ := pI; simp only [hmfI] at hmlI; have hlimI_le := mergeLoopBin_limit_le_of_some hmlI; obtain ⟨s', hs'⟩ := hin_split nextU rest_in' hmfI; unfold mergePhysNeed; rw [hs']; dsimp only
              have h1 : C * (innerRest0.length - cur_in.length) + C * (rest_in.length - rest_in'.length) ≤ C * (cur.length - (rest0.length - len.toNat)) := (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left C (by omega)); omega
    exact ⟨haux _ _ _ _ _ hb_out.1 hb_in.1, haux _ _ _ _ _ hb_out.2 hb_in.2, (fun h => nomatch h), (fun h => nomatch h)⟩
theorem innerBudgetU_exit_loopU {mode : BudgetMode} (houtMf : ∀ m tag wt d, ProtoPrefixStep (fun bs => outMf m tag wt bs d)) {Cp Ep Cs Es kOut pa sa curP curS pa_in sa_in depthOut depthMid depthIn : Nat} {fOut0 curFOut nextFOut : FOut} {mOut0 curM nextM : MOut} {inF0 curF : FIn} {inM0 curU : MIn}
    {bs rest0 cur rest innerRest0 cur_in : List (BitVec 8)} {len innerLen : BitVec 64} {tagOut : BitVec 32} (hgt_out : rest0.length - len.toNat < cur.length) (hdk_out : decodeKey cur = .ok ((tagOut, .lengthDelimited), rest)) (hdv_in : decodeVarint rest = .ok (innerLen, innerRest0)) (hlen_in : innerLen.toNat ≤ innerRest0.length)
    (heq_lim_in : cur_in.length = innerRest0.length - innerLen.toNat) (hok_out : outMf curM tagOut .lengthDelimited rest depthMid = .ok (nextM, cur_in)) (hcan_sc : mode = .canon → ∀ f' cp cs, outSc curFOut curM tagOut .lengthDelimited rest = some (f', cp, cs) → f' = nextFOut ∧ ∃ rf, mergeLoopCanon inMf inSc (innerRest0.length - (innerRest0.length - innerLen.toNat)) inF0 inM0
    innerRest0 (innerRest0.length - innerLen.toNat) depthIn = some (rf, cp, cs)) (hloop_eq : mergeLoopBin outMf (rest0.length - (rest0.length - len.toNat)) mOut0 rest0 (rest0.length - len.toNat) depthMid = mergeLoopBin outMf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depthMid)
    (hb_out : LoopBudgetU mode outMf outSc Cp Ep Cs Es kOut pa sa fOut0 mOut0 bs depthOut curFOut curM cur (rest0.length - len.toNat) depthMid curP curS) (hb_in : InnerBudgetU mode inMf inSc Cp Cs curP curS inF0 inM0 innerRest0 (innerRest0.length - innerLen.toNat) depthIn curF curU cur_in pa_in sa_in) :
    mergeLoopBin outMf (rest0.length - (rest0.length - len.toNat)) mOut0 rest0 (rest0.length - len.toNat) depthMid = mergeLoopBin outMf (cur_in.length - (rest0.length - len.toNat)) nextM cur_in (rest0.length - len.toNat) depthMid ∧
    LoopBudgetU mode outMf outSc Cp Ep Cs Es kOut pa sa fOut0 mOut0 bs depthOut nextFOut nextM cur_in (rest0.length - len.toNat) depthMid pa_in sa_in := by
  have hdk_lt := decodeKey_length_lt hdk_out; have hdv_lt := decodeVarint_length_lt hdv_in
  refine ⟨inner_step_loop_gen houtMf hgt_out hdk_out hok_out hloop_eq, ?_⟩
  cases mode with
  | linear =>
    have hpa : curP - Cp * (cur.length - cur_in.length) ≤ pa_in := le_trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left Cp (by omega)) curP) hb_in.1; have hsa : curS - Cs * (cur.length - cur_in.length) ≤ sa_in := le_trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left Cs (by omega)) curS) hb_in.2
    exact ⟨LibsignalBinary.Proofs.Spqr.ProtoMergeStep.loopBudget_step_ok houtMf hgt_out hdk_out hok_out (Nat.le_refl _) hpa hb_out.1, LibsignalBinary.Proofs.Spqr.ProtoMergeStep.loopBudget_step_ok houtMf hgt_out hdk_out hok_out (Nat.le_refl _) hsa hb_out.2⟩
  | canon =>
    dsimp only [LoopBudgetU] at hb_out ⊢; dsimp only [InnerBudgetU] at hb_in
    obtain ⟨finOut, totOutP, totOutS, remOutP, remOutS, htotO, hremO, h1, h2⟩ := hb_out
    obtain ⟨finIn, totInP, totInS, remInP, remInS, htotIn, hremIn, hi1, hi2, hi3, hi4⟩ := hb_in
    rw [mergeLoopCanon.eq_def] at hremIn; simp only [heq_lim_in, Nat.le_refl, ↓reduceIte, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hremIn
    rcases hremIn with ⟨_, rfl, rfl⟩
    obtain ⟨f, hf⟩ : ∃ f, cur.length - (rest0.length - len.toNat) = f + 1 := ⟨cur.length - (rest0.length - len.toNat) - 1, by omega⟩
    rw [hf, mergeLoopCanon.eq_def] at hremO; simp only [Nat.not_le_of_gt hgt_out, ↓reduceIte, hdk_out, Except.toOption] at hremO
    rcases hsc : outSc curFOut curM tagOut .lengthDelimited rest with _ | ⟨f', cp, cs⟩
    · simp [hsc] at hremO
    · simp only [hsc, hok_out] at hremO
      rcases hrec : mergeLoopCanon outMf outSc f f' nextM cur_in (rest0.length - len.toNat) depthMid with _ | ⟨f'', rp, rs⟩
      · simp [hrec] at hremO
      · simp only [hrec, Option.some.injEq, Prod.mk.injEq] at hremO; rcases hremO with ⟨rfl, rfl, rfl⟩
        rcases hcan_sc rfl f' cp cs hsc with ⟨rfl, rf, hml⟩
        rw [htotIn, Option.some.injEq, Prod.mk.injEq] at hml; rcases hml with ⟨_, rfl, rfl⟩
        have hrec' : mergeLoopCanon outMf outSc (cur_in.length - (rest0.length - len.toNat)) f' nextM cur_in (rest0.length - len.toNat) depthMid = some (f'', rp, rs) := by
          rw [← mergeLoopCanon_fuel houtMf (cur_in.length - (rest0.length - len.toNat)) cur_in (rest0.length - len.toNat) f (cur_in.length - (rest0.length - len.toNat)) f' nextM depthMid (Nat.le_refl _) (by omega) (Nat.le_refl _)]; exact hrec
        exact ⟨f'', totOutP, totOutS, rp, rs, htotO, hrec', by omega, by omega⟩

end InnerBudget

/-! ## 2. Unified Generic V5 Chunked Merge Framework -/
elab "prog_branch_as " h:ident : tactic => do
  Lean.Elab.Tactic.evalTactic (← `(tactic| split))
  if (← Lean.Elab.Tactic.getGoals).length < 2 then
    Lean.Elab.Tactic.evalTactic (← `(tactic| split_ifs with h_br_cond))
  let g1 :: g2 :: rest ← Lean.Elab.Tactic.getGoals | throwError "prog_branch_as: expected 2 goals"
  let g1' ← g1.withContext do
    let some d1 := (← Lean.getLCtx).lastDecl | throwError "prog_branch_as: empty lctx 1"
    let (_, g1') ← (← g1.assert h.getId d1.type (.fvar d1.fvarId)).intro1P; pure g1'
  let g2' ← g2.withContext do
    let some d2 := (← Lean.getLCtx).lastDecl | throwError "prog_branch_as: empty lctx 2"
    let htmp ← Lean.MonadQuotation.addMacroScope `htmp_br; let (_, g2a) ← (← g2.assert htmp d2.type (.fvar d2.fvarId)).intro1P
    Lean.Elab.Tactic.setGoals [g2a]
    Lean.Elab.Tactic.evalTactic (← `(tactic| have $h := Bool.eq_false_iff.mpr $(Lean.mkIdent htmp)))
    let [g2b] ← Lean.Elab.Tactic.getGoals | throwError "prog_branch_as: unexpected goal count"
    pure g2b
  Lean.Elab.Tactic.setGoals (g1' :: g2' :: rest)
@[expose] def chProg (fnL2 : V4Fn) (hints : Arm64AtomHints) : MidProg := MidProg.add MidProg.empty 100
    { fn := fnL2, cc := 0, abPred := fun ab => ProofLib.Arm64.V4.FrameChunksAbLayout hints.frameSize hints.chunks ab }
structure ChEnv (M : Type) where
  onExit : ProcessOutcome → Prop
  pl : LinkPlacement
  ctx : SepProp
  hPers : SepPersistent ctx
  mode : BudgetMode
  heap : Nat → Nat → SepProp
  block : BitVec 64 → Nat → SepProp
  deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block
  fnL2 : V4Fn
  hints : Arm64AtomHints
  Own : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → M → SepProp
  mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))
  sc : Unit → M → BitVec 32 → WireType → List (BitVec 8) → Option (Unit × Nat × Nat)
  hpre : ∀ m tag wt d, ProtoPrefixStep (fun bs => mf m tag wt bs d)
  vecOk : M → Nat → Nat → Prop
  ext : Arm64EnvCtx
  (msgPtr bufPtrPtr slicePtr dataPtr errBuf : BitVec 64)
  dq : Dfrac
  msg : M
  bs : List (BitVec 8)
  (physAvail slotsAvail : Nat)
  ab : AllocaId → BitVec 64
  (preSlot preSlotU : SepProp)
  hbs_max : bs.length ≤ deps.maxWireLen
  herrBnd : errBuf.toNat + 48 ≤ 2 ^ 64
  hPreToU : preSlot ⊢ |==> preSlotU
  hAlloca : (preSlotU ∗ ptsToUninit errBuf 48) ⊢ midAllocaRes arm64V4Arch.logic fnL2.allocas ab
abbrev ChEnv.physNeed {M : Type} (E : ChEnv M) (wt : WireType) : Nat := msgPhysNeedU E.mode E.mf E.sc E.deps.stepPhys E.deps.errPhys 3 wt () E.msg E.bs 99
abbrev ChEnv.slotsNeed {M : Type} (E : ChEnv M) (wt : WireType) : Nat := msgSlotsNeedU E.mode E.mf E.sc E.deps.stepSlots E.deps.errSlots 3 wt () E.msg E.bs 99
abbrev ChEnv.C {M : Type} (E : ChEnv M) (wt : WireType) : MidBlockCtx arm64V4Arch .erased := chCtx (chProg E.fnL2 E.hints) E.ext E.onExit E.fnL2 E.Own E.mf E.heap E.block wt
    E.msgPtr E.bufPtrPtr E.slicePtr E.dataPtr E.dq E.msg E.bs E.physAvail E.slotsAvail
    (E.physNeed wt) (E.slotsNeed wt) E.ab
abbrev ChEnv.wp {M : Type} (E : ChEnv M) (wt : WireType) (b : BlockId) (args : List Val) : SepProp := (E.C wt).wpBlk b args
abbrev ChEnv.errState {M : Type} (E : ChEnv M) (mErr : M) (pa sa : Nat) : SepProp := E.Own E.block E.msgPtr .full mErr ∗ ptsToU64 E.bufPtrPtr .full E.slicePtr ∗ ptsToUninit E.slicePtr 16 ∗ ptsTo E.dataPtr E.dq E.bs ∗ E.heap pa sa
abbrev ChEnv.okState {M : Type} (E : ChEnv M) (m' : M) (cur : List (BitVec 8)) (pa sa : Nat) : SepProp := E.preSlot ∗ ptsToUninit E.errBuf 48 ∗ E.Own E.block E.msgPtr .full m' ∗ ProstSubCursorOwn E.bufPtrPtr E.slicePtr E.dataPtr E.bs cur ∗ ptsTo E.dataPtr E.dq E.bs ∗ E.heap pa sa
abbrev ChEnv.OuterIH {M : Type} (E : ChEnv M) (bOutLoop : BlockId) (outCarry : List (BitVec 8) → BitVec 64 → List Val) (rest0 : List (BitVec 8)) (len : BitVec 64) (cur : List (BitVec 8)) : Prop := ∀ (nextM : M) (nextCur : List (BitVec 8)) (nextP nextS : Nat),
    nextCur.length < cur.length → nextCur.length ≤ rest0.length →
    nextCur = E.bs.drop (E.bs.length - nextCur.length) →
    E.vecOk nextM nextCur.length E.deps.maxVecCap →
    mergeLoopBin E.mf (rest0.length - (rest0.length - len.toNat)) E.msg rest0 (rest0.length - len.toNat) 98 = mergeLoopBin E.mf (nextCur.length - (rest0.length - len.toNat)) nextM nextCur (rest0.length - len.toNat) 98 →
    LoopBudgetU E.mode E.mf E.sc E.deps.stepPhys E.deps.errPhys E.deps.stepSlots E.deps.errSlots 3
      E.physAvail E.slotsAvail () E.msg E.bs 99 () nextM nextCur (rest0.length - len.toNat) 98 nextP nextS →
    E.okState nextM nextCur nextP nextS ⊢ E.wp .lengthDelimited bOutLoop (outCarry rest0 len)

/-! ### 2.1 Generic Return, Error-From, Error-Store, & Error-Push Theorems -/
theorem ch_physNeed_lin {M : Type} (E : ChEnv M) (wt : WireType) (hlin : E.mode = .linear) : E.physNeed wt = mergePhysNeed E.mf E.deps.stepPhys E.deps.errPhys 3 wt E.msg E.bs 99 := by dsimp only [ChEnv.physNeed, msgPhysNeedU]; split <;> [rfl; exact absurd (by assumption) (by simp [hlin])]
theorem ch_slotsNeed_lin {M : Type} (E : ChEnv M) (wt : WireType) (hlin : E.mode = .linear) : E.slotsNeed wt = mergeSlotsNeed E.mf E.deps.stepSlots E.deps.errSlots 3 wt E.msg E.bs 99 := by dsimp only [ChEnv.slotsNeed, msgSlotsNeedU]; split <;> [rfl; exact absurd (by assumption) (by simp [hlin])]
theorem ch_loopBudgetU_lin {M F : Type} {mode : BudgetMode} {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))} {sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)} {Cp Ep Cs Es k availP availS d0 d curP curS lim : Nat} {f0 curF : F} {m0 curM : M} {bs cur : List (BitVec 8)} (hlin : mode = .linear) :
    LoopBudgetU mode mf sc Cp Ep Cs Es k availP availS f0 m0 bs d0 curF curM cur lim d curP curS = (LoopBudget mf Cp Ep k availP m0 bs d0 curM cur lim d curP ∧ LoopBudget mf Cs Es k availS m0 bs d0 curM cur lim d curS) := by
  subst hlin; rfl
theorem ch_msgPhysNeedU_lin {M F : Type} {mode : BudgetMode} {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))} {sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)} {C E k d : Nat} {wt : WireType} {f0 : F} {m : M} {bs : List (BitVec 8)} (hlin : mode = .linear) :
    msgPhysNeedU mode mf sc C E k wt f0 m bs d = mergePhysNeed mf C E k wt m bs d := by
  subst hlin; rfl
theorem ch_msgSlotsNeedU_lin {M F : Type} {mode : BudgetMode} {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))} {sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)} {C E k d : Nat} {wt : WireType} {f0 : F} {m : M} {bs : List (BitVec 8)} (hlin : mode = .linear) :
    msgSlotsNeedU mode mf sc C E k wt f0 m bs d = mergeSlotsNeed mf C E k wt m bs d := by
  subst hlin; rfl
theorem ch_innerBudgetU_lin {U F : Type} {mode : BudgetMode} {umf : U → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (U × List (BitVec 8))} {usc : F → U → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)} {Cp Cs outP outS lim d curP curS : Nat} {f0 curF : F} {u0 curU : U} {ir0 cur : List (BitVec 8)} (hlin : mode = .linear) :
    InnerBudgetU mode umf usc Cp Cs outP outS f0 u0 ir0 lim d curF curU cur curP curS = (outP - Cp * (ir0.length - cur.length) ≤ curP ∧ outS - Cs * (ir0.length - cur.length) ≤ curS) := by
  subst hlin; rfl
theorem ch_loopBudgetU_canon {M F : Type} {mode : BudgetMode} {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))} {sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)} {Cp Ep Cs Es k availP availS d0 d curP curS lim : Nat} {f0 curF : F} {m0 curM : M} {bs cur : List (BitVec 8)} (hcan : mode = .canon)
    (hb : LoopBudgetU mode mf sc Cp Ep Cs Es k availP availS f0 m0 bs d0 curF curM cur lim d curP curS) : ∃ rf remP remS, mergeLoopCanon mf sc (cur.length - lim) curF curM cur lim d = some (rf, remP, remS) := by
  subst hcan; obtain ⟨_, _, _, _, _, _, hrem, _, _⟩ := hb; exact ⟨_, _, _, hrem⟩
theorem ch_bytesCostP_lin {mode : BudgetMode} {bp : Nat} {wt : WireType} {cur : List (BitVec 8)} (h : mode = .linear) : bytesCostP mode bp wt cur = bp := by subst h; rfl
theorem ch_bytesCostS_lin {mode : BudgetMode} {bs_ : Nat} {wt : WireType} {cur : List (BitVec 8)} (h : mode = .linear) : bytesCostS mode bs_ wt cur = bs_ := by subst h; rfl
theorem ch_err_rem_lin {M : Type} (E : ChEnv M) {wt : WireType} {e : DecodeErr} {curP curS k : Nat} (hlin : E.mode = .linear) (hmm : mergeMessage E.mf wt E.msg E.bs 99 = .error e) (hpa_rem : E.physAvail - msgPhysNeedU E.mode E.mf E.sc E.deps.stepPhys E.deps.errPhys 3 wt () E.msg E.bs 99 ≤ curP - k * E.deps.errPhys)
    (hsa_rem : E.slotsAvail - msgSlotsNeedU E.mode E.mf E.sc E.deps.stepSlots E.deps.errSlots 3 wt () E.msg E.bs 99 ≤ curS - k * E.deps.errSlots) : E.physAvail - E.physNeed wt ≤ curP - k * E.deps.errPhys ∧ E.slotsAvail - E.slotsNeed wt ≤ curS - k * E.deps.errSlots := by
  refine ⟨?_, ?_⟩; { rw [ch_physNeed_lin E _ hlin]; rw [ch_msgPhysNeedU_lin hlin] at hpa_rem; dsimp only [mergePhysNeed] at hpa_rem ⊢; rw [hmm] at hpa_rem ⊢; dsimp only at hpa_rem ⊢; omega }
  rw [ch_slotsNeed_lin E _ hlin]; rw [ch_msgSlotsNeedU_lin hlin] at hsa_rem; dsimp only [mergeSlotsNeed, mergePhysNeed] at hsa_rem ⊢; rw [hmm] at hsa_rem ⊢; dsimp only at hsa_rem ⊢; omega
theorem ch_errRet_gen {M : Type} (E : ChEnv M) (wt : WireType) (bErrRet : BlockId) (hStep : ∀ (boxPtr : BitVec 64) (P : SepProp), (P ⊢ (E.C wt).post [.int .w64 boxPtr]) → (P ⊢ E.wp wt bErrRet [.int .w64 boxPtr])) (_hlin : E.mode = .linear) (mErr : M) (boxPtr : BitVec 64) (k : Nat) (hk : k ≤ 3) (pa' sa' : Nat) (e : DecodeErr)
    (hmm : mergeMessage E.mf wt E.msg E.bs 99 = .error e) (hpa' : E.physAvail - E.physNeed wt ≤ pa') (hsa' : E.slotsAvail - E.slotsNeed wt ≤ sa') : (E.preSlotU ∗ ptsToUninit E.errBuf 48 ∗ E.errState mErr pa' sa' ∗ ProstDecodeErrOwn E.block boxPtr k) ⊢ E.wp wt bErrRet [.int .w64 boxPtr] := by
  refine hStep boxPtr _ ?_; dsimp only [ChEnv.C, chCtx]; ipm enter as [hpU, ha48, [hm, hb, hs, hd, hh], herr]; ipm have hal consuming [hpU, ha48] by E.hAlloca; ipm have herr3 consuming herr by prostDecodeErrOwn_mono E.block boxPtr hk; ipm update intro; ipm goal split left [hal]; { ipm frame }; ipm goal apply by (ch_ret_err (pa := pa') (sa := sa') mErr hmm hpa' hsa'); ipm frame
theorem ch_errRetC_gen {M : Type} (E : ChEnv M) (wt : WireType) (bErrRet : BlockId) (hAbs : ProofLib.Core.V5.blockAbsorbsBupd E.fnL2 16 bErrRet true = true) (hStep : ∀ (boxPtr : BitVec 64) (P : SepProp), (P ⊢ (E.C wt).post [.int .w64 boxPtr]) → (P ⊢ E.wp wt bErrRet [.int .w64 boxPtr]))
    (hlin : E.mode = .linear) (mErr : M) (boxPtr : BitVec 64) (k : Nat) (hk : k ≤ 3) (pa' sa' : Nat) (e : DecodeErr) (hmm : mergeMessage E.mf wt E.msg E.bs 99 = .error e) (hpa' : E.physAvail - E.physNeed wt ≤ pa') (hsa' : E.slotsAvail - E.slotsNeed wt ≤ sa') : (E.preSlot ∗ ptsToUninit E.errBuf 48 ∗ E.errState mErr pa' sa' ∗ ProstDecodeErrOwn E.block boxPtr k) ⊢
    E.wp wt bErrRet [.int .w64 boxPtr] := by
  refine chCtx_elim_bupd_goal hAbs fun _ => ?_
  ipm enter as [hp, ha48, hes, herr]; ipm update hpU consuming hp by E.hPreToU
  ipm goal apply by (ch_errRet_gen E wt bErrRet hStep hlin mErr boxPtr k hk pa' sa' e hmm hpa' hsa'); ipm frame
theorem ch_ok_gen {M : Type} (E : ChEnv M) (bOk : BlockId) (hStep : ∀ (P : SepProp), (P ⊢ (E.C .lengthDelimited).post [.int .w64 0#64]) → (P ⊢ E.wp .lengthDelimited bOk [])) (mFin : M) (bsFin : List (BitVec 8)) (pa' sa' : Nat) (hmm : mergeMessage E.mf .lengthDelimited E.msg E.bs 99 = .ok (mFin, bsFin))
    (hpa' : E.physAvail - E.physNeed .lengthDelimited ≤ pa') (hsa' : E.slotsAvail - E.slotsNeed .lengthDelimited ≤ sa') : (E.preSlot ∗ ptsToUninit E.errBuf 48 ∗ E.Own E.block E.msgPtr .full mFin ∗ ProstBufCursorOwn E.bufPtrPtr E.slicePtr (E.dataPtr + BitVec.ofNat 64 (E.bs.length - bsFin.length)) bsFin ∗
    ptsTo E.dataPtr E.dq E.bs ∗ E.heap pa' sa') ⊢ E.wp .lengthDelimited bOk [] := by
  refine hStep _ ?_; dsimp only [ChEnv.C, chCtx]; ipm enter as [hp, ha48, hm, hbuf, hd, hh]; ipm update hpU consuming hp by E.hPreToU; ipm have hal consuming [hpU, ha48] by E.hAlloca; ipm update intro; ipm goal split left [hal]; { ipm frame }; ipm goal apply by (ch_ret_ok (pa := pa') (sa := sa') hmm hpa' hsa'); ipm frame
theorem ch_errFrom_gen {M : Type} (E : ChEnv M) (wt : WireType) (bFrom bNext : BlockId) (preS : SepProp) (errMult : Nat) (hmul : 1 ≤ errMult) (hCallFrom : ∀ (initBytes : List (BitVec 8)) (pa sa : Nat), E.mode = .linear → E.ext.calls 1 2 (chErrFromV5Spec E.heap E.block E.errBuf initBytes 0 pa sa))
    (hStep : ∀ (sp : V4CallSpec SepProp) (F : SepProp) (P_ret : BitVec 64 → SepProp), E.ext.calls 1 2 sp → (∀ rets, (sp.post [.int .w64 E.errBuf] rets ∗ F) ⊢ ∃ₛ boxPtr : BitVec 64, ⌜rets = [.int .w64 boxPtr]⌝ ∗ P_ret boxPtr) → (∀ boxPtr, P_ret boxPtr ⊢ E.wp wt bNext [.int .w64 boxPtr]) → (sp.pre [.int .w64 E.errBuf] ∗ F) ⊢ E.wp wt bFrom [])
    (hNext : ∀ (mErr : M) (boxPtr : BitVec 64) (pa' sa' : Nat) (e : DecodeErr), E.mode = .linear → mergeMessage E.mf wt E.msg E.bs 99 = .error e → (errMult - 1) * E.deps.errPhys ≤ pa' → (errMult - 1) * E.deps.errSlots ≤ sa' → E.physAvail - E.physNeed wt ≤ pa' - (errMult - 1) * E.deps.errPhys → E.slotsAvail - E.slotsNeed wt ≤ sa' - (errMult - 1) * E.deps.errSlots →
    (preS ∗ ptsToUninit E.errBuf 48 ∗ E.errState mErr pa' sa' ∗ ProstDecodeErrOwn E.block boxPtr 0) ⊢ E.wp wt bNext [.int .w64 boxPtr]) (hlin : E.mode = .linear) (mErr : M) (initBytes : List (BitVec 8)) (hlen_lo : 8 ≤ initBytes.length) (hlen_hi : initBytes.length ≤ 48) (hkind : ∃ k : Nat, k < 11 ∧ initBytes.take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k))
    (pa sa : Nat) (e : DecodeErr) (hmm : mergeMessage E.mf wt E.msg E.bs 99 = .error e) (hp_e : errMult * E.deps.errPhys ≤ pa) (hs_e : errMult * E.deps.errSlots ≤ sa) (hpa' : E.physAvail - E.physNeed wt ≤ pa - errMult * E.deps.errPhys) (hsa' : E.slotsAvail - E.slotsNeed wt ≤ sa - errMult * E.deps.errSlots) : (preS ∗ ptsTo E.errBuf .full initBytes ∗
    ptsToUninit (E.errBuf + BitVec.ofNat 64 initBytes.length) (48 - initBytes.length) ∗ E.errState mErr pa sa) ⊢ E.wp wt bFrom [] := by
  have hep_b := E.deps.errPhys_bounds; have hes_b := E.deps.errSlots_bounds; have hm1 : E.deps.errPhys + (errMult - 1) * E.deps.errPhys = errMult * E.deps.errPhys := by conv => rhs; rw [show errMult = 1 + (errMult - 1) by omega, Nat.add_mul, Nat.one_mul]
  have hm2 : E.deps.errSlots + (errMult - 1) * E.deps.errSlots = errMult * E.deps.errSlots := (by conv => rhs; rw [show errMult = 1 + (errMult - 1) by omega, Nat.add_mul, Nat.one_mul]); let F := preS ∗ E.Own E.block E.msgPtr .full mErr ∗ ptsToU64 E.bufPtrPtr .full E.slicePtr ∗ ptsToUninit E.slicePtr 16 ∗ ptsTo E.dataPtr E.dq E.bs
  refine Entails.trans ?_ (hStep (chErrFromV5Spec E.heap E.block E.errBuf initBytes 0 pa sa) F (fun boxPtr => preS ∗ ptsToUninit E.errBuf 48 ∗ E.errState mErr (pa - prostErrStepPhys) (sa - prostErrStepSlots) ∗ ProstDecodeErrOwn E.block boxPtr 0) (hCallFrom initBytes pa sa hlin) ?_ ?_)
  · dsimp only [chErrFromV5Spec, F]; ipm enter as [hp, hi, hr, [hm, hb, hs, hd, hh]]
    ipm goal split left [hi, hr, hh]
    · ipm goal split; { exact ⟨rfl, E.herrBnd, hlen_hi, hlen_lo, hkind, by omega, by omega⟩ }; ipm frame
    · ipm frame
  · intro rets; dsimp only [chErrFromV5Spec, F, ChEnv.errState]; ipm enter as [[exists boxPtr, [pure hr, hu, herr, hh']], [hp, hm, hb, hs, hd]]; ipm goal exists boxPtr; ipm goal split; { exact hr }; ipm frame
  · intro boxPtr; exact hNext mErr boxPtr (pa - prostErrStepPhys) (sa - prostErrStepSlots) e hlin hmm
      (by omega) (by omega) (by omega) (by omega)
theorem ch_errStore_gen {M : Type} (E : ChEnv M) (wt : WireType) (bStore bNext : BlockId) (preS : SepProp) (errMult : Nat) (hmul : 1 ≤ errMult) (hCallFrom : ∀ (initBytes : List (BitVec 8)) (pa sa : Nat), E.mode = .linear → E.ext.calls 1 2 (chErrFromV5Spec E.heap E.block E.errBuf initBytes 0 pa sa))
    (hStep : ∀ (kindVal : BitVec 64) (sp : V4CallSpec SepProp) (F : SepProp) (P_ret : BitVec 64 → SepProp) (P_tail : SepProp), E.ext.calls 1 2 sp → ((ptsTo E.errBuf .full (leBytes64 kindVal) ∗ P_tail) ⊢ (sp.pre [.int .w64 E.errBuf] ∗ F)) → (∀ rets, (sp.post [.int .w64 E.errBuf] rets ∗ F) ⊢ ∃ₛ boxPtr : BitVec 64, ⌜rets = [.int .w64 boxPtr]⌝ ∗ P_ret boxPtr) →
    (∀ boxPtr, P_ret boxPtr ⊢ E.wp wt bNext [.int .w64 boxPtr]) → (ptsToUninit E.errBuf 8 ∗ P_tail) ⊢ E.wp wt bStore [.int .w64 kindVal]) (hNext : ∀ (mErr : M) (boxPtr : BitVec 64) (pa' sa' : Nat) (e : DecodeErr), E.mode = .linear → mergeMessage E.mf wt E.msg E.bs 99 = .error e → (errMult - 1) * E.deps.errPhys ≤ pa' → (errMult - 1) * E.deps.errSlots ≤ sa' →
    E.physAvail - E.physNeed wt ≤ pa' - (errMult - 1) * E.deps.errPhys → E.slotsAvail - E.slotsNeed wt ≤ sa' - (errMult - 1) * E.deps.errSlots → (preS ∗ ptsToUninit E.errBuf 48 ∗ E.errState mErr pa' sa' ∗ ProstDecodeErrOwn E.block boxPtr 0) ⊢ E.wp wt bNext [.int .w64 boxPtr])
    (hlin : E.mode = .linear) (mErr : M) (k : Nat) (hk : k < 11) (tailBs : List (BitVec 8)) (ht : tailBs.length ≤ 40) (pa sa : Nat) (e : DecodeErr) (hmm : mergeMessage E.mf wt E.msg E.bs 99 = .error e) (hp_e : errMult * E.deps.errPhys ≤ pa) (hs_e : errMult * E.deps.errSlots ≤ sa) (hpa' : E.physAvail - E.physNeed wt ≤ pa - errMult * E.deps.errPhys)
    (hsa' : E.slotsAvail - E.slotsNeed wt ≤ sa - errMult * E.deps.errSlots) : (preS ∗ ptsToUninit E.errBuf 8 ∗ ptsTo (E.errBuf + 8#64) .full tailBs ∗ ptsToUninit (E.errBuf + BitVec.ofNat 64 (8 + tailBs.length)) (40 - tailBs.length) ∗ E.errState mErr pa sa) ⊢ E.wp wt bStore [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 k)] := by
  have hep_b := E.deps.errPhys_bounds; have hes_b := E.deps.errSlots_bounds; have hm1 : E.deps.errPhys + (errMult - 1) * E.deps.errPhys = errMult * E.deps.errPhys := by conv => rhs; rw [show errMult = 1 + (errMult - 1) by omega, Nat.add_mul, Nat.one_mul]
  have hm2 : E.deps.errSlots + (errMult - 1) * E.deps.errSlots = errMult * E.deps.errSlots := (by conv => rhs; rw [show errMult = 1 + (errMult - 1) by omega, Nat.add_mul, Nat.one_mul]); let kindVal := 0x8000000000000000#64 + BitVec.ofNat 64 k; let init := leBytes64 kindVal ++ tailBs; have hkt := pm_errKind_tail_ok k hk tailBs ht
  have hjoin : (ptsTo E.errBuf .full (leBytes64 kindVal) ∗ ptsTo (E.errBuf + 8#64) .full tailBs) ⊢ ptsTo E.errBuf .full init := by have h := ptsTo_append (addr := E.errBuf) (dq := .full) (bs1 := leBytes64 kindVal) (bs2 := tailBs) (by rw [length_leBytes64]; omega); rw [length_leBytes64] at h; exact Entails.of_eq h.symm
  have hlen_init : init.length = 8 + tailBs.length := (by simp [init]); let F := preS ∗ E.Own E.block E.msgPtr .full mErr ∗ ptsToU64 E.bufPtrPtr .full E.slicePtr ∗ ptsToUninit E.slicePtr 16 ∗ ptsTo E.dataPtr E.dq E.bs
  let P_tail := preS ∗ ptsTo (E.errBuf + 8#64) .full tailBs ∗ ptsToUninit (E.errBuf + BitVec.ofNat 64 (8 + tailBs.length)) (40 - tailBs.length) ∗ E.errState mErr pa sa
  refine Entails.trans (by ipm enter as [hp, hu8, ht1, ht2, hes]; dsimp only [P_tail]; ipm frame : _ ⊢ ptsToUninit E.errBuf 8 ∗ P_tail) ?_; refine hStep kindVal (chErrFromV5Spec E.heap E.block E.errBuf init 0 pa sa) F
    (fun boxPtr => preS ∗ ptsToUninit E.errBuf 48 ∗ E.errState mErr (pa - prostErrStepPhys) (sa - prostErrStepSlots) ∗ ProstDecodeErrOwn E.block boxPtr 0)
    P_tail (hCallFrom init pa sa hlin) ?_ ?_ ?_
  · dsimp only [chErrFromV5Spec, F, P_tail, ChEnv.errState]; ipm enter as [h8, [hp, htl, hrem, hm, hb, hs, hd, hh]]
    ipm have hi consuming [h8, htl] by hjoin
    have hrem_eq : ptsToUninit (E.errBuf + BitVec.ofNat 64 (8 + tailBs.length)) (40 - tailBs.length) = ptsToUninit (E.errBuf + BitVec.ofNat 64 init.length) (48 - init.length) := (by rw [hlen_init]; congr 1; omega); ipm have hrem' consuming hrem by (Entails.of_eq hrem_eq)
    ipm goal split left [hi, hrem', hh]
    · ipm goal split; { exact ⟨rfl, E.herrBnd, hkt.1, hkt.2.1, hkt.2.2, by omega, by omega⟩ }; ipm frame
    · ipm frame
  · intro rets; dsimp only [chErrFromV5Spec, F, ChEnv.errState]; ipm enter as [[exists boxPtr, [pure hr, hu, herr, hh']], [hp, hm, hb, hs, hd]]; ipm goal exists boxPtr; ipm goal split; { exact hr }; ipm frame
  · intro boxPtr; exact hNext mErr boxPtr (pa - prostErrStepPhys) (sa - prostErrStepSlots) e hlin hmm
      (by omega) (by omega) (by omega) (by omega)

/-! ### 2.2 Generic Outer Sub-Message (`PolyEnc`, `PolyDec`, & Direct `Unchunked`), Skip, Loop, & Entry -/
theorem ch_errPush_gen {M : Type} (E : ChEnv M) (wt : WireType) (symPush : SymId) (bPush bNext : BlockId) (errMult : Nat) (hmul : 1 ≤ errMult) (hAbsNext : ProofLib.Core.V5.blockAbsorbsBupd E.fnL2 16 bNext true = true) (hCallPush : ∀ (boxPtr : BitVec 64) (entry : ProstStackEntry) (k pa sa : Nat),
    E.mode = .linear → E.ext.calls symPush 5 (chErrPushV5Spec E.heap E.block E.errBuf boxPtr entry k pa sa)) (hStep : ∀ (entry : ProstStackEntry) (boxPtr : BitVec 64) (sp : V4CallSpec SepProp) (F P_done : SepProp), E.ext.calls symPush 5 sp → (∀ rets, (sp.post [.int .w64 E.errBuf, .int .w64 entry.msgPtr, .int .w64 entry.msgLen,
    .int .w64 entry.fieldPtr, .int .w64 entry.fieldLen] rets ∗ F) ⊢ ⌜rets = []⌝ ∗ ptsTo E.errBuf .full (leBytes64 boxPtr) ∗ P_done) → ((ptsTo E.errBuf .full (leBytes64 boxPtr) ∗ P_done) ⊢ E.wp wt bNext [.int .w64 boxPtr]) → (sp.pre [.int .w64 E.errBuf, .int .w64 entry.msgPtr, .int .w64 entry.msgLen, .int .w64 entry.fieldPtr, .int .w64 entry.fieldLen] ∗ F) ⊢
    E.wp wt bPush [.int .w64 E.errBuf, .int .w64 entry.msgPtr, .int .w64 entry.msgLen, .int .w64 entry.fieldPtr, .int .w64 entry.fieldLen]) (hNext : ∀ (mErr : M) (boxPtr : BitVec 64) (k' : Nat) (pa' sa' : Nat) (e : DecodeErr), E.mode = .linear → k' + (errMult - 1) ≤ 3 → mergeMessage E.mf wt E.msg E.bs 99 = .error e →
    (errMult - 1) * E.deps.errPhys ≤ pa' → (errMult - 1) * E.deps.errSlots ≤ sa' → E.physAvail - E.physNeed wt ≤ pa' - (errMult - 1) * E.deps.errPhys → E.slotsAvail - E.slotsNeed wt ≤ sa' - (errMult - 1) * E.deps.errSlots → (E.preSlot ∗ ptsToUninit E.errBuf 48 ∗ E.errState mErr pa' sa' ∗ ProstDecodeErrOwn E.block boxPtr k') ⊢ E.wp wt bNext [.int .w64 boxPtr])
    (hlin : E.mode = .linear) (mErr : M) (boxPtr msgStr msgLen fldStr fldLen : BitVec 64) (k : Nat) (hk : k + errMult ≤ 3) (pa sa : Nat) (e : DecodeErr) (hmm : mergeMessage E.mf wt E.msg E.bs 99 = .error e) (hp_e : (errMult - 1) * E.deps.errPhys + prostErrStepPhys ≤ pa) (hs_e : (errMult - 1) * E.deps.errSlots + prostErrStepSlots ≤ sa)
    (hpa' : E.physAvail - E.physNeed wt ≤ pa - prostErrStepPhys - (errMult - 1) * E.deps.errPhys) (hsa' : E.slotsAvail - E.slotsNeed wt ≤ sa - prostErrStepSlots - (errMult - 1) * E.deps.errSlots) : (E.preSlot ∗ ptsTo E.errBuf .full (leBytes64 boxPtr) ∗ ptsToUninit (E.errBuf + 8#64) 40 ∗ E.errState mErr pa sa ∗ ProstDecodeErrOwn E.block boxPtr k) ⊢
    E.wp wt bPush [.int .w64 E.errBuf, .int .w64 msgStr, .int .w64 msgLen, .int .w64 fldStr, .int .w64 fldLen] := by
  let entry : ProstStackEntry := ⟨msgStr, msgLen, fldStr, fldLen⟩; let F := E.preSlot ∗ ptsToUninit (E.errBuf + 8#64) 40 ∗ E.Own E.block E.msgPtr .full mErr ∗ ptsToU64 E.bufPtrPtr .full E.slicePtr ∗ ptsToUninit E.slicePtr 16 ∗ ptsTo E.dataPtr E.dq E.bs
  let P_done := ∃ₛ pa' sa' : Nat,
    ⌜pa - prostErrStepPhys ≤ pa' ∧ sa - prostErrStepSlots ≤ sa'⌝ ∗
    E.preSlot ∗ ptsToUninit (E.errBuf + 8#64) 40 ∗ E.errState mErr pa' sa' ∗
    ProstDecodeErrOwn E.block boxPtr (k + 1)
  refine Entails.trans ?_ (hStep entry boxPtr (chErrPushV5Spec E.heap E.block E.errBuf boxPtr entry k pa sa) F P_done (hCallPush boxPtr entry k pa sa hlin) ?_ ?_)
  · dsimp only [chErrPushV5Spec, F]; ipm enter as [hp, hbox, ha40, [hm, hbp, hsp, hd, hh], herr]
    ipm goal split left [hbox, herr, hh]
    · ipm goal split; { exact ⟨rfl, by omega, by omega, by omega⟩ }; ipm frame
    · ipm frame
  · intro rets; dsimp only [chErrPushV5Spec, F, P_done, ChEnv.errState]; ipm enter as [[exists pa', [exists sa', [[pure hr, pure hp', pure hs'], hbox, herr', hh']]], [hp, ha40, hm, hbp, hsp, hd]]
    ipm goal split; · exact hr
    ipm frame [hbox]; ipm goal exists pa', sa'; ipm goal split; { exact ⟨hp', hs'⟩ }; ipm frame
  · refine chCtx_elim_bupd_goal hAbsNext fun _ => ?_; dsimp only [P_done]; ipm enter as [hbox, [exists pa', [exists sa', [[pure hp', pure hs'], hp, ha40, hes, herr']]]]; ipm update ha8 consuming hbox by ptsTo_u64_to_uninit E.errBuf boxPtr; ipm have ha48 consuming [ha8, ha40] by (Entails.of_eq (uninit_split_8 E.errBuf 48 (by decide) (by decide)).symm)
    ipm goal apply by (hNext mErr boxPtr (k + 1) pa' sa' e hlin (by omega) hmm (by omega) (by omega) (by omega) (by omega)); ipm frame
theorem ch_stackLeAll_gen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp} (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block) (frameSize : Nat) (hfr : frameSize ≤ 160) (_hfr2 : frameSize + 5440 ≤ 5600)
    (symPush symSkip : SymId) (symExtra1 symExtra2 : Option SymId) (stkExtra1 stkExtra2 stkDefault : Nat) (he1 : stkExtra1 ≤ deps.stackNeedU 2 5600 - frameSize) (he2 : stkExtra2 ≤ deps.stackNeedU 2 5600 - frameSize) (hdef : stkDefault ≤ deps.stackNeedU 2 5600 - frameSize) : ∀ s : SymId, s ≠ 100 → (if s == 100 then deps.stackNeedU 2 5600 else if s == 0 then deps.varintStack
    else if s == 1 then if mode == .linear then 32 + deps.allocStack else 0 else if s == symPush then if mode == .linear then 176 + Nat.max deps.allocStack deps.reallocStack else 0 else if s == symSkip then if mode == .linear then deps.skipStack else 0 else if symExtra1.any (· == s) then stkExtra1 else if symExtra2.any (· == s) then stkExtra2
    else stkDefault) ≤ deps.stackNeedU 2 5600 - frameSize := by
  have hstk := deps.baseCalleeStack_bounds; have hvar := AutoArm64W1S3StepDefs.stackNeedU_varint_le deps 2 5600 frameSize (by omega) (by omega); intro s hs100; simp only [beq_false_of_ne hs100, Bool.false_eq_true, ↓reduceIte]
  split_ifs with h0 h1 h2 h3 h4 h5 h6 h7 h8
  all_goals first
    | exact hvar | exact he1 | exact he2 | exact hdef | exact Nat.zero_le _
    | (cases mode with
       | linear => have hb := stackNeedU_lin_base_le deps 2 5600 frameSize (by omega); omega
       | canon => simp_all)

/-! ### 2.2 Generic Outer Sub-Message, Skip, Loop, & Entry Theorems -/
theorem sep_false_elim {Q : SepProp} : (⌜False⌝ : SepProp) ⊢ Q := by ipm enter as pure hf; cases hf
theorem ch_outerSubMsg_gen {M SubM SubF : Type} (E : ChEnv M) (subFlex : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → SubM → SepProp) (subOwn : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → SubM → SepProp) (subMf : SubM → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (SubM × List (BitVec 8)))
    (subSc : SubF → SubM → BitVec 32 → WireType → List (BitVec 8) → Option (SubF × Nat × Nat)) (subF0 : SubF) (subK : Nat) (hk : subK < 3) (symSub : SymId) (ccSub : CallConvId) (bCall bPush bOutLoop : BlockId) (outCarry : List (BitVec 8) → BitVec 64 → List Val) (callBlkArgs : List (BitVec 8) → BitVec 64 → BitVec 64 → List Val)
    (subPtr : BitVec 64) (tag : BitVec 32) (wtVal : BitVec 64) (wt_f : WireType) (rest0 cur rest : List (BitVec 8)) (len : BitVec 64) (curM : M) (curP curS : Nat) (subInit : SubM) (FieldRest : SepProp) (setFld : SubM → M) (hdv0 : decodeVarint E.bs = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length)
    (hcur_le : cur.length ≤ rest0.length) (hgt : rest0.length - len.toNat < cur.length) (hr_sub : rest = E.bs.drop (E.bs.length - rest.length)) (hdk : decodeKey cur = .ok ((tag, wt_f), rest)) (hwt_tr : wtVal.truncate 8 = wt_f.toU32.truncate 8) (herr_imp : ∀ e, mergeMessage subMf wt_f subInit rest 98 = .error e → E.mf curM tag wt_f rest 98 = .error e)
    (hok_imp : ∀ s' rest', mergeMessage subMf wt_f subInit rest 98 = .ok (s', rest') → E.mf curM tag wt_f rest 98 = .ok (setFld s', rest')) (hcan_sub : E.mode = .canon → ∀ f' cp cs, E.sc () curM tag wt_f rest = some (f', cp, cs) → f' = () ∧ ∃ sf, mergeMsgCanon subMf subSc wt_f subF0 subInit rest 98 = some (sf, cp, cs))
    (hpack : ∀ s', (subOwn E.block subPtr .full s' ∗ FieldRest) ⊢ E.Own E.block E.msgPtr .full (setFld s')) (hvec_step : ∀ s' rest', mergeMessage subMf wt_f subInit rest 98 = .ok (s', rest') → E.vecOk (setFld s') rest'.length E.deps.maxVecCap) (hloop_eq : mergeLoopBin E.mf (rest0.length - (rest0.length - len.toNat)) E.msg rest0 (rest0.length - len.toNat) 98 =
    mergeLoopBin E.mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 98) (hb : LoopBudgetU E.mode E.mf E.sc E.deps.stepPhys E.deps.errPhys E.deps.stepSlots E.deps.errSlots 3 E.physAvail E.slotsAvail () E.msg E.bs 99 () curM cur (rest0.length - len.toNat) 98 curP curS)
    (hCallSub : (E.mode = .canon → (mergeMsgCanon subMf subSc wt_f subF0 subInit rest 98).isSome = true) → E.ext.calls symSub ccSub (chSubMsgV5Spec ccSub subFlex subOwn subMf E.heap E.block wt_f 98 subK subPtr E.bufPtrPtr E.slicePtr E.dataPtr E.dq subInit E.bs rest curP curS (msgPhysNeedU E.mode subMf subSc E.deps.stepPhys E.deps.errPhys subK wt_f subF0 subInit rest 98)
    (msgSlotsNeedU E.mode subMf subSc E.deps.stepSlots E.deps.errSlots subK wt_f subF0 subInit rest 98))) (hCallBlk : ∀ (sp : V4CallSpec SepProp) (F P_ok : SepProp) (P_err : BitVec 64 → SepProp), E.ext.calls symSub ccSub sp → ((∀ rets, (sp.post [.int .w64 wtVal, .int .w64 subPtr, .int .w64 E.bufPtrPtr] rets ∗ F) ⊢ ⌜rets = [.int .w64 0#64]⌝ ∗ P_ok) ∨
    (∀ rets, (sp.post [.int .w64 wtVal, .int .w64 subPtr, .int .w64 E.bufPtrPtr] rets ∗ F) ⊢ ∃ₛ errPtr : BitVec 64, ⌜rets = [.int .w64 errPtr] ∧ errPtr ≠ 0#64⌝ ∗ ptsToUninit E.errBuf 8 ∗ P_err errPtr)) → (P_ok ⊢ E.wp .lengthDelimited bOutLoop (outCarry rest0 len)) → (∀ errPtr msgStr msgLen fldStr fldLen, errPtr ≠ 0#64 → (ptsTo E.errBuf .full (leBytes64 errPtr) ∗ P_err errPtr) ⊢
    E.wp .lengthDelimited bPush [.int .w64 E.errBuf, .int .w64 msgStr, .int .w64 msgLen, .int .w64 fldStr, .int .w64 fldLen]) → (sp.pre [.int .w64 wtVal, .int .w64 subPtr, .int .w64 E.bufPtrPtr] ∗ F) ⊢ E.wp .lengthDelimited bCall (callBlkArgs rest0 len wtVal)) (hOutPush : ∀ (mErr : M) (boxPtr msgStr msgLen fldStr fldLen : BitVec 64) (pa sa : Nat) (e : DecodeErr),
    E.mode = .linear → mergeMessage E.mf .lengthDelimited E.msg E.bs 99 = .error e → prostErrStepPhys ≤ pa → prostErrStepSlots ≤ sa → E.physAvail - E.physNeed .lengthDelimited ≤ pa - prostErrStepPhys → E.slotsAvail - E.slotsNeed .lengthDelimited ≤ sa - prostErrStepSlots → (E.preSlot ∗ ptsTo E.errBuf .full (leBytes64 boxPtr) ∗ ptsToUninit (E.errBuf + 8#64) 40 ∗
    E.errState mErr pa sa ∗ ProstDecodeErrOwn E.block boxPtr subK) ⊢ E.wp .lengthDelimited bPush [.int .w64 E.errBuf, .int .w64 msgStr, .int .w64 msgLen, .int .w64 fldStr, .int .w64 fldLen]) (hIH : E.OuterIH bOutLoop outCarry rest0 len cur) : (E.preSlot ∗ ptsToUninit E.errBuf 48 ∗ subFlex E.block subPtr .full subInit ∗ FieldRest ∗
    ProstSubCursorOwn E.bufPtrPtr E.slicePtr E.dataPtr E.bs rest ∗ ptsTo E.dataPtr E.dq E.bs ∗ E.heap curP curS) ⊢ E.wp .lengthDelimited bCall (callBlkArgs rest0 len wtVal) := by
  have hmax_lt := E.deps.h_maxWireLen_lt; have hbs_max := E.hbs_max; have hep_b := E.deps.errPhys_bounds; have hes_b := E.deps.errSlots_bounds; have hdk_lt := decodeKey_length_lt hdk; have hdv0_lt := decodeVarint_length_lt hdv0; have ⟨hsub_p, hsub_s, hsub_can, hcan_eq⟩ := sub_msg_need_le_u
    (subSc := subSc) (subF0 := subF0) (nextF := ()) (by omega : subK ≤ 3) hgt hdk_lt hdk
    herr_imp (fun s' rest' hok => ⟨setFld s', hok_imp s' rest' hok⟩) hcan_sub hb
  let sp := chSubMsgV5Spec ccSub subFlex subOwn subMf E.heap E.block wt_f 98 subK subPtr E.bufPtrPtr E.slicePtr E.dataPtr E.dq subInit E.bs rest curP curS (msgPhysNeedU E.mode subMf subSc E.deps.stepPhys E.deps.errPhys subK wt_f subF0 subInit rest 98) (msgSlotsNeedU E.mode subMf subSc E.deps.stepSlots E.deps.errSlots subK wt_f subF0 subInit rest 98)
  let F := E.preSlot ∗ ptsToUninit E.errBuf 48 ∗ FieldRest
  rcases hsub : mergeMessage subMf wt_f subInit rest 98 with esub | ⟨s', rest'⟩
  · obtain ⟨hlin, e, hmm, _, _⟩ := loopU_err_of_field E.hpre hdv0 hlen_le hgt hdk (herr_imp esub hsub) hloop_eq hb
    have hremP : ∀ pa', curP - msgPhysNeedU E.mode subMf subSc E.deps.stepPhys E.deps.errPhys subK wt_f subF0 subInit rest 98 ≤ pa' → E.deps.errPhys ≤ pa' ∧ E.physAvail - E.physNeed .lengthDelimited ≤ pa' - E.deps.errPhys := by
      intro pa' hpa'; rw [ch_loopBudgetU_lin hlin] at hb; rw [ch_msgPhysNeedU_lin hlin] at hpa'; rw [ch_physNeed_lin E _ hlin]; exact sub_msg_err_rem hk hgt hdk hsub (herr_imp esub hsub) hpa' hb.1
    have hremS : ∀ sa', curS - msgSlotsNeedU E.mode subMf subSc E.deps.stepSlots E.deps.errSlots subK wt_f subF0 subInit rest 98 ≤ sa' → E.deps.errSlots ≤ sa' ∧ E.slotsAvail - E.slotsNeed .lengthDelimited ≤ sa' - E.deps.errSlots := by
      intro sa' hsa'; rw [ch_loopBudgetU_lin hlin] at hb; rw [ch_msgSlotsNeedU_lin hlin] at hsa'; rw [ch_slotsNeed_lin E _ hlin]; exact sub_msg_err_rem hk hgt hdk hsub (herr_imp esub hsub) hsa' hb.2
    let P_err (errPtr : BitVec 64) := ∃ₛ mErrS : SubM, ∃ₛ pa' sa' : Nat,
      ⌜E.deps.errPhys ≤ pa' ∧ E.deps.errSlots ≤ sa' ∧ E.physAvail - E.physNeed .lengthDelimited ≤ pa' - E.deps.errPhys ∧ E.slotsAvail - E.slotsNeed .lengthDelimited ≤ sa' - E.deps.errSlots⌝ ∗
      E.preSlot ∗ ptsToUninit (E.errBuf + 8#64) 40 ∗
      E.errState (setFld mErrS) pa' sa' ∗ ProstDecodeErrOwn E.block errPtr subK
    refine Entails.trans ?_ (hCallBlk sp F ⌜False⌝ P_err (hCallSub hsub_can) (Or.inr ?_) sep_false_elim ?_)
    · dsimp only [sp, chSubMsgV5Spec, F]; ipm enter as [hp, ha48, hsub0, hfr, hcur, hd, hh]
      ipm goal split left [hsub0, hcur, hd, hh]
      · ipm goal split; { exact ⟨hwt_tr, rfl, rfl, by decide, by omega, hsub_p, hsub_s⟩ }; ipm frame
      · ipm frame
    · intro rets; dsimp only [sp, chSubMsgV5Spec, F, P_err]; rw [hsub]; dsimp only; ipm enter as [[exists errPtr, [exists mErrS, [exists pa', [exists sa', [[pure hr, pure hpe1, pure hpe2], hs', hb', hsp', hd', herr, hh']]]]], [hp, ha48, hfr]]; ipm have [pure hne0, herr] consuming herr by pm_err_ptr_ne_zero E.block errPtr subK
      ipm have [ha8, ha40] consuming ha48 by (Entails.of_eq (uninit_split_8 E.errBuf 48 (by decide) (by decide))); ipm have hown consuming [hs', hfr] by hpack mErrS; have ⟨hp1, hp2⟩ := hremP pa' hpe1; have ⟨hs1, hs2⟩ := hremS sa' hpe2
      ipm goal exists errPtr; ipm goal split; · exact ⟨hr, hne0⟩
      ipm frame [ha8]
      ipm goal exists mErrS, pa', sa'; ipm goal split; · exact ⟨hp1, hs1, hp2, hs2⟩
      dsimp only [ChEnv.errState]; ipm frame
    · intro errPtr msgStr msgLen fldStr fldLen _; dsimp only [P_err]; ipm enter as [hbox, [exists mErrS, [exists pa', [exists sa', [[pure hp1, pure hs1, pure hp2, pure hs2], hp, ha40, hes, herr]]]]]; ipm goal apply by (hOutPush (setFld mErrS) errPtr msgStr msgLen fldStr fldLen pa' sa' e hlin hmm (by omega) (by omega) (by omega) (by omega)); ipm frame
  · have ⟨hlt_s, hdrop_s⟩ := mergeMessage_suffix hsub; have hvec' := hvec_step s' rest' hsub; have hr'_sub : rest' = E.bs.drop (E.bs.length - rest'.length) := by rw [hdrop_s, hr_sub, List.drop_drop]; congr 1; simp only [List.length_drop]; omega
    let P_ok := ∃ₛ pa' sa' : Nat,
      ⌜curP - msgPhysNeedU E.mode subMf subSc E.deps.stepPhys E.deps.errPhys subK wt_f subF0 subInit rest 98 ≤ pa' ∧ curS - msgSlotsNeedU E.mode subMf subSc E.deps.stepSlots E.deps.errSlots subK wt_f subF0 subInit rest 98 ≤ sa'⌝ ∗
      E.okState (setFld s') rest' pa' sa'
    refine Entails.trans ?_ (hCallBlk sp F P_ok (fun _ => ⌜False⌝) (hCallSub hsub_can) (Or.inl ?_) ?_ (fun _ _ _ _ _ _ => by ipm enter as [_, pure hf]; cases hf))
    · dsimp only [sp, chSubMsgV5Spec, F]; ipm enter as [hp, ha48, hsub0, hfr, hcur, hd, hh]
      ipm goal split left [hsub0, hcur, hd, hh]
      · ipm goal split; { exact ⟨hwt_tr, rfl, rfl, by decide, by omega, hsub_p, hsub_s⟩ }; ipm frame
      · ipm frame
    · intro rets; dsimp only [sp, chSubMsgV5Spec, F, P_ok]; rw [hsub]; dsimp only; ipm enter as [[exists pa', [exists sa', [[pure hr, pure hpe1, pure hpe2], hs', hcur', hd', hh']]], [hp, ha48, hfr]]; ipm have hown consuming [hs', hfr] by hpack s'
      ipm goal split; · exact hr
      ipm goal exists pa', sa'; ipm goal split; · exact ⟨hpe1, hpe2⟩
      dsimp only [ChEnv.okState]; ipm frame
    · dsimp only [P_ok]; ipm enter as [exists pa', [exists sa', [[pure hpe1, pure hpe2], hok]]]; have ⟨hloop', hb'⟩ := sub_msg_ok_loopU E.hpre hgt hdk_lt hdk hsub (hok_imp s' rest' hsub) hcan_eq hpe1 hpe2 hloop_eq hb; ipm goal apply by (hIH (setFld s') rest' pa' sa' (by omega) (by omega) hr'_sub hvec' hloop' hb'); ipm frame
theorem ch_outSkip_gen {M : Type} (E : ChEnv M) (symSkip : SymId) (ccSkip : CallConvId) (bOutSkip bOutLoop bErrRet : BlockId) (outCarry : List (BitVec 8) → BitVec 64 → List Val) (skipArgs : List (BitVec 8) → BitVec 64 → BitVec 64 → BitVec 64 → List Val) (rest0 cur rest : List (BitVec 8)) (len : BitVec 64) (curM : M) (curP curS : Nat)
    (wtVal tagVal : BitVec 64) (tag : BitVec 32) (wt_f : WireType) (hdv0 : decodeVarint E.bs = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length) (hcur_le : cur.length ≤ rest0.length) (hgt : rest0.length - len.toNat < cur.length) (hr_sub : rest = E.bs.drop (E.bs.length - rest.length)) (hvec_cur : E.vecOk curM cur.length E.deps.maxVecCap)
    (hvec_mono : ∀ n, n ≤ cur.length → E.vecOk curM cur.length E.deps.maxVecCap → E.vecOk curM n E.deps.maxVecCap) (hwt_tr : wtVal.truncate 8 = wt_f.toU32.truncate 8) (htag_tr : tagVal.truncate 32 = tag) (hdk : decodeKey cur = .ok ((tag, wt_f), rest)) (hsc_none : E.sc () curM tag wt_f rest = none)
    (hmf_sk : E.mf curM tag wt_f rest 98 = (skipField wt_f tag rest 98 >>= fun rest' => .ok (curM, rest'))) (hloop_eq : mergeLoopBin E.mf (rest0.length - (rest0.length - len.toNat)) E.msg rest0 (rest0.length - len.toNat) 98 = mergeLoopBin E.mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 98)
    (hb : LoopBudgetU E.mode E.mf E.sc E.deps.stepPhys E.deps.errPhys E.deps.stepSlots E.deps.errSlots 3 E.physAvail E.slotsAvail () E.msg E.bs 99 () curM cur (rest0.length - len.toNat) 98 curP curS) (hCallSkip : E.mode = .linear → E.ext.calls symSkip ccSkip
    (chSkipV5Spec ccSkip E.heap E.block wt_f tag 98 E.bufPtrPtr E.slicePtr E.dataPtr E.dq E.bs rest curP curS E.deps.skipPhys E.deps.skipSlots)) (hSkipBlk : ∀ (sp : V4CallSpec SepProp) (F P_ok : SepProp) (P_err : BitVec 64 → SepProp), E.ext.calls symSkip ccSkip sp →
    ((∀ rets, (sp.post [.int .w64 wtVal, .int .w64 tagVal, .int .w64 E.bufPtrPtr, .int .w64 98#64] rets ∗ F) ⊢ ⌜rets = [.int .w64 0#64]⌝ ∗ P_ok) ∨ (∀ rets, (sp.post [.int .w64 wtVal, .int .w64 tagVal, .int .w64 E.bufPtrPtr, .int .w64 98#64] rets ∗ F) ⊢ ∃ₛ errPtr : BitVec 64, ⌜rets = [.int .w64 errPtr] ∧ errPtr ≠ 0#64⌝ ∗ P_err errPtr)) →
    (P_ok ⊢ E.wp .lengthDelimited bOutLoop (outCarry rest0 len)) → (∀ errPtr, errPtr ≠ 0#64 → P_err errPtr ⊢ E.wp .lengthDelimited bErrRet [.int .w64 errPtr]) → (sp.pre [.int .w64 wtVal, .int .w64 tagVal, .int .w64 E.bufPtrPtr, .int .w64 98#64] ∗ F) ⊢ E.wp .lengthDelimited bOutSkip (skipArgs rest0 len wtVal tagVal))
    (hErrRetC : ∀ (_ : E.mode = .linear) (mErr : M) (boxPtr : BitVec 64) (pa' sa' : Nat) (e : DecodeErr), mergeMessage E.mf .lengthDelimited E.msg E.bs 99 = .error e → E.physAvail - E.physNeed .lengthDelimited ≤ pa' → E.slotsAvail - E.slotsNeed .lengthDelimited ≤ sa' → (E.preSlot ∗ ptsToUninit E.errBuf 48 ∗ E.errState mErr pa' sa' ∗ ProstDecodeErrOwn E.block boxPtr 0) ⊢
    E.wp .lengthDelimited bErrRet [.int .w64 boxPtr]) (hIH : E.OuterIH bOutLoop outCarry rest0 len cur) : E.okState curM rest curP curS ⊢ E.wp .lengthDelimited bOutSkip (skipArgs rest0 len wtVal tagVal) := by
  have hep_b := E.deps.errPhys_bounds; have hes_b := E.deps.errSlots_bounds; have hsp_b := E.deps.stepPhys_bounds; have hss_b := E.deps.stepSlots_bounds; have hdk_lt := decodeKey_length_lt hdk; have hlin := loopU_step_not_canon hgt hdk hsc_none hb; have ⟨hc_p, hc_s⟩ := loopBudgetU_has_step_lin hgt hlin hb
  let sp := chSkipV5Spec ccSkip E.heap E.block wt_f tag 98 E.bufPtrPtr E.slicePtr E.dataPtr E.dq E.bs rest curP curS E.deps.skipPhys E.deps.skipSlots; let F := E.preSlot ∗ ptsToUninit E.errBuf 48 ∗ E.Own E.block E.msgPtr .full curM
  rcases hsk : skipField wt_f tag rest 98 with esk | rest'
  · obtain ⟨_, e, hmm, hpa_rem, hsa_rem⟩ := loopU_err_of_field E.hpre hdv0 hlen_le hgt hdk (by rw [hmf_sk, hsk]; rfl) hloop_eq hb
    let P_err (errPtr : BitVec 64) := ∃ₛ pa' sa' : Nat,
      ⌜curP - E.deps.skipPhys ≤ pa' ∧ curS - E.deps.skipSlots ≤ sa'⌝ ∗
      E.preSlot ∗ ptsToUninit E.errBuf 48 ∗ E.errState curM pa' sa' ∗ ProstDecodeErrOwn E.block errPtr 0
    refine Entails.trans ?_ (hSkipBlk sp F ⌜False⌝ P_err (hCallSkip hlin) (Or.inr ?_) sep_false_elim ?_)
    · dsimp only [sp, chSkipV5Spec, F, ChEnv.okState]; ipm enter as [hp, ha48, hm, hcur, hd, hh]
      ipm goal split left [hcur, hd, hh]
      · ipm goal split; { exact ⟨hwt_tr, htag_tr, rfl, rfl, by decide, by omega, by omega⟩ }; ipm frame
      · ipm frame
    · intro rets; dsimp only [sp, chSkipV5Spec, F, P_err]; rw [hsk]; dsimp only; ipm enter as [[exists errPtr, [exists pa', [exists sa', [[pure hr, pure hpe1, pure hpe2], hb', hsp', hd', herr, hh']]]], [hp, ha48, hm]]; ipm have [pure hne0, herr] consuming herr by pm_err_ptr_ne_zero E.block errPtr 0
      ipm goal exists errPtr; ipm goal split; · exact ⟨hr, hne0⟩
      ipm goal exists pa', sa'; ipm goal split; · exact ⟨hpe1, hpe2⟩
      dsimp only [ChEnv.errState]; ipm frame
    · intro errPtr _; dsimp only [P_err]; ipm enter as [exists pa', [exists sa', [[pure hpe1, pure hpe2], hp, ha48, hes, herr]]]; dsimp only [ChEnv.physNeed, ChEnv.slotsNeed] at *; ipm goal apply by (hErrRetC hlin curM errPtr pa' sa' e hmm (by omega) (by omega)); ipm frame
  · have ⟨hlt_sk, hdrop_sk⟩ := skipField_suffix hsk; have hr'_sub : rest' = E.bs.drop (E.bs.length - rest'.length) := (by rw [hdrop_sk, hr_sub, List.drop_drop]; congr 1; simp only [List.length_drop]; omega); have ⟨hloop', hb'⟩ := loopU_ok_of_field (mode := E.mode) (nextM := curM) (rest' := rest') E.hpre hgt hdk
      (by rw [hmf_sk, hsk]; rfl) (nextF := ()) (costP := 0) (costS := 0) (nextPhys := curP) (nextSlots := curS)
      (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩) (fun h => by rw [h] at hlin; exact nomatch hlin)
      (Nat.sub_le _ _) (Nat.sub_le _ _) hloop_eq hb
    refine Entails.trans ?_ (hSkipBlk sp F (E.okState curM rest' curP curS) (fun _ => ⌜False⌝) (hCallSkip hlin) (Or.inl ?_) ?_ (fun _ _ => sep_false_elim))
    · dsimp only [sp, chSkipV5Spec, F, ChEnv.okState]; ipm enter as [hp, ha48, hm, hcur, hd, hh]
      ipm goal split left [hcur, hd, hh]
      · ipm goal split; { exact ⟨hwt_tr, htag_tr, rfl, rfl, by decide, by omega, by omega⟩ }; ipm frame
      · ipm frame
    · intro rets; dsimp only [sp, chSkipV5Spec, F, ChEnv.okState]; rw [hsk]; dsimp only; ipm enter as [[pure hr, hcur', hd', hh'], [hp, ha48, hm]]; ipm goal split; { exact hr }; ipm frame
    · exact hIH curM rest' curP curS (by omega) (by omega) hr'_sub (hvec_mono _ (by omega) hvec_cur) hloop' hb'
theorem ch_outDk_gen {M : Type} (E : ChEnv M) (bOutDk bErrStore : BlockId) (dkArgs : List Val) (Target : SepProp) (P_badWt : Prop) (rest0 cur rest : List (BitVec 8)) (len keyVal : BitVec 64) (curM : M) (curP curS : Nat) (hdv0 : decodeVarint E.bs = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length) (hgt : rest0.length - len.toNat < cur.length)
    (hdv_k : decodeVarint cur = .ok (keyVal, rest)) (hloop_eq : mergeLoopBin E.mf (rest0.length - (rest0.length - len.toNat)) E.msg rest0 (rest0.length - len.toNat) 98 = mergeLoopBin E.mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 98) (hb : LoopBudgetU E.mode E.mf E.sc E.deps.stepPhys E.deps.errPhys E.deps.stepSlots E.deps.errSlots 3
    E.physAvail E.slotsAvail () E.msg E.bs 99 () curM cur (rest0.length - len.toNat) 98 curP curS) (hErrStoreC : ∀ (_ : E.mode = .linear) (mErr : M) (k : Nat) (_ : k < 11) (tailBs : List (BitVec 8)) (_ : tailBs.length ≤ 40) (pa sa : Nat) (e : DecodeErr), mergeMessage E.mf .lengthDelimited E.msg E.bs 99 = .error e → E.deps.errPhys ≤ pa → E.deps.errSlots ≤ sa →
    E.physAvail - E.physNeed .lengthDelimited ≤ pa - E.deps.errPhys → E.slotsAvail - E.slotsNeed .lengthDelimited ≤ sa - E.deps.errSlots → (E.preSlot ∗ ptsToUninit E.errBuf 8 ∗ ptsTo (E.errBuf + 8#64) .full tailBs ∗ ptsToUninit (E.errBuf + BitVec.ofNat 64 (8 + tailBs.length)) (40 - tailBs.length) ∗ E.errState mErr pa sa) ⊢
    E.wp .lengthDelimited bErrStore [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 k)]) (hBadWt : ∀ (_ : E.mode = .linear) (e : DecodeErr), mergeMessage E.mf .lengthDelimited E.msg E.bs 99 = .error e → E.deps.errPhys ≤ curP → E.deps.errSlots ≤ curS → E.physAvail - E.physNeed .lengthDelimited ≤ curP - E.deps.errPhys →
    E.slotsAvail - E.slotsNeed .lengthDelimited ≤ curS - E.deps.errSlots → P_badWt) (hDkBlk : (keyVal >>> 32 ≠ 0#64 → (E.preSlot ∗ ptsToUninit E.errBuf 8 ∗ ptsTo (E.errBuf + 8#64) .full (leBytes64 keyVal) ∗ ptsToUninit (E.errBuf + 16#64) 32 ∗ E.errState curM curP curS) ⊢ E.wp .lengthDelimited bErrStore [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 4)]) →
    (keyVal >>> 32 = 0#64 → 6 ≤ (keyVal &&& 7#64).toNat → P_badWt) → (keyVal >>> 32 = 0#64 → (keyVal &&& 7#64).toNat < 6 → (keyVal.truncate 32) >>> 3 = 0#32 → (E.preSlot ∗ ptsToUninit E.errBuf 8 ∗ ptsTo (E.errBuf + 8#64) .full [] ∗ ptsToUninit (E.errBuf + 8#64) 40 ∗ E.errState curM curP curS) ⊢
    E.wp .lengthDelimited bErrStore [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 5)]) → (keyVal >>> 32 = 0#64 → (keyVal &&& 7#64).toNat < 6 → (keyVal.truncate 32) >>> 3 ≠ 0#32 → E.okState curM rest curP curS ⊢ Target) → E.okState curM rest curP curS ⊢ E.wp .lengthDelimited bOutDk dkArgs) (hDisp : ∀ (wt_f : WireType), wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8 →
    decodeKey cur = .ok (((keyVal.truncate 32) >>> 3, wt_f), rest) → E.okState curM rest curP curS ⊢ Target) : E.okState curM rest curP curS ⊢ E.wp .lengthDelimited bOutDk dkArgs := by
  refine hDkBlk ?_ ?_ ?_ ?_
  · intro hhi_ne; obtain ⟨hlin, e, hmm, hp_e, hpa_rem, hs_e, hsa_rem⟩ := loopU_err_of_dk E.hpre hdv0 hlen_le hgt (decodeKey_err_of_hi32 hdv_k hhi_ne) hloop_eq hb; have h := hErrStoreC hlin curM 4 (by decide) (leBytes64 keyVal) (by simp) curP curS e hmm hp_e hs_e hpa_rem hsa_rem; simpa only [length_leBytes64] using h
  · intro hhi_eq hwt_ge; obtain ⟨hlin, e, hmm, hp_e, hpa_rem, hs_e, hsa_rem⟩ := loopU_err_of_dk E.hpre hdv0 hlen_le hgt (decodeKey_err_of_wt_ge6 hdv_k hhi_eq (by omega)) hloop_eq hb; exact hBadWt hlin e hmm hp_e hs_e hpa_rem hsa_rem
  · intro hhi_eq hwt_lt htag0; obtain ⟨hlin, e, hmm, hp_e, hpa_rem, hs_e, hsa_rem⟩ := loopU_err_of_dk E.hpre hdv0 hlen_le hgt (decodeKey_err_of_zero_tag hdv_k hhi_eq hwt_lt htag0) hloop_eq hb; have h := hErrStoreC hlin curM 5 (by decide) [] (by decide) curP curS e hmm hp_e hs_e hpa_rem hsa_rem; simpa only [List.length_nil, Nat.add_zero, Nat.sub_zero] using h
  · intro hhi_eq hwt_lt htag_ne0; obtain ⟨wt_f, hwt_tr8, _, _, hdk⟩ := decodeKey_ok_of_checks hdv_k hhi_eq hwt_lt htag_ne0; exact hDisp wt_f hwt_tr8 hdk
theorem ch_outerLoop_gen {M : Type} (E : ChEnv M) (bOutLoop bOutDk bOk bErrRet bErrStore : BlockId) (outCarry : List (BitVec 8) → BitVec 64 → List Val) (hAbsStore : ProofLib.Core.V5.blockAbsorbsBupd E.fnL2 16 bErrStore true = true) (hCallDv : ∀ (cur : List (BitVec 8)) (pa sa : Nat), cur.length ≤ E.deps.maxWireLen →
    (E.mode = .linear ∨ ∃ val r, decodeVarint cur = .ok (val, r)) → E.ext.calls 0 1 (chDvV5Spec E.heap E.block E.bufPtrPtr E.slicePtr E.dataPtr E.dq E.bs cur pa sa E.deps.varintPhys E.deps.varintSlots)) (hOk : ∀ mFin bsFin pa' sa', mergeMessage E.mf .lengthDelimited E.msg E.bs 99 = .ok (mFin, bsFin) →
    E.physAvail - E.physNeed .lengthDelimited ≤ pa' → E.slotsAvail - E.slotsNeed .lengthDelimited ≤ sa' → (E.preSlot ∗ ptsToUninit E.errBuf 48 ∗ E.Own E.block E.msgPtr .full mFin ∗ ProstBufCursorOwn E.bufPtrPtr E.slicePtr (E.dataPtr + BitVec.ofNat 64 (E.bs.length - bsFin.length)) bsFin ∗ ptsTo E.dataPtr E.dq E.bs ∗ E.heap pa' sa') ⊢ E.wp .lengthDelimited bOk [])
    (hErrRetC : ∀ (_ : E.mode = .linear) (mErr : M) (boxPtr : BitVec 64) (pa' sa' : Nat) (e : DecodeErr), mergeMessage E.mf .lengthDelimited E.msg E.bs 99 = .error e → E.physAvail - E.physNeed .lengthDelimited ≤ pa' → E.slotsAvail - E.slotsNeed .lengthDelimited ≤ sa' → (E.preSlot ∗ ptsToUninit E.errBuf 48 ∗ E.errState mErr pa' sa' ∗ ProstDecodeErrOwn E.block boxPtr 0) ⊢
    E.wp .lengthDelimited bErrRet [.int .w64 boxPtr]) (hErrStoreC : ∀ (_ : E.mode = .linear) (mErr : M) (k : Nat) (_ : k < 11) (tailBs : List (BitVec 8)) (_ : tailBs.length ≤ 40) (pa sa : Nat) (e : DecodeErr), mergeMessage E.mf .lengthDelimited E.msg E.bs 99 = .error e → E.deps.errPhys ≤ pa → E.deps.errSlots ≤ sa →
    E.physAvail - E.physNeed .lengthDelimited ≤ pa - E.deps.errPhys → E.slotsAvail - E.slotsNeed .lengthDelimited ≤ sa - E.deps.errSlots → (E.preSlot ∗ ptsToUninit E.errBuf 8 ∗ ptsTo (E.errBuf + 8#64) .full tailBs ∗ ptsToUninit (E.errBuf + BitVec.ofNat 64 (8 + tailBs.length)) (40 - tailBs.length) ∗ E.errState mErr pa sa) ⊢
    E.wp .lengthDelimited bErrStore [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 k)]) (hLoopBlk : ∀ (rest0 cur : List (BitVec 8)) (len : BitVec 64) (curM : M) (curP curS : Nat), cur.length < 2 ^ 64 → rest0.length - len.toNat < 2 ^ 64 → (cur.length = rest0.length - len.toNat → E.okState curM cur curP curS ⊢ E.wp .lengthDelimited bOk []) →
    (cur.length ≤ rest0.length - len.toNat → cur.length ≠ rest0.length - len.toNat → E.okState curM cur curP curS ⊢ E.wp .lengthDelimited bErrStore [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 8)]) → (rest0.length - len.toNat < cur.length → ∃ (sp : V4CallSpec SepProp) (F : SepProp) (P_ok P_err : BitVec 64 → SepProp), E.ext.calls 0 1 sp ∧
    (E.okState curM cur curP curS ⊢ sp.pre [.int .w64 E.bufPtrPtr] ∗ F) ∧ ((∃ keyVal, ∀ rets, (sp.post [.int .w64 E.bufPtrPtr] rets ∗ F) ⊢ ⌜rets = [.int .w64 0#64, .int .w64 keyVal]⌝ ∗ P_ok keyVal) ∨ (∀ rets, (sp.post [.int .w64 E.bufPtrPtr] rets ∗ F) ⊢ ∃ₛ errPtr : BitVec 64, ⌜rets = [.int .w64 1#64, .int .w64 errPtr]⌝ ∗ P_err errPtr)) ∧
    (∀ keyVal, P_ok keyVal ⊢ E.wp .lengthDelimited bOutDk (.int .w64 keyVal :: outCarry rest0 len)) ∧ (∀ errPtr, P_err errPtr ⊢ E.wp .lengthDelimited bErrRet [.int .w64 errPtr])) → E.okState curM cur curP curS ⊢ E.wp .lengthDelimited bOutLoop (outCarry rest0 len)) (hDkStep : ∀ (rest0 cur rest : List (BitVec 8)) (len keyVal : BitVec 64) (curM : M) (curP curS : Nat),
    decodeVarint E.bs = .ok (len, rest0) → len.toNat ≤ rest0.length → cur.length ≤ rest0.length → rest0.length - len.toNat < cur.length → rest = E.bs.drop (E.bs.length - rest.length) → E.vecOk curM cur.length E.deps.maxVecCap → decodeVarint cur = .ok (keyVal, rest) → mergeLoopBin E.mf (rest0.length - (rest0.length - len.toNat)) E.msg rest0 (rest0.length - len.toNat) 98 =
    mergeLoopBin E.mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 98 → LoopBudgetU E.mode E.mf E.sc E.deps.stepPhys E.deps.errPhys E.deps.stepSlots E.deps.errSlots 3 E.physAvail E.slotsAvail () E.msg E.bs 99 () curM cur (rest0.length - len.toNat) 98 curP curS → E.OuterIH bOutLoop outCarry rest0 len cur →
    E.okState curM rest curP curS ⊢ E.wp .lengthDelimited bOutDk (.int .w64 keyVal :: outCarry rest0 len)) (rest0 : List (BitVec 8)) (len : BitVec 64) (hdv0 : decodeVarint E.bs = .ok (len, rest0)) (hr0_sub : rest0 = E.bs.drop (E.bs.length - rest0.length)) (hr0_le : rest0.length ≤ E.bs.length) (hlen_le : len.toNat ≤ rest0.length)
    (fuel : Nat) (curM : M) (cur : List (BitVec 8)) (curP curS : Nat) (hfuel : cur.length ≤ fuel) (hcur_le : cur.length ≤ rest0.length) (hcur_sub : cur = E.bs.drop (E.bs.length - cur.length)) (hvec_cur : E.vecOk curM cur.length E.deps.maxVecCap) (hloop_eq : mergeLoopBin E.mf (rest0.length - (rest0.length - len.toNat)) E.msg rest0 (rest0.length - len.toNat) 98 =
    mergeLoopBin E.mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 98) (hb : LoopBudgetU E.mode E.mf E.sc E.deps.stepPhys E.deps.errPhys E.deps.stepSlots E.deps.errSlots 3 E.physAvail E.slotsAvail () E.msg E.bs 99 () curM cur (rest0.length - len.toNat) 98 curP curS) :
    E.okState curM cur curP curS ⊢ E.wp .lengthDelimited bOutLoop (outCarry rest0 len) := by
  have hmax_lt := E.deps.h_maxWireLen_lt; have hbs_max := E.hbs_max; have hep_b := E.deps.errPhys_bounds; have hes_b := E.deps.errSlots_bounds; revert curM cur curP curS hfuel hcur_le hcur_sub hvec_cur hloop_eq hb; refine Nat.strongRecOn fuel fun fuel ih curM cur curP curS hfuel hcur_le hcur_sub hvec_cur hloop_eq hb => ?_
  have hih : E.OuterIH bOutLoop outCarry rest0 len cur := fun nm nc np ns hlt hle hsub => ih nc.length (by omega) nm nc np ns (Nat.le_refl _) hle hsub
  refine hLoopBlk rest0 cur len curM curP curS (by omega) (by omega) ?_ ?_ ?_
  · intro heq_lim; have ⟨hmm, hpa_ok, hsa_ok⟩ := loopU_exit_ok E.hpre hdv0 hlen_le heq_lim hloop_eq hb; dsimp only [ChEnv.okState]; ipm enter as [hp, ha48, hm, hcur, hd, hh]
    ipm have [pure _, hbuf_end] consuming hcur by
      prostSubCursorOwn_finish_ok E.bufPtrPtr E.slicePtr E.dataPtr E.bs rest0 cur len.toNat hr0_sub hr0_le hlen_le heq_lim
    ipm goal apply by (hOk curM (rest0.drop len.toNat) curP curS hmm hpa_ok hsa_ok); ipm frame
  · intro hle_lim hne_lim; obtain ⟨hlin, e, hmm, hp_e, hpa_rem, hs_e, hsa_rem⟩ := loopU_err_of_eof E.hpre hdv0 hlen_le hle_lim hne_lim hloop_eq hb; refine chCtx_elim_bupd_goal hAbsStore fun _ => ?_; dsimp only [ChEnv.okState]; ipm enter as [hp, ha48, hm, hcur, hd, hh]
    ipm update [hbp', hsp'] consuming hcur by prostSubCursorOwn_forget_slice E.bufPtrPtr E.slicePtr E.dataPtr E.bs cur; ipm have [ha8, ha40] consuming ha48 by (Entails.of_eq (uninit_split_8 E.errBuf 48 (by decide) (by decide))); ipm goal apply by (hErrStoreC hlin curM 8 (by decide) [] (by decide) curP curS e hmm hp_e hs_e hpa_rem hsa_rem)
    dsimp only [List.length_nil, Nat.add_zero, Nat.sub_zero, ChEnv.errState]
    ipm frame; ipm goal apply by (ptsTo_nil_intro _); ipm frame
  · intro hgt; have ⟨hp_dv, hs_dv⟩ := loopBudgetU_varint_le E.deps hgt hb; let sp := chDvV5Spec E.heap E.block E.bufPtrPtr E.slicePtr E.dataPtr E.dq E.bs cur curP curS E.deps.varintPhys E.deps.varintSlots; let F := E.preSlot ∗ ptsToUninit E.errBuf 48 ∗ E.Own E.block E.msgPtr .full curM
    have hPre : E.okState curM cur curP curS ⊢ sp.pre [.int .w64 E.bufPtrPtr] ∗ F := by
      dsimp only [sp, chDvV5Spec, F, ChEnv.okState]; ipm enter as [hp, ha48, hm, hcur, hd, hh]; ipm goal split left [hcur, hd, hh]
      · ipm goal split; { exact ⟨rfl, hp_dv, hs_dv⟩ }; ipm frame
      · ipm frame
    rcases hdv_k : decodeVarint cur with edv | ⟨keyVal, rest⟩
    · obtain ⟨hlin, e, hmm, _, hpa_rem, _, hsa_rem⟩ := loopU_err_of_dk E.hpre hdv0 hlen_le hgt
        (by simp [decodeKey, hdv_k, Bind.bind, Except.bind, Except.toOption]) hloop_eq hb
      let P_err (errPtr : BitVec 64) := ∃ₛ pa' sa' : Nat,
        ⌜curP - E.deps.varintPhys ≤ pa' ∧ curS - E.deps.varintSlots ≤ sa'⌝ ∗
        E.preSlot ∗ ptsToUninit E.errBuf 48 ∗ E.errState curM pa' sa' ∗ ProstDecodeErrOwn E.block errPtr 0
      refine ⟨sp, F, fun _ => ⌜False⌝, P_err, hCallDv cur curP curS (by omega) (loopBudgetU_decode_varint_ok_or_lin hgt hb), hPre, Or.inr ?_, fun _ => sep_false_elim, ?_⟩
      · intro rets; dsimp only [sp, chDvV5Spec, F, P_err]; rw [hdv_k]; dsimp only; ipm enter as [[exists errPtr, [exists pa', [exists sa', [[pure hr, pure hp', pure hs'], hb', hsp', hd', herr, hh']]]], [hp, ha48, hm]]
        ipm goal exists errPtr; ipm goal split; · exact hr
        ipm goal exists pa', sa'; ipm goal split; · exact ⟨hp', hs'⟩
        dsimp only [ChEnv.errState]; ipm frame
      · intro errPtr; dsimp only [P_err]; ipm enter as [exists pa', [exists sa', [[pure hp', pure hs'], hp, ha48, hes, herr]]]; dsimp only [ChEnv.physNeed, ChEnv.slotsNeed] at *; ipm goal apply by (hErrRetC hlin curM errPtr pa' sa' e hmm (by omega) (by omega)); ipm frame
    · have ⟨hlt_dv, hdrop_dv⟩ := decodeVarint_suffix hdv_k; have hr_sub : rest = E.bs.drop (E.bs.length - rest.length) := by rw [hdrop_dv, hcur_sub, List.drop_drop]; congr 1; simp only [List.length_drop]; omega
      refine ⟨sp, F, fun kv => ⌜kv = keyVal⌝ ∗ E.okState curM rest curP curS, fun _ => ⌜False⌝, hCallDv cur curP curS (by omega) (loopBudgetU_decode_varint_ok_or_lin hgt hb), hPre, Or.inl ⟨keyVal, ?_⟩, ?_, fun _ => sep_false_elim⟩
      · intro rets; dsimp only [sp, chDvV5Spec, F, ChEnv.okState]; rw [hdv_k]; dsimp only; ipm enter as [[pure hr, hcur', hd', hh'], [hp, ha48, hm]]
        ipm goal split; · exact hr
        ipm goal split; { rfl }; ipm frame
      · intro kv; ipm enter as [pure hkv, hok]; subst hkv; ipm goal apply by (hDkStep rest0 cur rest len kv curM curP curS hdv0 hlen_le hcur_le hgt hr_sub hvec_cur hdv_k hloop_eq hb hih); ipm frame
theorem ch_entry_gen {M : Type} (E : ChEnv M) (wt : WireType) (wtVal : BitVec 64) (bOutLoop bErrRet bErrStore : BlockId) (roPre : SepProp) [SepPersistent roPre] (P_wtNe2 : Prop) (outCarry : List (BitVec 8) → BitVec 64 → List Val) (hphys : E.physNeed wt ≤ E.physAvail) (hslots : E.slotsNeed wt ≤ E.slotsAvail)
    (hcan : E.mode = .canon → (mergeMsgCanon E.mf E.sc wt () E.msg E.bs 99).isSome = true) (hvec_max : E.vecOk E.msg E.bs.length E.deps.maxVecCap) (hvec_mono : ∀ n, n ≤ E.bs.length → E.vecOk E.msg E.bs.length E.deps.maxVecCap → E.vecOk E.msg n E.deps.maxVecCap) (hCallDv : ∀ (pa sa : Nat), (E.mode = .linear ∨ ∃ val r, decodeVarint E.bs = .ok (val, r)) →
    E.ext.calls 0 1 (chDvV5Spec E.heap E.block E.bufPtrPtr E.slicePtr E.dataPtr E.dq E.bs E.bs pa sa E.deps.varintPhys E.deps.varintSlots)) (hErrRet : ∀ (_ : E.mode = .linear) (mErr : M) (boxPtr : BitVec 64) (pa' sa' : Nat) (e : DecodeErr), mergeMessage E.mf wt E.msg E.bs 99 = .error e → E.physAvail - E.physNeed wt ≤ pa' → E.slotsAvail - E.slotsNeed wt ≤ sa' →
    (E.preSlotU ∗ ptsToUninit E.errBuf 48 ∗ E.errState mErr pa' sa' ∗ ProstDecodeErrOwn E.block boxPtr 0) ⊢ E.wp wt bErrRet [.int .w64 boxPtr]) (hErrStore : ∀ (_ : E.mode = .linear) (mErr : M) (k : Nat) (_ : k < 11) (tailBs : List (BitVec 8)) (_ : tailBs.length ≤ 40) (pa sa : Nat) (e : DecodeErr), mergeMessage E.mf wt E.msg E.bs 99 = .error e →
    E.deps.errPhys ≤ pa → E.deps.errSlots ≤ sa → E.physAvail - E.physNeed wt ≤ pa - E.deps.errPhys → E.slotsAvail - E.slotsNeed wt ≤ sa - E.deps.errSlots → (E.preSlotU ∗ ptsToUninit E.errBuf 8 ∗ ptsTo (E.errBuf + 8#64) .full tailBs ∗ ptsToUninit (E.errBuf + BitVec.ofNat 64 (8 + tailBs.length)) (40 - tailBs.length) ∗ E.errState mErr pa sa) ⊢
    E.wp wt bErrStore [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 k)]) (hWtNe2 : ∀ (_ : E.mode = .linear) (e : DecodeErr), mergeMessage E.mf wt E.msg E.bs 99 = .error e → E.deps.errPhys ≤ E.physAvail → E.deps.errSlots ≤ E.slotsAvail → E.physAvail - E.physNeed wt ≤ E.physAvail - E.deps.errPhys → E.slotsAvail - E.slotsNeed wt ≤ E.slotsAvail - E.deps.errSlots → P_wtNe2)
    (hOuterLoop : ∀ (rest0 : List (BitVec 8)) (len : BitVec 64), wt = .lengthDelimited → decodeVarint E.bs = .ok (len, rest0) → rest0 = E.bs.drop (E.bs.length - rest0.length) → rest0.length ≤ E.bs.length → len.toNat ≤ rest0.length → E.vecOk E.msg rest0.length E.deps.maxVecCap → LoopBudgetU E.mode E.mf E.sc E.deps.stepPhys E.deps.errPhys E.deps.stepSlots E.deps.errSlots 3
    E.physAvail E.slotsAvail () E.msg E.bs 99 () E.msg rest0 (rest0.length - len.toNat) 98 E.physAvail E.slotsAvail → E.okState E.msg rest0 E.physAvail E.slotsAvail ⊢ E.wp wt bOutLoop (outCarry rest0 len)) (hEntryBlk : (wt ≠ .lengthDelimited → P_wtNe2) → (wt = .lengthDelimited → ∃ (sp : V4CallSpec SepProp) (F : SepProp) (P_err : BitVec 64 → SepProp), E.ext.calls 0 1 sp ∧
    ((roPre ∗ E.preSlotU ∗ ptsToUninit E.errBuf 48 ∗ E.Own E.block E.msgPtr .full E.msg ∗ ProstBufCursorOwn E.bufPtrPtr E.slicePtr E.dataPtr E.bs ∗ ptsTo E.dataPtr E.dq E.bs ∗ E.heap E.physAvail E.slotsAvail) ⊢ sp.pre [.int .w64 E.bufPtrPtr] ∗ F) ∧
    ((∀ rets, (sp.post [.int .w64 E.bufPtrPtr] rets ∗ F) ⊢ ∃ₛ errPtr : BitVec 64, ⌜rets = [.int .w64 1#64, .int .w64 errPtr]⌝ ∗ P_err errPtr) ∨ (∃ len rest0, rest0.length < 2 ^ 64 ∧ (∀ rets, (sp.post [.int .w64 E.bufPtrPtr] rets ∗ F) ⊢ ⌜rets = [.int .w64 0#64, .int .w64 len]⌝ ∗ (roPre ∗ E.preSlotU ∗ ptsToUninit E.errBuf 48 ∗ E.Own E.block E.msgPtr .full E.msg ∗
    ProstSubCursorOwn E.bufPtrPtr E.slicePtr E.dataPtr E.bs rest0 ∗ ptsTo E.dataPtr E.dq E.bs ∗ E.heap E.physAvail E.slotsAvail)) ∧ (len.toNat ≤ rest0.length → E.okState E.msg rest0 E.physAvail E.slotsAvail ⊢ E.wp wt bOutLoop (outCarry rest0 len)) ∧ (rest0.length < len.toNat → (E.preSlotU ∗ ptsToUninit E.errBuf 8 ∗ ptsTo (E.errBuf + 8#64) .full [] ∗
    ptsToUninit (E.errBuf + 8#64) 40 ∗ E.errState E.msg E.physAvail E.slotsAvail) ⊢ E.wp wt bErrStore [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 7)]))) ∧ (∀ errPtr, P_err errPtr ⊢ E.wp wt bErrRet [.int .w64 errPtr])) → (roPre ∗ E.preSlotU ∗ ptsToUninit E.errBuf 48 ∗ E.Own E.block E.msgPtr .full E.msg ∗
    ProstBufCursorOwn E.bufPtrPtr E.slicePtr E.dataPtr E.bs ∗ ptsTo E.dataPtr E.dq E.bs ∗ E.heap E.physAvail E.slotsAvail) ⊢ E.wp wt 0 [.int .w64 wtVal, .int .w64 E.msgPtr, .int .w64 E.bufPtrPtr]) : (roPre ∗ E.preSlotU ∗ ptsToUninit E.errBuf 48 ∗ E.Own E.block E.msgPtr .full E.msg ∗ ProstBufCursorOwn E.bufPtrPtr E.slicePtr E.dataPtr E.bs ∗ ptsTo E.dataPtr E.dq E.bs ∗
    E.heap E.physAvail E.slotsAvail) ⊢ E.wp wt 0 [.int .w64 wtVal, .int .w64 E.msgPtr, .int .w64 E.bufPtrPtr] := by
  have hmax_lt := E.deps.h_maxWireLen_lt; have hbs_max := E.hbs_max
  refine hEntryBlk ?_ ?_
  · intro hwt_ne2
    have hlin : E.mode = .linear := by cases h : E.mode with | linear => rfl | canon => have hc := hcan h; simp [mergeMsgCanon, hwt_ne2] at hc
    have hmm : mergeMessage E.mf wt E.msg E.bs 99 = .error (.unexpectedWireType .lengthDelimited wt) := by simp [mergeMessage, CryptoVerification.LibsignalSpqrV1.Proto.checkWireType, Bind.bind, Except.bind, Ne.symm hwt_ne2]
    have hp_e : E.deps.errPhys ≤ E.physAvail := (by rw [ch_physNeed_lin E wt hlin] at hphys; dsimp only [mergePhysNeed] at hphys; rw [hmm] at hphys; dsimp only at hphys; omega); have hs_e : E.deps.errSlots ≤ E.slotsAvail := by rw [ch_slotsNeed_lin E wt hlin] at hslots; dsimp only [mergeSlotsNeed, mergePhysNeed] at hslots; rw [hmm] at hslots; dsimp only at hslots; omega
    have hpa' : E.physAvail - E.physNeed wt ≤ E.physAvail - E.deps.errPhys := (by rw [ch_physNeed_lin E wt hlin]; dsimp only [mergePhysNeed]; rw [hmm]; dsimp only; omega); have hsa' : E.slotsAvail - E.slotsNeed wt ≤ E.slotsAvail - E.deps.errSlots := by rw [ch_slotsNeed_lin E wt hlin]; dsimp only [mergeSlotsNeed, mergePhysNeed]; rw [hmm]; dsimp only; omega
    exact hWtNe2 hlin _ hmm hp_e hs_e hpa' hsa'
  · intro hwt_eq2; subst hwt_eq2; have ⟨hp_dv0, hs_dv0⟩ := AutoArm64W1S3StepDefs.need_ge_varint_u E.deps (by decide : 1 ≤ 3) hphys hslots; let sp := chDvV5Spec E.heap E.block E.bufPtrPtr E.slicePtr E.dataPtr E.dq E.bs E.bs E.physAvail E.slotsAvail E.deps.varintPhys E.deps.varintSlots; let F := roPre ∗ E.preSlotU ∗ ptsToUninit E.errBuf 48 ∗ E.Own E.block E.msgPtr .full E.msg
    have hPre : (roPre ∗ E.preSlotU ∗ ptsToUninit E.errBuf 48 ∗ E.Own E.block E.msgPtr .full E.msg ∗ ProstBufCursorOwn E.bufPtrPtr E.slicePtr E.dataPtr E.bs ∗ ptsTo E.dataPtr E.dq E.bs ∗ E.heap E.physAvail E.slotsAvail) ⊢ sp.pre [.int .w64 E.bufPtrPtr] ∗ F := by
      dsimp only [sp, chDvV5Spec, F]; ipm enter as [hro, hp, ha48, hm, hbuf, hd, hh]; ipm have hcur consuming hbuf by prostSubCursorOwn_init E.bufPtrPtr E.slicePtr E.dataPtr E.bs
      ipm goal split left [hcur, hd, hh]
      · ipm goal split; { exact ⟨rfl, hp_dv0, hs_dv0⟩ }; ipm frame
      · ipm frame
    rcases hdv0 : decodeVarint E.bs with edv | ⟨len, rest0⟩
    · have hmm : mergeMessage E.mf .lengthDelimited E.msg E.bs 99 = .error edv := by
        simp [mergeMessage, CryptoVerification.LibsignalSpqrV1.Proto.checkWireType, Bind.bind, Except.bind, hdv0]
      have hlin : E.mode = .linear := by cases h : E.mode with | linear => rfl | canon => have hc := hcan h; simp [mergeMsgCanon, hdv0, Except.toOption] at hc
      let P_err (errPtr : BitVec 64) := ∃ₛ pa' sa' : Nat,
        ⌜E.physAvail - E.deps.varintPhys ≤ pa' ∧ E.slotsAvail - E.deps.varintSlots ≤ sa'⌝ ∗
        E.preSlotU ∗ ptsToUninit E.errBuf 48 ∗ E.errState E.msg pa' sa' ∗ ProstDecodeErrOwn E.block errPtr 0
      refine ⟨sp, F, P_err, hCallDv E.physAvail E.slotsAvail (entry_dv_ok_or_lin hcan), hPre, Or.inl ?_, ?_⟩
      · intro rets; dsimp only [sp, chDvV5Spec, F, P_err]; rw [hdv0]; dsimp only; ipm enter as [[exists errPtr, [exists pa', [exists sa', [[pure hr, pure hp', pure hs'], hb', hsp', hd', herr, hh']]]], [pers hro_u, hp, ha48, hm]]
        ipm goal exists errPtr; ipm goal split; · exact hr
        ipm goal exists pa', sa'; ipm goal split; · exact ⟨hp', hs'⟩
        dsimp only [ChEnv.errState]; ipm frame
      · intro errPtr; dsimp only [P_err]; ipm enter as [exists pa', [exists sa', [[pure hp', pure hs'], hp, ha48, hes, herr]]]; have hpa' : E.physAvail - E.physNeed .lengthDelimited ≤ pa' := by have hep_b := E.deps.errPhys_bounds; have hsp_b := E.deps.stepPhys_bounds; rw [ch_physNeed_lin E _ hlin]; dsimp only [mergePhysNeed]; rw [hmm]; dsimp only; omega
        have hsa' : E.slotsAvail - E.slotsNeed .lengthDelimited ≤ sa' := (by have hes_b := E.deps.errSlots_bounds; have hss_b := E.deps.stepSlots_bounds; rw [ch_slotsNeed_lin E _ hlin]; dsimp only [mergeSlotsNeed, mergePhysNeed]; rw [hmm]; dsimp only; omega); ipm goal apply by (hErrRet hlin E.msg errPtr pa' sa' edv hmm hpa' hsa'); ipm frame
    · have ⟨hlt0, hr0_sub⟩ := decodeVarint_suffix hdv0
      refine ⟨sp, F, fun _ => ⌜False⌝, hCallDv E.physAvail E.slotsAvail (entry_dv_ok_or_lin hcan), hPre, Or.inr ⟨len, rest0, by omega, ?_, ?_, ?_⟩, fun _ => sep_false_elim⟩
      · intro rets; dsimp only [sp, chDvV5Spec, F]; rw [hdv0]; dsimp only; ipm enter as [[pure hr, hcur', hd', hh'], [hro, hp, ha48, hm]]; ipm goal split; { exact hr }; ipm frame
      · intro hlen_le; have hb0 := LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base.loopBudgetU_init E.hpre hdv0 hlen_le hcan hphys hslots; exact hOuterLoop rest0 len rfl hdv0 hr0_sub (Nat.le_of_lt hlt0) hlen_le (hvec_mono _ (Nat.le_of_lt hlt0) hvec_max) hb0
      · intro hlen_gt; obtain ⟨e, hmm⟩ := mergeMessage_of_bin_none E.hpre
          (show mergeMessageBin E.mf .lengthDelimited E.msg E.bs 98 = none by unfold mergeMessageBin; simp [hdv0, Except.toOption, Nat.not_le_of_gt hlen_gt])
        change mergeMessage E.mf .lengthDelimited E.msg E.bs 99 = .error e at hmm
        have hlin : E.mode = .linear := by cases h : E.mode with | linear => rfl | canon => have hc := hcan h; simp [mergeMsgCanon, hdv0, Except.toOption, hlen_gt] at hc
        have hp_e : E.deps.errPhys ≤ E.physAvail := (by rw [ch_physNeed_lin E _ hlin] at hphys; dsimp only [mergePhysNeed] at hphys; rw [hmm] at hphys; dsimp only at hphys; omega); have hs_e : E.deps.errSlots ≤ E.slotsAvail := by rw [ch_slotsNeed_lin E _ hlin] at hslots; dsimp only [mergeSlotsNeed, mergePhysNeed] at hslots; rw [hmm] at hslots; dsimp only at hslots; omega
        have hpa' : E.physAvail - E.physNeed .lengthDelimited ≤ E.physAvail - E.deps.errPhys := by rw [ch_physNeed_lin E _ hlin]; dsimp only [mergePhysNeed]; rw [hmm]; dsimp only; omega
        have hsa' : E.slotsAvail - E.slotsNeed .lengthDelimited ≤ E.slotsAvail - E.deps.errSlots := by rw [ch_slotsNeed_lin E _ hlin]; dsimp only [mergeSlotsNeed, mergePhysNeed]; rw [hmm]; dsimp only; omega
        have h := hErrStore hlin E.msg 7 (by decide) [] (by decide) E.physAvail E.slotsAvail e hmm hp_e hs_e hpa' hsa'; simpa only [List.length_nil, Nat.add_zero, Nat.sub_zero] using h

/-! ### 2.3. Generic Inlined Inner-Loop & Tag-1 Theorems (`k = 0..6`) -/
structure ChInEnv (M U F : Type) where
  E : ChEnv M
  UFlex : F → (BitVec 64 → Nat → SepProp) → BitVec 64 → U → SepProp
  UOwn : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → U → SepProp
  uToOwn : ∀ f b p u, UFlex f b p u ⊢ UOwn b p .full u
  umf : U → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (U × List (BitVec 8))
  usc : F → U → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)
  hupre : ∀ u tag wt d, ProtoPrefixStep (fun bs => umf u tag wt bs d)
  ucPtr : BitVec 64
  packUc : M → U → M
  restOwn : M → SepProp
  hPack : ∀ m u, (UOwn E.block ucPtr .full u ∗ restOwn m) ⊢ E.Own E.block E.msgPtr .full (packUc m u)
  (rest0 cur rest innerRest0 : List (BitVec 8))
  (len innerLen : BitVec 64)
  curM : M
  (curP curS : Nat)
  inF0 : F
  inM0 : U
  hdv0 : decodeVarint E.bs = .ok (len, rest0)
  hlen_le : len.toNat ≤ rest0.length
  hcur_le : cur.length ≤ rest0.length
  hgt : rest0.length - len.toNat < cur.length
  hdk1 : decodeKey cur = .ok ((1#32, .lengthDelimited), rest)
  hdv_in : decodeVarint rest = .ok (innerLen, innerRest0)
  hlen_in : innerLen.toNat ≤ innerRest0.length
  hout_split : ∀ nextM rest', E.mf curM 1#32 .lengthDelimited rest 98 = .ok (nextM, rest') → ∃ u', mergeMessage umf .lengthDelimited inM0 rest 98 = .ok (u', rest')
  herr_out : ∀ e_in, mergeMessage umf .lengthDelimited inM0 rest 98 = .error e_in → E.mf curM 1#32 .lengthDelimited rest 98 = .error e_in
  hloop_eq : mergeLoopBin E.mf (rest0.length - (rest0.length - len.toNat)) E.msg rest0 (rest0.length - len.toNat) 98 = mergeLoopBin E.mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 98
  hb : LoopBudgetU E.mode E.mf E.sc E.deps.stepPhys E.deps.errPhys E.deps.stepSlots E.deps.errSlots 3
    E.physAvail E.slotsAvail () E.msg E.bs 99 () curM cur (rest0.length - len.toNat) 98 curP curS
abbrev ChInEnv.inState {M U F : Type} (I : ChInEnv M U F) (curF : F) (curU : U) (rem : List (BitVec 8)) (pa sa : Nat) : SepProp := I.E.preSlot ∗ ptsToUninit I.E.errBuf 48 ∗ I.UFlex curF I.E.block I.ucPtr curU ∗ I.restOwn I.curM ∗ ProstSubCursorOwn I.E.bufPtrPtr I.E.slicePtr I.E.dataPtr I.E.bs rem ∗ ptsTo I.E.dataPtr I.E.dq I.E.bs ∗ I.E.heap pa sa
abbrev ChInEnv.InnerIH {M U F : Type} (I : ChInEnv M U F) (bInLoop : BlockId) (inCarry : List Val) (cur_in : List (BitVec 8)) : Prop := ∀ (nf : F) (nu : U) (nc : List (BitVec 8)) (np ns : Nat),
    nc.length < cur_in.length → nc.length ≤ I.innerRest0.length →
    nc = I.innerRest0.drop (I.innerRest0.length - nc.length) →
    nc = I.E.bs.drop (I.E.bs.length - nc.length) →
    mergeLoopBin I.umf (I.innerRest0.length - (I.innerRest0.length - I.innerLen.toNat)) I.inM0 I.innerRest0 (I.innerRest0.length - I.innerLen.toNat) 97 = mergeLoopBin I.umf (nc.length - (I.innerRest0.length - I.innerLen.toNat)) nu nc (I.innerRest0.length - I.innerLen.toNat) 97 →
    InnerBudgetU I.E.mode I.umf I.usc I.E.deps.stepPhys I.E.deps.stepSlots I.curP I.curS
      I.inF0 I.inM0 I.innerRest0 (I.innerRest0.length - I.innerLen.toNat) 97 nf nu nc np ns →
    I.inState nf nu nc np ns ⊢ I.E.wp .lengthDelimited bInLoop inCarry
theorem ChInEnv.packErr {M U F : Type} (I : ChInEnv M U F) (curF : F) (curU : U) (pa sa : Nat) : (I.UFlex curF I.E.block I.ucPtr curU ∗ I.restOwn I.curM ∗ ptsToU64 I.E.bufPtrPtr .full I.E.slicePtr ∗ ptsToUninit I.E.slicePtr 16 ∗ ptsTo I.E.dataPtr I.E.dq I.E.bs ∗ I.E.heap pa sa) ⊢ I.E.errState (I.packUc I.curM curU) pa sa := by
  ipm enter as [hu, hr, hbp, hsp, hd, hh]; ipm have huo consuming hu by I.uToOwn curF I.E.block I.ucPtr curU; ipm have hm consuming [huo, hr] by I.hPack I.curM curU; dsimp only [ChEnv.errState]; ipm frame
theorem ChInEnv.err_of_inner_none {M U F : Type} (I : ChInEnv M U F) {curF : F} {curU : U} {cur_in : List (BitVec 8)} {pa_in sa_in : Nat} (hcur_in_le : cur_in.length ≤ I.innerRest0.length) (hloop_in : mergeLoopBin I.umf (I.innerRest0.length - (I.innerRest0.length - I.innerLen.toNat)) I.inM0 I.innerRest0 (I.innerRest0.length - I.innerLen.toNat) 97 =
    mergeLoopBin I.umf (cur_in.length - (I.innerRest0.length - I.innerLen.toNat)) curU cur_in (I.innerRest0.length - I.innerLen.toNat) 97) (hb_in : InnerBudgetU I.E.mode I.umf I.usc I.E.deps.stepPhys I.E.deps.stepSlots I.curP I.curS I.inF0 I.inM0 I.innerRest0 (I.innerRest0.length - I.innerLen.toNat) 97 curF curU cur_in pa_in sa_in)
    (hnone : mergeLoopBin I.umf (cur_in.length - (I.innerRest0.length - I.innerLen.toNat)) curU cur_in (I.innerRest0.length - I.innerLen.toNat) 97 = none) : ∃ (_ : I.E.mode = .linear) (e : DecodeErr), mergeMessage I.E.mf .lengthDelimited I.E.msg I.E.bs 99 = .error e ∧ 2 * I.E.deps.errPhys ≤ pa_in ∧ 2 * I.E.deps.errSlots ≤ sa_in ∧
    I.E.physAvail - I.E.physNeed .lengthDelimited + I.E.deps.stepPhys + 4 * I.E.deps.errPhys ≤ pa_in ∧ I.E.slotsAvail - I.E.slotsNeed .lengthDelimited + I.E.deps.stepSlots + 4 * I.E.deps.errSlots ≤ sa_in ∧ (I.innerRest0.length - I.innerLen.toNat < cur_in.length → I.E.deps.stepPhys + 2 * I.E.deps.errPhys ≤ pa_in ∧ I.E.deps.stepSlots + 2 * I.E.deps.errSlots ≤ sa_in) := by
  have hdv0_lt := decodeVarint_length_lt I.hdv0; have hdk1_lt := decodeKey_length_lt I.hdk1
  have hdv_in_lt := decodeVarint_length_lt I.hdv_in
  obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none I.E.hpre I.hupre
    I.hdv0 I.hlen_le I.hgt I.hdk1 I.hdv_in I.hlen_in rfl rfl I.herr_out hnone hloop_in I.hloop_eq I.hb hb_in
  have ⟨hp_le, hs_le⟩ := (ch_loopBudgetU_lin hlin).mp I.hb
  have ⟨hin_p1, hin_p2⟩ := (ch_innerBudgetU_lin hlin).mp hb_in
  have hmulP : I.E.deps.stepPhys * (I.innerRest0.length - cur_in.length) ≤ I.E.deps.stepPhys * I.rest.length := Nat.mul_le_mul_left _ (by omega); have hmulS : I.E.deps.stepSlots * (I.innerRest0.length - cur_in.length) ≤ I.E.deps.stepSlots * I.rest.length := Nat.mul_le_mul_left _ (by omega)
  have hnp : I.E.physAvail - I.E.physNeed .lengthDelimited + I.E.deps.stepPhys + 4 * I.E.deps.errPhys ≤ pa_in := by rw [ch_physNeed_lin I.E _ hlin]; rw [ch_msgPhysNeedU_lin hlin] at hbp_err; dsimp only [mergePhysNeed] at hbp_err ⊢; rw [hmm] at hbp_err ⊢; dsimp only at hbp_err ⊢; omega
  have hns : I.E.slotsAvail - I.E.slotsNeed .lengthDelimited + I.E.deps.stepSlots + 4 * I.E.deps.errSlots ≤ sa_in := by rw [ch_slotsNeed_lin I.E _ hlin]; rw [ch_msgSlotsNeedU_lin hlin] at hbs_err; dsimp only [mergeSlotsNeed, mergePhysNeed] at hbs_err ⊢; rw [hmm] at hbs_err ⊢; dsimp only at hbs_err ⊢; omega
  refine ⟨hlin, e, hmm, by omega, by omega, hnp, hns, fun hgt_in => ?_⟩
  have hstepP := inner_has_step_lin I.hupre I.hgt I.hdk1 I.hdv_in I.hlen_in hcur_in_le hgt_in rfl I.hout_split hp_le hin_p1; have hstepS := inner_has_step_lin I.hupre I.hgt I.hdk1 I.hdv_in I.hlen_in hcur_in_le hgt_in rfl I.hout_split hs_le hin_p2
  exact ⟨by omega, by omega⟩
theorem ch_inSkip_gen {M U F : Type} (I : ChInEnv M U F) (symSkip ccSkip : Nat) (bInSkip bInLoop bOutPushUc : BlockId) (inCarry inSkipArgs : List Val) (cur_in rest_in : List (BitVec 8)) (curF : F) (curU : U) (pa_in sa_in : Nat) (wtInVal tagInVal : BitVec 64) (tag_in : BitVec 32) (wt_in : WireType)
    (hcur_in_le : cur_in.length ≤ I.innerRest0.length) (hgt_in : I.innerRest0.length - I.innerLen.toNat < cur_in.length) (hcur_in_sub : cur_in = I.innerRest0.drop (I.innerRest0.length - cur_in.length)) (hr_in_sub_bs : rest_in = I.E.bs.drop (I.E.bs.length - rest_in.length)) (hdk_in : decodeKey cur_in = .ok ((tag_in, wt_in), rest_in))
    (hwt_tr : wt_in.toU32.truncate 8 = wtInVal.truncate 8) (htag_tr : tagInVal.truncate 32 = tag_in) (hsc_none : I.usc curF curU tag_in wt_in rest_in = none) (hmf_sk_err : ∀ e, skipField wt_in tag_in rest_in 97 = .error e → I.umf curU tag_in wt_in rest_in 97 = .error e)
    (hmf_sk_ok : ∀ r', skipField wt_in tag_in rest_in 97 = .ok r' → I.umf curU tag_in wt_in rest_in 97 = .ok (curU, r')) (hloop_in : mergeLoopBin I.umf (I.innerRest0.length - (I.innerRest0.length - I.innerLen.toNat)) I.inM0 I.innerRest0 (I.innerRest0.length - I.innerLen.toNat) 97 =
    mergeLoopBin I.umf (cur_in.length - (I.innerRest0.length - I.innerLen.toNat)) curU cur_in (I.innerRest0.length - I.innerLen.toNat) 97) (hb_in : InnerBudgetU I.E.mode I.umf I.usc I.E.deps.stepPhys I.E.deps.stepSlots I.curP I.curS I.inF0 I.inM0 I.innerRest0 (I.innerRest0.length - I.innerLen.toNat) 97 curF curU cur_in pa_in sa_in) (hCallSkip : I.E.mode = .linear →
    I.E.ext.calls symSkip ccSkip (chSkipV5Spec ccSkip I.E.heap I.E.block wt_in tag_in 97 I.E.bufPtrPtr I.E.slicePtr I.E.dataPtr I.E.dq I.E.bs rest_in pa_in sa_in I.E.deps.skipPhys I.E.deps.skipSlots)) (hSkipBlk : ∀ (sp : V4CallSpec SepProp) (F_fr P_ok : SepProp) (P_err : BitVec 64 → SepProp), I.E.ext.calls symSkip ccSkip sp →
    (I.inState curF curU rest_in pa_in sa_in ⊢ sp.pre [.int .w64 wtInVal, .int .w64 tagInVal, .int .w64 I.E.bufPtrPtr, .int .w64 97#64] ∗ F_fr) → ((∀ rets, (sp.post [.int .w64 wtInVal, .int .w64 tagInVal, .int .w64 I.E.bufPtrPtr, .int .w64 97#64] rets ∗ F_fr) ⊢ ⌜rets = [.int .w64 0#64]⌝ ∗ P_ok) ∨
    (∀ rets, (sp.post [.int .w64 wtInVal, .int .w64 tagInVal, .int .w64 I.E.bufPtrPtr, .int .w64 97#64] rets ∗ F_fr) ⊢ ∃ₛ errPtr : BitVec 64, ⌜rets = [.int .w64 errPtr] ∧ errPtr ≠ 0#64⌝ ∗ P_err errPtr)) → (P_ok ⊢ I.E.wp .lengthDelimited bInLoop inCarry) → (∀ errPtr, errPtr ≠ 0#64 → P_err errPtr ⊢ I.E.wp .lengthDelimited bOutPushUc [.int .w64 errPtr]) →
    I.inState curF curU rest_in pa_in sa_in ⊢ I.E.wp .lengthDelimited bInSkip inSkipArgs) (hOutPushUc : ∀ (errPtr : BitVec 64) (pa1 sa1 : Nat) (e : DecodeErr), I.E.mode = .linear → mergeMessage I.E.mf .lengthDelimited I.E.msg I.E.bs 99 = .error e → I.E.deps.errPhys ≤ pa1 → I.E.deps.errSlots ≤ sa1 → I.E.physAvail - I.E.physNeed .lengthDelimited ≤ pa1 - I.E.deps.errPhys →
    I.E.slotsAvail - I.E.slotsNeed .lengthDelimited ≤ sa1 - I.E.deps.errSlots → (I.E.preSlot ∗ ptsToUninit I.E.errBuf 48 ∗ I.E.errState (I.packUc I.curM curU) pa1 sa1 ∗ ProstDecodeErrOwn I.E.block errPtr 0) ⊢ I.E.wp .lengthDelimited bOutPushUc [.int .w64 errPtr]) (hInIH : I.InnerIH bInLoop inCarry cur_in) :
    I.inState curF curU rest_in pa_in sa_in ⊢ I.E.wp .lengthDelimited bInSkip inSkipArgs := by
  have hdv0_lt := decodeVarint_length_lt I.hdv0; have hdk1_lt := decodeKey_length_lt I.hdk1
  have hdv_in_lt := decodeVarint_length_lt I.hdv_in; have hdk_in_lt := decodeKey_length_lt hdk_in
  have hep_b := I.E.deps.errPhys_bounds; have hes_b := I.E.deps.errSlots_bounds; have hsp_b := I.E.deps.stepPhys_bounds; have hss_b := I.E.deps.stepSlots_bounds
  have hlin := innerBudgetU_step_not_canon hgt_in hdk_in hsc_none hb_in
  have ⟨hp_le, hs_le⟩ := (ch_loopBudgetU_lin hlin).mp I.hb
  have ⟨hin_p1, hin_p2⟩ := (ch_innerBudgetU_lin hlin).mp hb_in
  have hstepP := inner_has_step_lin I.hupre I.hgt I.hdk1 I.hdv_in I.hlen_in hcur_in_le hgt_in rfl I.hout_split hp_le hin_p1; have hstepS := inner_has_step_lin I.hupre I.hgt I.hdk1 I.hdv_in I.hlen_in hcur_in_le hgt_in rfl I.hout_split hs_le hin_p2
  let sp := chSkipV5Spec ccSkip I.E.heap I.E.block wt_in tag_in 97 I.E.bufPtrPtr I.E.slicePtr I.E.dataPtr I.E.dq I.E.bs rest_in pa_in sa_in I.E.deps.skipPhys I.E.deps.skipSlots; let F_fr := I.E.preSlot ∗ ptsToUninit I.E.errBuf 48 ∗ I.UFlex curF I.E.block I.ucPtr curU ∗ I.restOwn I.curM
  have hPre : I.inState curF curU rest_in pa_in sa_in ⊢ sp.pre [.int .w64 wtInVal, .int .w64 tagInVal, .int .w64 I.E.bufPtrPtr, .int .w64 97#64] ∗ F_fr := by
    dsimp only [sp, chSkipV5Spec, F_fr, ChInEnv.inState]; ipm enter as [hp, ha48, huc, hr, hcur, hd, hh]; ipm goal split left [hcur, hd, hh]
    · ipm goal split; { exact ⟨hwt_tr.symm, htag_tr, rfl, rfl, by decide, by omega, by omega⟩ }; ipm frame
    · ipm frame
  rcases hsk : skipField wt_in tag_in rest_in 97 with esk | rest_sk
  · obtain ⟨_, e, hmm, _, _, hpa_r, hsa_r, hst⟩ := I.err_of_inner_none hcur_in_le hloop_in hb_in
      (inner_none_of_field_err_gen hgt_in hdk_in (hmf_sk_err esk hsk))
    have ⟨_, _⟩ := hst hgt_in
    let P_err (errPtr : BitVec 64) := ∃ₛ pa1 sa1 : Nat,
      ⌜pa_in - I.E.deps.skipPhys ≤ pa1 ∧ sa_in - I.E.deps.skipSlots ≤ sa1⌝ ∗
      I.E.preSlot ∗ ptsToUninit I.E.errBuf 48 ∗ I.E.errState (I.packUc I.curM curU) pa1 sa1 ∗ ProstDecodeErrOwn I.E.block errPtr 0
    refine hSkipBlk sp F_fr ⌜False⌝ P_err (hCallSkip hlin) hPre (Or.inr ?_) sep_false_elim ?_
    · intro rets; dsimp only [sp, chSkipV5Spec, F_fr, P_err]; rw [hsk]; dsimp only; ipm enter as [[exists errPtr, [exists pa1, [exists sa1, [[pure hr, pure hp1, pure hs1], hbp, hsp, hd, herr, hh']]]], [hp, ha48, huc, hrm]]; ipm have [pure hne0, herr] consuming herr by (pm_err_ptr_ne_zero I.E.block errPtr 0)
      ipm have hes consuming [huc, hrm, hbp, hsp, hd, hh'] by I.packErr curF curU pa1 sa1; ipm goal exists errPtr; ipm goal split; { exact ⟨hr, hne0⟩ }; ipm goal exists pa1; ipm goal exists sa1; ipm goal split; { exact ⟨hp1, hs1⟩ }; ipm frame
    · intro errPtr _; dsimp only [P_err]; ipm enter as [exists pa1, [exists sa1, [[pure hp1, pure hs1], hp, ha48, hes, herr]]]; ipm goal apply by (hOutPushUc errPtr pa1 sa1 e hlin hmm (by omega) (by omega) (by omega) (by omega)); ipm frame
  · have ⟨hsk_le, hsk_drop⟩ := skipField_suffix hsk; have hrsk_ir : rest_sk = I.innerRest0.drop (I.innerRest0.length - rest_sk.length) := by rw [hsk_drop, (decodeKey_suffix hdk_in).2, hcur_in_sub, List.drop_drop, List.drop_drop]; congr 1; simp only [List.length_drop]; omega
    have hrsk_bs : rest_sk = I.E.bs.drop (I.E.bs.length - rest_sk.length) := (by rw [hsk_drop, hr_in_sub_bs, List.drop_drop]; congr 1; simp only [List.length_drop]; omega); have ⟨hloop_in', hb_in'⟩ := innerBudgetU_step_ok I.hupre hcur_in_le hgt_in hdk_in (hmf_sk_ok rest_sk hsk)
      (costP := 0) (costS := 0) (nextF := curF) (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
      (fun hc => by rw [hlin] at hc; exact nomatch hc) (Nat.le_refl _) (Nat.le_refl _) hloop_in hb_in
    refine hSkipBlk sp F_fr (I.inState curF curU rest_sk pa_in sa_in) (fun _ => ⌜False⌝) (hCallSkip hlin) hPre (Or.inl ?_) ?_ (fun _ _ => sep_false_elim)
    · intro rets; dsimp only [sp, chSkipV5Spec, F_fr, ChInEnv.inState]; rw [hsk]; dsimp only; ipm enter as [[pure hr, hcur', hd', hh'], [hp, ha48, huc, hrm]]; ipm goal split; { exact hr }; ipm frame
    · exact hInIH curF curU rest_sk pa_in sa_in (by omega) (by omega) hrsk_ir hrsk_bs hloop_in' hb_in'
theorem ch_inEpoch_gen {M U F : Type} (I : ChInEnv M U F) (bInEpoch bInLoop bInPush : BlockId) (inCarry inFldArgs : List Val) (setEp : U → BitVec 64 → U) (cur_in rest_in : List (BitVec 8)) (curF : F) (curU : U) (pa_in sa_in : Nat) (wtInVal : BitVec 64) (wt_in : WireType)
    (hcur_in_le : cur_in.length ≤ I.innerRest0.length) (hgt_in : I.innerRest0.length - I.innerLen.toNat < cur_in.length) (hcur_in_sub : cur_in = I.innerRest0.drop (I.innerRest0.length - cur_in.length)) (hr_in_sub_bs : rest_in = I.E.bs.drop (I.E.bs.length - rest_in.length)) (hdk_in1 : decodeKey cur_in = .ok ((1#32, wt_in), rest_in))
    (hmf_ne : ∀ wt', wt' ≠ .varint → I.umf curU 1#32 wt' rest_in 97 = .error (.unexpectedWireType .varint wt')) (hmf_err : ∀ e, decodeVarint rest_in = .error e → I.umf curU 1#32 .varint rest_in 97 = .error e) (hmf_ok : ∀ v r, decodeVarint rest_in = .ok (v, r) → I.umf curU 1#32 .varint rest_in 97 = .ok (setEp curU v, r))
    (hsc_ok : ∀ v r, decodeVarint rest_in = .ok (v, r) → I.usc curF curU 1#32 .varint rest_in = some (curF, 0, 0)) (hloop_in : mergeLoopBin I.umf (I.innerRest0.length - (I.innerRest0.length - I.innerLen.toNat)) I.inM0 I.innerRest0 (I.innerRest0.length - I.innerLen.toNat) 97 =
    mergeLoopBin I.umf (cur_in.length - (I.innerRest0.length - I.innerLen.toNat)) curU cur_in (I.innerRest0.length - I.innerLen.toNat) 97) (hb_in : InnerBudgetU I.E.mode I.umf I.usc I.E.deps.stepPhys I.E.deps.stepSlots I.curP I.curS I.inF0 I.inM0 I.innerRest0 (I.innerRest0.length - I.innerLen.toNat) 97 curF curU cur_in pa_in sa_in)
    (hCallEf : ∀ initBytes, I.E.mode = .linear → I.E.ext.calls 1 2 (chErrFromV5Spec I.E.heap I.E.block I.E.errBuf initBytes 0 pa_in sa_in)) (hCallDv : (I.E.mode = .linear ∨ ∃ v r, decodeVarint rest_in = .ok (v, r)) →
    I.E.ext.calls 0 1 (chDvV5Spec I.E.heap I.E.block I.E.bufPtrPtr I.E.slicePtr I.E.dataPtr I.E.dq I.E.bs rest_in pa_in sa_in I.E.deps.varintPhys I.E.deps.varintSlots)) (hInPush : ∀ (boxPtr msgStr msgLen fldStr fldLen : BitVec 64) (pa1 sa1 : Nat) (e : DecodeErr), I.E.mode = .linear → mergeMessage I.E.mf .lengthDelimited I.E.msg I.E.bs 99 = .error e →
    2 * I.E.deps.errPhys ≤ pa1 → 2 * I.E.deps.errSlots ≤ sa1 → I.E.physAvail - I.E.physNeed .lengthDelimited ≤ pa1 - 2 * I.E.deps.errPhys → I.E.slotsAvail - I.E.slotsNeed .lengthDelimited ≤ sa1 - 2 * I.E.deps.errSlots → (I.E.preSlot ∗ ptsTo I.E.errBuf .full (leBytes64 boxPtr) ∗ ptsToUninit (I.E.errBuf + 8#64) 40 ∗
    I.E.errState (I.packUc I.curM curU) pa1 sa1 ∗ ProstDecodeErrOwn I.E.block boxPtr 0) ⊢ I.E.wp .lengthDelimited bInPush [.int .w64 I.E.errBuf, .int .w64 msgStr, .int .w64 msgLen, .int .w64 fldStr, .int .w64 fldLen]) (hEpBlk : (wt_in ≠ .varint → let eb10 : List (BitVec 8) := leBytes64 0x8000000000000006#64 ++ [wtInVal.truncate 8, 0#8]
        ∃ (sp : V4CallSpec SepProp) (F_fr : SepProp) (P_ret : BitVec 64 → SepProp),
          I.E.ext.calls 1 2 sp ∧
          ((I.E.preSlot ∗ ptsTo I.E.errBuf .full eb10 ∗ ptsToUninit (I.E.errBuf + 10#64) 38 ∗ I.UFlex curF I.E.block I.ucPtr curU ∗ I.restOwn I.curM ∗ ptsToU64 I.E.bufPtrPtr .full I.E.slicePtr ∗ ptsToUninit I.E.slicePtr 16 ∗ ptsTo I.E.dataPtr I.E.dq I.E.bs ∗ I.E.heap pa_in sa_in) ⊢ sp.pre [.int .w64 I.E.errBuf] ∗ F_fr) ∧
          (∀ rets, (sp.post [.int .w64 I.E.errBuf] rets ∗ F_fr) ⊢ ∃ₛ boxPtr : BitVec 64, ⌜rets = [.int .w64 boxPtr]⌝ ∗ ptsToUninit I.E.errBuf 8 ∗ P_ret boxPtr) ∧
          (∀ boxPtr msgStr msgLen fldStr fldLen, (ptsTo I.E.errBuf .full (leBytes64 boxPtr) ∗ P_ret boxPtr) ⊢ I.E.wp .lengthDelimited bInPush [.int .w64 I.E.errBuf, .int .w64 msgStr, .int .w64 msgLen, .int .w64 fldStr, .int .w64 fldLen])) →
      (wt_in = .varint → ∃ (sp : V4CallSpec SepProp) (F_fr : SepProp) (P_err : BitVec 64 → SepProp), I.E.ext.calls 0 1 sp ∧ (I.inState curF curU rest_in pa_in sa_in ⊢ sp.pre [.int .w64 I.E.bufPtrPtr] ∗ F_fr) ∧ ((∃ epVal rest_ep, (∀ rets, (sp.post [.int .w64 I.E.bufPtrPtr] rets ∗ F_fr) ⊢ ⌜rets = [.int .w64 0#64, .int .w64 epVal]⌝ ∗ I.inState curF curU rest_ep pa_in sa_in) ∧
              (I.inState curF (setEp curU epVal) rest_ep pa_in sa_in ⊢ I.E.wp .lengthDelimited bInLoop inCarry)) ∨
           (∀ rets, (sp.post [.int .w64 I.E.bufPtrPtr] rets ∗ F_fr) ⊢ ∃ₛ errPtr : BitVec 64, ⌜rets = [.int .w64 1#64, .int .w64 errPtr] ∧ errPtr ≠ 0#64⌝ ∗ ptsToUninit I.E.errBuf 8 ∗ P_err errPtr)) ∧
          (∀ errPtr msgStr msgLen fldStr fldLen, errPtr ≠ 0#64 → (ptsTo I.E.errBuf .full (leBytes64 errPtr) ∗ P_err errPtr) ⊢ I.E.wp .lengthDelimited bInPush [.int .w64 I.E.errBuf, .int .w64 msgStr, .int .w64 msgLen, .int .w64 fldStr, .int .w64 fldLen])) →
      I.inState curF curU rest_in pa_in sa_in ⊢ I.E.wp .lengthDelimited bInEpoch inFldArgs)
    (hInIH : I.InnerIH bInLoop inCarry cur_in) :
    I.inState curF curU rest_in pa_in sa_in ⊢ I.E.wp .lengthDelimited bInEpoch inFldArgs := by
  have hep_b := I.E.deps.errPhys_bounds; have hes_b := I.E.deps.errSlots_bounds; have hsp_b := I.E.deps.stepPhys_bounds; have hss_b := I.E.deps.stepSlots_bounds; have hdk_in_lt := decodeKey_length_lt hdk_in1
  refine hEpBlk ?_ ?_
  · intro hwt_ne0
    obtain ⟨hlin, e, hmm, _, _, hpa_r, hsa_r, hst⟩ := I.err_of_inner_none hcur_in_le hloop_in hb_in
      (inner_none_of_field_err_gen hgt_in hdk_in1 (hmf_ne wt_in hwt_ne0))
    have ⟨hstepP, hstepS⟩ := hst hgt_in
    let eb10 : List (BitVec 8) := leBytes64 0x8000000000000006#64 ++ [wtInVal.truncate 8, 0#8]; have heb10_len : eb10.length = 10 := (by simp [eb10]); have heb10_tk8 : eb10.take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 6) := by dsimp only [eb10]; rw [List.take_left' (by simp)]; decide
    let sp := chErrFromV5Spec I.E.heap I.E.block I.E.errBuf eb10 0 pa_in sa_in; let F_fr := I.E.preSlot ∗ I.UFlex curF I.E.block I.ucPtr curU ∗ I.restOwn I.curM ∗ ptsToU64 I.E.bufPtrPtr .full I.E.slicePtr ∗ ptsToUninit I.E.slicePtr 16 ∗ ptsTo I.E.dataPtr I.E.dq I.E.bs
    let P_ret (boxPtr : BitVec 64) := I.E.preSlot ∗ ptsToUninit (I.E.errBuf + 8#64) 40 ∗ I.E.errState (I.packUc I.curM curU) (pa_in - prostErrStepPhys) (sa_in - prostErrStepSlots) ∗ ProstDecodeErrOwn I.E.block boxPtr 0
    refine ⟨sp, F_fr, P_ret, hCallEf eb10 hlin, ?_, ?_, ?_⟩
    · dsimp only [sp, chErrFromV5Spec, F_fr]; ipm enter as [hp, heb, hrem, huc, hr, hbp, hsp, hd, hh]; ipm goal split left [heb, hrem, hh]
      · ipm goal split; { exact ⟨rfl, I.E.herrBnd, by omega, by omega, ⟨6, by decide, heb10_tk8⟩, by omega, by omega⟩ }; rw [heb10_len]; ipm frame
      · ipm frame
    · intro rets; dsimp only [sp, chErrFromV5Spec, F_fr, P_ret]; ipm enter as [[exists boxPtr, [pure hr, ha48, herr, hh']], [hp, huc, hrm, hbp, hsp, hd]]; ipm have [ha8, ha40] consuming ha48 by (Entails.of_eq (uninit_split_8 I.E.errBuf 48 (by decide) (by decide)))
      ipm have hes consuming [huc, hrm, hbp, hsp, hd, hh'] by I.packErr curF curU (pa_in - prostErrStepPhys) (sa_in - prostErrStepSlots); ipm goal exists boxPtr; ipm goal split; { exact hr }
      ipm goal split left [ha8]; { ipm frame }; ipm frame
    · intro boxPtr ms ml fs fl; dsimp only [P_ret]; ipm enter as [hbox, hp, ha40, hes, herr]; ipm goal apply by (hInPush boxPtr ms ml fs fl (pa_in - prostErrStepPhys) (sa_in - prostErrStepSlots) e hlin hmm (by omega) (by omega) (by omega) (by omega)); ipm frame
  · intro hwt_eq0; subst hwt_eq0
    have hdv_ok_or_lin : I.E.mode = .linear ∨ ∃ v r, decodeVarint rest_in = .ok (v, r) := by
      refine dv_ok_or_lin_of_canon fun hc => ?_
      rcases hdv_c : decodeVarint rest_in with e_c | ⟨_, _⟩
      · exfalso
        have ⟨hlin, _⟩ := I.err_of_inner_none hcur_in_le hloop_in hb_in (inner_none_of_field_err_gen hgt_in hdk_in1 (hmf_err e_c hdv_c))
        rw [hc] at hlin; exact nomatch hlin
      · rfl
    have ⟨hp_dv, hs_dv⟩ := innerBudgetU_varint_le I.E.deps I.hupre I.hgt I.hdk1 I.hdv_in I.hlen_in hcur_in_le hgt_in rfl I.hout_split I.hb hb_in
    let sp := chDvV5Spec I.E.heap I.E.block I.E.bufPtrPtr I.E.slicePtr I.E.dataPtr I.E.dq I.E.bs rest_in pa_in sa_in I.E.deps.varintPhys I.E.deps.varintSlots; let F_fr := I.E.preSlot ∗ ptsToUninit I.E.errBuf 48 ∗ I.UFlex curF I.E.block I.ucPtr curU ∗ I.restOwn I.curM
    have hPre : I.inState curF curU rest_in pa_in sa_in ⊢ sp.pre [.int .w64 I.E.bufPtrPtr] ∗ F_fr := by
      dsimp only [sp, chDvV5Spec, F_fr, ChInEnv.inState]; ipm enter as [hp, ha48, huc, hr, hcur, hd, hh]; ipm goal split left [hcur, hd, hh]
      · ipm goal split; { exact ⟨rfl, hp_dv, hs_dv⟩ }; ipm frame
      · ipm frame
    rcases hdv_ep : decodeVarint rest_in with edv | ⟨epVal, rest_ep⟩
    · obtain ⟨hlin, e, hmm, _, _, hpa_r, hsa_r, hst⟩ := I.err_of_inner_none hcur_in_le hloop_in hb_in
        (inner_none_of_field_err_gen hgt_in hdk_in1 (hmf_err edv hdv_ep))
      have ⟨hstepP, hstepS⟩ := hst hgt_in
      let P_err (errPtr : BitVec 64) := ∃ₛ pa1 sa1 : Nat,
        ⌜pa_in - I.E.deps.varintPhys ≤ pa1 ∧ sa_in - I.E.deps.varintSlots ≤ sa1⌝ ∗
        I.E.preSlot ∗ ptsToUninit (I.E.errBuf + 8#64) 40 ∗ I.E.errState (I.packUc I.curM curU) pa1 sa1 ∗ ProstDecodeErrOwn I.E.block errPtr 0
      refine ⟨sp, F_fr, P_err, hCallDv hdv_ok_or_lin, hPre, Or.inr ?_, ?_⟩
      · intro rets; dsimp only [sp, chDvV5Spec, F_fr, P_err]; rw [hdv_ep]; dsimp only; ipm enter as [[exists errPtr, [exists pa1, [exists sa1, [[pure hr, pure hp1, pure hs1], hbp, hsp, hd, herr, hh']]]], [hp, ha48, huc, hrm]]; ipm have [pure hne0, herr] consuming herr by (pm_err_ptr_ne_zero I.E.block errPtr 0)
        ipm have [ha8, ha40] consuming ha48 by (Entails.of_eq (uninit_split_8 I.E.errBuf 48 (by decide) (by decide))); ipm have hes consuming [huc, hrm, hbp, hsp, hd, hh'] by I.packErr curF curU pa1 sa1; ipm goal exists errPtr; ipm goal split; { exact ⟨hr, hne0⟩ }
        ipm goal split left [ha8]; { ipm frame }
        ipm goal exists pa1; ipm goal exists sa1; ipm goal split; { exact ⟨hp1, hs1⟩ }; ipm frame
      · intro errPtr ms ml fs fl _; dsimp only [P_err]; ipm enter as [hbox, [exists pa1, [exists sa1, [[pure hp1, pure hs1], hp, ha40, hes, herr]]]]; ipm goal apply by (hInPush errPtr ms ml fs fl pa1 sa1 e hlin hmm (by omega) (by omega) (by omega) (by omega)); ipm frame
    · have ⟨hdv_ep_lt, hdv_ep_drop⟩ := decodeVarint_suffix hdv_ep; have ⟨hloop_in', hb_in'⟩ := innerBudgetU_step_ok I.hupre hcur_in_le hgt_in hdk_in1 (hmf_ok epVal rest_ep hdv_ep)
        (costP := 0) (costS := 0) (nextF := curF) (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
        (fun _ => hsc_ok epVal rest_ep hdv_ep) (Nat.le_refl _) (Nat.le_refl _) hloop_in hb_in
      have hrep_ir : rest_ep = I.innerRest0.drop (I.innerRest0.length - rest_ep.length) := by rw [hdv_ep_drop, (decodeKey_suffix hdk_in1).2, hcur_in_sub, List.drop_drop, List.drop_drop]; congr 1; simp only [List.length_drop]; omega
      have hrep_bs : rest_ep = I.E.bs.drop (I.E.bs.length - rest_ep.length) := by rw [hdv_ep_drop, hr_in_sub_bs, List.drop_drop]; congr 1; simp only [List.length_drop]; omega
      refine ⟨sp, F_fr, fun _ => ⌜False⌝, hCallDv hdv_ok_or_lin, hPre, Or.inl ⟨epVal, rest_ep, ?_, ?_⟩, fun _ _ _ _ _ _ => by ipm enter as [_, pure hf]; exact False.elim hf⟩
      · intro rets; dsimp only [sp, chDvV5Spec, F_fr, ChInEnv.inState]; rw [hdv_ep]; dsimp only; ipm enter as [[pure hr, hcur, hd, hh], [hp, ha48, huc, hrm]]; ipm goal split; { exact hr }; ipm frame
      · exact hInIH curF (setEp curU epVal) rest_ep pa_in sa_in (by omega) (by omega) hrep_ir hrep_bs hloop_in' hb_in'
theorem ch_inAuth_gen {M U F : Type} (I : ChInEnv M U F) (symAuth ccAuth : Nat) (bAuthCall bInLoop bInPush : BlockId) (inCarry inFldArgs : List Val) (authPtr : BitVec 64) (getAuth : U → Option ProtoAuthenticator) (setAuth : U → ProtoAuthenticator → U) (cur_in rest_in : List (BitVec 8)) (curF : F) (curU : U) (pa_in sa_in : Nat)
    (wtInVal : BitVec 64) (wt_in : WireType) (aInit : ProtoAuthenticator) (uOther : SepProp) (hcur_in_le : cur_in.length ≤ I.innerRest0.length) (hgt_in : I.innerRest0.length - I.innerLen.toNat < cur_in.length) (hcur_in_sub : cur_in = I.innerRest0.drop (I.innerRest0.length - cur_in.length)) (hr_in_sub_bs : rest_in = I.E.bs.drop (I.E.bs.length - rest_in.length))
    (hdk_in2 : decodeKey cur_in = .ok ((2#32, wt_in), rest_in)) (hwt_tr : wt_in.toU32.truncate 8 = wtInVal.truncate 8) (_ha_init : aInit = (getAuth curU).getD default) (_hcan_none : I.E.mode = .canon → getAuth curU = none) (hmf_err : ∀ e, mergeMessage ProtoAuthenticator.mergeField wt_in aInit rest_in 97 = .error e → I.umf curU 2#32 wt_in rest_in 97 = .error e)
    (hmf_ok : ∀ a' r', mergeMessage ProtoAuthenticator.mergeField wt_in aInit rest_in 97 = .ok (a', r') → I.umf curU 2#32 wt_in rest_in 97 = .ok (setAuth curU a', r')) (hsc_auth : I.E.mode = .canon → ∀ f' cp cs, I.usc curF curU 2#32 wt_in rest_in = some (f', cp, cs) →
    f' = curF ∧ ∃ sf, mergeMsgCanon ProtoAuthenticator.mergeField authStepCanon wt_in (true, true) aInit rest_in 97 = some (sf, cp, cs)) (hPackA : ∀ a', (ProtoAuthenticatorOwn I.E.block authPtr .full a' ∗ uOther) ⊢ I.UFlex curF I.E.block I.ucPtr (setAuth curU a'))
    (hPackAErr : ∀ a', (ProtoAuthenticatorOwn I.E.block authPtr .full a' ∗ uOther) ⊢ I.UOwn I.E.block I.ucPtr .full (setAuth curU a')) (hloop_in : mergeLoopBin I.umf (I.innerRest0.length - (I.innerRest0.length - I.innerLen.toNat)) I.inM0 I.innerRest0 (I.innerRest0.length - I.innerLen.toNat) 97 =
    mergeLoopBin I.umf (cur_in.length - (I.innerRest0.length - I.innerLen.toNat)) curU cur_in (I.innerRest0.length - I.innerLen.toNat) 97) (hb_in : InnerBudgetU I.E.mode I.umf I.usc I.E.deps.stepPhys I.E.deps.stepSlots I.curP I.curS I.inF0 I.inM0 I.innerRest0 (I.innerRest0.length - I.innerLen.toNat) 97 curF curU cur_in pa_in sa_in)
    (hCallAuth : (I.E.mode = .canon → (mergeMsgCanon ProtoAuthenticator.mergeField authStepCanon wt_in (true, true) aInit rest_in 97).isSome = true) → I.E.ext.calls symAuth ccAuth (chSubMsgV5Spec ccAuth (fun b p _ u => AuthFlexOwn (I.E.mode == .canon, I.E.mode == .canon) b p u) ProtoAuthenticatorOwn ProtoAuthenticator.mergeField I.E.heap I.E.block wt_in 97 1
    authPtr I.E.bufPtrPtr I.E.slicePtr I.E.dataPtr I.E.dq aInit I.E.bs rest_in pa_in sa_in (msgPhysNeedU I.E.mode ProtoAuthenticator.mergeField authStepCanon I.E.deps.stepPhys I.E.deps.errPhys 1 wt_in (I.E.mode == .canon, I.E.mode == .canon) aInit rest_in 97)
    (msgSlotsNeedU I.E.mode ProtoAuthenticator.mergeField authStepCanon I.E.deps.stepSlots I.E.deps.errSlots 1 wt_in (I.E.mode == .canon, I.E.mode == .canon) aInit rest_in 97))) (hAuthBlk : ∀ (sp : V4CallSpec SepProp) (F_fr P_ok : SepProp) (P_err : BitVec 64 → SepProp), I.E.ext.calls symAuth ccAuth sp →
    ((I.E.preSlot ∗ ptsToUninit I.E.errBuf 48 ∗ AuthFlexOwn (I.E.mode == .canon, I.E.mode == .canon) I.E.block authPtr aInit ∗ uOther ∗ I.restOwn I.curM ∗ ProstSubCursorOwn I.E.bufPtrPtr I.E.slicePtr I.E.dataPtr I.E.bs rest_in ∗ ptsTo I.E.dataPtr I.E.dq I.E.bs ∗ I.E.heap pa_in sa_in) ⊢ sp.pre [.int .w64 wtInVal, .int .w64 authPtr, .int .w64 I.E.bufPtrPtr] ∗ F_fr) →
    ((∀ rets, (sp.post [.int .w64 wtInVal, .int .w64 authPtr, .int .w64 I.E.bufPtrPtr] rets ∗ F_fr) ⊢ ⌜rets = [.int .w64 0#64]⌝ ∗ P_ok) ∨ (∀ rets, (sp.post [.int .w64 wtInVal, .int .w64 authPtr, .int .w64 I.E.bufPtrPtr] rets ∗ F_fr) ⊢ ∃ₛ errPtr : BitVec 64, ⌜rets = [.int .w64 errPtr] ∧ errPtr ≠ 0#64⌝ ∗ ptsToUninit I.E.errBuf 8 ∗ P_err errPtr)) →
    (P_ok ⊢ I.E.wp .lengthDelimited bInLoop inCarry) → (∀ errPtr msgStr msgLen fldStr fldLen, errPtr ≠ 0#64 → (ptsTo I.E.errBuf .full (leBytes64 errPtr) ∗ P_err errPtr) ⊢ I.E.wp .lengthDelimited bInPush [.int .w64 I.E.errBuf, .int .w64 msgStr, .int .w64 msgLen, .int .w64 fldStr, .int .w64 fldLen]) →
    (I.E.preSlot ∗ ptsToUninit I.E.errBuf 48 ∗ AuthFlexOwn (I.E.mode == .canon, I.E.mode == .canon) I.E.block authPtr aInit ∗ uOther ∗ I.restOwn I.curM ∗ ProstSubCursorOwn I.E.bufPtrPtr I.E.slicePtr I.E.dataPtr I.E.bs rest_in ∗ ptsTo I.E.dataPtr I.E.dq I.E.bs ∗ I.E.heap pa_in sa_in) ⊢ I.E.wp .lengthDelimited bAuthCall inFldArgs)
    (hInPush : ∀ (uErr : U) (boxPtr msgStr msgLen fldStr fldLen : BitVec 64) (pa1 sa1 : Nat) (e : DecodeErr), I.E.mode = .linear → mergeMessage I.E.mf .lengthDelimited I.E.msg I.E.bs 99 = .error e → 2 * I.E.deps.errPhys ≤ pa1 → 2 * I.E.deps.errSlots ≤ sa1 → I.E.physAvail - I.E.physNeed .lengthDelimited ≤ pa1 - 2 * I.E.deps.errPhys →
    I.E.slotsAvail - I.E.slotsNeed .lengthDelimited ≤ sa1 - 2 * I.E.deps.errSlots → (I.E.preSlot ∗ ptsTo I.E.errBuf .full (leBytes64 boxPtr) ∗ ptsToUninit (I.E.errBuf + 8#64) 40 ∗ I.E.errState (I.packUc I.curM uErr) pa1 sa1 ∗ ProstDecodeErrOwn I.E.block boxPtr 1) ⊢
    I.E.wp .lengthDelimited bInPush [.int .w64 I.E.errBuf, .int .w64 msgStr, .int .w64 msgLen, .int .w64 fldStr, .int .w64 fldLen]) (hInIH : I.InnerIH bInLoop inCarry cur_in) : (I.E.preSlot ∗ ptsToUninit I.E.errBuf 48 ∗ AuthFlexOwn (I.E.mode == .canon, I.E.mode == .canon) I.E.block authPtr aInit ∗ uOther ∗
    I.restOwn I.curM ∗ ProstSubCursorOwn I.E.bufPtrPtr I.E.slicePtr I.E.dataPtr I.E.bs rest_in ∗ ptsTo I.E.dataPtr I.E.dq I.E.bs ∗ I.E.heap pa_in sa_in) ⊢ I.E.wp .lengthDelimited bAuthCall inFldArgs := by
  have hdv0_lt := decodeVarint_length_lt I.hdv0; have hdk1_lt := decodeKey_length_lt I.hdk1; have hdv_in_lt := decodeVarint_length_lt I.hdv_in; have hdk_in_lt := decodeKey_length_lt hdk_in2
  have hin_split : ∀ nextU rest_in', I.umf curU 2#32 wt_in rest_in 97 = .ok (nextU, rest_in') → ∃ a', mergeMessage ProtoAuthenticator.mergeField wt_in aInit rest_in 97 = .ok (a', rest_in') := by
    intro nextU rest_in' hok; cases hm : mergeMessage ProtoAuthenticator.mergeField wt_in aInit rest_in 97 with
    | error e => rw [hmf_err e hm] at hok; exact nomatch hok
    | ok p =>
      rcases p with ⟨a', r'⟩
      rw [hmf_ok a' r' hm] at hok
      injection hok with h
      have hr' : r' = rest_in' := congrArg Prod.snd h; subst hr'; exact ⟨a', rfl⟩
  have ⟨hsub_p, hsub_s, hsub_can0, hcan_a_eq⟩ := innerBudgetU_sub_msg_budget I.hupre
    (subSc := authStepCanon) (subF0 := (I.E.mode == .canon, I.E.mode == .canon)) (nextF := curF) (kSub := 1) (by decide) rfl
    I.hgt I.hdk1 I.hdv_in I.hlen_in hcur_in_le hgt_in hdk_in2 I.hout_split hin_split
    (fun hc f' cp cs hsc => by
      have ⟨h1, sf, h2⟩ := hsc_auth hc f' cp cs hsc
      exact ⟨h1, sf, by simpa only [hc, beq_self_eq_true] using h2⟩)
    hloop_in I.hb hb_in
  have hsub_can : I.E.mode = .canon → (mergeMsgCanon ProtoAuthenticator.mergeField authStepCanon wt_in (true, true) aInit rest_in 97).isSome = true := fun hc => by have h := hsub_can0 hc; simpa only [hc, beq_self_eq_true] using h
  let sp := chSubMsgV5Spec ccAuth (fun b p _ u => AuthFlexOwn (I.E.mode == .canon, I.E.mode == .canon) b p u) ProtoAuthenticatorOwn ProtoAuthenticator.mergeField I.E.heap I.E.block wt_in 97 1 authPtr I.E.bufPtrPtr I.E.slicePtr I.E.dataPtr I.E.dq aInit I.E.bs rest_in pa_in sa_in
    (msgPhysNeedU I.E.mode ProtoAuthenticator.mergeField authStepCanon I.E.deps.stepPhys I.E.deps.errPhys 1 wt_in (I.E.mode == .canon, I.E.mode == .canon) aInit rest_in 97)
    (msgSlotsNeedU I.E.mode ProtoAuthenticator.mergeField authStepCanon I.E.deps.stepSlots I.E.deps.errSlots 1 wt_in (I.E.mode == .canon, I.E.mode == .canon) aInit rest_in 97)
  let F_fr := I.E.preSlot ∗ ptsToUninit I.E.errBuf 48 ∗ uOther ∗ I.restOwn I.curM
  have hPre : (I.E.preSlot ∗ ptsToUninit I.E.errBuf 48 ∗ AuthFlexOwn (I.E.mode == .canon, I.E.mode == .canon) I.E.block authPtr aInit ∗ uOther ∗ I.restOwn I.curM ∗ ProstSubCursorOwn I.E.bufPtrPtr I.E.slicePtr I.E.dataPtr I.E.bs rest_in ∗ ptsTo I.E.dataPtr I.E.dq I.E.bs ∗ I.E.heap pa_in sa_in) ⊢ sp.pre [.int .w64 wtInVal, .int .w64 authPtr, .int .w64 I.E.bufPtrPtr] ∗ F_fr := by
    dsimp only [sp, chSubMsgV5Spec, F_fr]; have hmax := I.E.deps.h_maxWireLen_lt; have hbs := I.E.hbs_max; have hcl := I.hcur_le; ipm enter as [hp, ha48, ha, huo, hr, hcur, hd, hh]; ipm goal split left [ha, hcur, hd, hh]
    · ipm goal split; { exact ⟨hwt_tr.symm, rfl, rfl, by decide, by omega, hsub_p, hsub_s⟩ }; ipm frame
    · ipm frame
  rcases hsub : mergeMessage ProtoAuthenticator.mergeField wt_in aInit rest_in 97 with esub | ⟨a', rest_a⟩
  · obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := innerBudgetU_err_of_none I.E.hpre I.hupre
      I.hdv0 I.hlen_le I.hgt I.hdk1 I.hdv_in I.hlen_in rfl rfl I.herr_out
      (inner_none_of_field_err_gen hgt_in hdk_in2 (hmf_err esub hsub)) hloop_in I.hloop_eq I.hb hb_in
    have hmulP : I.E.deps.stepPhys * (I.innerRest0.length - cur_in.length) + I.E.deps.stepPhys * rest_in.length ≤ I.E.deps.stepPhys * I.rest.length := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    have hmulS : I.E.deps.stepSlots * (I.innerRest0.length - cur_in.length) + I.E.deps.stepSlots * rest_in.length ≤ I.E.deps.stepSlots * I.rest.length := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    have ⟨hin_p1, hin_p2⟩ := (ch_innerBudgetU_lin hlin).mp hb_in
    have hmp : msgPhysNeedU I.E.mode ProtoAuthenticator.mergeField authStepCanon I.E.deps.stepPhys I.E.deps.errPhys 1 wt_in (I.E.mode == .canon, I.E.mode == .canon) aInit rest_in 97 = I.E.deps.stepPhys * rest_in.length + (1 + 1) * I.E.deps.errPhys := by rw [ch_msgPhysNeedU_lin hlin]; dsimp only [mergePhysNeed]; rw [hsub]
    have hms : msgSlotsNeedU I.E.mode ProtoAuthenticator.mergeField authStepCanon I.E.deps.stepSlots I.E.deps.errSlots 1 wt_in (I.E.mode == .canon, I.E.mode == .canon) aInit rest_in 97 = I.E.deps.stepSlots * rest_in.length + (1 + 1) * I.E.deps.errSlots := by rw [ch_msgSlotsNeedU_lin hlin]; dsimp only [mergeSlotsNeed, mergePhysNeed]; rw [hsub]
    let P_err (errPtr : BitVec 64) := ∃ₛ pa1 sa1 : Nat, ∃ₛ aErr : ProtoAuthenticator,
      ⌜pa_in - (I.E.deps.stepPhys * rest_in.length + (1 + 1) * I.E.deps.errPhys) ≤ pa1 ∧ sa_in - (I.E.deps.stepSlots * rest_in.length + (1 + 1) * I.E.deps.errSlots) ≤ sa1⌝ ∗
      I.E.preSlot ∗ ptsToUninit (I.E.errBuf + 8#64) 40 ∗ I.E.errState (I.packUc I.curM (setAuth curU aErr)) pa1 sa1 ∗ ProstDecodeErrOwn I.E.block errPtr 1
    refine hAuthBlk sp F_fr ⌜False⌝ P_err (hCallAuth hsub_can) hPre (Or.inr ?_) sep_false_elim ?_
    · intro rets; dsimp only [sp, chSubMsgV5Spec, F_fr, P_err]; rw [hsub, hmp, hms]; dsimp only; ipm enter as [[exists errPtr, [exists aErr, [exists pa1, [exists sa1, [[pure hr, pure hp1, pure hs1], ha', hbp, hsp, hd, herr, hh']]]]], [hp, ha48, huo, hrm]]; ipm have [pure hne0, herr] consuming herr by (pm_err_ptr_ne_zero I.E.block errPtr 1)
      ipm have [ha8, ha40] consuming ha48 by (Entails.of_eq (uninit_split_8 I.E.errBuf 48 (by decide) (by decide))); ipm have huco consuming [ha', huo] by hPackAErr aErr; ipm have hm consuming [huco, hrm] by I.hPack I.curM (setAuth curU aErr); ipm goal exists errPtr; ipm goal split; { exact ⟨hr, hne0⟩ }
      ipm goal split left [ha8]; { ipm frame }
      ipm goal exists pa1; ipm goal exists sa1; ipm goal exists aErr; ipm goal split; { exact ⟨hp1, hs1⟩ }; dsimp only [ChEnv.errState]; ipm frame
    · intro errPtr ms ml fs fl _; dsimp only [P_err]; ipm enter as [hbox, [exists pa1, [exists sa1, [exists aErr, [[pure hp1, pure hs1], hp, ha40, hes, herr]]]]]; rw [ch_msgPhysNeedU_lin hlin] at hbp_err; rw [ch_msgSlotsNeedU_lin hlin] at hbs_err; dsimp only [mergePhysNeed, mergeSlotsNeed] at hbp_err hbs_err; rw [hmm] at hbp_err hbs_err; dsimp only at hbp_err hbs_err
      have hpa_e : I.E.physAvail - I.E.physNeed .lengthDelimited ≤ pa1 - 2 * I.E.deps.errPhys := by rw [ch_physNeed_lin I.E _ hlin]; dsimp only [mergePhysNeed]; rw [hmm]; dsimp only; omega
      have hsa_e : I.E.slotsAvail - I.E.slotsNeed .lengthDelimited ≤ sa1 - 2 * I.E.deps.errSlots := (by rw [ch_slotsNeed_lin I.E _ hlin]; dsimp only [mergeSlotsNeed, mergePhysNeed]; rw [hmm]; dsimp only; omega); ipm goal apply by (hInPush (setAuth curU aErr) errPtr ms ml fs fl pa1 sa1 e hlin hmm (by omega) (by omega) hpa_e hsa_e); ipm frame
  · have ⟨hm_le, hm_drop⟩ := mergeMessage_suffix hsub; have hra_ir : rest_a = I.innerRest0.drop (I.innerRest0.length - rest_a.length) := by rw [hm_drop, (decodeKey_suffix hdk_in2).2, hcur_in_sub, List.drop_drop, List.drop_drop]; congr 1; simp only [List.length_drop]; omega
    have hra_bs : rest_a = I.E.bs.drop (I.E.bs.length - rest_a.length) := by rw [hm_drop, hr_in_sub_bs, List.drop_drop]; congr 1; simp only [List.length_drop]; omega
    let costP := msgPhysNeedU I.E.mode ProtoAuthenticator.mergeField authStepCanon I.E.deps.stepPhys I.E.deps.errPhys 1 wt_in (I.E.mode == .canon, I.E.mode == .canon) aInit rest_in 97; let costS := msgSlotsNeedU I.E.mode ProtoAuthenticator.mergeField authStepCanon I.E.deps.stepSlots I.E.deps.errSlots 1 wt_in (I.E.mode == .canon, I.E.mode == .canon) aInit rest_in 97
    have hcost_lin : I.E.mode = .linear → costP ≤ I.E.deps.stepPhys * (cur_in.length - rest_a.length) ∧ costS ≤ I.E.deps.stepSlots * (cur_in.length - rest_a.length) := by
      intro hl; dsimp only [costP, costS]; rw [ch_msgPhysNeedU_lin hl, ch_msgSlotsNeedU_lin hl]; dsimp only [mergePhysNeed, mergeSlotsNeed]; rw [hsub]; dsimp only; exact ⟨Nat.mul_le_mul_left _ (by omega), Nat.mul_le_mul_left _ (by omega)⟩
    let P_ok := ∃ₛ pa1 sa1 : Nat, ⌜pa_in - costP ≤ pa1 ∧ sa_in - costS ≤ sa1⌝ ∗ I.inState curF (setAuth curU a') rest_a pa1 sa1
    refine hAuthBlk sp F_fr P_ok (fun _ => ⌜False⌝) (hCallAuth hsub_can) hPre (Or.inl ?_) ?_
      (fun _ _ _ _ _ _ => by ipm enter as [_, pure hf]; exact False.elim hf)
    · intro rets; dsimp only [sp, chSubMsgV5Spec, F_fr, P_ok, ChInEnv.inState, costP, costS]; rw [hsub]; dsimp only; ipm enter as [[exists pa1, [exists sa1, [[pure hr, pure hp1, pure hs1], ha', hcur', hd', hh']]], [hp, ha48, huo, hrm]]; ipm have huc' consuming [ha', huo] by hPackA a'; ipm goal split; { exact hr }
      ipm goal exists pa1; ipm goal exists sa1; ipm goal split; { exact ⟨hp1, hs1⟩ }; ipm frame
    · dsimp only [P_ok]; ipm enter as [exists pa1, [exists sa1, [[pure hp1, pure hs1], hst]]]; have ⟨hloop_in', hb_in'⟩ := innerBudgetU_step_ok I.hupre hcur_in_le hgt_in hdk_in2 (hmf_ok a' rest_a hsub)
        (nextF := curF) hcost_lin hcan_a_eq hp1 hs1 hloop_in hb_in
      ipm goal apply by (hInIH curF (setAuth curU a') rest_a pa1 sa1 (by omega) (by omega) hra_ir hra_bs hloop_in' hb_in'); ipm frame
theorem ch_inBytes_gen {M U F : Type} (I : ChInEnv M U F) (symBytes : Nat) (bCall bInLoop bInPush : BlockId) (inCarry inFldArgs : List Val) (tag : BitVec 32) (vecPtr : BitVec 64) (getBs : U → List (BitVec 8)) (setBs : U → List (BitVec 8) → U) (frCur : Bool) (frNext : F) (uOther : SepProp) (cur_in rest_in : List (BitVec 8)) (curF : F) (curU : U) (pa_in sa_in : Nat)
    (wtInVal : BitVec 64) (wt_in : WireType) (hcur_in_le : cur_in.length ≤ I.innerRest0.length) (hgt_in : I.innerRest0.length - I.innerLen.toNat < cur_in.length) (hcur_in_sub : cur_in = I.innerRest0.drop (I.innerRest0.length - cur_in.length)) (hr_in_sub_bs : rest_in = I.E.bs.drop (I.E.bs.length - rest_in.length)) (hdk_in : decodeKey cur_in = .ok ((tag, wt_in), rest_in))
    (hwt_tr : wt_in.toU32.truncate 8 = wtInVal.truncate 8) (hmf_err : ∀ e, mergeBytes wt_in rest_in = .error e → I.umf curU tag wt_in rest_in 97 = .error e) (hmf_ok : ∀ nb r', mergeBytes wt_in rest_in = .ok (nb, r') → I.umf curU tag wt_in rest_in 97 = .ok (setBs curU nb, r')) (hcan_b : I.E.mode = .canon → ∀ f' cp cs, I.usc curF curU tag wt_in rest_in = some (f', cp, cs) →
    frCur = true ∧ f' = frNext ∧ (∃ nb r', mergeBytes wt_in rest_in = .ok (nb, r')) ∧ cp = bytesCostP .canon I.E.deps.bytesPhys wt_in rest_in ∧ cs = bytesCostS .canon I.E.deps.bytesSlots wt_in rest_in) (hPackB : ∀ nb, (SpqrByteVecOwn I.E.block vecPtr .full nb ∗ uOther) ⊢ I.UFlex frNext I.E.block I.ucPtr (setBs curU nb))
    (hPackBErr : ∀ v', (SpqrByteVecOwn I.E.block vecPtr .full v' ∗ uOther) ⊢ I.UOwn I.E.block I.ucPtr .full (setBs curU v')) (hloop_in : mergeLoopBin I.umf (I.innerRest0.length - (I.innerRest0.length - I.innerLen.toNat)) I.inM0 I.innerRest0 (I.innerRest0.length - I.innerLen.toNat) 97 =
    mergeLoopBin I.umf (cur_in.length - (I.innerRest0.length - I.innerLen.toNat)) curU cur_in (I.innerRest0.length - I.innerLen.toNat) 97) (hb_in : InnerBudgetU I.E.mode I.umf I.usc I.E.deps.stepPhys I.E.deps.stepSlots I.curP I.curS I.inF0 I.inM0 I.innerRest0 (I.innerRest0.length - I.innerLen.toNat) 97 curF curU cur_in pa_in sa_in)
    (hCallBytes : (I.E.mode = .canon → frCur = true ∧ ∃ nb r', mergeBytes wt_in rest_in = .ok (nb, r')) → I.E.ext.calls symBytes 3 (chBytesV5Spec 3 frCur I.E.heap I.E.block wt_in vecPtr I.E.bufPtrPtr I.E.slicePtr I.E.dataPtr I.E.dq (getBs curU) I.E.bs rest_in pa_in sa_in
    (bytesCostP I.E.mode I.E.deps.bytesPhys wt_in rest_in) (bytesCostS I.E.mode I.E.deps.bytesSlots wt_in rest_in))) (hBytesBlk : ∀ (sp : V4CallSpec SepProp) (F_fr P_ok : SepProp) (P_err : BitVec 64 → SepProp), I.E.ext.calls symBytes 3 sp → ((I.E.preSlot ∗ ptsToUninit I.E.errBuf 48 ∗ MaybeZeroCapByteVecOwn frCur I.E.block vecPtr (getBs curU) ∗ uOther ∗
    I.restOwn I.curM ∗ ProstSubCursorOwn I.E.bufPtrPtr I.E.slicePtr I.E.dataPtr I.E.bs rest_in ∗ ptsTo I.E.dataPtr I.E.dq I.E.bs ∗ I.E.heap pa_in sa_in) ⊢ sp.pre [.int .w64 wtInVal, .int .w64 vecPtr, .int .w64 I.E.bufPtrPtr] ∗ F_fr) → ((∀ rets, (sp.post [.int .w64 wtInVal, .int .w64 vecPtr, .int .w64 I.E.bufPtrPtr] rets ∗ F_fr) ⊢ ⌜rets = [.int .w64 0#64]⌝ ∗ P_ok) ∨
    (∀ rets, (sp.post [.int .w64 wtInVal, .int .w64 vecPtr, .int .w64 I.E.bufPtrPtr] rets ∗ F_fr) ⊢ ∃ₛ errPtr : BitVec 64, ⌜rets = [.int .w64 errPtr] ∧ errPtr ≠ 0#64⌝ ∗ ptsToUninit I.E.errBuf 8 ∗ P_err errPtr)) → (P_ok ⊢ I.E.wp .lengthDelimited bInLoop inCarry) → (∀ errPtr msgStr msgLen fldStr fldLen, errPtr ≠ 0#64 → (ptsTo I.E.errBuf .full (leBytes64 errPtr) ∗ P_err errPtr) ⊢
    I.E.wp .lengthDelimited bInPush [.int .w64 I.E.errBuf, .int .w64 msgStr, .int .w64 msgLen, .int .w64 fldStr, .int .w64 fldLen]) → (I.E.preSlot ∗ ptsToUninit I.E.errBuf 48 ∗ MaybeZeroCapByteVecOwn frCur I.E.block vecPtr (getBs curU) ∗ uOther ∗ I.restOwn I.curM ∗ ProstSubCursorOwn I.E.bufPtrPtr I.E.slicePtr I.E.dataPtr I.E.bs rest_in ∗
    ptsTo I.E.dataPtr I.E.dq I.E.bs ∗ I.E.heap pa_in sa_in) ⊢ I.E.wp .lengthDelimited bCall inFldArgs) (hInPush : ∀ (uErr : U) (boxPtr msgStr msgLen fldStr fldLen : BitVec 64) (pa1 sa1 : Nat) (e : DecodeErr), I.E.mode = .linear → mergeMessage I.E.mf .lengthDelimited I.E.msg I.E.bs 99 = .error e → 2 * I.E.deps.errPhys ≤ pa1 → 2 * I.E.deps.errSlots ≤ sa1 →
    I.E.physAvail - I.E.physNeed .lengthDelimited ≤ pa1 - 2 * I.E.deps.errPhys → I.E.slotsAvail - I.E.slotsNeed .lengthDelimited ≤ sa1 - 2 * I.E.deps.errSlots → (I.E.preSlot ∗ ptsTo I.E.errBuf .full (leBytes64 boxPtr) ∗ ptsToUninit (I.E.errBuf + 8#64) 40 ∗ I.E.errState (I.packUc I.curM uErr) pa1 sa1 ∗ ProstDecodeErrOwn I.E.block boxPtr 0) ⊢
    I.E.wp .lengthDelimited bInPush [.int .w64 I.E.errBuf, .int .w64 msgStr, .int .w64 msgLen, .int .w64 fldStr, .int .w64 fldLen]) (hInIH : I.InnerIH bInLoop inCarry cur_in) : (I.E.preSlot ∗ ptsToUninit I.E.errBuf 48 ∗ MaybeZeroCapByteVecOwn frCur I.E.block vecPtr (getBs curU) ∗ uOther ∗
    I.restOwn I.curM ∗ ProstSubCursorOwn I.E.bufPtrPtr I.E.slicePtr I.E.dataPtr I.E.bs rest_in ∗ ptsTo I.E.dataPtr I.E.dq I.E.bs ∗ I.E.heap pa_in sa_in) ⊢ I.E.wp .lengthDelimited bCall inFldArgs := by
  have hmax_lt := I.E.deps.h_maxWireLen_lt; have hbs_max := I.E.hbs_max; have hcur_le := I.hcur_le; have hdv0_lt := decodeVarint_length_lt I.hdv0; have hdk1_lt := decodeKey_length_lt I.hdk1
  have hdv_in_lt := decodeVarint_length_lt I.hdv_in; have hdk_in_lt := decodeKey_length_lt hdk_in
  have hep_b := I.E.deps.errPhys_bounds; have hes_b := I.E.deps.errSlots_bounds; have hsp_b := I.E.deps.stepPhys_bounds; have hss_b := I.E.deps.stepSlots_bounds; have ⟨hb_p, hb_s, hb_can, hsc_b⟩ := innerBudgetU_bytes_budget I.E.deps I.hupre
    I.hgt I.hdk1 I.hdv_in I.hlen_in hcur_in_le hgt_in hdk_in rfl I.hout_split hcan_b I.hb hb_in
  let sp := chBytesV5Spec 3 frCur I.E.heap I.E.block wt_in vecPtr I.E.bufPtrPtr I.E.slicePtr I.E.dataPtr I.E.dq (getBs curU) I.E.bs rest_in pa_in sa_in (bytesCostP I.E.mode I.E.deps.bytesPhys wt_in rest_in) (bytesCostS I.E.mode I.E.deps.bytesSlots wt_in rest_in); let F_fr := I.E.preSlot ∗ ptsToUninit I.E.errBuf 48 ∗ uOther ∗ I.restOwn I.curM
  have hPre : (I.E.preSlot ∗ ptsToUninit I.E.errBuf 48 ∗ MaybeZeroCapByteVecOwn frCur I.E.block vecPtr (getBs curU) ∗ uOther ∗ I.restOwn I.curM ∗ ProstSubCursorOwn I.E.bufPtrPtr I.E.slicePtr I.E.dataPtr I.E.bs rest_in ∗ ptsTo I.E.dataPtr I.E.dq I.E.bs ∗ I.E.heap pa_in sa_in) ⊢ sp.pre [.int .w64 wtInVal, .int .w64 vecPtr, .int .w64 I.E.bufPtrPtr] ∗ F_fr := by
    dsimp only [sp, chBytesV5Spec, F_fr]; ipm enter as [hp, ha48, hv, huo, hr, hcur, hd, hh]; ipm goal split left [hv, hcur, hd, hh]
    · ipm goal split; { exact ⟨hwt_tr.symm, rfl, rfl, by omega, hb_p, hb_s⟩ }; ipm frame
    · ipm frame
  rcases hmb : mergeBytes wt_in rest_in with emb | ⟨newBs, rest_b⟩
  · obtain ⟨hlin, e, hmm, _, _, hpa_r, hsa_r, hst⟩ := I.err_of_inner_none hcur_in_le hloop_in hb_in
      (inner_none_of_field_err_gen hgt_in hdk_in (hmf_err emb hmb))
    have ⟨hstepP, hstepS⟩ := hst hgt_in
    have hcp : bytesCostP I.E.mode I.E.deps.bytesPhys wt_in rest_in = I.E.deps.bytesPhys := ch_bytesCostP_lin hlin
    have hcs : bytesCostS I.E.mode I.E.deps.bytesSlots wt_in rest_in = I.E.deps.bytesSlots := ch_bytesCostS_lin hlin
    let P_err (errPtr : BitVec 64) := ∃ₛ pa1 sa1 : Nat,
      ⌜pa_in - I.E.deps.bytesPhys ≤ pa1 ∧ sa_in - I.E.deps.bytesSlots ≤ sa1⌝ ∗
      I.E.preSlot ∗ ptsToUninit (I.E.errBuf + 8#64) 40 ∗ I.E.errState (I.packUc I.curM (setBs curU (getBs curU))) pa1 sa1 ∗ ProstDecodeErrOwn I.E.block errPtr 0
    refine hBytesBlk sp F_fr ⌜False⌝ P_err (hCallBytes hb_can) hPre (Or.inr ?_) sep_false_elim ?_
    · intro rets; dsimp only [sp, chBytesV5Spec, F_fr, P_err]; rw [hmb, hcp, hcs]; dsimp only; ipm enter as [[exists errPtr, [exists pa1, [exists sa1, [[pure hr, pure hp1, pure hs1], hv', hbp, hsp, hd, herr, hh']]]], [hp, ha48, huo, hrm]]; ipm have [pure hne0, herr] consuming herr by (pm_err_ptr_ne_zero I.E.block errPtr 0)
      ipm have [ha8, ha40] consuming ha48 by (Entails.of_eq (uninit_split_8 I.E.errBuf 48 (by decide) (by decide))); ipm have huco consuming [hv', huo] by hPackBErr (getBs curU); ipm have hm consuming [huco, hrm] by I.hPack I.curM (setBs curU (getBs curU)); ipm goal exists errPtr; ipm goal split; { exact ⟨hr, hne0⟩ }
      ipm goal split left [ha8]; { ipm frame }
      ipm goal exists pa1; ipm goal exists sa1; ipm goal split; { exact ⟨hp1, hs1⟩ }; dsimp only [ChEnv.errState]; ipm frame
    · intro errPtr ms ml fs fl _; dsimp only [P_err]; ipm enter as [hbox, [exists pa1, [exists sa1, [[pure hp1, pure hs1], hp, ha40, hes, herr]]]]; ipm goal apply by (hInPush (setBs curU (getBs curU)) errPtr ms ml fs fl pa1 sa1 e hlin hmm (by omega) (by omega) (by omega) (by omega)); ipm frame
  · have ⟨hmb_lt, hmb_drop⟩ := mergeBytes_suffix hmb; have hrb_ir : rest_b = I.innerRest0.drop (I.innerRest0.length - rest_b.length) := by rw [hmb_drop, (decodeKey_suffix hdk_in).2, hcur_in_sub, List.drop_drop, List.drop_drop]; congr 1; simp only [List.length_drop]; omega
    have hrb_bs : rest_b = I.E.bs.drop (I.E.bs.length - rest_b.length) := by rw [hmb_drop, hr_in_sub_bs, List.drop_drop]; congr 1; simp only [List.length_drop]; omega
    let costP := bytesCostP I.E.mode I.E.deps.bytesPhys wt_in rest_in; let costS := bytesCostS I.E.mode I.E.deps.bytesSlots wt_in rest_in; let P_ok := ∃ₛ pa1 sa1 : Nat, ⌜pa_in - costP ≤ pa1 ∧ sa_in - costS ≤ sa1⌝ ∗ I.inState frNext (setBs curU newBs) rest_b pa1 sa1
    refine hBytesBlk sp F_fr P_ok (fun _ => ⌜False⌝) (hCallBytes hb_can) hPre (Or.inl ?_) ?_
      (fun _ _ _ _ _ _ => by ipm enter as [_, pure hf]; exact False.elim hf)
    · intro rets; dsimp only [sp, chBytesV5Spec, F_fr, P_ok, ChInEnv.inState, costP, costS]; rw [hmb]; dsimp only; ipm enter as [[exists pa1, [exists sa1, [[pure hr, pure hp1, pure hs1], hv', hcur', hd', hh']]], [hp, ha48, huo, hrm]]; ipm have huc' consuming [hv', huo] by hPackB newBs; ipm goal split; { exact hr }
      ipm goal exists pa1; ipm goal exists sa1; ipm goal split; { exact ⟨hp1, hs1⟩ }; ipm frame
    · dsimp only [P_ok]; ipm enter as [exists pa1, [exists sa1, [[pure hp1, pure hs1], hst]]]; have ⟨hloop_in', hb_in'⟩ := innerBudgetU_step_ok I.hupre hcur_in_le hgt_in hdk_in (hmf_ok newBs rest_b hmb)
        (nextF := frNext)
        (fun hl => by rw [ch_bytesCostP_lin hl, ch_bytesCostS_lin hl]; exact ⟨le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega)), le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))⟩)
        hsc_b hp1 hs1 hloop_in hb_in
      ipm goal apply by (hInIH frNext (setBs curU newBs) rest_b pa1 sa1 (by omega) (by omega) hrb_ir hrb_bs hloop_in' hb_in'); ipm frame
theorem ch_inDk_gen {M U F : Type} (I : ChInEnv M U F) (bInDv bInStore bOutPushUc : BlockId) (inCarry : List Val) (Target : BitVec 64 → List (BitVec 8) → SepProp) (cur_in : List (BitVec 8)) (curF : F) (curU : U) (pa_in sa_in : Nat) (hcur_in_le : cur_in.length ≤ I.innerRest0.length) (hgt_in : I.innerRest0.length - I.innerLen.toNat < cur_in.length)
    (hcur_in_sub_bs : cur_in = I.E.bs.drop (I.E.bs.length - cur_in.length)) (hloop_in : mergeLoopBin I.umf (I.innerRest0.length - (I.innerRest0.length - I.innerLen.toNat)) I.inM0 I.innerRest0 (I.innerRest0.length - I.innerLen.toNat) 97 = mergeLoopBin I.umf (cur_in.length - (I.innerRest0.length - I.innerLen.toNat)) curU cur_in (I.innerRest0.length - I.innerLen.toNat) 97)
    (hb_in : InnerBudgetU I.E.mode I.umf I.usc I.E.deps.stepPhys I.E.deps.stepSlots I.curP I.curS I.inF0 I.inM0 I.innerRest0 (I.innerRest0.length - I.innerLen.toNat) 97 curF curU cur_in pa_in sa_in) (hCallDv : (I.E.mode = .linear ∨ ∃ v r, decodeVarint cur_in = .ok (v, r)) →
    I.E.ext.calls 0 1 (chDvV5Spec I.E.heap I.E.block I.E.bufPtrPtr I.E.slicePtr I.E.dataPtr I.E.dq I.E.bs cur_in pa_in sa_in I.E.deps.varintPhys I.E.deps.varintSlots)) (hInStore : ∀ (_ : I.E.mode = .linear) (k : Nat) (_ : k < 11) (tailBs : List (BitVec 8)) (_ : tailBs.length ≤ 40) (e : DecodeErr), mergeMessage I.E.mf .lengthDelimited I.E.msg I.E.bs 99 = .error e →
    2 * I.E.deps.errPhys ≤ pa_in → 2 * I.E.deps.errSlots ≤ sa_in → I.E.physAvail - I.E.physNeed .lengthDelimited ≤ pa_in - 2 * I.E.deps.errPhys → I.E.slotsAvail - I.E.slotsNeed .lengthDelimited ≤ sa_in - 2 * I.E.deps.errSlots → (I.E.preSlot ∗ ptsToUninit I.E.errBuf 8 ∗ ptsTo (I.E.errBuf + 8#64) .full tailBs ∗
    ptsToUninit (I.E.errBuf + BitVec.ofNat 64 (8 + tailBs.length)) (40 - tailBs.length) ∗ I.E.errState (I.packUc I.curM curU) pa_in sa_in) ⊢ I.E.wp .lengthDelimited bInStore [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 k)]) (hOutPushUc : ∀ (errPtr : BitVec 64) (pa1 sa1 : Nat) (e : DecodeErr),
    I.E.mode = .linear → mergeMessage I.E.mf .lengthDelimited I.E.msg I.E.bs 99 = .error e → I.E.deps.errPhys ≤ pa1 → I.E.deps.errSlots ≤ sa1 → I.E.physAvail - I.E.physNeed .lengthDelimited ≤ pa1 - I.E.deps.errPhys → I.E.slotsAvail - I.E.slotsNeed .lengthDelimited ≤ sa1 - I.E.deps.errSlots →
    (I.E.preSlot ∗ ptsToUninit I.E.errBuf 48 ∗ I.E.errState (I.packUc I.curM curU) pa1 sa1 ∗ ProstDecodeErrOwn I.E.block errPtr 0) ⊢ I.E.wp .lengthDelimited bOutPushUc [.int .w64 errPtr]) (hDvChkBlk : ∀ (sp : V4CallSpec SepProp) (F_fr : SepProp) (P_err : BitVec 64 → SepProp), I.E.ext.calls 0 1 sp →
    (I.inState curF curU cur_in pa_in sa_in ⊢ sp.pre [.int .w64 I.E.bufPtrPtr] ∗ F_fr) → ((∀ rets, (sp.post [.int .w64 I.E.bufPtrPtr] rets ∗ F_fr) ⊢ ∃ₛ errPtr : BitVec 64, ⌜rets = [.int .w64 1#64, .int .w64 errPtr]⌝ ∗ P_err errPtr) ∨ (∃ keyIn rest_in, (∀ rets, (sp.post [.int .w64 I.E.bufPtrPtr] rets ∗ F_fr) ⊢
    ⌜rets = [.int .w64 0#64, .int .w64 keyIn]⌝ ∗ I.inState curF curU rest_in pa_in sa_in) ∧ (keyIn >>> 32 ≠ 0#64 → (I.E.preSlot ∗ ptsToUninit I.E.errBuf 8 ∗ ptsTo (I.E.errBuf + 8#64) .full (leBytes64 keyIn) ∗ ptsToUninit (I.E.errBuf + 16#64) 32 ∗ I.E.errState (I.packUc I.curM curU) pa_in sa_in) ⊢
    I.E.wp .lengthDelimited bInStore [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 4)]) ∧ (keyIn >>> 32 = 0#64 → 6 ≤ (keyIn &&& 7#64).toNat → (I.E.preSlot ∗ ptsToUninit I.E.errBuf 8 ∗ ptsTo (I.E.errBuf + 8#64) .full (leBytes64 (keyIn &&& 7#64)) ∗ ptsToUninit (I.E.errBuf + 16#64) 32 ∗ I.E.errState (I.packUc I.curM curU) pa_in sa_in) ⊢
    I.E.wp .lengthDelimited bInStore [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 3)]) ∧ (keyIn >>> 32 = 0#64 → (keyIn &&& 7#64).toNat < 6 → (keyIn.truncate 32) >>> 3 = 0#32 → (I.E.preSlot ∗ ptsToUninit I.E.errBuf 8 ∗ ptsTo (I.E.errBuf + 8#64) .full [] ∗ ptsToUninit (I.E.errBuf + 8#64) 40 ∗ I.E.errState (I.packUc I.curM curU) pa_in sa_in) ⊢
    I.E.wp .lengthDelimited bInStore [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 5)]) ∧ (keyIn >>> 32 = 0#64 → (keyIn &&& 7#64).toNat < 6 → (keyIn.truncate 32) >>> 3 ≠ 0#32 → I.inState curF curU rest_in pa_in sa_in ⊢ Target keyIn rest_in))) → (∀ errPtr, P_err errPtr ⊢ I.E.wp .lengthDelimited bOutPushUc [.int .w64 errPtr]) →
    I.inState curF curU cur_in pa_in sa_in ⊢ I.E.wp .lengthDelimited bInDv inCarry) (hDisp : ∀ (keyIn : BitVec 64) (wt_in : WireType) (rest_in : List (BitVec 8)), decodeVarint cur_in = .ok (keyIn, rest_in) → keyIn >>> 32 = 0#64 → (keyIn &&& 7#64).toNat < 6 → (keyIn.truncate 32) >>> 3 ≠ 0#32 → wt_in.toU32.truncate 8 = (keyIn &&& 7#64).truncate 8 →
    (((keyIn &&& 7#64) == 0#64) = true ↔ wt_in = .varint) → decodeKey cur_in = .ok (((keyIn.truncate 32) >>> 3, wt_in), rest_in) → rest_in = I.E.bs.drop (I.E.bs.length - rest_in.length) → I.inState curF curU rest_in pa_in sa_in ⊢ Target keyIn rest_in) : I.inState curF curU cur_in pa_in sa_in ⊢ I.E.wp .lengthDelimited bInDv inCarry := by
  have hep_b := I.E.deps.errPhys_bounds; have hes_b := I.E.deps.errSlots_bounds; have hsp_b := I.E.deps.stepPhys_bounds; have hss_b := I.E.deps.stepSlots_bounds
  have ⟨hp_dv, hs_dv⟩ := innerBudgetU_varint_le I.E.deps I.hupre I.hgt I.hdk1 I.hdv_in I.hlen_in hcur_in_le hgt_in rfl I.hout_split I.hb hb_in
  have hdv_ok_or_lin : I.E.mode = .linear ∨ ∃ v r, decodeVarint cur_in = .ok (v, r) := by
    refine dv_ok_or_lin_of_canon fun hc => ?_
    rcases hdv_c : decodeVarint cur_in with _ | ⟨_, _⟩
    · exfalso; have ⟨hlin, _⟩ := I.err_of_inner_none hcur_in_le hloop_in hb_in
        (inner_none_of_dk_err_gen hgt_in (by simp [decodeKey, hdv_c, Bind.bind, Except.bind, Except.toOption]))
      rw [hc] at hlin; exact nomatch hlin
    · rfl
  let sp := chDvV5Spec I.E.heap I.E.block I.E.bufPtrPtr I.E.slicePtr I.E.dataPtr I.E.dq I.E.bs cur_in pa_in sa_in I.E.deps.varintPhys I.E.deps.varintSlots; let F_fr := I.E.preSlot ∗ ptsToUninit I.E.errBuf 48 ∗ I.UFlex curF I.E.block I.ucPtr curU ∗ I.restOwn I.curM
  have hPre : I.inState curF curU cur_in pa_in sa_in ⊢ sp.pre [.int .w64 I.E.bufPtrPtr] ∗ F_fr := by
    dsimp only [sp, chDvV5Spec, F_fr, ChInEnv.inState]; ipm enter as [hp, ha48, huc, hr, hcur, hd, hh]; ipm goal split left [hcur, hd, hh]
    · ipm goal split; { exact ⟨rfl, hp_dv, hs_dv⟩ }; ipm frame
    · ipm frame
  rcases hdv_k : decodeVarint cur_in with edv | ⟨keyIn, rest_in⟩
  · obtain ⟨hlin, e, hmm, _, _, hpa_r, hsa_r, hst⟩ := I.err_of_inner_none hcur_in_le hloop_in hb_in
      (inner_none_of_dk_err_gen hgt_in (by simp [decodeKey, hdv_k, Bind.bind, Except.bind, Except.toOption]))
    have ⟨hstepP, hstepS⟩ := hst hgt_in
    let P_err (errPtr : BitVec 64) := ∃ₛ pa1 sa1 : Nat,
      ⌜pa_in - I.E.deps.varintPhys ≤ pa1 ∧ sa_in - I.E.deps.varintSlots ≤ sa1⌝ ∗
      I.E.preSlot ∗ ptsToUninit I.E.errBuf 48 ∗ I.E.errState (I.packUc I.curM curU) pa1 sa1 ∗ ProstDecodeErrOwn I.E.block errPtr 0
    refine hDvChkBlk sp F_fr P_err (hCallDv hdv_ok_or_lin) hPre (Or.inl ?_) ?_
    · intro rets; dsimp only [sp, chDvV5Spec, F_fr, P_err]; rw [hdv_k]; dsimp only; ipm enter as [[exists errPtr, [exists pa1, [exists sa1, [[pure hr, pure hp1, pure hs1], hbp, hsp, hd, herr, hh']]]], [hp, ha48, huc, hrm]]; ipm have hes consuming [huc, hrm, hbp, hsp, hd, hh'] by I.packErr curF curU pa1 sa1; ipm goal exists errPtr; ipm goal split; { exact hr }
      ipm goal exists pa1; ipm goal exists sa1; ipm goal split; { exact ⟨hp1, hs1⟩ }; ipm frame
    · intro errPtr; dsimp only [P_err]; ipm enter as [exists pa1, [exists sa1, [[pure hp1, pure hs1], hp, ha48, hes, herr]]]; ipm goal apply by (hOutPushUc errPtr pa1 sa1 e hlin hmm (by omega) (by omega) (by omega) (by omega)); ipm frame
  · have ⟨hdv_lt, hdv_drop⟩ := decodeVarint_suffix hdv_k
    have hr_bs : rest_in = I.E.bs.drop (I.E.bs.length - rest_in.length) := by
      have hdv0_lt := decodeVarint_length_lt I.hdv0; have hdk1_lt := decodeKey_length_lt I.hdk1; have hdv_in_lt := decodeVarint_length_lt I.hdv_in
      rw [hdv_drop, hcur_in_sub_bs, List.drop_drop]; congr 1; simp only [List.length_drop]; omega
    refine hDvChkBlk sp F_fr (fun _ => ⌜False⌝) (hCallDv hdv_ok_or_lin) hPre (Or.inr ⟨keyIn, rest_in, ?_, ?_, ?_, ?_, ?_⟩) (fun _ => sep_false_elim)
    · intro rets; dsimp only [sp, chDvV5Spec, F_fr, ChInEnv.inState]; rw [hdv_k]; dsimp only; ipm enter as [[pure hr, hcur, hd, hh], [hp, ha48, huc, hrm]]; ipm goal split; { exact hr }; ipm frame
    · intro hhi_ne
      obtain ⟨hlin, e, hmm, hp_e, hs_e, hpa_r, hsa_r, _⟩ := I.err_of_inner_none hcur_in_le hloop_in hb_in
        (inner_none_of_dk_err_gen hgt_in (by simp [decodeKey_err_of_hi32 hdv_k hhi_ne]))
      simpa only [length_leBytes64] using hInStore hlin 4 (by decide) (leBytes64 keyIn) (by simp) e hmm hp_e hs_e (by omega) (by omega)
    · intro hhi0 hwt_ge
      obtain ⟨hlin, e, hmm, hp_e, hs_e, hpa_r, hsa_r, _⟩ := I.err_of_inner_none hcur_in_le hloop_in hb_in
        (inner_none_of_dk_err_gen hgt_in (by simp [decodeKey_err_of_wt_ge6 hdv_k hhi0 (by omega)]))
      simpa only [length_leBytes64] using hInStore hlin 3 (by decide) (leBytes64 (keyIn &&& 7#64)) (by simp) e hmm hp_e hs_e (by omega) (by omega)
    · intro hhi0 hwt_lt htag0
      obtain ⟨hlin, e, hmm, hp_e, hs_e, hpa_r, hsa_r, _⟩ := I.err_of_inner_none hcur_in_le hloop_in hb_in
        (inner_none_of_dk_err_gen hgt_in (by simp [decodeKey_err_of_zero_tag hdv_k hhi0 hwt_lt htag0]))
      simpa only [List.length_nil, Nat.add_zero, Nat.sub_zero] using hInStore hlin 5 (by decide) [] (by decide) e hmm hp_e hs_e (by omega) (by omega)
    · intro hhi0 hwt_lt htag_ne0; obtain ⟨wt_in, hwt_tr, hwt0, _, hdk_in⟩ := decodeKey_ok_of_checks hdv_k hhi0 hwt_lt htag_ne0; exact hDisp keyIn wt_in rest_in hdv_k hhi0 hwt_lt htag_ne0 hwt_tr hwt0 hdk_in hr_bs
theorem ch_innerLoop_gen {M U F : Type} (I : ChInEnv M U F) (bOutLoop bInLoop bInStore bInDv : BlockId) (outCarry : List (BitVec 8) → BitVec 64 → List Val) (inCarry : List Val) (hvec_uc : ∀ u' n, n < I.cur.length → I.E.vecOk (I.packUc I.curM u') n I.E.deps.maxVecCap) (hout_ok : ∀ u' rest', mergeMessage I.umf .lengthDelimited I.inM0 I.rest 98 = .ok (u', rest') →
    I.E.mf I.curM 1#32 .lengthDelimited I.rest 98 = .ok (I.packUc I.curM u', rest')) (hcan_sc : I.E.mode = .canon → ∀ f' cp cs, I.E.sc () I.curM 1#32 .lengthDelimited I.rest = some (f', cp, cs) → f' = () ∧ ∃ rf, mergeLoopCanon I.umf I.usc (I.innerRest0.length - (I.innerRest0.length - I.innerLen.toNat)) I.inF0 I.inM0
    I.innerRest0 (I.innerRest0.length - I.innerLen.toNat) 97 = some (rf, cp, cs)) (hOutIH : I.E.OuterIH bOutLoop outCarry I.rest0 I.len I.cur) (hInStore : ∀ (curU : U) (pa_in sa_in : Nat) (_ : I.E.mode = .linear) (k : Nat) (_ : k < 11) (tailBs : List (BitVec 8)) (_ : tailBs.length ≤ 40) (e : DecodeErr), mergeMessage I.E.mf .lengthDelimited I.E.msg I.E.bs 99 = .error e →
    2 * I.E.deps.errPhys ≤ pa_in → 2 * I.E.deps.errSlots ≤ sa_in → I.E.physAvail - I.E.physNeed .lengthDelimited ≤ pa_in - 2 * I.E.deps.errPhys → I.E.slotsAvail - I.E.slotsNeed .lengthDelimited ≤ sa_in - 2 * I.E.deps.errSlots → (I.E.preSlot ∗ ptsToUninit I.E.errBuf 8 ∗ ptsTo (I.E.errBuf + 8#64) .full tailBs ∗
    ptsToUninit (I.E.errBuf + BitVec.ofNat 64 (8 + tailBs.length)) (40 - tailBs.length) ∗ I.E.errState (I.packUc I.curM curU) pa_in sa_in) ⊢ I.E.wp .lengthDelimited bInStore [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 k)]) (hInLoopBlk : ∀ (curF : F) (curU : U) (cur_in : List (BitVec 8)) (pa_in sa_in : Nat),
    cur_in.length < 2 ^ 64 → I.innerRest0.length - I.innerLen.toNat < 2 ^ 64 → (cur_in.length = I.innerRest0.length - I.innerLen.toNat → I.E.okState (I.packUc I.curM curU) cur_in pa_in sa_in ⊢ I.E.wp .lengthDelimited bOutLoop (outCarry I.rest0 I.len)) → (cur_in.length ≤ I.innerRest0.length - I.innerLen.toNat → cur_in.length ≠ I.innerRest0.length - I.innerLen.toNat →
    (I.E.preSlot ∗ ptsToUninit I.E.errBuf 8 ∗ ptsTo (I.E.errBuf + 8#64) .full [] ∗ ptsToUninit (I.E.errBuf + 8#64) 40 ∗ I.E.errState (I.packUc I.curM curU) pa_in sa_in) ⊢ I.E.wp .lengthDelimited bInStore [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 8)]) → (I.innerRest0.length - I.innerLen.toNat < cur_in.length →
    I.inState curF curU cur_in pa_in sa_in ⊢ I.E.wp .lengthDelimited bInDv inCarry) → I.inState curF curU cur_in pa_in sa_in ⊢ I.E.wp .lengthDelimited bInLoop inCarry) (hStep : ∀ (curF : F) (curU : U) (cur_in : List (BitVec 8)) (pa_in sa_in : Nat), cur_in.length ≤ I.innerRest0.length → I.innerRest0.length - I.innerLen.toNat < cur_in.length →
    cur_in = I.innerRest0.drop (I.innerRest0.length - cur_in.length) → cur_in = I.E.bs.drop (I.E.bs.length - cur_in.length) → mergeLoopBin I.umf (I.innerRest0.length - (I.innerRest0.length - I.innerLen.toNat)) I.inM0 I.innerRest0 (I.innerRest0.length - I.innerLen.toNat) 97 =
    mergeLoopBin I.umf (cur_in.length - (I.innerRest0.length - I.innerLen.toNat)) curU cur_in (I.innerRest0.length - I.innerLen.toNat) 97 → InnerBudgetU I.E.mode I.umf I.usc I.E.deps.stepPhys I.E.deps.stepSlots I.curP I.curS I.inF0 I.inM0 I.innerRest0 (I.innerRest0.length - I.innerLen.toNat) 97 curF curU cur_in pa_in sa_in → I.InnerIH bInLoop inCarry cur_in →
    I.inState curF curU cur_in pa_in sa_in ⊢ I.E.wp .lengthDelimited bInDv inCarry) (fuel : Nat) (curF : F) (curU : U) (cur_in : List (BitVec 8)) (pa_in sa_in : Nat) (hfuel : cur_in.length ≤ fuel) (hcur_in_le : cur_in.length ≤ I.innerRest0.length) (hcur_in_sub : cur_in = I.innerRest0.drop (I.innerRest0.length - cur_in.length))
    (hcur_in_sub_bs : cur_in = I.E.bs.drop (I.E.bs.length - cur_in.length)) (hloop_in : mergeLoopBin I.umf (I.innerRest0.length - (I.innerRest0.length - I.innerLen.toNat)) I.inM0 I.innerRest0 (I.innerRest0.length - I.innerLen.toNat) 97 = mergeLoopBin I.umf (cur_in.length - (I.innerRest0.length - I.innerLen.toNat)) curU cur_in (I.innerRest0.length - I.innerLen.toNat) 97)
    (hb_in : InnerBudgetU I.E.mode I.umf I.usc I.E.deps.stepPhys I.E.deps.stepSlots I.curP I.curS I.inF0 I.inM0 I.innerRest0 (I.innerRest0.length - I.innerLen.toNat) 97 curF curU cur_in pa_in sa_in) : I.inState curF curU cur_in pa_in sa_in ⊢ I.E.wp .lengthDelimited bInLoop inCarry := by
  have hmax_lt := I.E.deps.h_maxWireLen_lt; have hbs_max := I.E.hbs_max; have hcur_le := I.hcur_le; have hlen_le := I.hlen_le; have hlen_in := I.hlen_in; have hgt := I.hgt
  have hdv0_lt := decodeVarint_length_lt I.hdv0; have hdk1_lt := decodeKey_length_lt I.hdk1; have hdv_in_lt := decodeVarint_length_lt I.hdv_in
  revert curF curU cur_in pa_in sa_in hfuel hcur_in_le hcur_in_sub hcur_in_sub_bs hloop_in hb_in
  refine Nat.strongRecOn fuel fun fuel ih curF curU cur_in pa_in sa_in hfuel hcur_in_le hcur_in_sub hcur_in_sub_bs hloop_in hb_in => ?_
  have hih : I.InnerIH bInLoop inCarry cur_in := fun nf nu nc np ns hlt hle hsub1 hsub2 => ih nc.length (by omega) nf nu nc np ns (Nat.le_refl _) hle hsub1 hsub2
  refine hInLoopBlk curF curU cur_in pa_in sa_in (by omega) (by omega) ?_ ?_ ?_
  · intro heq_lim
    have hmsg_in := inner_exit_ok_gen I.hupre I.hdv_in hcur_in_le hcur_in_sub I.hlen_in heq_lim hloop_in
    have ⟨hloop_out', hb_out'⟩ := innerBudgetU_exit_loopU I.E.hpre I.hgt I.hdk1 I.hdv_in I.hlen_in heq_lim (hout_ok curU cur_in hmsg_in) hcan_sc I.hloop_eq I.hb hb_in
    exact hOutIH (I.packUc I.curM curU) cur_in pa_in sa_in (by omega) (by omega) hcur_in_sub_bs (hvec_uc curU cur_in.length (by omega)) hloop_out' hb_out'
  · intro hle_lim hne_lim; obtain ⟨hlin, e, hmm, hp_e, hs_e, hpa_r, hsa_r, _⟩ := I.err_of_inner_none hcur_in_le hloop_in hb_in (inner_none_of_eof_gen hle_lim hne_lim); simpa only [List.length_nil, Nat.add_zero, Nat.sub_zero] using hInStore curU pa_in sa_in hlin 8 (by decide) [] (by decide) e hmm hp_e hs_e (by omega) (by omega)
  · intro hgt_in
    exact hStep curF curU cur_in pa_in sa_in hcur_in_le hgt_in hcur_in_sub hcur_in_sub_bs hloop_in hb_in hih
theorem ch_inlOutTag1_gen {M U F : Type} (E : ChEnv M) (UFlex : F → (BitVec 64 → Nat → SepProp) → BitVec 64 → U → SepProp) (UOwn : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → U → SepProp) (uToOwn : ∀ f b p u, UFlex f b p u ⊢ UOwn b p .full u) (umf : U → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (U × List (BitVec 8)))
    (hupre : ∀ u tag wt d, ProtoPrefixStep (fun bs => umf u tag wt bs d)) (ucPtr : BitVec 64) (packUc : M → U → M) (restOwn : M → SepProp) (hPack : ∀ m u, (UOwn E.block ucPtr .full u ∗ restOwn m) ⊢ E.Own E.block E.msgPtr .full (packUc m u)) (bInStart bInLoop bInFrom bInStore bOutPushUc : BlockId) (outFldArgs : List Val) (inCarryOf : List (BitVec 8) → BitVec 64 → List Val)
    (rest0 cur rest : List (BitVec 8)) (len : BitVec 64) (curM : M) (curP curS : Nat) (wtVal : BitVec 64) (wt_f : WireType) (inF0 : F) (inM0 : U) (hdv0 : decodeVarint E.bs = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length) (hcur_le : cur.length ≤ rest0.length) (hgt : rest0.length - len.toNat < cur.length) (hr_sub_bs : rest = E.bs.drop (E.bs.length - rest.length))
    (hdk1 : decodeKey cur = .ok ((1#32, wt_f), rest)) (hloop_eq : mergeLoopBin E.mf (rest0.length - (rest0.length - len.toNat)) E.msg rest0 (rest0.length - len.toNat) 98 = mergeLoopBin E.mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 98) (hb : LoopBudgetU E.mode E.mf E.sc E.deps.stepPhys E.deps.errPhys E.deps.stepSlots E.deps.errSlots 3
    E.physAvail E.slotsAvail () E.msg E.bs 99 () curM cur (rest0.length - len.toNat) 98 curP curS) (herr_out : ∀ wt' e_in, mergeMessage umf wt' inM0 rest 98 = .error e_in → E.mf curM 1#32 wt' rest 98 = .error e_in) (hcan_dv : E.mode = .canon → ∀ f' cp cs, E.sc () curM 1#32 .lengthDelimited rest = some (f', cp, cs) → ∃ v r, decodeVarint rest = .ok (v, r))
    (hCallDv : (E.mode = .linear ∨ ∃ v r, decodeVarint rest = .ok (v, r)) → E.ext.calls 0 1 (chDvV5Spec E.heap E.block E.bufPtrPtr E.slicePtr E.dataPtr E.dq E.bs rest curP curS E.deps.varintPhys E.deps.varintSlots)) (hInFrom : ∀ (_ : E.mode = .linear) (initBytes : List (BitVec 8)) (_ : 8 ≤ initBytes.length) (_ : initBytes.length ≤ 48)
    (_ : ∃ k, k < 11 ∧ initBytes.take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k)) (e : DecodeErr), mergeMessage E.mf .lengthDelimited E.msg E.bs 99 = .error e → 2 * E.deps.errPhys ≤ curP → 2 * E.deps.errSlots ≤ curS → E.physAvail - E.physNeed .lengthDelimited ≤ curP - 2 * E.deps.errPhys → E.slotsAvail - E.slotsNeed .lengthDelimited ≤ curS - 2 * E.deps.errSlots →
    (E.preSlot ∗ ptsTo E.errBuf .full initBytes ∗ ptsToUninit (E.errBuf + BitVec.ofNat 64 initBytes.length) (48 - initBytes.length) ∗ E.errState (packUc curM inM0) curP curS) ⊢ E.wp .lengthDelimited bInFrom []) (hInStore : ∀ (_ : E.mode = .linear) (k : Nat) (_ : k < 11) (tailBs : List (BitVec 8)) (_ : tailBs.length ≤ 40) (e : DecodeErr),
    mergeMessage E.mf .lengthDelimited E.msg E.bs 99 = .error e → 2 * E.deps.errPhys ≤ curP → 2 * E.deps.errSlots ≤ curS → E.physAvail - E.physNeed .lengthDelimited ≤ curP - 2 * E.deps.errPhys → E.slotsAvail - E.slotsNeed .lengthDelimited ≤ curS - 2 * E.deps.errSlots → (E.preSlot ∗ ptsToUninit E.errBuf 8 ∗ ptsTo (E.errBuf + 8#64) .full tailBs ∗
    ptsToUninit (E.errBuf + BitVec.ofNat 64 (8 + tailBs.length)) (40 - tailBs.length) ∗ E.errState (packUc curM inM0) curP curS) ⊢ E.wp .lengthDelimited bInStore [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 k)]) (hOutPushUc : ∀ (errPtr : BitVec 64) (pa1 sa1 : Nat) (e : DecodeErr), E.mode = .linear → mergeMessage E.mf .lengthDelimited E.msg E.bs 99 = .error e →
    E.deps.errPhys ≤ pa1 → E.deps.errSlots ≤ sa1 → E.physAvail - E.physNeed .lengthDelimited ≤ pa1 - E.deps.errPhys → E.slotsAvail - E.slotsNeed .lengthDelimited ≤ sa1 - E.deps.errSlots → (E.preSlot ∗ ptsToUninit E.errBuf 48 ∗ E.errState (packUc curM inM0) pa1 sa1 ∗ ProstDecodeErrOwn E.block errPtr 0) ⊢ E.wp .lengthDelimited bOutPushUc [.int .w64 errPtr])
    (hInnerLoop : ∀ (innerLen : BitVec 64) (innerRest0 : List (BitVec 8)), wt_f = .lengthDelimited → decodeVarint rest = .ok (innerLen, innerRest0) → innerLen.toNat ≤ innerRest0.length → innerRest0 = E.bs.drop (E.bs.length - innerRest0.length) → (E.preSlot ∗ ptsToUninit E.errBuf 48 ∗ UFlex inF0 E.block ucPtr inM0 ∗ restOwn curM ∗
    ProstSubCursorOwn E.bufPtrPtr E.slicePtr E.dataPtr E.bs innerRest0 ∗ ptsTo E.dataPtr E.dq E.bs ∗ E.heap curP curS) ⊢ E.wp .lengthDelimited bInLoop (inCarryOf innerRest0 innerLen)) (hTag1Blk : (wt_f ≠ .lengthDelimited → (E.preSlot ∗ ptsTo E.errBuf .full (leBytes64 0x8000000000000006#64 ++ [wtVal.truncate 8, 2#8]) ∗
    ptsToUninit (E.errBuf + 10#64) 38 ∗ E.errState (packUc curM inM0) curP curS) ⊢ E.wp .lengthDelimited bInFrom []) → (wt_f = .lengthDelimited → ∃ (sp : V4CallSpec SepProp) (F_fr : SepProp) (P_err : BitVec 64 → SepProp), E.ext.calls 0 1 sp ∧ ((E.preSlot ∗ ptsToUninit E.errBuf 48 ∗ UFlex inF0 E.block ucPtr inM0 ∗ restOwn curM ∗
    ProstSubCursorOwn E.bufPtrPtr E.slicePtr E.dataPtr E.bs rest ∗ ptsTo E.dataPtr E.dq E.bs ∗ E.heap curP curS) ⊢ sp.pre [.int .w64 E.bufPtrPtr] ∗ F_fr) ∧ ((∀ rets, (sp.post [.int .w64 E.bufPtrPtr] rets ∗ F_fr) ⊢ ∃ₛ errPtr : BitVec 64, ⌜rets = [.int .w64 1#64, .int .w64 errPtr] ∧ errPtr ≠ 0#64⌝ ∗ P_err errPtr) ∨ (∃ innerLen innerRest0, innerRest0.length < 2 ^ 64 ∧
    (∀ rets, (sp.post [.int .w64 E.bufPtrPtr] rets ∗ F_fr) ⊢ ⌜rets = [.int .w64 0#64, .int .w64 innerLen]⌝ ∗ (E.preSlot ∗ ptsToUninit E.errBuf 48 ∗ UFlex inF0 E.block ucPtr inM0 ∗ restOwn curM ∗ ProstSubCursorOwn E.bufPtrPtr E.slicePtr E.dataPtr E.bs innerRest0 ∗ ptsTo E.dataPtr E.dq E.bs ∗ E.heap curP curS)) ∧ (innerLen.toNat ≤ innerRest0.length →
    (E.preSlot ∗ ptsToUninit E.errBuf 48 ∗ UFlex inF0 E.block ucPtr inM0 ∗ restOwn curM ∗ ProstSubCursorOwn E.bufPtrPtr E.slicePtr E.dataPtr E.bs innerRest0 ∗ ptsTo E.dataPtr E.dq E.bs ∗ E.heap curP curS) ⊢ E.wp .lengthDelimited bInLoop (inCarryOf innerRest0 innerLen)) ∧ (innerRest0.length < innerLen.toNat →
    (E.preSlot ∗ ptsToUninit E.errBuf 8 ∗ ptsTo (E.errBuf + 8#64) .full [] ∗ ptsToUninit (E.errBuf + 8#64) 40 ∗ E.errState (packUc curM inM0) curP curS) ⊢ E.wp .lengthDelimited bInStore [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 7)]))) ∧ (∀ errPtr, errPtr ≠ 0#64 → P_err errPtr ⊢ E.wp .lengthDelimited bOutPushUc [.int .w64 errPtr])) →
    (E.preSlot ∗ ptsToUninit E.errBuf 48 ∗ UFlex inF0 E.block ucPtr inM0 ∗ restOwn curM ∗ ProstSubCursorOwn E.bufPtrPtr E.slicePtr E.dataPtr E.bs rest ∗ ptsTo E.dataPtr E.dq E.bs ∗ E.heap curP curS) ⊢ E.wp .lengthDelimited bInStart outFldArgs) : (E.preSlot ∗ ptsToUninit E.errBuf 48 ∗ UFlex inF0 E.block ucPtr inM0 ∗ restOwn curM ∗
    ProstSubCursorOwn E.bufPtrPtr E.slicePtr E.dataPtr E.bs rest ∗ ptsTo E.dataPtr E.dq E.bs ∗ E.heap curP curS) ⊢ E.wp .lengthDelimited bInStart outFldArgs := by
  have hmax_lt := E.deps.h_maxWireLen_lt; have hbs_max := E.hbs_max; have hep_b := E.deps.errPhys_bounds; have hes_b := E.deps.errSlots_bounds; have hsp_b := E.deps.stepPhys_bounds; have hss_b := E.deps.stepSlots_bounds; have hdv0_lt := decodeVarint_length_lt hdv0; have hdk1_lt := decodeKey_length_lt hdk1
  refine hTag1Blk ?_ ?_
  · intro hwt_ne2; have hmf_err := herr_out wt_f (.unexpectedWireType .lengthDelimited wt_f)
      (by simp [mergeMessage, CryptoVerification.LibsignalSpqrV1.Proto.checkWireType, Bind.bind, Except.bind, Ne.symm hwt_ne2])
    obtain ⟨hlin, e, hmm, hpa_rem, hsa_rem⟩ := loopU_err_of_field E.hpre hdv0 hlen_le hgt hdk1 hmf_err hloop_eq hb; have ⟨hstepP, hstepS⟩ := loopBudgetU_has_step_lin hgt hlin hb; have ⟨hpa', hsa'⟩ := ch_err_rem_lin E (k := 2) (curP := curP) (curS := curS) hlin hmm (by omega) (by omega)
    have h := hInFrom hlin (leBytes64 0x8000000000000006#64 ++ [wtVal.truncate 8, 2#8]) (by simp) (by simp)
      ⟨6, by decide, by rw [List.take_left' (by simp)]; decide⟩ e hmm (by omega) (by omega) hpa' hsa'
    simpa only [List.length_append, length_leBytes64, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, Nat.reduceSub] using h
  · intro hwt_eq2; subst hwt_eq2
    have hdv_in_ok_or_lin : E.mode = .linear ∨ ∃ v r, decodeVarint rest = .ok (v, r) := by
      cases hm : E.mode with
      | linear => exact Or.inl rfl
      | canon =>
        right
        obtain ⟨_, _, _, hremO⟩ := ch_loopBudgetU_canon hm hb
        obtain ⟨f, hf⟩ : ∃ f, cur.length - (rest0.length - len.toNat) = f + 1 := ⟨cur.length - (rest0.length - len.toNat) - 1, by omega⟩
        rw [hf, mergeLoopCanon.eq_def] at hremO; simp only [Nat.not_le_of_gt hgt, ↓reduceIte, hdk1, Except.toOption] at hremO
        rcases hsc : E.sc () curM 1#32 .lengthDelimited rest with _ | ⟨f', cp, cs⟩
        · simp [hsc] at hremO
        · exact hcan_dv hm f' cp cs hsc
    have ⟨hp_dv, hs_dv⟩ := loopBudgetU_varint_le E.deps hgt hb; let sp := chDvV5Spec E.heap E.block E.bufPtrPtr E.slicePtr E.dataPtr E.dq E.bs rest curP curS E.deps.varintPhys E.deps.varintSlots; let F_fr := E.preSlot ∗ ptsToUninit E.errBuf 48 ∗ UFlex inF0 E.block ucPtr inM0 ∗ restOwn curM
    have hPre : (E.preSlot ∗ ptsToUninit E.errBuf 48 ∗ UFlex inF0 E.block ucPtr inM0 ∗ restOwn curM ∗ ProstSubCursorOwn E.bufPtrPtr E.slicePtr E.dataPtr E.bs rest ∗ ptsTo E.dataPtr E.dq E.bs ∗ E.heap curP curS) ⊢ sp.pre [.int .w64 E.bufPtrPtr] ∗ F_fr := by
      dsimp only [sp, chDvV5Spec, F_fr]; ipm enter as [hp, ha48, huc, hr, hcur, hd, hh]; ipm goal split left [hcur, hd, hh]
      · ipm goal split; { exact ⟨rfl, hp_dv, hs_dv⟩ }; ipm frame
      · ipm frame
    rcases hdv_in : decodeVarint rest with edv | ⟨innerLen, innerRest0⟩
    · have hmf_err := herr_out .lengthDelimited edv (by simp [mergeMessage, CryptoVerification.LibsignalSpqrV1.Proto.checkWireType, Bind.bind, Except.bind, hdv_in]); obtain ⟨hlin, e, hmm, hpa_rem, hsa_rem⟩ := loopU_err_of_field E.hpre hdv0 hlen_le hgt hdk1 hmf_err hloop_eq hb; have ⟨hstepP, hstepS⟩ := loopBudgetU_has_step_lin hgt hlin hb
      have hpa' : E.physAvail - E.physNeed .lengthDelimited ≤ curP - E.deps.stepPhys - E.deps.errPhys := by rw [ch_physNeed_lin E _ hlin]; rw [ch_msgPhysNeedU_lin hlin] at hpa_rem; dsimp only [mergePhysNeed] at hpa_rem ⊢; rw [hmm] at hpa_rem ⊢; dsimp only at hpa_rem ⊢; omega
      have hsa' : E.slotsAvail - E.slotsNeed .lengthDelimited ≤ curS - E.deps.stepSlots - E.deps.errSlots := by rw [ch_slotsNeed_lin E _ hlin]; rw [ch_msgSlotsNeedU_lin hlin] at hsa_rem; dsimp only [mergeSlotsNeed, mergePhysNeed] at hsa_rem ⊢; rw [hmm] at hsa_rem ⊢; dsimp only at hsa_rem ⊢; omega
      let P_err (errPtr : BitVec 64) := ∃ₛ pa1 sa1 : Nat,
        ⌜curP - E.deps.varintPhys ≤ pa1 ∧ curS - E.deps.varintSlots ≤ sa1⌝ ∗
        E.preSlot ∗ ptsToUninit E.errBuf 48 ∗ E.errState (packUc curM inM0) pa1 sa1 ∗ ProstDecodeErrOwn E.block errPtr 0
      refine ⟨sp, F_fr, P_err, hCallDv hdv_in_ok_or_lin, hPre, Or.inl ?_, ?_⟩
      · intro rets; dsimp only [sp, chDvV5Spec, F_fr, P_err]; rw [hdv_in]; dsimp only; ipm enter as [[exists errPtr, [exists pa1, [exists sa1, [[pure hr, pure hp1, pure hs1], hbp, hsp, hd, herr, hh']]]], [hp, ha48, huc, hrm]]; ipm have [pure hne0, herr] consuming herr by (pm_err_ptr_ne_zero E.block errPtr 0); ipm have huco consuming huc by uToOwn inF0 E.block ucPtr inM0
        ipm have hm consuming [huco, hrm] by hPack curM inM0; ipm goal exists errPtr; ipm goal split; { exact ⟨hr, hne0⟩ }; ipm goal exists pa1; ipm goal exists sa1; ipm goal split; { exact ⟨hp1, hs1⟩ }; dsimp only [ChEnv.errState]; ipm frame
      · intro errPtr _; dsimp only [P_err]; ipm enter as [exists pa1, [exists sa1, [[pure hp1, pure hs1], hp, ha48, hes, herr]]]; ipm goal apply by (hOutPushUc errPtr pa1 sa1 e hlin hmm (by omega) (by omega) (by omega) (by omega)); ipm frame
    · have ⟨hdv_in_lt, hdv_in_drop⟩ := decodeVarint_suffix hdv_in
      have hr_in_bs : innerRest0 = E.bs.drop (E.bs.length - innerRest0.length) := by rw [hdv_in_drop, hr_sub_bs, List.drop_drop]; congr 1; simp only [List.length_drop]; omega
      refine ⟨sp, F_fr, fun _ => ⌜False⌝, hCallDv hdv_in_ok_or_lin, hPre, Or.inr ⟨innerLen, innerRest0, by omega, ?_, ?_, ?_⟩, fun _ _ => sep_false_elim⟩
      · intro rets; dsimp only [sp, chDvV5Spec, F_fr]; rw [hdv_in]; dsimp only; ipm enter as [[pure hr, hcur, hd, hh], [hp, ha48, huc, hrm]]; ipm goal split; { exact hr }; ipm frame
      · intro hlen_in; exact hInnerLoop innerLen innerRest0 rfl hdv_in hlen_in hr_in_bs
      · intro hlen_gt
        obtain ⟨e_in, he_in⟩ := mergeMessage_of_bin_none hupre (show mergeMessageBin umf .lengthDelimited inM0 rest 97 = none by
          unfold mergeMessageBin; simp [hdv_in, Except.toOption, hlen_gt])
        obtain ⟨hlin, e, hmm, hpa_rem, hsa_rem⟩ := loopU_err_of_field E.hpre hdv0 hlen_le hgt hdk1 (herr_out .lengthDelimited e_in he_in) hloop_eq hb; have ⟨hstepP, hstepS⟩ := loopBudgetU_has_step_lin hgt hlin hb; have ⟨hpa', hsa'⟩ := ch_err_rem_lin E (k := 2) (curP := curP) (curS := curS) hlin hmm (by omega) (by omega)
        simpa only [List.length_nil, Nat.add_zero, Nat.sub_zero] using hInStore hlin 7 (by decide) [] (by decide) e hmm (by omega) (by omega) hpa' hsa'

/-! ## 3. Unified V5 Chunked Variant Generator (`k = 0..10`: Direct & Inlined) -/
theorem optEncMax_getD_le (o : Option PolynomialEncoder) : (o.getD default).pts.length ≤ optEncMax o ∧ (o.getD default).polys.length ≤ optEncMax o := by
  cases o with
  | none => decide
  | some _ => simp [optEncMax]
theorem optDecMax_getD_le (o : Option PolynomialDecoder) : (o.getD default).pts.length ≤ optDecMax o := by
  cases o with
  | none => decide
  | some _ => simp [optDecMax]
theorem bv64_add16_8 (a : BitVec 64) : (a + 16#64) + 8#64 = a + 24#64 := by rw [BitVec.add_assoc]; rfl
theorem bv64_add16_9 (a : BitVec 64) : (a + 16#64) + 9#64 = a + 25#64 := by rw [BitVec.add_assoc]; rfl
theorem bv64_add16_10 (a : BitVec 64) : (a + 16#64) + 10#64 = a + 26#64 := by rw [BitVec.add_assoc]; rfl
theorem bv64_add16_16 (a : BitVec 64) : (a + 16#64) + 16#64 = a + 32#64 := by rw [BitVec.add_assoc]; rfl

macro "ch_cc_eq" hcc:ident c:ident hLk:ident tbl:term "," idx:term "," n1:num "," n2:num : tactic => `(tactic| have $hcc:ident : $c = aapcs64CallConv $n1 $n2 0 0 false := by rw [show ($tbl).lookup $idx = some (aapcs64CallConv $n1 $n2 0 0 false) from rfl] at $hLk:ident; exact (Option.some.inj $hLk).symm)
macro "ch_tag_eq" h:ident k:ident n:term : tactic => `(tactic| have $h:ident : ($k:ident).truncate 32 >>> 3 = $n := by have h := eq_of_beq ‹_›; (try rw [pm_tr32_zext64_eq] at h); exact h)
macro "ch_tag_eqb" h:ident k:ident n:term : tactic => `(tactic| have $h:ident : ($k:ident).truncate 32 >>> 3 = $n := by have h := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr ‹¬ (_ = true)›); (try rw [pm_tr32_zext64_eq] at h); exact h)
macro "ch_tag_ne" h:ident k:ident n:term : tactic => `(tactic| have $h:ident : ($k:ident).truncate 32 >>> 3 ≠ $n := by intro h; exact ‹¬ (_ = true)› (by (try rw [pm_tr32_zext64_eq]); rw [h]; decide))
macro "ch_tag_neb" h:ident k:ident n:term : tactic => `(tactic| have $h:ident : ($k:ident).truncate 32 >>> 3 ≠ $n := by intro h; have h1 := ‹(_ != $n) = true›; (try rw [pm_tr32_zext64_eq] at h1); rw [h] at h1; exact absurd h1 (by decide))

macro "ch_norm" t:term : term => `(by have h__ := $t; (try simp only [Nat.reduceAdd, Nat.reduceSub, bv64_add16_8, bv64_add16_9, bv64_add16_10, bv64_add16_16] at h__); exact h__)
meta structure VarDesc where
  k : Nat
  (isDir is144 hasPoly hasPe hasPd hasBytes : Bool)
  (M U F : Lean.TSyntax `term)
  (Own UOwn UOpt : Lean.Ident)
  (UFlex uToOwn uFrInit uFrCanon sc usc hpre hupre mf umf vecOk : Lean.TSyntax `term)
  (ucOff authOff epOff msgSz : Nat)
  (ucPtr authPtr epPtr restOwn errBuf : Lean.TSyntax `term)
  roCst16Atom : Lean.Ident
  (symPush symSkip ccSkip symBytes symAuth ccAuth symPe symPd ccPoly bErrRet bErrStore : Lean.TSyntax `num)
  (bOL bIL bOk bOP bOPU bIF bIS bIP bIJ bIE bAE bAC bOT1 bISt bOS bISk bInDv bInDisp bOutDk : Lean.TSyntax `num)
  (ucAtom ucOffs ucMerge ucFlexId : Lean.Ident)
  (ucFrFalse ucNone ucDef : Lean.TSyntax `term)
  ucNonePat : Lean.TSyntax `ipmPat
  ucDrop : Lean.TSyntax `num
meta def mkVarDesc (k : Nat) : Lean.MacroM VarDesc := do
  let isDir := k >= 7; let is144 := k < 4 || isDir; let hasPoly := k != 4; let hasBytes := k < 4; let hasPe := k == 0 || k == 1 || k == 2 || k == 6 || k == 7 || k == 10; let hasPd := k == 0 || k == 3 || k == 5 || k == 8 || k == 9 || k == 10; let mkN (s : String) := Lean.Syntax.mkNumLit s; let gId (s : String) := Lean.mkIdent ((s.splitOn ".").foldl Lean.Name.str .anonymous)
  let row := match k with
    | 0 => ("HeaderSent", "EkSent", "chunkedHSStepCanon", "ucEkSentStepCanon", "protoPrefixStep_chunked_headerSent_mergeField", "protoPrefixStep_unchunked_ekSent_mergeField", 0, 24, 72, 176, "10", "5", "4", "6", "7", "3", "4", "3", "9", "39", "60", "71", "70", "69", "68", "79", "37", "52", "48", "50", "25", "27", "32", "47", 39)
    | 1 => ("EkReceivedCt1Sampled", "Ct1SentEkReceived", "chunkedERCSStepCanon", "ucCt1SentEkRecvStepCanon", "protoPrefixStep_chunked_ekReceivedCt1Sampled_mergeField", "protoPrefixStep_unchunked_ct1SentEkReceived_mergeField", 0, 72, 120, 184, "9", "4", "4", "5", "6", "3", "3", "0",
        "9", "30", "62", "72", "71", "70", "69", "84", "54", "51", "43", "45", "21", "23", "27", "57", 30)
    | 2 => ("KeysSampled", "HeaderSent", "chunkedKSStepCanon", "ucHeaderSentStepCanon", "protoPrefixStep_chunked_keysSampled_mergeField", "protoPrefixStep_unchunked_headerSent_mergeField", 0, 48, 96, 160, "9", "4", "4", "5", "6", "3", "3", "0", "9", "34", "59", "69", "68", "67", "66", "80", "32", "51", "42", "44", "21", "23", "27", "50", 34)
    | 3 => ("HeaderReceived", "HeaderReceived", "chunkedHRStepCanon", "ucHeaderRecvStepCanon", "protoPrefixStep_chunked_headerReceived_mergeField", "protoPrefixStep_unchunked_headerReceived_mergeField", 0, 24, 72, 120, "9", "4", "4", "5", "6", "3", "0", "3", "9", "34", "55", "65", "64", "63", "62", "73", "32", "47", "43", "45", "21", "23", "27", "42", 34)
    | 4 => ("KeysUnsampled", "KeysUnsampled", "chunkedKUStepCanon", "ucKeysUnsampledStepCanon", "protoPrefixStep_chunked_keysUnsampled_mergeField", "protoPrefixStep_unchunked_keysUnsampled_mergeField", 0, 0, 48, 56, "6", "2", "3", "0", "3", "4", "0", "0", "10", "26", "45", "53", "53", "52", "51", "60", "40", "37", "33", "35", "16", "18", "9", "24", 26)
    | 5 => ("NoHeaderReceived", "NoHeaderReceived", "chunkedNHRStepCanon", "ucNoHeaderRecvStepCanon", "protoPrefixStep_chunked_noHeaderReceived_mergeField", "protoPrefixStep_unchunked_noHeaderReceived_mergeField", 40, 40, 88, 96, "7", "3", "4", "0", "4", "3", "0", "2", "9", "33", "52", "62", "61", "60", "59", "69", "47", "44", "40", "42", "21", "23", "27", "31", 33)
    | 6 => ("Ct2Sampled", "Ct2Sent", "chunkedC2SStepCanon", "ucCt2SentStepCanon", "protoPrefixStep_chunked_ct2Sampled_mergeField", "protoPrefixStep_unchunked_ct2Sent_mergeField", 56, 56, 104, 112, "7", "3", "4", "0", "4", "3", "2", "0", "9", "33", "52", "62", "61", "60", "59", "69", "47", "44", "40", "42", "21", "23", "27", "31", 33)
    | 7 => ("Ct1Received", "EkSentCt1Received", "chunkedCRStepCanon", "ucEkSentCt1RecvStepCanon", "protoPrefixStep_chunked_ct1Received_mergeField", "protoPrefixStep_unchunked_ekSent_mergeField", 0, 0, 0, 160, "9", "3", "3", "0", "5", "4", "4", "0", "9", "0", "25", "32", "32", "0", "0", "0", "0", "0", "0", "0", "20", "22", "8", "0", 0)
    | 8 => ("EkSentCt1Received", "EkSentCt1Received", "chunkedESCRStepCanon", "ucEkSentCt1RecvStepCanon", "protoPrefixStep_chunked_ekSentCt1Received_mergeField", "protoPrefixStep_unchunked_ekSent_mergeField", 0, 0, 0, 144, "9", "3", "3", "0", "5", "4", "0", "4", "9", "0", "25", "32", "32", "0", "0", "0", "0", "0", "0", "0", "20", "22", "8", "0", 0)
    | 9 => ("Ct1Acknowledged", "Ct1Sent", "chunkedCAStepCanon", "ucCt1SentStepCanon", "protoPrefixStep_chunked_ct1Acknowledged_mergeField", "protoPrefixStep_unchunked_ekSent_mergeField", 0, 0, 0, 168, "9", "3", "3", "0", "5", "4", "0", "4", "9", "0", "25", "32", "32", "0", "0", "0", "0", "0", "0", "0", "20", "22", "8", "0", 0)
    | _ => ("Ct1Sampled", "Ct1Sent", "chunkedCSStepCanon", "ucCt1SentStepCanon", "protoPrefixStep_chunked_ct1Sampled_mergeField", "protoPrefixStep_unchunked_ekSent_mergeField", 0, 0, 0, 224, "11", "3", "3", "0", "6", "4", "5", "4", "9", "0", "30", "38", "38", "0", "0", "0", "0", "0", "0", "0", "25", "27", "8", "0", 0)
  let (mNm, uNm, scS, uscS, hpS, hupS, ucOff, authOff, epOff, msgSz, sPuS, sSkS, cSkS, sByS, sAuS, cAuS, sPeS, sPdS, bOLS, bILS, bOkS, bOPS, bOPUS, bIFS, bISS, bIPS, bIJS, bIES, bAES, bACS, bOT1S, bIStS, bOSS, bISkS, bILN) := row; let M : Lean.TSyntax `term := gId ("V1State.Chunked." ++ mNm); let U : Lean.TSyntax `term := gId ("V1State.Unchunked." ++ uNm)
  let F ← match k with | 0 | 3 => `(term| Bool) | 1 => `(term| Bool × Bool × Bool) | 2 => `(term| Bool × Bool) | _ => `(term| Unit)
  let Own := gId ("Chunked" ++ mNm ++ "PBOwn"); let UOwn := gId ("Unchunked" ++ uNm ++ "PBOwn"); let UOpt := gId ("OptUnchunked" ++ uNm ++ "PBOwn")
  let UFlex ← match k with
    | 0 => `(term| UcEkSentFlexOwn) | 1 => `(term| UcCt1SentEkRecvFlexOwn)
    | 2 => `(term| UcHdrSentFlexOwn) | 3 => `(term| UcHdrRecvFlexOwn)
    | 7 | 8 => `(term| UcEkSentCt1RecvFlexOwn) | 9 | 10 => `(term| UcCt1SentFlexOwn)
    | _ => `(term| fun (_ : Unit) (b : BitVec 64 → Nat → SepProp) (p : BitVec 64) (u : $U) => $UOwn b p .full u)
  let uToOwn ← match k with
    | 0 => `(term| ucEkSentFlexOwn_to_own) | 1 => `(term| ucCt1SentEkRecvFlexOwn_to_own)
    | 2 => `(term| ucHdrSentFlexOwn_to_own) | 3 => `(term| ucHdrRecvFlexOwn_to_own)
    | _ => `(term| fun (_ : Unit) (_ : BitVec 64 → Nat → SepProp) (_ : BitVec 64) (_ : $U) => Entails.rfl)
  let uFrInit ← match k with
    | 0 | 3 => `(term| (mode == .canon)) | 1 | 9 | 10 => `(term| (mode == .canon, mode == .canon, mode == .canon))
    | 2 | 7 | 8 => `(term| (mode == .canon, mode == .canon)) | _ => `(term| ())
  let uFrCanon ← match k with
    | 0 | 3 => `(term| true) | 1 | 9 | 10 => `(term| (true, true, true)) | 2 | 7 | 8 => `(term| (true, true)) | _ => `(term| ())
  let ucPtr ← if ucOff == 0 then `(term| msgPtr) else `(term| msgPtr + BitVec.ofNat 64 $(mkN (toString ucOff)))
  let authPtr ← if authOff == 0 then `(term| msgPtr) else `(term| msgPtr + BitVec.ofNat 64 $(mkN (toString authOff)))
  let epPtr ← `(term| msgPtr + BitVec.ofNat 64 $(mkN (toString epOff)))
  let (vecOk, restOwn, roCst16Atom) ← match k with
    | 0 => pure (← `(term| fun (m : $M) (n cap : Nat) => Nat.max (optEncMax m.sendingEk) (optDecMax m.receivingCt1) + n ≤ cap), ← `(term| fun (m : $M) => OptPolyEncoderPBOwn block (msgPtr + 0x50#64) .full m.sendingEk ∗ OptPolyDecoderPBOwn block (msgPtr + 0x88#64) .full m.receivingCt1), ← `(ident| cst16_off10Atom))
    | 1 => pure (← `(term| fun (m : $M) (n cap : Nat) => optEncMax m.sendingCt1 + n ≤ cap), ← `(term| fun (m : $M) => OptPolyEncoderPBOwn block (msgPtr + 0x80#64) .full m.sendingCt1), ← `(ident| cst16_off70Atom))
    | 2 => pure (← `(term| fun (m : $M) (n cap : Nat) => optEncMax m.sendingHdr + n ≤ cap), ← `(term| fun (m : $M) => OptPolyEncoderPBOwn block (msgPtr + 0x68#64) .full m.sendingHdr), ← `(ident| cst16_off30Atom))
    | 3 => pure (← `(term| fun (m : $M) (n cap : Nat) => optDecMax m.receivingEk + n ≤ cap), ← `(term| fun (m : $M) => OptPolyDecoderPBOwn block (msgPtr + 0x50#64) .full m.receivingEk), ← `(ident| cst16_off40Atom))
    | 4 => pure (← `(term| fun (_ : $M) (_ _ : Nat) => True), ← `(term| fun (_ : $M) => emp), ← `(ident| cst16_off40Atom))
    | 5 => pure (← `(term| fun (m : $M) (n cap : Nat) => optDecMax m.receivingHdr + n ≤ cap), ← `(term| fun (m : $M) => OptPolyDecoderPBOwn block msgPtr .full m.receivingHdr), ← `(ident| cst16_off40Atom))
    | 6 => pure (← `(term| fun (m : $M) (n cap : Nat) => optEncMax m.sendingCt2 + n ≤ cap), ← `(term| fun (m : $M) => OptPolyEncoderPBOwn block msgPtr .full m.sendingCt2), ← `(ident| cst16_off40Atom))
    | 7 => pure (← `(term| fun (m : $M) (n cap : Nat) => optEncMax m.sendingEk + n ≤ cap), ← `(term| fun (m : $M) => OptPolyEncoderPBOwn block (msgPtr + 0x68#64) .full m.sendingEk), ← `(ident| cst16_off20Atom))
    | 8 => pure (← `(term| fun (m : $M) (n cap : Nat) => optDecMax m.receivingCt2 + n ≤ cap), ← `(term| fun (m : $M) => OptPolyDecoderPBOwn block (msgPtr + 0x68#64) .full m.receivingCt2), ← `(ident| cst16_off60Atom))
    | 9 => pure (← `(term| fun (m : $M) (n cap : Nat) => optDecMax m.receivingEk + n ≤ cap), ← `(term| fun (m : $M) => OptPolyDecoderPBOwn block (msgPtr + 0x80#64) .full m.receivingEk), ← `(ident| cst16_off50Atom))
    | _ => pure (← `(term| fun (m : $M) (n cap : Nat) => Nat.max (optEncMax m.sendingCt1) (optDecMax m.receivingEk) + n ≤ cap), ← `(term| fun (m : $M) => OptPolyEncoderPBOwn block (msgPtr + 0x80#64) .full m.sendingCt1 ∗ OptPolyDecoderPBOwn block (msgPtr + 0xb8#64) .full m.receivingEk), ← `(ident| cst16_off0Atom))
  let errBuf ← if is144 then `(term| ab 0 + 16#64) else `(term| ab 0)
  let isUcA := k == 7 || k == 8
  let (ucAtom, ucOffs, ucMerge, ucFlexId, ucFrFalse, ucNone, ucDef, ucNonePat) ← if isUcA then
    pure (← `(ident| mergeUnchunkedEkSentCt1ReceivedAtom), ← `(ident| unchunkedEkSentCt1ReceivedCallOffs), gId "LibsignalBinary.Proofs.Spqr.ProtoMergeUnchunked.merge_unchunked_ek_sent_ct1_received_unified_atom_ok", ← `(ident| UcEkSentCt1RecvFlexOwn), ← `(term| (false, false)), ← `(term| tail96_ucHdrSent_to_uninit_v5), ← `(term| ucEkSentCt1RecvFlexOwn_of_v5_stps), ← `(ipmPat| [u8, [u10, [u20, [u28, [ht40, u60]]]]]))
  else
    pure (← `(ident| mergeUnchunkedCt1SentAtom), ← `(ident| unchunkedCt1SentCallOffs), gId "LibsignalBinary.Proofs.Spqr.ProtoMergeUnchunked.merge_unchunked_ct1_sent_unified_atom_ok", ← `(ident| UcCt1SentFlexOwn), ← `(term| (false, false, false)), ← `(term| tail120_ucCt1SentEkRecv_to_uninit_v5), ← `(term| ucCt1SentFlexOwn_of_v5_stps), ← `(ipmPat| [u8, [u10, [u20, [u28, [u38, [u40, [ht40, u78]]]]]]]))
  pure ⟨k, isDir, is144, hasPoly, hasPe, hasPd, hasBytes, M, U, F, Own, UOwn, UOpt, UFlex, uToOwn, uFrInit, uFrCanon, gId scS, gId uscS, gId hpS, gId hupS, gId ("V1State.Chunked." ++ mNm ++ ".mergeField"), gId ("V1State.Unchunked." ++ uNm ++ ".mergeField"), vecOk, ucOff, authOff, epOff, msgSz, ucPtr, authPtr, epPtr, restOwn, errBuf, roCst16Atom,
    mkN sPuS, mkN sSkS, mkN cSkS, mkN sByS, mkN sAuS, mkN cAuS, mkN sPeS, mkN sPdS, mkN (if isDir then "4" else "3"),
    mkN (if isDir then "6" else "7"), mkN (if isDir then "5" else "4"),
    mkN bOLS, mkN bILS, mkN bOkS, mkN bOPS, mkN bOPUS, mkN bIFS, mkN bISS, mkN bIPS,
    mkN bIJS, mkN bIES, mkN bAES, mkN bACS, mkN bOT1S, mkN bIStS, mkN bOSS, mkN bISkS,
    mkN (toString (bILN + 1)), mkN (toString (bILN + 5)), mkN (if k == 4 then "12" else "11"),
    ucAtom, ucOffs, ucMerge, ucFlexId, ucFrFalse, ucNone, ucDef, ucNonePat, mkN (if isUcA then "48" else "72")⟩
meta def mkInlPolyTac (d : VarDesc) (isEnc : Bool) (polyOff tagN bCa : Nat) (fldName : String) : Lean.MacroM (Lean.TSyntax `tactic) := do
  let mkN (n : Nat) := Lean.Syntax.mkNumLit (toString n); let fldId := Lean.mkIdent (Lean.Name.mkSimple fldName)
  let tagLit ← `(term| BitVec.ofNat 32 $(mkN tagN))
  let subPtr ← if polyOff == 0 then `(term| msgPtr) else `(term| msgPtr + BitVec.ofNat 64 $(mkN polyOff))
  let subTy ← if isEnc then `(term| PolynomialEncoder) else `(term| PolynomialDecoder)
  let subMf ← if isEnc then `(term| PolynomialEncoder.mergeField) else `(term| PolynomialDecoder.mergeField)
  let subSc ← if isEnc then `(term| polyEncStepCanon) else `(term| polyDecStepCanon)
  let subFlex ← if isEnc then `(term| PolyEncFlexOwn) else `(term| PolyDecFlexOwn)
  let subOwn ← if isEnc then `(ident| PolynomialEncoderPBOwn) else `(ident| PolynomialDecoderPBOwn)
  let subOpt ← if isEnc then `(ident| OptPolyEncoderPBOwn) else `(ident| OptPolyDecoderPBOwn)
  let subNone ← if isEnc then `(term| tail48_polyEnc_to_uninit_v5) else `(term| tail32_polyDec_to_uninit_v5)
  let subDef ← if isEnc then `(term| polyEncFlexOwn_of_v5_stps_off) else `(term| polyDecFlexOwn_of_v5_stps_off)
  let subOpen ← if isEnc then `(term| polyEncPBOwn_open_cap) else `(term| polyDecPBOwn_open_cap)
  let subSym := if isEnc then d.symPe else d.symPd
  let padDrop := mkN (if isEnc then 44 else 25)
  let nonePat ← if isEnc then `(ipmPat| [u8, [u16, [u32, [u40, [u48, hpad]]]]]) else `(ipmPat| [u8, [u16, [u32, hpad]]])
  let openMsg ← match d.k with
    | 0 | 10 => if isEnc then `(tactic| (unfold $(d.Own); ipm have ⟨pure hb_m, huc_r, hsub_o, hoth_r⟩ from hyp hmsg))
                else `(tactic| (unfold $(d.Own); ipm have ⟨pure hb_m, huc_r, hoth_r, hsub_o⟩ from hyp hmsg))
    | 5 | 6 => `(tactic| (unfold $(d.Own); ipm have ⟨pure hb_m, hsub_o, huc_r⟩ from hyp hmsg))
    | _ => `(tactic| (unfold $(d.Own); ipm have ⟨pure hb_m, huc_r, hsub_o⟩ from hyp hmsg))
  let otherOwn ← match d.k with
    | 0 => if isEnc then `(term| $(d.UOpt) block msgPtr .full curM.uc ∗ OptPolyDecoderPBOwn block (msgPtr + 0x88#64) .full curM.receivingCt1)
           else `(term| $(d.UOpt) block msgPtr .full curM.uc ∗ OptPolyEncoderPBOwn block (msgPtr + 0x50#64) .full curM.sendingEk)
    | 10 => if isEnc then `(term| $(d.UOpt) block msgPtr .full curM.uc ∗ OptPolyDecoderPBOwn block (msgPtr + 0xb8#64) .full curM.receivingEk)
            else `(term| $(d.UOpt) block msgPtr .full curM.uc ∗ OptPolyEncoderPBOwn block (msgPtr + 0x80#64) .full curM.sendingCt1)
    | _ => `(term| $(d.UOpt) block $(d.ucPtr) .full curM.uc)
  let hvecStepTac ← if isEnc then
      `(tactic| (have ⟨h1, h2⟩ := polyEnc_mergeMessage_pts_polys_le hok; have ⟨h3, h4⟩ := optEncMax_getD_le curM.$fldId; have ⟨hlt_s, _⟩ := mergeMessage_suffix hok; have := decodeKey_length_lt hdk_p; rw [hsub_init] at h1 h2; dsimp only [E] at hvec_cur ⊢; dsimp only [optEncMax] at ⊢; (try simp only [Nat.max_def] at hvec_cur ⊢); (try split_ifs at hvec_cur ⊢) <;> omega))
    else
      `(tactic| (have h1 := polyDec_mergeMessage_pts_le hok; have h3 := optDecMax_getD_le curM.$fldId; have ⟨hlt_s, _⟩ := mergeMessage_suffix hok; have := decodeKey_length_lt hdk_p; rw [hsub_init] at h1; dsimp only [E] at hvec_cur ⊢; dsimp only [optDecMax] at ⊢; (try simp only [Nat.max_def] at hvec_cur ⊢); (try split_ifs at hvec_cur ⊢) <;> omega))
  let callSubTerm ← if isEnc then
      `(term| fun hcanS => hCall_pe $subPtr subInit rest curP curS wt_f
        (by have h1 := decodeVarint_length_lt hdv0; have h2 := decodeKey_length_lt hdk_p; have h3 := E.hbs_max; dsimp only [E] at h1 h3; omega)
        (by have := optEncMax_getD_le curM.$fldId; have := decodeKey_length_lt hdk_p; rw [hsub_init]; dsimp only [E] at hvec_cur ⊢; (try simp only [Nat.max_def] at hvec_cur); (try split_ifs at hvec_cur) <;> omega)
        (by have := optEncMax_getD_le curM.$fldId; have := decodeKey_length_lt hdk_p; rw [hsub_init]; dsimp only [E] at hvec_cur ⊢; (try simp only [Nat.max_def] at hvec_cur); (try split_ifs at hvec_cur) <;> omega)
        hcanS)
    else
      `(term| fun hcanS => hCall_pd $subPtr subInit rest curP curS wt_f
        (by have h1 := decodeVarint_length_lt hdv0; have h2 := decodeKey_length_lt hdk_p; have h3 := E.hbs_max; dsimp only [E] at h1 h3; omega)
        (by have := optDecMax_getD_le curM.$fldId; have := decodeKey_length_lt hdk_p; rw [hsub_init]; dsimp only [E] at hvec_cur ⊢; (try simp only [Nat.max_def] at hvec_cur); (try split_ifs at hvec_cur) <;> omega)
        hcanS)
  let okJumpTac ← if d.k == 0 || d.isDir then `(tactic| (prog_enter; prog_term; try prog_term)) else `(tactic| (prog_enter; prog_steps_block; (try prog_branch_true by decide)))
  let splitTailTac ← if polyOff == 0 then
      `(tactic| ipm update $nonePat by (by simpa only [Nat.zero_add, BitVec.add_zero] using $subNone msgPtr 0 tail ht_p.2))
    else `(tactic| ipm update $nonePat by ($subNone msgPtr $(mkN polyOff) tail ht_p.2))
  let buildFlexTac ← if polyOff == 0 then
      `(tactic| ipm goal apply by (by simpa only [Nat.zero_add, BitVec.add_zero] using $subDef (mode == .canon) block msgPtr 0 (tail.drop $padDrop) (by simpa only [BitVec.add_zero] using ht_p.1) (by simp [ht_p.2])))
    else `(tactic| ipm goal apply by ($subDef (mode == .canon) block msgPtr $(mkN polyOff) (tail.drop $padDrop) ht_p.1 (by simp [ht_p.2])))
  `(tactic| (
    have hcall : ∀ (subInit : $subTy) (hb_m : msgPtr.toNat + $(mkN d.msgSz) ≤ 2 ^ 64), subInit = (curM.$fldId).getD default → (mode = .canon → curM.$fldId = none) → (E.preSlot ∗ ptsToUninit E.errBuf 48 ∗ $subFlex (mode == .canon) block $subPtr subInit ∗ $otherOwn ∗ ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curP curS) ⊢
        E.wp .lengthDelimited $(mkN bCa) (outFldArgs rest0 len (keyVal &&& 7#64)) := by
      intro subInit hb_m hsub_init hsub_can0
      exact ch_outerSubMsg_gen E (fun b p _ u => $subFlex (mode == .canon) b p u) $subOwn $subMf $subSc () 1 (by decide)
        $subSym $(d.ccPoly) $(mkN bCa) $(d.bOP) $(d.bOL) outCarry outFldArgs
        $subPtr $tagLit (keyVal &&& 7#64) wt_f rest0 cur rest len curM curP curS subInit ($otherOwn)
        (fun s' => { curM with $fldId:ident := some s' }) hdv0 hlen_le hcur_le hgt hr_sub hdk_p hwt_tr8.symm
        (fun e he => by dsimp only [E]; subst hsub_init; simp [$(d.mf):term, mergeOptMessage_err he, Bind.bind, Except.bind])
        (fun s' rest' hok => by dsimp only [E]; subst hsub_init; simp [$(d.mf):term, mergeOptMessage_ok hok, Bind.bind, Except.bind])
        (fun hcan f' p s hsc => by
          dsimp only [E] at hcan hsc; have hnone := hsub_can0 hcan; have hinit_eq : subInit = default := (by rw [hsub_init, hnone]; rfl); subst hcan; subst hinit_eq; (try dsimp only at hnone)
          rcases hmc : mergeMsgCanon $subMf $subSc wt_f () default rest 98 with _ | ⟨rf, p0, s0⟩
          · simp [$(d.sc):term, hnone, hmc] at hsc
          · simp [$(d.sc):term, hnone, hmc] at hsc; rcases hsc with ⟨hp0, hs0⟩; cases f'; subst hp0 hs0; exact ⟨rfl, rf, rfl⟩)
        (fun s' => by dsimp only [E]; ipm enter; unfold $(d.Own) $subOpt; (try dsimp only); ipm goal split; { exact hb_m }; ipm frame)
        (fun s' rest' hok => by $hvecStepTac:tactic)
        hloop_eq hb ($callSubTerm)
        (fun sp F P_ok P_err hcs hres hok_k hpush_k => by
          (try dsimp only [E, ChEnv.wp, ChEnv.C, ChEnv.physNeed, ChEnv.slotsNeed, outCarry, outFldArgs, List.cons_append, List.nil_append] at hok_k hpush_k ⊢); clear * - hcs hres hok_k hpush_k keyVal; have hzw := pm_zext64_tr32_and7 keyVal; prog_enter; prog_steps_block; (try rw [hzw]); prog_ext_call hcs with F; { exact Entails.rfl }; intro rets
          rcases hres with hok_r | herr_r
          · refine Entails.trans (hok_r rets) ?_; ipm enter as [pure hr, hp]; subst hr; ipm exit
            prog_steps_block; $okJumpTac:tactic; ipm enter; ipm goal apply by hok_k; ipm frame
          · refine Entails.trans (herr_r rets) ?_; ipm enter as [exists errPtr, [[pure hr, pure hne0], ha8, hp]]; subst hr; ipm exit
            prog_steps_block; prog_branch_true by simp [hne0]
            prog_enter; prog_steps_block; (try dsimp only [Val.encodeLE, Val.asInt, Val.as64])
            ipm enter; ipm goal apply by (hpush_k errPtr _ _ _ _ hne0); ipm frame)
        (fun mErr boxPtr msgStr msgLen fldStr fldLen pa sa e hlin hmm hp hs hpa hsa => hOutPush hlin mErr boxPtr msgStr msgLen fldStr fldLen 1 (by decide) pa sa e hmm hp hs hpa hsa) hih
    rcases hopt : curM.$fldId with _ | v0
    · (try dsimp only [E, ChEnv.wp, ChEnv.C, ChEnv.physNeed, ChEnv.slotsNeed, ChEnv.okState, outCarry, outFldArgs, List.cons_append, List.nil_append] at hcall ⊢); clear * - hcall hopt; ipm enter as [hc16, ha48, hmsg, hcur, hdata, hh]; $openMsg:tactic; rw [hopt]; dsimp only [$subOpt:term]; ipm have [exists tail, [pure ht_p, hniche, htail]] from hyp hsub_o; ipm exit
      prog_enter; prog_steps_block; prog_branch_false by decide
      refine chCtx_elim_bupd_goal (by decide +kernel) fun _ => ?_
      ipm enter; ipm update u0 by (ptsToU64_to_uninit $subPtr vecNoneNicheWord); $splitTailTac:tactic
      ipm exit; prog_enter; prog_steps_block; (try dsimp only [Val.encodeLE, Val.asInt, Val.as64])
      ipm enter; ipm goal apply by (hcall default hb_m (by rw [hopt]; rfl) (fun _ => hopt))
      ipm frame; $buildFlexTac:tactic; ipm frame
    · have hlin := loopU_step_not_canon hgt hdk_p (by (try dsimp only [E]); simp [$(d.sc):term, hopt]) hb
      (try dsimp only [E, ChEnv.wp, ChEnv.C, ChEnv.physNeed, ChEnv.slotsNeed, ChEnv.okState, outCarry, outFldArgs, List.cons_append, List.nil_append] at hcall ⊢)
      clear * - hcall hopt hlin; subst hlin
      ipm enter as [hc16, ha48, hmsg, hcur, hdata, hh]; $openMsg:tactic; rw [hopt]; dsimp only [$subOpt:term]; ipm have [exists cap, [exists R, [pure hcap_r, hcap_p, hR]]] consuming hsub_o by ($subOpen block $subPtr v0)
      ipm exit; prog_enter; prog_steps_block; prog_branch_true by simp [pm_add1_ne0_of_cap hcap_r.1]
      ipm enter; ipm goal apply by (hcall v0 hb_m (by rw [hopt]; rfl) (fun h => nomatch h))
      ipm frame; ipm goal apply by hcap_r.2; ipm frame))
meta def mkInlBaseHelpersTac (d : VarDesc) (fnL2 hints : Lean.Ident) : Lean.MacroM (Lean.TSyntax `tactic) := do
  let errBndTac ← if d.is144 then `(tactic| have herrBnd : (ab 0 + 16#64).toNat + 48 ≤ 2 ^ 64 := add_bnd_v5 (off := 16) (sz := 48) hab0) else `(tactic| have herrBnd : (ab 0).toNat + 48 ≤ 2 ^ 64 := hab0)
  let preSlotT ← if d.is144 then `(term| ptsTo (ab 0) .full (leBytes128 cst16Word)) else `(term| emp)
  let preSlotUT ← if d.is144 then `(term| ptsToUninit (ab 0) 16) else `(term| emp)
  let preToUT ← if d.is144 then `(term| ptsTo_16_to_uninit (ab 0) cst16Word) else `(term| AtomSep.bupd_intro emp)
  let allocaTac ← if d.is144 then `(tactic| (
      ipm enter as [h16, h48]; ipm have h64 consuming [h16, h48] by (Entails.trans (uninit_rejoin_at (ab 0) 16 48 (by decide)) (Entails.of_eq (by rw [show (16 + 48 : Nat) = 64 by decide]))); dsimp only [midAllocaRes, ProofLib.Core.V5.midAllocaResAux, $fnL2:term]; ipm goal split; { exact hab0 }; dsimp only [ProofLib.Core.V5.midAllocaResAux]; ipm frame))
    else `(tactic| (
      ipm enter as [_, h48]; dsimp only [midAllocaRes, ProofLib.Core.V5.midAllocaResAux, $fnL2:term]; ipm goal split; { exact hab0 }; dsimp only [ProofLib.Core.V5.midAllocaResAux]; ipm frame))
  let outCarryT ← match d.k with
    | 4 => `(term| fun (r0 : List (BitVec 8)) (l : BitVec 64) => [.int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 (r0.length - l.toNat)), .int .w64 0xffffffffffffffff#64, .int .w64 1#64])
    | 5 | 6 => `(term| fun (r0 : List (BitVec 8)) (l : BitVec 64) => [.int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 (r0.length - l.toNat)), .int .w64 0xffffffffffffffff#64, .int .w64 1#64, .int .w64 8#64])
    | _ => `(term| fun (r0 : List (BitVec 8)) (l : BitVec 64) => [.int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 (r0.length - l.toNat)), .int .w64 1#64, .int .w64 8#64])
  let outFldT ← if d.k == 0 || d.isDir then `(term| fun r0 l wv => .int .w64 wv :: outCarry r0 l) else `(term| fun r0 l wv => outCarry r0 l ++ [.int .w64 wv])
  let outSkT ← if d.k == 0 || d.isDir then `(term| fun r0 l wv tv => .int .w64 wv :: .int .w64 tv :: outCarry r0 l) else `(term| fun r0 l wv tv => .int .w64 tv :: outCarry r0 l ++ [.int .w64 wv])
  let b7Step ← if d.k == 0 || d.isDir then `(tactic| (prog_enter; prog_steps_block)) else `(tactic| (prog_enter; prog_term; prog_term))
  let b6Post ← if d.k == 0 || d.isDir then `(tactic| prog_steps_block) else `(tactic| prog_term)
  let storePreStep ← if d.isDir then `(tactic| (prog_enter; prog_steps_block)) else `(tactic| (prog_enter; prog_steps_block; (try dsimp only [Val.encodeLE, Val.asInt, Val.as64]); prog_enter; prog_steps_block))
  let outPushUcTac ← if d.k == 4 then `(tactic| (
      have hOutPushUc : ∀ (hlin : mode = .linear) (mErr : $(d.M)) (bp : BitVec 64) (k : Nat) (hk : k + 1 ≤ 3) (pa sa : Nat) (e : DecodeErr) (hmm : mergeMessage E.mf .lengthDelimited msg bs 99 = .error e) (hp : prostErrStepPhys ≤ pa) (hs : prostErrStepSlots ≤ sa) (hpa : E.physAvail - E.physNeed .lengthDelimited ≤ pa - prostErrStepPhys)
          (hsa : E.slotsAvail - E.slotsNeed .lengthDelimited ≤ sa - prostErrStepSlots), (E.preSlot ∗ ptsToUninit E.errBuf 48 ∗ E.errState mErr pa sa ∗ ProstDecodeErrOwn block bp k) ⊢ E.wp .lengthDelimited 53 [.int .w64 bp] := by
        intro hlin mErr bp k hk pa sa e hmm hp hs hpa hsa; let entry : ProstStackEntry := ⟨ext.symAddr 4, 13#64, ext.symAddr 5, 2#64⟩
        have hcs := hCall_ep E.errBuf bp entry k pa sa hlin
        have hret := fun pa' sa' h1 h2 => hErrRetC .lengthDelimited hlin mErr bp (k + 1) hk pa' sa' e hmm h1 h2
        (try dsimp only [E, ChEnv.wp, ChEnv.C, ChEnv.physNeed, ChEnv.slotsNeed, ChEnv.errState] at hcs hret hpa hsa ⊢); clear * - hcs hret hab0 hp hs hpa hsa hk; refine chCtx_elim_bupd_goal (by decide +kernel) fun _ => ?_; ipm enter as [hp0, ha48, [hm, hbp, hsp, hd, hh], herr]
        ipm have [ha8, ha40] consuming ha48 by (Entails.of_eq (uninit_split_8 (ab 0) 48 (by decide) (by decide))); ipm exit; prog_enter; prog_steps_block; (try dsimp only [Val.encodeLE, Val.asInt, Val.as64])
        prog_ext_call hcs with (emp ∗ ptsToUninit (ab 0 + 8#64) 40 ∗ $(d.Own) block msgPtr .full mErr ∗ ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs); { dsimp only [chErrPushV5Spec]; ipm enter; rw [AtomSep.sepConj_assoc]; ipm goal split; { exact ⟨rfl, by omega, hp, hs⟩ }; ipm frame }
        intro rets; dsimp only [chErrPushV5Spec]; ipm enter as [[exists pa', [exists sa', [[pure hr, pure hp', pure hs'], hbox, herr', hh']]], hfr]; subst hr; ipm exit
        prog_steps_block; refine chCtx_elim_bupd_goal (by decide +kernel) fun _ => ?_
        ipm enter; ipm update ha8 by (ptsTo_u64_to_uninit (ab 0) bp)
        ipm goal apply by (hret pa' sa' (by omega) (by omega)) <;> ipm frame <;>
          (ipm goal apply by (Entails.of_eq (uninit_split_8 (ab 0) 48 (by decide) (by decide)).symm) <;> ipm frame)
      have hOutPush : True := trivial))
    else do
      let pushNext := Lean.Syntax.mkNumLit (if d.isDir then "6" else "7")
      let ucTail ← if d.isDir then `(tactic| skip) else `(tactic| (
        have hOutPushUc : ∀ (hlin : mode = .linear) (mErr : $(d.M)) (bp : BitVec 64) (k : Nat) (hk : k + 1 ≤ 3) (pa sa : Nat) (e : DecodeErr) (hmm : mergeMessage E.mf .lengthDelimited msg bs 99 = .error e) (hp : prostErrStepPhys ≤ pa) (hs : prostErrStepSlots ≤ sa)
            (hpa : E.physAvail - E.physNeed .lengthDelimited ≤ pa - prostErrStepPhys) (hsa : E.slotsAvail - E.slotsNeed .lengthDelimited ≤ sa - prostErrStepSlots), (E.preSlot ∗ ptsToUninit E.errBuf 48 ∗ E.errState mErr pa sa ∗ ProstDecodeErrOwn block bp k) ⊢ E.wp .lengthDelimited $(d.bOPU) [.int .w64 bp] := by
          intro hlin mErr bp k hk pa sa e hmm hp hs hpa hsa; have hP := hOutPush hlin mErr bp; (try dsimp only [E, ChEnv.wp, ChEnv.C, ChEnv.physNeed, ChEnv.slotsNeed] at hP ⊢); clear * - hP hlin mErr bp k hk pa sa e hmm hp hs hpa hsa
          ipm enter as [hp0, ha48, hes, herr]; ipm have [ha8, ha40] consuming ha48 by (Entails.of_eq (uninit_split_8 $(d.errBuf) 48 (by decide) (by decide)))
          ipm exit; prog_enter; prog_steps_block; (try dsimp only [Val.encodeLE, Val.asInt, Val.as64])
          ipm enter; ipm goal apply by (hP _ _ _ _ k hk pa sa e hmm hp hs hpa hsa); ipm frame))
      `(tactic| (
        have hOutPush := fun hlin mErr bp ms ml fs fl k (hk : k + 1 ≤ 3) pa sa e hmm (hp : prostErrStepPhys ≤ pa) (hs : prostErrStepSlots ≤ sa)
            (hpa : E.physAvail - E.physNeed .lengthDelimited ≤ pa - prostErrStepPhys) (hsa : E.slotsAvail - E.slotsNeed .lengthDelimited ≤ sa - prostErrStepSlots) =>
          ch_errPush_gen E .lengthDelimited $(d.symPush) $(d.bOP) $pushNext 1 (by decide) (show ProofLib.Core.V5.blockAbsorbsBupd $fnL2 16 $pushNext true = true by decide +kernel)
            (fun bp entry k pa sa hlin => hCall_ep $(d.errBuf) bp entry k pa sa hlin)
            (fun entry bp sp F P_done hcs hPost hCont => by
              (try dsimp only [E, ChEnv.wp, ChEnv.C, ChEnv.physNeed, ChEnv.slotsNeed] at hCont ⊢); clear * - hcs hPost hCont
              prog_enter; prog_ext_call hcs with F; { exact Entails.rfl }; intro rets; refine Entails.trans (hPost rets) ?_
              ipm enter as [pure hr, hbox, hp]; subst hr; ipm exit; prog_steps_block; ipm enter; ipm goal apply by hCont; ipm frame)
            (fun mErr bp k' pa' sa' e hlin hk' hmm _ _ hpa hsa => hErrRetC .lengthDelimited hlin mErr bp k' (by omega) pa' sa' e hmm (by simpa only [Nat.sub_self, Nat.zero_mul, Nat.sub_zero] using hpa) (by simpa only [Nat.sub_self, Nat.zero_mul, Nat.sub_zero] using hsa))
            hlin mErr bp ms ml fs fl k hk pa sa e hmm
            (by simpa only [Nat.sub_self, Nat.zero_mul, Nat.zero_add] using hp) (by simpa only [Nat.sub_self, Nat.zero_mul, Nat.zero_add] using hs)
            (by simpa only [Nat.sub_self, Nat.zero_mul, Nat.sub_zero] using hpa) (by simpa only [Nat.sub_self, Nat.zero_mul, Nat.sub_zero] using hsa)
        $ucTail:tactic))
  let inJoinBr ← if d.k == 1 then `(tactic| prog_branch_true by decide) else `(tactic| prog_branch_false by decide)
  let inlOnlyHelpers ← if d.isDir then `(tactic| skip) else `(tactic| (
      have hErrFromStep : ∀ (wt' : WireType) (sp : V4CallSpec SepProp) (F : SepProp) (P_ret : BitVec 64 → SepProp), ext.calls 1 2 sp → (∀ rets, (sp.post [.int .w64 $(d.errBuf)] rets ∗ F) ⊢ ∃ₛ boxPtr : BitVec 64, ⌜rets = [.int .w64 boxPtr]⌝ ∗ P_ret boxPtr) → (∀ boxPtr, P_ret boxPtr ⊢ E.wp wt' 7 [.int .w64 boxPtr]) → (sp.pre [.int .w64 $(d.errBuf)] ∗ F) ⊢ E.wp wt' 6 [] := by
        intro wt' sp F P_ret hcs hPost hCont; (try dsimp only [E, ChEnv.wp, ChEnv.C, ChEnv.physNeed, ChEnv.slotsNeed] at hCont ⊢); clear * - hcs hPost hCont; prog_enter; prog_steps_block; prog_ext_call hcs with F; { exact Entails.rfl }; intro rets; refine Entails.trans (hPost rets) ?_; ipm enter as [exists boxPtr, [pure hr, hp]]; subst hr; ipm exit
        $b6Post:tactic; ipm enter; ipm goal apply by (hCont boxPtr); ipm frame
      have hErrFrom := fun wt' hlin mErr init hlo hhi hk pa sa e hmm (hp : E.deps.errPhys ≤ pa) (hs : E.deps.errSlots ≤ sa)
          (hpa : E.physAvail - E.physNeed wt' ≤ pa - E.deps.errPhys) (hsa : E.slotsAvail - E.slotsNeed wt' ≤ sa - E.deps.errSlots) =>
        ch_errFrom_gen E wt' 6 7 E.preSlotU 1 (by decide) (fun ib pa sa hlin => hCall_ef $(d.errBuf) ib pa sa hlin) (hErrFromStep wt') (fun mErr bp pa' sa' e hlin hmm _ _ hpa hsa => hErrRet wt' hlin mErr bp 0 (by decide) pa' sa' e hmm (by simpa only [Nat.sub_self, Nat.zero_mul, Nat.sub_zero] using hpa) (by simpa only [Nat.sub_self, Nat.zero_mul, Nat.sub_zero] using hsa))
          hlin mErr init hlo hhi hk pa sa e hmm (by simpa only [Nat.one_mul] using hp) (by simpa only [Nat.one_mul] using hs) (by simpa only [Nat.one_mul] using hpa) (by simpa only [Nat.one_mul] using hsa)
      have hErrFromC := fun wt' hlin mErr init hlo hhi hk pa sa e hmm (hp : E.deps.errPhys ≤ pa) (hs : E.deps.errSlots ≤ sa)
          (hpa : E.physAvail - E.physNeed wt' ≤ pa - E.deps.errPhys) (hsa : E.slotsAvail - E.slotsNeed wt' ≤ sa - E.deps.errSlots) =>
        ch_errFrom_gen E wt' 6 7 E.preSlot 1 (by decide) (fun ib pa sa hlin => hCall_ef $(d.errBuf) ib pa sa hlin) (hErrFromStep wt') (fun mErr bp pa' sa' e hlin hmm _ _ hpa hsa => hErrRetC wt' hlin mErr bp 0 (by decide) pa' sa' e hmm (by simpa only [Nat.sub_self, Nat.zero_mul, Nat.sub_zero] using hpa) (by simpa only [Nat.sub_self, Nat.zero_mul, Nat.sub_zero] using hsa))
          hlin mErr init hlo hhi hk pa sa e hmm (by simpa only [Nat.one_mul] using hp) (by simpa only [Nat.one_mul] using hs) (by simpa only [Nat.one_mul] using hpa) (by simpa only [Nat.one_mul] using hsa)
      have hInFrom := fun hlin mErr init hlo hhi hk pa sa e hmm hp hs hpa hsa =>
        ch_errFrom_gen E .lengthDelimited $(d.bIF) $(d.bOPU) E.preSlot 2 (by decide) (fun ib pa sa hlin => hCall_ef $(d.errBuf) ib pa sa hlin)
          (fun sp F P_ret hcs hPost hCont => by
            (try dsimp only [E, ChEnv.wp, ChEnv.C, ChEnv.physNeed, ChEnv.slotsNeed] at hCont ⊢); clear * - hcs hPost hCont; prog_enter; prog_steps_block; prog_ext_call hcs with F; { exact Entails.rfl }; intro rets; refine Entails.trans (hPost rets) ?_; ipm enter as [exists boxPtr, [pure hr, hp]]; subst hr; ipm exit
            prog_steps_block; ipm enter; ipm goal apply by (hCont boxPtr); ipm frame)
          (fun mErr bp pa' sa' e hlin hmm hp' hs' hpa' hsa' => hOutPushUc hlin mErr bp 0 (by decide) pa' sa' e hmm (by have := E.deps.errPhys_bounds; omega) (by have := E.deps.errSlots_bounds; omega) (by have := E.deps.errPhys_bounds; omega) (by have := E.deps.errSlots_bounds; omega))
          hlin mErr init hlo hhi hk pa sa e hmm hp hs hpa hsa
      have hInStore := fun hlin mErr k hk tBs ht pa sa e hmm hp hs hpa hsa =>
        ch_errStore_gen E .lengthDelimited $(d.bIS) $(d.bOPU) E.preSlot 2 (by decide) (fun ib pa sa hlin => hCall_ef $(d.errBuf) ib pa sa hlin)
          (fun kindVal sp F P_ret P_tail hcs hPre hPost hCont => by
            (try dsimp only [E, ChEnv.wp, ChEnv.C, ChEnv.physNeed, ChEnv.slotsNeed] at hCont ⊢); clear * - hcs hPre hPost hCont; prog_enter; prog_steps_block; (try dsimp only [Val.encodeLE, Val.asInt, Val.as64]); prog_enter; prog_steps_block; refine Entails.trans hPre ?_; prog_ext_call hcs with F; { exact Entails.rfl }
            intro rets; refine Entails.trans (hPost rets) ?_; ipm enter as [exists boxPtr, [pure hr, hp]]; subst hr; ipm exit
            prog_steps_block; ipm enter; ipm goal apply by (hCont boxPtr); ipm frame)
          (fun mErr bp pa' sa' e hlin hmm hp' hs' hpa' hsa' => hOutPushUc hlin mErr bp 0 (by decide) pa' sa' e hmm (by have := E.deps.errPhys_bounds; omega) (by have := E.deps.errSlots_bounds; omega) (by have := E.deps.errPhys_bounds; omega) (by have := E.deps.errSlots_bounds; omega))
          hlin mErr k hk tBs ht pa sa e hmm hp hs hpa hsa
      have hInPush := fun hlin mErr bp ms ml fs fl k (hk : k + 2 ≤ 3) pa sa e hmm (hp : 2 * E.deps.errPhys ≤ pa) (hs : 2 * E.deps.errSlots ≤ sa)
          (hpa : E.physAvail - E.physNeed .lengthDelimited ≤ pa - 2 * E.deps.errPhys) (hsa : E.slotsAvail - E.slotsNeed .lengthDelimited ≤ sa - 2 * E.deps.errSlots) =>
        ch_errPush_gen E .lengthDelimited $(d.symPush) $(d.bIP) $(d.bOPU) 2 (by decide) (show ProofLib.Core.V5.blockAbsorbsBupd $fnL2 16 $(d.bOPU) true = true by decide +kernel)
          (fun bp entry k pa sa hlin => hCall_ep $(d.errBuf) bp entry k pa sa hlin)
          (fun entry bp sp F P_done hcs hPost hCont => by
            (try dsimp only [E, ChEnv.wp, ChEnv.C, ChEnv.physNeed, ChEnv.slotsNeed] at hCont ⊢); clear * - hcs hPost hCont; prog_enter; prog_ext_call hcs with F; { exact Entails.rfl }
            intro rets; refine Entails.trans (hPost rets) ?_
            ipm enter as [pure hr, hbox, hp]; subst hr; ipm exit; prog_steps_block; ipm enter; ipm goal apply by hCont; ipm frame)
          (fun mErr bp k' pa' sa' e hlin hk' hmm hp' hs' hpa' hsa' => hOutPushUc hlin mErr bp k' (by omega) pa' sa' e hmm (by have := E.deps.errPhys_bounds; omega) (by have := E.deps.errSlots_bounds; omega) (by have := E.deps.errPhys_bounds; omega) (by have := E.deps.errSlots_bounds; omega))
          hlin mErr bp ms ml fs fl k hk pa sa e hmm
          (by have := E.deps.errPhys_bounds; omega) (by have := E.deps.errSlots_bounds; omega)
          (by have := E.deps.errPhys_bounds; omega) (by have := E.deps.errSlots_bounds; omega)
      have hInJoinOk : ∀ (r0 : List (BitVec 8)) (l : BitVec 64) (ir0 : List (BitVec 8)) (il : BitVec 64) (P : SepProp), (P ⊢ E.wp .lengthDelimited $(d.bIL) (outCarry r0 l ++ [.int .w64 (BitVec.ofNat 64 (ir0.length - il.toNat))])) → (P ⊢ E.wp .lengthDelimited $(d.bIJ) (outCarry r0 l ++ [.int .w64 (BitVec.ofNat 64 (ir0.length - il.toNat))])) := by
        intro r0 l ir0 il P hnext; (try dsimp only [E, ChEnv.wp, ChEnv.C, ChEnv.physNeed, ChEnv.slotsNeed, outCarry, List.cons_append, List.nil_append] at hnext ⊢); clear * - hnext; prog_enter; prog_steps_block; prog_enter; prog_steps_block; (try $inJoinBr:tactic); exact hnext))
  `(tactic| (
      $errBndTac:tactic
      let E : ChEnv $(d.M) :=
        { onExit := onExit, pl := pl, ctx := ctx, hPers := inferInstance, mode := mode, heap := heap, block := block, deps := deps
          ext := ext, fnL2 := $fnL2, hints := $hints, Own := $(d.Own), mf := $(d.mf), sc := $(d.sc), hpre := $(d.hpre), vecOk := $(d.vecOk)
          msgPtr := msgPtr, bufPtrPtr := bufPtrPtr, slicePtr := slicePtr, dataPtr := dataPtr, dq := dq
          msg := msg, bs := bs, physAvail := physAvail, slotsAvail := slotsAvail, ab := ab
          errBuf := $(d.errBuf), preSlot := $preSlotT, preSlotU := $preSlotUT
          hbs_max := hbs_max, herrBnd := herrBnd, hPreToU := $preToUT
          hAlloca := by $allocaTac:tactic }
      let outCarry : List (BitVec 8) → BitVec 64 → List Val := $outCarryT; let outFldArgs : List (BitVec 8) → BitVec 64 → BitVec 64 → List Val := $outFldT; let outSkipArgs : List (BitVec 8) → BitVec 64 → BitVec 64 → BitVec 64 → List Val := $outSkT
      have hErrRetStep : ∀ (wt' : WireType) (boxPtr : BitVec 64) (P : SepProp), (P ⊢ (E.C wt').post [.int .w64 boxPtr]) → (P ⊢ E.wp wt' $(d.bErrRet) [.int .w64 boxPtr]) := by intro wt' boxPtr P hP; (try dsimp only [E, ChEnv.wp, ChEnv.C, ChEnv.physNeed, ChEnv.slotsNeed] at hP ⊢); clear * - hP; $b7Step:tactic; exact hP
      have hErrRet := fun wt' => ch_errRet_gen E wt' $(d.bErrRet) (hErrRetStep wt')
      have hErrRetC := fun wt' => ch_errRetC_gen E wt' $(d.bErrRet) (show ProofLib.Core.V5.blockAbsorbsBupd $fnL2 16 $(d.bErrRet) true = true by decide +kernel) (hErrRetStep wt')
      have hOk := ch_ok_gen E $(d.bOk) (fun P hP => by (try dsimp only [E, ChEnv.wp, ChEnv.C, ChEnv.physNeed, ChEnv.slotsNeed] at hP ⊢); clear * - hP; prog_enter; prog_steps_block; prog_enter; prog_steps_block; exact hP)
      have hErrStoreStep : ∀ (wt' : WireType) (kindVal : BitVec 64) (sp : V4CallSpec SepProp) (F : SepProp) (P_ret : BitVec 64 → SepProp) (P_tail : SepProp), ext.calls 1 2 sp → ((ptsTo $(d.errBuf) .full (leBytes64 kindVal) ∗ P_tail) ⊢ sp.pre [.int .w64 $(d.errBuf)] ∗ F) →
          (∀ rets, (sp.post [.int .w64 $(d.errBuf)] rets ∗ F) ⊢ ∃ₛ boxPtr : BitVec 64, ⌜rets = [.int .w64 boxPtr]⌝ ∗ P_ret boxPtr) → (∀ boxPtr, P_ret boxPtr ⊢ E.wp wt' $(d.bErrRet) [.int .w64 boxPtr]) → (ptsToUninit $(d.errBuf) 8 ∗ P_tail) ⊢ E.wp wt' $(d.bErrStore) [.int .w64 kindVal] := by
        intro wt' kindVal sp F P_ret P_tail hcs hPre hPost hCont; (try dsimp only [E, ChEnv.wp, ChEnv.C, ChEnv.physNeed, ChEnv.slotsNeed] at hCont ⊢); clear * - hcs hPre hPost hCont
        $storePreStep:tactic; refine Entails.trans hPre ?_; prog_ext_call hcs with F; { exact Entails.rfl }
        intro rets; refine Entails.trans (hPost rets) ?_; ipm enter as [exists boxPtr, [pure hr, hp]]; subst hr; ipm exit
        $b6Post:tactic; ipm enter; ipm goal apply by (hCont boxPtr); ipm frame
      have hErrStore := fun wt' hlin mErr k hk tBs ht pa sa e hmm (hp : E.deps.errPhys ≤ pa) (hs : E.deps.errSlots ≤ sa)
          (hpa : E.physAvail - E.physNeed wt' ≤ pa - E.deps.errPhys) (hsa : E.slotsAvail - E.slotsNeed wt' ≤ sa - E.deps.errSlots) =>
        ch_errStore_gen E wt' $(d.bErrStore) $(d.bErrRet) E.preSlotU 1 (by decide) (fun ib pa sa hlin => hCall_ef $(d.errBuf) ib pa sa hlin) (hErrStoreStep wt')
          (fun mErr bp pa' sa' e hlin hmm _ _ hpa hsa => hErrRet wt' hlin mErr bp 0 (by decide) pa' sa' e hmm (by simpa only [Nat.sub_self, Nat.zero_mul, Nat.sub_zero] using hpa) (by simpa only [Nat.sub_self, Nat.zero_mul, Nat.sub_zero] using hsa))
          hlin mErr k hk tBs ht pa sa e hmm (by simpa only [Nat.one_mul] using hp) (by simpa only [Nat.one_mul] using hs) (by simpa only [Nat.one_mul] using hpa) (by simpa only [Nat.one_mul] using hsa)
      have hErrStoreC := fun wt' hlin mErr k hk tBs ht pa sa e hmm (hp : E.deps.errPhys ≤ pa) (hs : E.deps.errSlots ≤ sa)
          (hpa : E.physAvail - E.physNeed wt' ≤ pa - E.deps.errPhys) (hsa : E.slotsAvail - E.slotsNeed wt' ≤ sa - E.deps.errSlots) =>
        ch_errStore_gen E wt' $(d.bErrStore) $(d.bErrRet) E.preSlot 1 (by decide) (fun ib pa sa hlin => hCall_ef $(d.errBuf) ib pa sa hlin) (hErrStoreStep wt')
          (fun mErr bp pa' sa' e hlin hmm _ _ hpa hsa => hErrRetC wt' hlin mErr bp 0 (by decide) pa' sa' e hmm (by simpa only [Nat.sub_self, Nat.zero_mul, Nat.sub_zero] using hpa) (by simpa only [Nat.sub_self, Nat.zero_mul, Nat.sub_zero] using hsa))
          hlin mErr k hk tBs ht pa sa e hmm (by simpa only [Nat.one_mul] using hp) (by simpa only [Nat.one_mul] using hs) (by simpa only [Nat.one_mul] using hpa) (by simpa only [Nat.one_mul] using hsa)
      $outPushUcTac:tactic; $inlOnlyHelpers:tactic))
meta def mkInlBytesTac (d : VarDesc) (fldIdx tagN vecOff bCall : Nat) (errBrIsNe hasEmptyErr hasMidErr : Bool) (fldName : String) : Lean.MacroM (Lean.TSyntax `tactic) := do
  let mkN (n : Nat) := Lean.Syntax.mkNumLit (toString n); let fldId := Lean.mkIdent (Lean.Name.mkSimple fldName)
  let vecPtr ← if vecOff == 0 then `(term| msgPtr) else `(term| msgPtr + BitVec.ofNat 64 $(mkN vecOff))
  let frCur ← match d.k, fldIdx with
    | 0, _ | 3, _ => `(term| curF) | 1, 0 => `(term| curF.1) | 1, 1 => `(term| curF.2.1)
    | 1, _ => `(term| curF.2.2) | _, 0 => `(term| curF.1) | _, _ => `(term| curF.2)
  let frNext ← match d.k, fldIdx with
    | 0, _ | 3, _ => `(term| false) | 1, 0 => `(term| (false, curF.2.1, curF.2.2))
    | 1, 1 => `(term| (curF.1, false, curF.2.2)) | 1, _ => `(term| (curF.1, curF.2.1, false))
    | _, 0 => `(term| (false, curF.2)) | _, _ => `(term| (curF.1, false))
  let uFlexId ← match d.k with
    | 0 => `(ident| UcEkSentFlexOwn) | 1 => `(ident| UcCt1SentEkRecvFlexOwn)
    | 2 => `(ident| UcHdrSentFlexOwn) | _ => `(ident| UcHdrRecvFlexOwn)
  let uOther ← match d.k, fldIdx with
    | 0, _ | 3, _ => `(term| ⌜msgPtr.toNat + 0x50 ≤ 2 ^ 64⌝ ∗ OptProtoAuthenticatorOwn block (msgPtr + 0x18#64) .full curU.auth ∗ ptsToU64 (msgPtr + 0x48#64) .full curU.epoch)
    | 2, 0 => `(term| ⌜msgPtr.toNat + 0x68 ≤ 2 ^ 64⌝ ∗ MaybeZeroCapByteVecOwn curF.2 block (msgPtr + 0x18#64) curU.dk ∗ OptProtoAuthenticatorOwn block (msgPtr + 0x30#64) .full curU.auth ∗ ptsToU64 (msgPtr + 0x60#64) .full curU.epoch)
    | 2, _ => `(term| ⌜msgPtr.toNat + 0x68 ≤ 2 ^ 64⌝ ∗ MaybeZeroCapByteVecOwn curF.1 block msgPtr curU.ek ∗ OptProtoAuthenticatorOwn block (msgPtr + 0x30#64) .full curU.auth ∗ ptsToU64 (msgPtr + 0x60#64) .full curU.epoch)
    | 1, 0 => `(term| ⌜msgPtr.toNat + 0x80 ≤ 2 ^ 64⌝ ∗ MaybeZeroCapByteVecOwn curF.2.1 block (msgPtr + 0x18#64) curU.ek ∗ MaybeZeroCapByteVecOwn curF.2.2 block (msgPtr + 0x30#64) curU.ct1 ∗ OptProtoAuthenticatorOwn block (msgPtr + 0x48#64) .full curU.auth ∗ ptsToU64 (msgPtr + 0x78#64) .full curU.epoch)
    | 1, 1 => `(term| ⌜msgPtr.toNat + 0x80 ≤ 2 ^ 64⌝ ∗ MaybeZeroCapByteVecOwn curF.1 block msgPtr curU.es ∗ MaybeZeroCapByteVecOwn curF.2.2 block (msgPtr + 0x30#64) curU.ct1 ∗ OptProtoAuthenticatorOwn block (msgPtr + 0x48#64) .full curU.auth ∗ ptsToU64 (msgPtr + 0x78#64) .full curU.epoch)
    | _, _ => `(term| ⌜msgPtr.toNat + 0x80 ≤ 2 ^ 64⌝ ∗ MaybeZeroCapByteVecOwn curF.1 block msgPtr curU.es ∗ MaybeZeroCapByteVecOwn curF.2.1 block (msgPtr + 0x18#64) curU.ek ∗ OptProtoAuthenticatorOwn block (msgPtr + 0x48#64) .full curU.auth ∗ ptsToU64 (msgPtr + 0x78#64) .full curU.epoch)
  let errSteps ← match hasEmptyErr, hasMidErr with
    | false, false => `(tactic| (prog_enter; prog_steps_block))
    | true, false => `(tactic| (prog_enter; prog_term; prog_term; prog_enter; prog_steps_block))
    | false, true => `(tactic| (prog_enter; prog_steps_block; prog_enter; prog_steps_block))
    | true, true => `(tactic| (prog_enter; prog_term; prog_term; prog_enter; prog_steps_block; prog_enter; prog_steps_block))
  let errBr ← if errBrIsNe then `(tactic| prog_branch_true by simp [hne0]) else `(tactic| prog_branch_false by simp [hne0])
  let okBr ← if errBrIsNe then `(tactic| try (prog_branch_false by decide)) else `(tactic| try (prog_branch_true by decide))
  `(tactic| (
    have hb_step := ch_inBytes_gen InE $(d.symBytes) $(mkN bCall) $(d.bIL) $(d.bIP) inCarry (.int .w64 (keyIn &&& 7#64) :: inCarry)
      (BitVec.ofNat 32 $(mkN tagN)) $vecPtr (·.$fldId) (fun u nb => { u with $fldId:ident := nb }) $frCur $frNext ($uOther)
      cur_in rest_in curF curU pa_in sa_in (keyIn &&& 7#64) wt_in hcur_in_le hgt_in hcur_in_sub hr_in_sub_bs hdk_b hwt_tr
      (fun e hm => by dsimp only [InE]; simp [$(d.umf):term, hm, Bind.bind, Except.bind])
      (fun nb r' hm => by dsimp only [InE]; simp [$(d.umf):term, hm, Bind.bind, Except.bind])
      (fun _ f' cp cs hsc => by
        dsimp only [InE] at hsc; simp only [$(d.usc):term] at hsc
        rcases hfr : $frCur with _ | _
        · simp [hfr] at hsc
        · rcases hmb : mergeBytes wt_in rest_in with _ | ⟨nb, r'⟩
          · simp [hfr, hmb, Except.toOption] at hsc
          · simp [hfr, hmb, Except.toOption] at hsc; rcases hsc with ⟨hf', hcp, hcs⟩
            exact ⟨rfl, by first | exact hf' | exact hf'.symm, ⟨nb, r', rfl⟩, hcp.symm, hcs.symm⟩)
      (fun nb => by dsimp only [InE]; ipm enter; unfold $uFlexId; (try dsimp only [MaybeZeroCapByteVecOwn]); (try simp only [Bool.false_eq_true, ↓reduceIte]); ipm frame)
      (fun v' => by dsimp only [InE]; ipm enter; ipm goal apply by ($(d.uToOwn) $frNext block $(d.ucPtr) { curU with $fldId:ident := v' }); unfold $uFlexId; (try dsimp only [MaybeZeroCapByteVecOwn]); (try simp only [Bool.false_eq_true, ↓reduceIte]); ipm frame)
      hloop_in hb_in
      (fun hcanB => hCall_bytes $frCur wt_in $vecPtr curU.$fldId rest_in pa_in sa_in (by have h1 := decodeVarint_length_lt hdv0; dsimp only [InE, E] at h1 hcur_in_le; have := decodeKey_length_lt hdk1; have := decodeVarint_length_lt hdv_in; have := decodeKey_length_lt hdk_b; omega) hcanB)
      (fun sp F P_ok P_err hcs hPre hres hok_k hpush_k => by
        have hjoin := fun P hP => hInJoinOk rest0 len innerRest0 innerLen P hP
        (try dsimp only [InE, E, ChEnv.wp, ChEnv.C, ChEnv.physNeed, ChEnv.slotsNeed, outCarry, inCarry, List.cons_append, List.nil_append] at hres hok_k hpush_k hjoin ⊢)
        clear * - hcs hPre hres hok_k hpush_k hjoin
        prog_enter; prog_steps_block; refine Entails.trans hPre ?_; prog_ext_call hcs with F; { exact Entails.rfl }; intro rets
        rcases hres with hok_r | herr_r
        · refine Entails.trans (hok_r rets) ?_; ipm enter as [pure hr, hp]; subst hr; ipm exit
          prog_steps_block; $okBr:tactic; ipm enter; ipm goal apply by (hjoin _ hok_k); ipm frame
        · refine Entails.trans (herr_r rets) ?_; ipm enter as [exists errPtr, [[pure hr, pure hne0], ha8, hp]]; subst hr; ipm exit; prog_steps_block; $errBr:tactic
          $errSteps:tactic; (try dsimp only [Val.encodeLE, Val.asInt, Val.as64])
          ipm enter; ipm goal apply by (hpush_k errPtr _ _ _ _ hne0); ipm frame)
      (fun uErr bp ms ml fs fl pa1 sa1 e hlin hmm hp hs hpa hsa => hInPush hlin { curM with uc := some uErr } bp ms ml fs fl 0 (by decide) pa1 sa1 e hmm hp hs hpa hsa) hInIH
    dsimp only [ChInEnv.inState, InE, E] at hb_step ⊢; unfold $uFlexId; ipm enter; ipm goal apply by hb_step; ipm frame))
meta def mkInlInFieldHelpersTac (d : VarDesc) : Lean.MacroM (Lean.TSyntax `tactic) := do
  let mkN (n : Nat) := Lean.Syntax.mkNumLit (toString n)
  let inSkipErrBr ← if d.k == 1 then `(tactic| (
      prog_enter; prog_steps_block; prog_branch_false by simp [hne0]
      prog_enter; prog_term; prog_term))
    else `(tactic| (prog_enter; prog_steps_block; prog_branch_true by simp [hne0]))
  let inSkipOkBr ← if d.k == 1 then `(tactic| (prog_enter; prog_steps_block; (try prog_branch_true by decide))) else `(tactic| (prog_enter; prog_steps_block; (try prog_branch_false by decide)))
  let epDvErrBr ← if d.k == 0 || d.k == 2 || d.k == 3 then `(tactic| (
      prog_enter; prog_steps_block; prog_branch_false by simp [hne0]
      prog_enter; prog_term; prog_term))
    else `(tactic| (prog_enter; prog_steps_block; prog_branch_true by simp [hne0]))
  let epStoreBr ← if d.k == 1 then `(tactic| (prog_enter; prog_steps_block; (try prog_branch_true by decide))) else `(tactic| (prog_enter; prog_steps_block; (try prog_branch_false by decide)))
  let uFlexUnfold ← match d.k with
    | 0 => `(ident| UcEkSentFlexOwn) | 1 => `(ident| UcCt1SentEkRecvFlexOwn)
    | 2 => `(ident| UcHdrSentFlexOwn) | 3 => `(ident| UcHdrRecvFlexOwn)
    | _ => pure d.UOwn
  let openUForEp ← match d.k with
    | 0 | 3 => `(tactic| ipm have [pure hu_b, hv0, hau, hep] by (Entails.of_eq (show $(d.UFlex) curF block $(d.ucPtr) curU = _ by unfold $uFlexUnfold; rfl)))
    | 1 => `(tactic| ipm have [pure hu_b, hv0, hv1, hv2, hau, hep] by (Entails.of_eq (show $(d.UFlex) curF block $(d.ucPtr) curU = _ by unfold $uFlexUnfold; rfl)))
    | 2 => `(tactic| ipm have [pure hu_b, hv0, hv1, hau, hep] by (Entails.of_eq (show $(d.UFlex) curF block $(d.ucPtr) curU = _ by unfold $uFlexUnfold; rfl)))
    | _ => `(tactic| ipm have [pure hu_b, hau, hep] by (Entails.of_eq (show $(d.UFlex) curF block $(d.ucPtr) curU = _ by unfold $uFlexUnfold; rfl)))
  let epPtrEq ← if d.k == 5 then `(term| show (msgPtr + 0x28#64) + 0x30#64 = msgPtr + BitVec.ofNat 64 88 by rw [BitVec.add_assoc]; rfl) else if d.k == 6 then `(term| show (msgPtr + 0x38#64) + 0x30#64 = msgPtr + BitVec.ofNat 64 104 by rw [BitVec.add_assoc]; rfl)
                else `(term| rfl)
  let epUninit ← if d.k == 5 || d.k == 6 then
      `(tactic| ipm update uep consuming hep by (Entails.trans (ptsToU64_to_uninit ($(d.ucPtr) + 0x30#64) curU.epoch) (Entails.of_eq (congrArg (fun a => |==> ptsToUninit a 8) ($epPtrEq:term)))))
    else `(tactic| ipm update uep consuming hep by (ptsToU64_to_uninit ($(d.ucPtr) + BitVec.ofNat 64 $(mkN (d.epOff - d.ucOff))) curU.epoch))
  let epRejoin ← if d.k == 5 || d.k == 6 then `(tactic| rw [← ($epPtrEq:term)]) else `(tactic| skip)
  let uAuthOther ← match d.k with
    | 0 => `(term| ⌜msgPtr.toNat + 0x50 ≤ 2 ^ 64⌝ ∗ MaybeZeroCapByteVecOwn curF block msgPtr curU.dk ∗ ptsToU64 (msgPtr + 0x48#64) .full curU.epoch)
    | 1 => `(term| ⌜msgPtr.toNat + 0x80 ≤ 2 ^ 64⌝ ∗ MaybeZeroCapByteVecOwn curF.1 block msgPtr curU.es ∗ MaybeZeroCapByteVecOwn curF.2.1 block (msgPtr + 0x18#64) curU.ek ∗ MaybeZeroCapByteVecOwn curF.2.2 block (msgPtr + 0x30#64) curU.ct1 ∗ ptsToU64 (msgPtr + 0x78#64) .full curU.epoch)
    | 2 => `(term| ⌜msgPtr.toNat + 0x68 ≤ 2 ^ 64⌝ ∗ MaybeZeroCapByteVecOwn curF.1 block msgPtr curU.ek ∗ MaybeZeroCapByteVecOwn curF.2 block (msgPtr + 0x18#64) curU.dk ∗ ptsToU64 (msgPtr + 0x60#64) .full curU.epoch)
    | 3 => `(term| ⌜msgPtr.toNat + 0x50 ≤ 2 ^ 64⌝ ∗ MaybeZeroCapByteVecOwn curF block msgPtr curU.hdr ∗ ptsToU64 (msgPtr + 0x48#64) .full curU.epoch)
    | 4 => `(term| ⌜msgPtr.toNat + 0x38 ≤ 2 ^ 64⌝ ∗ ptsToU64 (msgPtr + 0x30#64) .full curU.epoch)
    | 5 => `(term| ⌜(msgPtr + 0x28#64).toNat + 0x38 ≤ 2 ^ 64⌝ ∗ ptsToU64 ((msgPtr + 0x28#64) + 0x30#64) .full curU.epoch)
    | _ => `(term| ⌜(msgPtr + 0x38#64).toNat + 0x38 ≤ 2 ^ 64⌝ ∗ ptsToU64 ((msgPtr + 0x38#64) + 0x30#64) .full curU.epoch)
  let authSplitTail ← if d.authOff == 0 then
      `(tactic| ipm update [u8, [u10, [u20, u28]]] by (by simpa only [Nat.zero_add, BitVec.add_zero] using tail40_auth_to_uninit_v5 msgPtr 0 tail ht.2))
    else `(tactic| ipm update [u8, [u10, [u20, u28]]] by (tail40_auth_to_uninit_v5 msgPtr $(mkN d.authOff) tail ht.2))
  let authBuildFlex ← if d.authOff == 0 then
      `(tactic| ipm goal apply by (by simpa only [Nat.zero_add, BitVec.add_zero] using authFlexOwn_of_v5_stps_off (mode == .canon) block msgPtr 0 (by simpa only [BitVec.add_zero] using ht.1)))
    else `(tactic| ipm goal apply by (authFlexOwn_of_v5_stps_off (mode == .canon) block msgPtr $(mkN d.authOff) ht.1))
  `(tactic| (
      have hInSkip := fun (cur_in rest_in : List (BitVec 8)) (curF : $(d.F)) (curU : $(d.U)) (pa_in sa_in : Nat) (keyIn : BitVec 64) (wt_in : WireType)
          hcur_in_le hgt_in hcur_in_sub hr_in_sub_bs hdk_in hwt_tr hsc_none hmf_sk_err hmf_sk_ok hloop_in hb_in hInIH =>
        ch_inSkip_gen InE $(d.symSkip) $(d.ccSkip) $(d.bISk) $(d.bIL) $(d.bOPU) inCarry (.int .w64 (keyIn &&& 7#64) :: .int .w64 (BitVec.zeroExtend 64 (keyIn.truncate 32 >>> 3)) :: inCarry) cur_in rest_in curF curU pa_in sa_in (keyIn &&& 7#64) (BitVec.zeroExtend 64 (keyIn.truncate 32 >>> 3)) (keyIn.truncate 32 >>> 3) wt_in
          hcur_in_le hgt_in hcur_in_sub hr_in_sub_bs hdk_in hwt_tr (pm_tr32_zext64_eq _) hsc_none hmf_sk_err hmf_sk_ok hloop_in hb_in
          (fun hlin => hCall_sk wt_in (keyIn.truncate 32 >>> 3) 97 rest_in pa_in sa_in hlin (by decide) (by have h1 := decodeVarint_length_lt hdv0; dsimp only [InE, E] at h1 hcur_in_le; have := decodeKey_length_lt hdk1; have := decodeVarint_length_lt hdv_in; have := decodeKey_length_lt hdk_in; omega))
          (fun sp F P_ok P_err hcs hPre hres hok_k herr_k => by
            (try dsimp only [InE, E, ChEnv.wp, ChEnv.C, ChEnv.physNeed, ChEnv.slotsNeed, outCarry, inCarry, List.cons_append, List.nil_append] at hok_k herr_k ⊢); clear * - hcs hPre hres hok_k herr_k; prog_enter; prog_steps_block; refine Entails.trans hPre ?_; prog_ext_call hcs with F; { exact Entails.rfl }; intro rets
            rcases hres with hok_r | herr_r
            · refine Entails.trans (hok_r rets) ?_; ipm enter as [pure hr, hp]; subst hr; ipm exit
              prog_steps_block; $inSkipOkBr:tactic; ipm enter; ipm goal apply by hok_k; ipm frame
            · refine Entails.trans (herr_r rets) ?_; ipm enter as [exists errPtr, [[pure hr, pure hne0], hp]]; subst hr; ipm exit
              prog_steps_block; $inSkipErrBr:tactic; ipm enter; ipm goal apply by (herr_k errPtr hne0); ipm frame)
          (fun errPtr pa1 sa1 e hlin hmm hp hs hpa hsa => hOutPushUc hlin { curM with uc := some curU } errPtr 0 (by decide) pa1 sa1 e hmm
            (by dsimp only [InE, E] at *; have := deps.errPhys_bounds; omega) (by dsimp only [InE, E] at *; have := deps.errSlots_bounds; omega) (by dsimp only [InE, E] at *; have := deps.errPhys_bounds; omega) (by dsimp only [InE, E] at *; have := deps.errSlots_bounds; omega)) hInIH
      have hInEpoch := fun (cur_in rest_in : List (BitVec 8)) (curF : $(d.F)) (curU : $(d.U)) (pa_in sa_in : Nat) (wtInVal : BitVec 64) (wt_in : WireType)
          hcur_in_le hgt_in hcur_in_sub hr_in_sub_bs hdk_in1 (hwt0 : (wtInVal == 0#64) = true ↔ wt_in = .varint) hloop_in hb_in hInIH =>
        ch_inEpoch_gen InE $(d.bIE) $(d.bIL) $(d.bIP) inCarry (.int .w64 wtInVal :: inCarry) (fun u v => { u with epoch := v }) cur_in rest_in curF curU pa_in sa_in wtInVal wt_in hcur_in_le hgt_in hcur_in_sub hr_in_sub_bs hdk_in1
          (fun wt' hne => by dsimp only [InE]; simp [$(d.umf):term, mergeUint64_ne rest_in hne, Bind.bind, Except.bind])
          (fun e he => by dsimp only [InE]; simp [$(d.umf):term, mergeUint64_err he, Bind.bind, Except.bind])
          (fun v r hv => by dsimp only [InE]; simp [$(d.umf):term, mergeUint64_ok hv, Bind.bind, Except.bind])
          (fun v r hv => by dsimp only [InE]; simp [$(d.usc):term, hv]) hloop_in hb_in
          (fun ib hlin => hCall_ef $(d.errBuf) ib pa_in sa_in hlin)
          (fun hok => hCall_dv rest_in pa_in sa_in (by have h1 := decodeVarint_length_lt hdv0; dsimp only [InE, E] at h1 hcur_in_le; have := decodeKey_length_lt hdk1; have := decodeVarint_length_lt hdv_in; have := decodeKey_length_lt hdk_in1; omega) hok)
          (fun bp ms ml fs fl pa1 sa1 e hlin hmm hp hs hpa hsa => hInPush hlin { curM with uc := some curU } bp ms ml fs fl 0 (by decide) pa1 sa1 e hmm hp hs hpa hsa)
          (fun hne_k heq_k => by
            (try dsimp only [InE, E, ChEnv.wp, ChEnv.C, ChEnv.physNeed, ChEnv.slotsNeed, ChInEnv.inState, outCarry, inCarry, List.cons_append, List.nil_append] at hne_k heq_k ⊢); clear * - hwt0 hne_k heq_k curF; prog_enter; prog_steps_block; split
            · have hwt_ne0 : wt_in ≠ .varint := fun h => bne_iff_ne.mp ‹_› (eq_of_beq (hwt0.mpr h))
              obtain ⟨sp, F, P_ret, hcs, hPre, hPost, hCont⟩ := hne_k hwt_ne0; refine chCtx_elim_bupd_goal (by decide +kernel) fun _ => ?_; ipm enter as [hp0, ha48, huc, hrest, hcur, hd, hh]; ipm update [hbp', hsp'] consuming hcur by (prostSubCursorOwn_forget_slice bufPtrPtr slicePtr dataPtr bs rest_in)
              ipm have [ha8, [ha1a, [ha1b, ha38]]] consuming ha48 by (Entails.of_eq (ch_norm (uninit_48_split_10_w8 $(d.errBuf)))); ipm exit; prog_enter; prog_steps_block; (try dsimp only [Val.encodeLE, Val.asInt])
              refine Entails.trans ?_ (by prog_ext_call hcs with F; { exact Entails.rfl }; intro rets; refine Entails.trans (hPost rets) ?_; ipm enter as [exists bp, [pure hr, ha8, hp]]; subst hr; ipm exit; prog_steps_block; prog_enter; prog_steps_block; (try dsimp only [Val.encodeLE, Val.asInt]); ipm enter; ipm goal apply by (hCont bp _ _ _ _); ipm frame)
              ipm enter; ipm goal apply by (ch_norm (hPre)); ipm frame
              ipm goal apply by (ch_norm (ptsTo_epoch_err10 $(d.errBuf) (wtInVal.truncate 8))); ipm frame
            · have hwt_eq0 : wt_in = .varint := hwt0.mp (bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr ‹_›)); obtain ⟨sp, F, P_err, hcs, hPre, hres, herr_k⟩ := heq_k hwt_eq0; prog_enter; prog_steps_block; refine Entails.trans hPre ?_; prog_ext_call hcs with F; { exact Entails.rfl }; intro rets
              rcases hres with ⟨epVal, rest_ep, hok_r, hcont_k⟩ | herr_r
              · refine Entails.trans (hok_r rets) ?_; ipm enter as [pure hr, hst]; subst hr; ipm exit
                prog_steps_block; refine chCtx_elim_bupd_goal (by decide +kernel) fun _ => ?_
                ipm enter; $openUForEp:tactic; $epUninit:tactic; ipm exit; prog_enter; prog_steps_block; (try dsimp only [Val.encodeLE, Val.asInt, Val.as64]); $epStoreBr:tactic
                ipm enter; ipm goal apply by hcont_k; ipm frame; $epRejoin:tactic; unfold $uFlexUnfold; ipm goal split; { exact hu_b }; ipm frame
              · refine Entails.trans (herr_r rets) ?_; ipm enter as [exists errPtr, [[pure hr, pure hne0], ha8, hp]]; subst hr; ipm exit; prog_steps_block; $epDvErrBr:tactic; prog_enter; prog_steps_block; (try dsimp only [Val.encodeLE, Val.asInt])
                ipm enter; ipm goal apply by (herr_k errPtr _ _ _ _ hne0); ipm frame) hInIH
      have hInAuth : ∀ (cur_in rest_in : List (BitVec 8)) (curF : $(d.F)) (curU : $(d.U)) (pa_in sa_in : Nat) (wtInVal : BitVec 64) (wt_in : WireType), cur_in.length ≤ InE.innerRest0.length → InE.innerRest0.length - InE.innerLen.toNat < cur_in.length → cur_in = InE.innerRest0.drop (InE.innerRest0.length - cur_in.length) →
          rest_in = InE.E.bs.drop (InE.E.bs.length - rest_in.length) → decodeKey cur_in = .ok ((2#32, wt_in), rest_in) → wt_in.toU32.truncate 8 = wtInVal.truncate 8 → mergeLoopBin InE.umf (InE.innerRest0.length - (InE.innerRest0.length - InE.innerLen.toNat)) InE.inM0 InE.innerRest0 (InE.innerRest0.length - InE.innerLen.toNat) 97 =
          mergeLoopBin InE.umf (cur_in.length - (InE.innerRest0.length - InE.innerLen.toNat)) curU cur_in (InE.innerRest0.length - InE.innerLen.toNat) 97 → InnerBudgetU InE.E.mode InE.umf InE.usc InE.E.deps.stepPhys InE.E.deps.stepSlots InE.curP InE.curS InE.inF0 InE.inM0 InE.innerRest0 (InE.innerRest0.length - InE.innerLen.toNat) 97 curF curU cur_in pa_in sa_in →
          InE.InnerIH $(d.bIL) inCarry cur_in → InE.inState curF curU rest_in pa_in sa_in ⊢ E.wp .lengthDelimited $(d.bAE) (.int .w64 wtInVal :: inCarry) := by
        intro cur_in rest_in curF curU pa_in sa_in wtInVal wt_in hcur_in_le hgt_in hcur_in_sub hr_in_sub_bs hdk_in2 hwt_tr hloop_in hb_in hInIH
        have hcall_a : ∀ (aInit : ProtoAuthenticator), aInit = curU.auth.getD default → (mode = .canon → curU.auth = none) → (E.preSlot ∗ ptsToUninit E.errBuf 48 ∗ AuthFlexOwn (mode == .canon, mode == .canon) block $(d.authPtr) aInit ∗ ($uAuthOther) ∗ InE.restOwn curM ∗ ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest_in ∗ ptsTo dataPtr dq bs ∗ heap pa_in sa_in) ⊢
            E.wp .lengthDelimited $(d.bAC) (.int .w64 wtInVal :: inCarry) := by
          intro aInit ha_init hcan_none; exact ch_inAuth_gen InE $(d.symAuth) $(d.ccAuth) $(d.bAC) $(d.bIL) $(d.bIP) inCarry (.int .w64 wtInVal :: inCarry)
            $(d.authPtr) (·.auth) (fun u a' => { u with auth := some a' }) cur_in rest_in curF curU pa_in sa_in wtInVal wt_in aInit ($uAuthOther)
            hcur_in_le hgt_in hcur_in_sub hr_in_sub_bs hdk_in2 hwt_tr ha_init hcan_none
            (fun e hm => by dsimp only [InE]; subst ha_init; simp [$(d.umf):term, mergeOptMessage_err hm, Bind.bind, Except.bind])
            (fun a' r' hm => by dsimp only [InE]; subst ha_init; simp [$(d.umf):term, mergeOptMessage_ok hm, Bind.bind, Except.bind])
            (fun hc f' cp cs hsc => by
              dsimp only [InE] at hc hsc; have hnone := hcan_none hc; have hdef : aInit = default := (by rw [ha_init, hnone]; rfl); subst hdef; simp only [$(d.usc):term, hnone] at hsc; cases hmc : mergeMsgCanon ProtoAuthenticator.mergeField authStepCanon wt_in (true, true) default rest_in 97 with
              | none => simp [hmc] at hsc | some t => simp only [hmc] at hsc; cases hsc; exact ⟨rfl, t.1, rfl⟩)
            (fun a' => by dsimp only [InE]; ipm enter; unfold $uFlexUnfold OptProtoAuthenticatorOwn; (try dsimp only); ipm frame)
            (fun a' => by dsimp only [InE]; ipm enter; ipm goal apply by ($(d.uToOwn) curF block $(d.ucPtr) { curU with auth := some a' }); unfold $uFlexUnfold OptProtoAuthenticatorOwn; (try dsimp only); ipm frame)
            hloop_in hb_in
            (fun hcanA => hCall_auth $(d.authPtr) (mode == .canon, mode == .canon) aInit rest_in pa_in sa_in wt_in (by have h1 := decodeVarint_length_lt hdv0; dsimp only [InE, E] at h1 hcur_in_le; have := decodeKey_length_lt hdk1; have := decodeVarint_length_lt hdv_in; have := decodeKey_length_lt hdk_in2; omega)
              (fun hc => by have h := hcanA hc; simpa only [hc, beq_self_eq_true] using h))
            (fun sp F P_ok P_err hcs hPre hres hok_k hpush_k => by
              have hjoin := fun P hP => hInJoinOk rest0 len innerRest0 innerLen P hP
              (try dsimp only [InE, E, ChEnv.wp, ChEnv.C, ChEnv.physNeed, ChEnv.slotsNeed, outCarry, inCarry, List.cons_append, List.nil_append] at hres hok_k hpush_k hjoin ⊢)
              clear * - hcs hPre hres hok_k hpush_k hjoin
              prog_enter; prog_steps_block; refine Entails.trans hPre ?_; prog_ext_call hcs with F; { exact Entails.rfl }; intro rets
              rcases hres with hok_r | herr_r
              · refine Entails.trans (hok_r rets) ?_; ipm enter as [pure hr, hp]; subst hr; ipm exit
                prog_steps_block; (try prog_branch_true by decide); ipm enter; ipm goal apply by (hjoin _ hok_k); ipm frame
              · refine Entails.trans (herr_r rets) ?_; ipm enter as [exists errPtr, [[pure hr, pure hne0], ha8, hp]]; subst hr; ipm exit
                prog_steps_block; prog_branch_false by simp [hne0]
                prog_enter; prog_term; prog_term; prog_enter; prog_steps_block; (try dsimp only [Val.encodeLE, Val.asInt, Val.as64])
                ipm enter; ipm goal apply by (hpush_k errPtr _ _ _ _ hne0); ipm frame)
            (fun uErr bp ms ml fs fl pa1 sa1 e hlin hmm hp hs hpa hsa => hInPush hlin { curM with uc := some uErr } bp ms ml fs fl 1 (by decide) pa1 sa1 e hmm hp hs hpa hsa) hInIH
        rcases hopt : curU.auth with _ | a0
        · (try dsimp only [InE, E, ChEnv.wp, ChEnv.C, ChEnv.physNeed, ChEnv.slotsNeed, ChInEnv.inState, outCarry, inCarry, List.cons_append, List.nil_append] at hcall_a ⊢); clear * - hcall_a hopt curF curU; ipm enter; $openUForEp:tactic; rw [hopt]; dsimp only [OptProtoAuthenticatorOwn]; ipm have [exists tail, [pure ht, h0, htl]] from hyp hau; ipm exit
          prog_enter; prog_steps_block; prog_branch_false by decide
          refine chCtx_elim_bupd_goal (by decide +kernel) fun _ => ?_
          ipm enter; ipm update u0 by (ptsToU64_to_uninit $(d.authPtr) vecNoneNicheWord); $authSplitTail:tactic
          ipm exit; prog_enter; prog_steps_block; (try dsimp only [Val.encodeLE, Val.asInt])
          ipm enter; ipm goal apply by (hcall_a default (by rw [hopt]; rfl) (fun _ => hopt)); ipm frame
          ipm goal split; { $authBuildFlex:tactic; ipm frame }; exact hu_b
        · have hlin := innerBudgetU_step_not_canon hgt_in hdk_in2 (by dsimp only [InE]; simp [$(d.usc):term, hopt]) hb_in
          (try dsimp only [InE, E, ChEnv.wp, ChEnv.C, ChEnv.physNeed, ChEnv.slotsNeed, ChInEnv.inState, outCarry, inCarry, List.cons_append, List.nil_append] at hcall_a ⊢)
          clear * - hcall_a hopt hlin curF curU; subst hlin
          ipm enter; $openUForEp:tactic; rw [hopt]; dsimp only [OptProtoAuthenticatorOwn]; ipm have [exists cap, [exists R, [pure hcap_r, h0, hR]]] consuming hau by (protoAuth_open_cap block $(d.authPtr) a0); ipm exit
          prog_enter; prog_steps_block; prog_branch_true by simp [pm_add1_ne0_of_cap hcap_r.1]
          ipm enter; ipm goal apply by (hcall_a a0 (by rw [hopt]; rfl) (fun hc => nomatch hc)); ipm frame
          ipm goal split; { ipm goal apply by hcap_r.2; ipm frame }
          exact hu_b))
meta def mkInlInnerLoopTac (d : VarDesc) : Lean.MacroM (Lean.TSyntax `tactic) := do
  let preSlotT ← if d.is144 then `(term| ptsTo (ab 0) .full (leBytes128 cst16Word)) else `(term| emp)
  let mkSk (nes : List Lean.Ident) : Lean.MacroM (Lean.TSyntax `tactic) := do
    let arr ← nes.toArray.mapM fun x => `(Lean.Parser.Tactic.simpLemma| $x:ident)
    `(tactic| exact hInSkip cur_in rest_in curF curU pa_in sa_in keyIn wt_in hcur_in_le hgt_in hcur_in_sub hr_in_sub_bs hdk_in hwt_tr
      (by dsimp only [InE]; simp [$(d.usc):term, beq_iff_eq, $arr,*])
      (fun e he => by dsimp only [InE]; simp [$(d.umf):term, beq_iff_eq, $arr,*, he, Bind.bind, Except.bind, Functor.map, Except.map])
      (fun r' hr => by dsimp only [InE]; simp [$(d.umf):term, beq_iff_eq, $arr,*, hr, Bind.bind, Except.bind, Functor.map, Except.map]) hloop_in hb_in hInIH)
  let ht1Ne ← `(ident| ht1_ne); let ht2Ne ← `(ident| ht2_ne); let ht3Ne ← `(ident| ht3_ne)
  let ht4Ne ← `(ident| ht4_ne); let ht5Ne ← `(ident| ht5_ne)
  let callEp ← `(tactic| exact hInEpoch cur_in rest_in curF curU pa_in sa_in (keyIn &&& 7#64) wt_in hcur_in_le hgt_in hcur_in_sub hr_in_sub_bs (by rwa [← ht1_eq]) hwt0 hloop_in hb_in hInIH)
  let callAu ← `(tactic| exact hInAuth cur_in rest_in curF curU pa_in sa_in (keyIn &&& 7#64) wt_in hcur_in_le hgt_in hcur_in_sub hr_in_sub_bs (by rwa [← ht2_eq]) hwt_tr hloop_in hb_in hInIH)
  let dispTac ← match d.k with
    | 0 | 3 => do
      let b1 ← if d.k == 0 then mkInlBytesTac d 0 3 0 36 true false false "dk" else mkInlBytesTac d 0 3 0 31 true false false "hdr"
      let sk ← mkSk [ht1Ne, ht2Ne, ht3Ne]
      `(tactic| (
        prog_enter; prog_steps_block; split
        · ch_tag_eq ht1_eq keyIn 1#32; $callEp:tactic
        · ch_tag_ne $ht1Ne:ident keyIn 1#32; prog_enter; prog_steps_block; split
          · ch_tag_eq ht2_eq keyIn 2#32; $callAu:tactic
          · ch_tag_ne $ht2Ne:ident keyIn 2#32; prog_enter; prog_steps_block; split
            · ch_tag_eq ht3_eq keyIn 3#32; have hdk_b : decodeKey cur_in = .ok ((BitVec.ofNat 32 3, wt_in), rest_in) := (by rwa [← ht3_eq]); $b1:tactic
            · ch_tag_ne $ht3Ne:ident keyIn 3#32; $sk:tactic))
    | 1 => do
      let b1 ← mkInlBytesTac d 0 3 0 47 false true true "es"; let b2 ← mkInlBytesTac d 1 4 24 49 false true true "ek"; let b3 ← mkInlBytesTac d 2 5 48 39 false true false "ct1"; let sk ← mkSk [ht1Ne, ht2Ne, ht3Ne, ht4Ne, ht5Ne]
      `(tactic| (
        prog_enter; prog_steps_block; split
        · have hle2 : ((keyIn.truncate 32) >>> 3).toNat ≤ 2 := (by have h := ‹_›; (try rw [pm_tr32_zext64_eq] at h); exact pm_tag_sle_2_le keyIn hhi0 h); have $ht3Ne:ident : (keyIn.truncate 32) >>> 3 ≠ 3#32 := (by intro h; rw [h] at hle2; simp at hle2); have $ht4Ne:ident : (keyIn.truncate 32) >>> 3 ≠ 4#32 := by intro h; rw [h] at hle2; simp at hle2
          have $ht5Ne:ident : (keyIn.truncate 32) >>> 3 ≠ 5#32 := (by intro h; rw [h] at hle2; simp at hle2); prog_enter; prog_steps_block; split
          · ch_tag_eq ht1_eq keyIn 1#32; $callEp:tactic
          · ch_tag_ne $ht1Ne:ident keyIn 1#32
            have ht2_eq : (keyIn.truncate 32) >>> 3 = 2#32 := by
              apply BitVec.eq_of_toNat_eq
              have h0 : ((keyIn.truncate 32) >>> 3).toNat ≠ 0 := fun h => htag_ne0 (BitVec.eq_of_toNat_eq h)
              have h1 : ((keyIn.truncate 32) >>> 3).toNat ≠ 1 := fun h => ($ht1Ne) (BitVec.eq_of_toNat_eq h)
              simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
            prog_enter; prog_steps_block; (try prog_branch_false by simp [ht2_eq])
            $callAu:tactic
        · have hgt2 : 2 < ((keyIn.truncate 32) >>> 3).toNat := (by have h := Bool.eq_false_iff.mpr ‹¬ (_ = true)›; (try rw [pm_tr32_zext64_eq] at h); exact pm_tag_not_sle_2_gt keyIn hhi0 h); have $ht1Ne:ident : (keyIn.truncate 32) >>> 3 ≠ 1#32 := by intro h; rw [h] at hgt2; simp at hgt2
          have $ht2Ne:ident : (keyIn.truncate 32) >>> 3 ≠ 2#32 := (by intro h; rw [h] at hgt2; simp at hgt2); prog_enter; prog_steps_block; split
          · ch_tag_eq ht3_eq keyIn 3#32; have hdk_b : decodeKey cur_in = .ok ((BitVec.ofNat 32 3, wt_in), rest_in) := (by rwa [← ht3_eq]); $b1:tactic
          · ch_tag_ne $ht3Ne:ident keyIn 3#32; prog_enter; prog_steps_block; split
            · ch_tag_eq ht4_eq keyIn 4#32; have hdk_b : decodeKey cur_in = .ok ((BitVec.ofNat 32 4, wt_in), rest_in) := (by rwa [← ht4_eq]); $b2:tactic
            · ch_tag_ne $ht4Ne:ident keyIn 4#32; prog_enter; prog_steps_block; split
              · ch_tag_neb $ht5Ne:ident keyIn 5#32; $sk:tactic
              · ch_tag_eqb ht5_eq keyIn 5#32; have hdk_b : decodeKey cur_in = .ok ((BitVec.ofNat 32 5, wt_in), rest_in) := (by rwa [← ht5_eq]); $b3:tactic))
    | 2 => do
      let b1 ← mkInlBytesTac d 0 3 0 31 true false true "ek"; let b2 ← mkInlBytesTac d 1 4 24 48 false true true "dk"; let sk ← mkSk [ht1Ne, ht2Ne, ht3Ne, ht4Ne]
      `(tactic| (
        prog_enter; prog_steps_block; split
        · have hgt2 : 2 < ((keyIn.truncate 32) >>> 3).toNat := (by have h := ‹_›; (try rw [pm_tr32_zext64_eq] at h); exact pm_tag_sgt_2_gt keyIn hhi0 h); have $ht1Ne:ident : (keyIn.truncate 32) >>> 3 ≠ 1#32 := (by intro h; rw [h] at hgt2; simp at hgt2); have $ht2Ne:ident : (keyIn.truncate 32) >>> 3 ≠ 2#32 := by intro h; rw [h] at hgt2; simp at hgt2
          prog_enter; prog_steps_block; split
          · ch_tag_eq ht3_eq keyIn 3#32; have hdk_b : decodeKey cur_in = .ok ((BitVec.ofNat 32 3, wt_in), rest_in) := (by rwa [← ht3_eq]); $b1:tactic
          · ch_tag_ne $ht3Ne:ident keyIn 3#32; prog_enter; prog_steps_block; split
            · ch_tag_neb $ht4Ne:ident keyIn 4#32; $sk:tactic
            · ch_tag_eqb ht4_eq keyIn 4#32; have hdk_b : decodeKey cur_in = .ok ((BitVec.ofNat 32 4, wt_in), rest_in) := (by rwa [← ht4_eq]); $b2:tactic
        · have hle2 : ((keyIn.truncate 32) >>> 3).toNat ≤ 2 := (by have h := Bool.eq_false_iff.mpr ‹¬ (_ = true)›; (try rw [pm_tr32_zext64_eq] at h); exact pm_tag_not_sgt_2_le keyIn hhi0 h); have $ht3Ne:ident : (keyIn.truncate 32) >>> 3 ≠ 3#32 := by intro h; rw [h] at hle2; simp at hle2
          have $ht4Ne:ident : (keyIn.truncate 32) >>> 3 ≠ 4#32 := (by intro h; rw [h] at hle2; simp at hle2); prog_enter; prog_steps_block; split
          · ch_tag_eq ht1_eq keyIn 1#32; $callEp:tactic
          · ch_tag_ne $ht1Ne:ident keyIn 1#32
            have ht2_eq : (keyIn.truncate 32) >>> 3 = 2#32 := by
              apply BitVec.eq_of_toNat_eq
              have h0 : ((keyIn.truncate 32) >>> 3).toNat ≠ 0 := fun h => htag_ne0 (BitVec.eq_of_toNat_eq h)
              have h1 : ((keyIn.truncate 32) >>> 3).toNat ≠ 1 := fun h => ($ht1Ne) (BitVec.eq_of_toNat_eq h)
              simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
            prog_enter; prog_steps_block; (try prog_branch_false by simp [ht2_eq])
            $callAu:tactic))
    | _ => do
      let sk ← mkSk [ht1Ne, ht2Ne]
      `(tactic| (
        prog_enter; prog_steps_block; split
        · ch_tag_eq ht1_eq keyIn 1#32; $callEp:tactic
        · ch_tag_ne $ht1Ne:ident keyIn 1#32; prog_enter; prog_steps_block; split
          · ch_tag_neb $ht2Ne:ident keyIn 2#32; $sk:tactic
          · ch_tag_eqb ht2_eq keyIn 2#32; $callAu:tactic))
  let hvecUc ← if d.k == 4 then `(term| fun _ _ _ => trivial) else `(term| fun _ _ hlt => by dsimp only [InE, E] at hvec_cur hlt ⊢; omega)
  let fieldHelpers ← mkInlInFieldHelpersTac d
  `(tactic| (
      $fieldHelpers:tactic; exact ch_innerLoop_gen InE $(d.bOL) $(d.bIL) $(d.bIS) $(d.bInDv) outCarry inCarry ($hvecUc) hout_ok hcan_sc hih
        (fun curU pa_in sa_in hlin k hk tBs ht e hmm hp hs hpa hsa => hInStore hlin { curM with uc := some curU } k hk tBs ht pa_in sa_in e hmm hp hs hpa hsa)
        (fun curF curU cur_in pa_in sa_in hlt64 hlim64 hok_k herr_k hdv_k => by
          have hpack_e := fun (u : $(d.U)) (f : $(d.F)) => InE.packErr f u pa_in sa_in
          have hpack_o := fun (u : $(d.U)) (f : $(d.F)) => Entails.trans (AtomSep.sepConj_mono_left _ (InE.uToOwn f block $(d.ucPtr) u)) (InE.hPack curM u)
          (try dsimp only [InE, E, ChEnv.wp, ChEnv.C, ChEnv.physNeed, ChEnv.slotsNeed, ChEnv.okState, ChEnv.errState, ChInEnv.inState, outCarry, inCarry, List.cons_append, List.nil_append] at hok_k herr_k hdv_k hpack_e hpack_o ⊢); clear * - hlt64 hlim64 hok_k herr_k hdv_k hpack_e hpack_o curF curU; ipm enter as [hp0, ha48, huc, hrest, hcur, hd, hh]
          ipm have [pure hcb, hbp, hsp, hlp] consuming hcur by (subCursor_expose_v5 bufPtrPtr slicePtr dataPtr bs cur_in); ipm exit; prog_enter; prog_steps_block
          suffices hre : ($preSlotT ∗ ptsToUninit $(d.errBuf) 48 ∗ $(d.UFlex) curF block $(d.ucPtr) curU ∗ $(d.restOwn) curM ∗ ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur_in ∗ ptsTo dataPtr dq bs ∗ heap pa_in sa_in) ⊢ _ by
            (try dsimp only at hre); ipm enter; ipm goal apply by hre; ipm frame
            ipm goal apply by (subCursor_reclose_v5 bufPtrPtr slicePtr dataPtr bs cur_in hcb.1 hcb.2.1 hcb.2.2.1 hcb.2.2.2.1 hcb.2.2.2.2.1 hcb.2.2.2.2.2); ipm frame
          (try dsimp only); split
          · have hle := pm_le_of_ule hlt64 hlim64 ‹_›; prog_enter; prog_term; prog_term; split
            · have heq := pm_eq_of_beq64 hlt64 hlim64 ‹_›; prog_enter; prog_term; prog_term; ipm enter as [hp0, ha48, huc, hrest, hcur, hd, hh]; ipm have hm consuming [huc, hrest] by (hpack_o curU curF); ipm goal apply by (hok_k heq); ipm frame
            · have hne := pm_ne_of_not_beq64 hlt64 hlim64 (Bool.eq_false_iff.mpr ‹_›); prog_enter; prog_steps_block; refine wpBlockTerm_args_eq (args2 := [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 8)]) (by decide +kernel) ?_; refine chCtx_elim_bupd_goal (by decide +kernel) fun _ => ?_; ipm enter as [hp0, ha48, huc, hrest, hcur, hd, hh]
              ipm update [hbp', hsp'] consuming hcur by (prostSubCursorOwn_forget_slice bufPtrPtr slicePtr dataPtr bs cur_in); ipm have [ha8, ha40] consuming ha48 by (Entails.of_eq (uninit_split_8 $(d.errBuf) 48 (by decide) (by decide))); ipm have hes consuming [huc, hrest, hbp', hsp', hd, hh] by (hpack_e curU curF)
              ipm goal apply by (herr_k hle hne); ipm frame <;> (ipm goal apply by (ptsTo_nil_intro _) <;> ipm frame)
          · exact hdv_k (pm_gt_of_not_ule hlt64 hlim64 (Bool.eq_false_iff.mpr ‹_›)))
        (fun curF curU cur_in pa_in sa_in hcur_in_le hgt_in hcur_in_sub hcur_in_sub_bs hloop_in hb_in hInIH =>
          ch_inDk_gen InE $(d.bInDv) $(d.bIS) $(d.bOPU) inCarry (fun keyIn _ => E.wp .lengthDelimited $(d.bInDisp) (.int .w64 (keyIn &&& 7#64) :: .int .w64 (BitVec.zeroExtend 64 ((keyIn.truncate 32) >>> 3)) :: inCarry)) cur_in curF curU pa_in sa_in hcur_in_le hgt_in hcur_in_sub_bs hloop_in hb_in
            (fun hok => hCall_dv cur_in pa_in sa_in (by have h1 := decodeVarint_length_lt hdv0; dsimp only [InE, E] at h1 hcur_in_le; have := decodeKey_length_lt hdk1; have := decodeVarint_length_lt hdv_in; omega) hok)
            (fun hlin k hk tBs ht e hmm hp hs hpa hsa => hInStore hlin { curM with uc := some curU } k hk tBs ht pa_in sa_in e hmm hp hs hpa hsa)
            (fun errPtr pa1 sa1 e hlin hmm hp hs hpa hsa => hOutPushUc hlin { curM with uc := some curU } errPtr 0 (by decide) pa1 sa1 e hmm
              (by dsimp only [InE, E] at *; have := deps.errPhys_bounds; omega) (by dsimp only [InE, E] at *; have := deps.errSlots_bounds; omega) (by dsimp only [InE, E] at *; have := deps.errPhys_bounds; omega) (by dsimp only [InE, E] at *; have := deps.errSlots_bounds; omega))
            (fun sp F P_err hcs hPre hres herr_k => by
              have hpack_m : ($(d.UFlex) curF block $(d.ucPtr) curU ∗ $(d.restOwn) curM) ⊢ $(d.Own) block msgPtr .full { curM with uc := some curU } := Entails.trans (AtomSep.sepConj_mono_left _ (InE.uToOwn curF block $(d.ucPtr) curU)) (InE.hPack curM curU)
              (try dsimp only [InE, E, ChEnv.wp, ChEnv.C, ChEnv.physNeed, ChEnv.slotsNeed, ChEnv.errState, ChInEnv.inState, outCarry, inCarry, List.cons_append, List.nil_append] at hres herr_k hpack_m ⊢); clear * - hcs hPre hres herr_k hpack_m; prog_enter; prog_steps_block; refine Entails.trans hPre ?_; prog_ext_call hcs with F; { exact Entails.rfl }; intro rets
              rcases hres with herr_r | ⟨keyIn, rest_in, hok_r, hhi_k, hbw_k, ht0_k, hdisp_k⟩
              · refine Entails.trans (herr_r rets) ?_; ipm enter as [exists errPtr, [pure hr, hp]]; subst hr; ipm exit
                prog_steps_block; ipm enter; ipm goal apply by (herr_k errPtr); ipm frame
              · refine Entails.trans (hok_r rets) ?_; ipm enter as [pure hr, hp]; subst hr; ipm exit; prog_steps_block; prog_enter; prog_steps_block; split
                · have hhi_ne : keyIn >>> 32 ≠ 0#64 := bne_iff_ne.mp ‹_›; refine chCtx_elim_bupd_goal (by decide +kernel) fun _ => ?_; ipm enter; ipm update [hbp', hsp'] by (prostSubCursorOwn_forget_slice bufPtrPtr slicePtr dataPtr bs rest_in); ipm have [ha8, [ha8b, ha32]] by (Entails.of_eq (ch_norm (uninit_48_for_err16 $(d.errBuf))))
                  ipm exit; prog_enter; prog_steps_block; (try dsimp only [Val.encodeLE, Val.asInt, Val.as64]); refine wpBlockTerm_args_eq (args2 := [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 4)]) (by decide +kernel) ?_
                  ipm enter; ipm goal apply by (ch_norm (hhi_k hhi_ne)); ipm frame; ipm goal apply by hpack_m; ipm frame
                · have hhi0 : keyIn >>> 32 = 0#64 := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr ‹_›); prog_enter; prog_steps_block; split
                  · have hge6 : 6 ≤ (keyIn &&& 7#64).toNat := (by have h := ‹BitVec.ule 6#64 (keyIn &&& 7#64) = true›; simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_true_eq] at h; exact h); refine chCtx_elim_bupd_goal (by decide +kernel) fun _ => ?_; ipm enter; ipm update [hbp', hsp'] by (prostSubCursorOwn_forget_slice bufPtrPtr slicePtr dataPtr bs rest_in)
                    ipm have [ha8, [ha8b, ha32]] by (Entails.of_eq (ch_norm (uninit_48_for_err16 $(d.errBuf)))); ipm exit; prog_enter; prog_steps_block; (try dsimp only [Val.encodeLE, Val.asInt, Val.as64]); refine wpBlockTerm_args_eq (args2 := [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 3)]) (by decide +kernel) ?_
                    ipm enter; ipm goal apply by (ch_norm (hbw_k hhi0 hge6)); ipm frame; ipm goal apply by hpack_m; ipm frame
                  · have hwt_lt : (keyIn &&& 7#64).toNat < 6 := (by have h := Bool.eq_false_iff.mpr ‹¬ BitVec.ule 6#64 (keyIn &&& 7#64) = true›; simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_false_iff_not] at h; omega); prog_enter; prog_steps_block; split
                    · have ht0 : (keyIn.truncate 32) >>> 3 = 0#32 := eq_of_beq ‹_›; refine chCtx_elim_bupd_goal (by decide +kernel) fun _ => ?_; ipm enter; ipm update [hbp', hsp'] by (prostSubCursorOwn_forget_slice bufPtrPtr slicePtr dataPtr bs rest_in); ipm have [ha8, ha40] by (Entails.of_eq (uninit_split_8 $(d.errBuf) 48 (by decide) (by decide)))
                      ipm exit; prog_enter; prog_steps_block; refine wpBlockTerm_args_eq (args2 := [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 5)]) (by decide +kernel) ?_
                      ipm enter; ipm goal apply by (ht0_k hhi0 hwt_lt ht0); ipm frame
                      ipm goal split left []; { ipm goal apply by (ptsTo_nil_intro _) <;> ipm frame }; ipm goal apply by hpack_m; ipm frame
                    · ipm enter; ipm goal apply by (hdisp_k hhi0 hwt_lt (fun h0 => ‹¬ (_ = true)› (by rw [h0]; decide))); ipm frame)
            (fun keyIn wt_in rest_in hdv_k hhi0 hwt_lt htag_ne0 hwt_tr hwt0 hdk_in hr_in_sub_bs => by (try dsimp only [InE, E, ChEnv.wp, ChEnv.C, ChEnv.physNeed, ChEnv.slotsNeed, outCarry, inCarry, List.cons_append, List.nil_append]); $dispTac:tactic))
        innerRest0.length inF0 inM0 innerRest0 curP curS (Nat.le_refl _) (Nat.le_refl _) (by dsimp only [InE]; simp) hr_in_bs rfl hb_in0))
meta def mkInlTag1Tac (d : VarDesc) : Lean.MacroM (Lean.TSyntax `tactic) := do
  let mkN (n : Nat) := Lean.Syntax.mkNumLit (toString n)
  let preSlotT ← if d.is144 then `(term| ptsTo (ab 0) .full (leBytes128 cst16Word)) else `(term| emp)
  let hpackBody ← if d.k == 4 then `(tactic| (dsimp only [E]; ipm enter; unfold $(d.Own) $(d.UOpt); (try dsimp only); ipm frame)) else `(tactic| (dsimp only [E]; ipm enter; unfold $(d.Own) $(d.UOpt); (try dsimp only); ipm goal split; { exact hm_b }; ipm frame))
  let gtBody ← `(tactic| (
      refine wpBlockTerm_args_eq (args2 := [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 7)]) (by decide +kernel) ?_; refine chCtx_elim_bupd_goal (by decide +kernel) fun _ => ?_
      ipm enter as [hp0, ha48, huc, hrest, hcur, hd, hh]; ipm update [hbp', hsp'] consuming hcur by (prostSubCursorOwn_forget_slice bufPtrPtr slicePtr dataPtr bs innerRest0)
      ipm have [ha8, ha40] consuming ha48 by (Entails.of_eq (uninit_split_8 $(d.errBuf) 48 (by decide) (by decide))); ipm have hes consuming [huc, hrest, hbp', hsp', hd, hh] by hpack_e
      ipm goal apply by (hgt_k hgt); ipm frame <;> (ipm goal apply by (ptsTo_nil_intro _) <;> ipm frame)))
  let lenCheck ← if d.k == 1 then `(tactic| (
      split
      · have hgt := pm_lt_of_ult hr_lt64 ‹_›; prog_enter; prog_steps_block; $gtBody:tactic
      · have hle := pm_le_of_not_ult hr_lt64 (Bool.eq_false_iff.mpr ‹_›); rw [pm_sub_len_eq hr_lt64 hle]; exact hle_k hle))
    else `(tactic| (
      split
      · have hle := pm_le_of_uge hr_lt64 ‹_›; rw [pm_sub_len_eq hr_lt64 hle]; exact hle_k hle
      · have hgt := pm_lt_of_not_uge hr_lt64 (Bool.eq_false_iff.mpr ‹_›); prog_enter; prog_term; prog_term; prog_enter; prog_steps_block; $gtBody:tactic))
  let openRestPat ← match d.k with
    | 0 => `(tactic| (unfold $(d.Own); ipm have ⟨pure hm_b, huc_v, hr1, hr2⟩ from hyp hm))
    | 4 => `(tactic| (unfold $(d.Own); ipm have huc_v consuming hm by Entails.rfl))
    | 5 | 6 => `(tactic| (unfold $(d.Own); ipm have ⟨pure hm_b, hr1, huc_v⟩ from hyp hm))
    | _ => `(tactic| (unfold $(d.Own); ipm have ⟨pure hm_b, huc_v, hr1⟩ from hyp hm))
  let ucNone ← if d.is144 then do
      let (pat, splitFn, frArg, defFn, dropN) ← match d.k with
        | 0 => pure (← `(ipmPat| [u8, [u10, [ht40, u48]]]), ← `(term| tail72_ucEkSent_to_uninit_v5), ← `(term| (mode == .canon)), Lean.mkIdent `ucEkSentFlexOwn_of_v5_stps, mkN 24)
        | 3 => pure (← `(ipmPat| [u8, [u10, [ht40, u48]]]), ← `(term| tail72_ucEkSent_to_uninit_v5), ← `(term| (mode == .canon)), Lean.mkIdent `ucHdrRecvFlexOwn_of_v5_stps, mkN 24)
        | 1 => pure (← `(ipmPat| [u8, [u10, [u20, [u28, [u38, [u40, [ht40, u78]]]]]]]), ← `(term| tail120_ucCt1SentEkRecv_to_uninit_v5_20_30), ← `(term| (mode == .canon, mode == .canon, mode == .canon)), Lean.mkIdent `ucCt1SentEkRecvFlexOwn_of_v5_stps_20_30, mkN 72)
        | _ => pure (← `(ipmPat| [u8, [u10, [u20, [u28, [ht40, u60]]]]]), ← `(term| tail96_ucHdrSent_to_uninit_v5), ← `(term| (mode == .canon, mode == .canon)), Lean.mkIdent `ucHdrSentFlexOwn_of_v5_stps, mkN 48)
      `(tactic| (
        ipm enter as [hp0, ha48, hm, hcur, hd, hh]; $openRestPat:tactic; rw [hopt]; dsimp only [$(d.UOpt):term]
        ipm have [exists tail, [pure ht_p, hniche, htail]] from hyp huc_v; ipm exit; prog_enter; prog_steps_block; prog_branch_false by decide
        prog_enter; prog_pure_n 1; ipm enter; ipm update u0 by (ptsToU64_to_uninit msgPtr vecNoneNicheWord); ipm update $pat by ($splitFn msgPtr tail ht_p.2)
        ipm exit; prog_steps_block; (try dsimp only [Val.encodeLE, Val.asInt, Val.as64])
        ipm enter; ipm goal apply by (hmerge $frArg default hm_b (Or.inl ⟨hopt, rfl, rfl⟩) (fun _ => hopt))
        ipm frame; ipm goal apply by ($defFn (mode == .canon) block msgPtr ((tail.drop $dropN).take 40) ht_p.1 (by simp [ht_p.2])); ipm frame))
    else do
      let epEq ← if d.ucOff == 0 then `(term| rfl) else `(term| (show $(d.ucPtr) + 0x30#64 = $(d.epPtr) by rw [BitVec.add_assoc]; rfl))
      let hmBNone ← if d.k == 4 then `(term| ht_p.1) else `(term| hm_b)
      let rwEp ← if d.ucOff == 0 then `(tactic| skip) else `(tactic| rw [← ($epEq:term)])
      `(tactic| (
        ipm enter as [hp0, ha48, hm, hcur, hd, hh]; $openRestPat:tactic; rw [hopt]; dsimp only [$(d.UOpt):term]; ipm have [exists tail, [pure ht_p, hniche, htail]] from hyp huc_v; ipm exit
        prog_enter; prog_steps_block; prog_branch_false by decide
        refine chCtx_elim_bupd_goal (by decide +kernel) fun _ => ?_
        ipm enter; ipm update u0 by (ptsToU64_to_uninit $(d.ucPtr) nicheMinus2Word)
        ipm update [ht40, uep] by (uc56_none_to_init_slots $(d.ucPtr) $(d.epPtr) $epEq tail ht_p.2); ipm exit; prog_enter; prog_steps_block; (try dsimp only [Val.encodeLE, Val.asInt, Val.as64])
        ipm enter; ipm goal apply by (hmerge () default $hmBNone (Or.inl ⟨hopt, rfl, rfl⟩) (fun _ => hopt))
        ipm frame; unfold $(d.UOwn); $rwEp:tactic; ipm goal split; { exact ht_p.1 }; ipm goal apply by (AtomSep.sepConj_mono_left _ (optAuth_none_of_cst16_tail40 block $(d.ucPtr) (tail.take 40) (by omega) (by simp [ht_p.2]))); ipm frame))
  let ucSome ← if d.is144 then do
      let uFrF ← match d.k with | 0 | 3 => `(term| false) | 1 => `(term| (false, false, false)) | _ => `(term| (false, false))
      let uFlexId ← match d.k with | 0 => `(ident| UcEkSentFlexOwn) | 1 => `(ident| UcCt1SentEkRecvFlexOwn) | 2 => `(ident| UcHdrSentFlexOwn) | _ => `(ident| UcHdrRecvFlexOwn)
      `(tactic| (
        have hlin := loopU_step_not_canon hgt hdk1 (by (try dsimp only [E]); simp [$(d.sc):term, hopt]) hb
        (try dsimp only [E, ChEnv.wp, ChEnv.C, ChEnv.physNeed, ChEnv.slotsNeed, ChEnv.okState, outCarry, outFldArgs, List.cons_append, List.nil_append] at hmerge ⊢)
        clear * - hmerge hopt hlin; subst hlin
        ipm enter as [hp0, ha48, hm, hcur, hd, hh]; $openRestPat:tactic; rw [hopt]; dsimp only [$(d.UOpt):term]; unfold $(d.UOwn); have hop := open_vec0_cap block msgPtr _ _ _ ($(d.UFlex) $uFrF block msgPtr u0) (by unfold $uFlexId; simp only [MaybeZeroCapByteVecOwn, Bool.false_eq_true, ↓reduceIte]; exact Entails.rfl)
        ipm have [exists cap, [exists R, [pure hcap_r, hcap_p, hR]]] consuming huc_v by hop; ipm exit
        prog_enter; prog_steps_block; prog_branch_true by simp [pm_add1_ne0_of_cap hcap_r.1]
        ipm enter; ipm goal apply by (hmerge $uFrF u0 hm_b (Or.inr ⟨u0, hopt, rfl, rfl⟩) (fun h => nomatch h))
        ipm frame; ipm goal apply by hcap_r.2; ipm frame))
    else do
      let hmBSome ← if d.k == 4 then `(term| hu_b) else `(term| hm_b)
      `(tactic| (
        have hlin := loopU_step_not_canon hgt hdk1 (by (try dsimp only [E]); simp [$(d.sc):term, hopt]) hb
        (try dsimp only [E, ChEnv.wp, ChEnv.C, ChEnv.physNeed, ChEnv.slotsNeed, ChEnv.okState, outCarry, outFldArgs, List.cons_append, List.nil_append] at hmerge ⊢)
        clear * - hmerge hopt hlin; subst hlin
        ipm enter as [hp0, ha48, hm, hcur, hd, hh]; $openRestPat:tactic; rw [hopt]; dsimp only [$(d.UOpt):term]; unfold $(d.UOwn); ipm have [pure hu_b, hau, hep] from hyp huc_v; ipm have [exists w0, [exists R, [pure hw_r, hw_p, hR]]] consuming hau by (optAuth_open_word0_ne_minus2 block $(d.ucPtr) u0.auth); ipm exit
        prog_enter; prog_steps_block; prog_branch_true by simp [hw_r.1]
        ipm enter; ipm goal apply by (hmerge () u0 $hmBSome (Or.inr ⟨u0, hopt, rfl, rfl⟩) (fun h => nomatch h))
        ipm frame; unfold $(d.UOwn); ipm goal split; { exact hu_b }; ipm goal apply by (AtomSep.sepConj_mono_left _ hw_r.2); ipm frame))
  let innerLoopTac ← mkInlInnerLoopTac d
  `(tactic| (
    have hmerge : ∀ (inF0 : $(d.F)) (inM0 : $(d.U)) (hm_b : msgPtr.toNat + $(mkN d.msgSz) ≤ 2 ^ 64), ((curM.uc = none ∧ inM0 = default ∧ inF0 = $(d.uFrInit)) ∨ (∃ u, curM.uc = some u ∧ inM0 = u ∧ mode = .linear)) → (mode = .canon → curM.uc = none) → (E.preSlot ∗ ptsToUninit E.errBuf 48 ∗ $(d.UFlex) inF0 block $(d.ucPtr) inM0 ∗ ($(d.restOwn) curM) ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curP curS) ⊢ E.wp .lengthDelimited $(d.bISt) (outFldArgs rest0 len (keyVal &&& 7#64)) := by
      intro inF0 inM0 hm_b hinit hcan_none
      have hPack : ∀ (m : $(d.M)) (u : $(d.U)), ($(d.UOwn) block $(d.ucPtr) .full u ∗ $(d.restOwn) m) ⊢ $(d.Own) block msgPtr .full { m with uc := some u } := by intro m u; $hpackBody:tactic
      have hout_split : ∀ nextM rest', $(d.mf) curM 1#32 .lengthDelimited rest 98 = .ok (nextM, rest') → ∃ u', mergeMessage $(d.umf) .lengthDelimited inM0 rest 98 = .ok (u', rest') := by
        intro nextM rest' hok
        rcases hinit with ⟨hnone, hdef, _⟩ | ⟨u, hsome, hdef, _⟩
        · rw [hdef]; rcases hm : mergeMessage $(d.umf) .lengthDelimited default rest 98 with e | ⟨u', r'⟩
          · simp [$(d.mf):term, hnone, mergeOptMessage, Option.getD, hm, Bind.bind, Except.bind] at hok
          · simp [$(d.mf):term, hnone, mergeOptMessage, Option.getD, hm, Bind.bind, Except.bind] at hok; rcases hok with ⟨_, hr'⟩; exact ⟨u', by rw [hr']⟩
        · rw [hdef]; rcases hm : mergeMessage $(d.umf) .lengthDelimited u rest 98 with e | ⟨u', r'⟩
          · simp [$(d.mf):term, hsome, mergeOptMessage, Option.getD, hm, Bind.bind, Except.bind] at hok
          · simp [$(d.mf):term, hsome, mergeOptMessage, Option.getD, hm, Bind.bind, Except.bind] at hok; rcases hok with ⟨_, hr'⟩; exact ⟨u', by rw [hr']⟩
      have herr_out : ∀ wt' e_in, mergeMessage $(d.umf) wt' inM0 rest 98 = .error e_in → $(d.mf) curM 1#32 wt' rest 98 = .error e_in := by
        intro wt' e_in he; rcases hinit with ⟨hnone, hdef, _⟩ | ⟨u, hsome, hdef, _⟩
        · subst hdef; simp [$(d.mf):term, hnone, mergeOptMessage, Option.getD, he, Bind.bind, Except.bind]
        · subst hdef; simp [$(d.mf):term, hsome, mergeOptMessage, Option.getD, he, Bind.bind, Except.bind]
      have hout_ok : ∀ u' rest', mergeMessage $(d.umf) .lengthDelimited inM0 rest 98 = .ok (u', rest') → $(d.mf) curM 1#32 .lengthDelimited rest 98 = .ok ({ curM with uc := some u' }, rest') := by
        intro u' rest' hok; rcases hinit with ⟨hnone, hdef, _⟩ | ⟨u, hsome, hdef, _⟩
        · subst hdef; simp [$(d.mf):term, hnone, mergeOptMessage, Option.getD, hok, Bind.bind, Except.bind]
        · subst hdef; simp [$(d.mf):term, hsome, mergeOptMessage, Option.getD, hok, Bind.bind, Except.bind]
      exact ch_inlOutTag1_gen E $(d.UFlex) $(d.UOwn) $(d.uToOwn) $(d.umf) $(d.hupre) $(d.ucPtr) (fun m u => { m with uc := some u }) $(d.restOwn) hPack
        $(d.bISt) $(d.bIL) $(d.bIF) $(d.bIS) $(d.bOPU) (outFldArgs rest0 len (keyVal &&& 7#64)) (fun ir0 il => outCarry rest0 len ++ [.int .w64 (BitVec.ofNat 64 (ir0.length - il.toNat))])
        rest0 cur rest len curM curP curS (keyVal &&& 7#64) wt_f inF0 inM0 hdv0 hlen_le hcur_le hgt hr_sub hdk1 hloop_eq hb herr_out
        (fun hc f' cp cs hsc => by
          have hnone := hcan_none hc; dsimp only [E] at hsc; simp only [$(d.sc):term, hnone, mergeMsgCanon] at hsc
          cases hdv : decodeVarint rest with | error _ => simp [hdv, Except.toOption] at hsc | ok p => exact ⟨p.1, p.2, rfl⟩)
        (fun hok => hCall_dv rest curP curS (by have h1 := decodeVarint_length_lt hdv0; dsimp only [E] at h1; have := decodeKey_length_lt hdk1; omega) hok)
        (fun hlin ib hlo hhi hk e hmm hp hs hpa hsa => hInFrom hlin { curM with uc := some inM0 } ib hlo hhi hk curP curS e hmm hp hs hpa hsa)
        (fun hlin k hk tBs ht e hmm hp hs hpa hsa => hInStore hlin { curM with uc := some inM0 } k hk tBs ht curP curS e hmm hp hs hpa hsa)
        (fun errPtr pa1 sa1 e hlin hmm hp hs hpa hsa => hOutPushUc hlin { curM with uc := some inM0 } errPtr 0 (by decide) pa1 sa1 e hmm
          (by dsimp only [E] at *; have := deps.errPhys_bounds; omega) (by dsimp only [E] at *; have := deps.errSlots_bounds; omega) (by dsimp only [E] at *; have := deps.errPhys_bounds; omega) (by dsimp only [E] at *; have := deps.errSlots_bounds; omega))
        (fun innerLen innerRest0 hwt_eq2 hdv_in hlen_in hr_in_bs => by
          have hcan_sc : mode = .canon → ∀ f' cp cs, $(d.sc) () curM 1#32 .lengthDelimited rest = some (f', cp, cs) → f' = () ∧ ∃ rf, mergeLoopCanon $(d.umf) $(d.usc) (innerRest0.length - (innerRest0.length - innerLen.toNat)) inF0 inM0 innerRest0 (innerRest0.length - innerLen.toNat) 97 = some (rf, cp, cs) := by
            intro hc f' cp cs hsc; have hnone := hcan_none hc
            have ⟨h1, h2⟩ : inM0 = default ∧ inF0 = $(d.uFrInit) := by rcases hinit with ⟨_, a, b⟩ | ⟨_, hs, _, _⟩; { exact ⟨a, b⟩ }; rw [hnone] at hs; exact nomatch hs
            subst h1; have hnl : ¬ (innerRest0.length < innerLen.toNat) := (by omega); have hls : innerRest0.length - (innerRest0.length - innerLen.toNat) = innerLen.toNat := (by omega); rw [hls]; (try rw [hc] at h2); (try simp only [beq_self_eq_true] at h2); (try subst h2)
            simp only [$(d.sc):term, hnone, mergeMsgCanon, hdv_in, Except.toOption, hnl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, show (98 = 0) = False by decide, show (98 - 1) = 97 by decide] at hsc ⊢
            rcases hml : mergeLoopCanon $(d.umf) $(d.usc) innerLen.toNat $(d.uFrCanon) default innerRest0 (innerRest0.length - innerLen.toNat) 97 with _ | ⟨fst, p, s⟩
            · rw [hml] at hsc; simp at hsc
            · rw [hml] at hsc; cases hsc; exact ⟨by first | exact trivial | rfl, fst, rfl⟩
          have hb_in0 := innerBudgetU_init (nextFOut := ()) hgt (hwt_eq2 ▸ hdk1) hdv_in hlen_in hcan_sc hb
          let InE : ChInEnv $(d.M) $(d.U) $(d.F) :=
            { E := E, UFlex := $(d.UFlex), UOwn := $(d.UOwn), uToOwn := $(d.uToOwn), umf := $(d.umf), usc := $(d.usc), hupre := $(d.hupre)
              ucPtr := $(d.ucPtr), packUc := fun m u => { m with uc := some u }, restOwn := $(d.restOwn), hPack := hPack
              rest0 := rest0, cur := cur, rest := rest, innerRest0 := innerRest0, len := len, innerLen := innerLen, curM := curM
              curP := curP, curS := curS, inF0 := inF0, inM0 := inM0, hdv0 := hdv0, hlen_le := hlen_le, hcur_le := hcur_le, hgt := hgt
              hdk1 := (hwt_eq2 ▸ hdk1), hdv_in := hdv_in, hlen_in := hlen_in, hout_split := hout_split, herr_out := herr_out .lengthDelimited
              hloop_eq := hloop_eq, hb := hb }
          let inCarry : List Val := outCarry rest0 len ++ [.int .w64 (BitVec.ofNat 64 (innerRest0.length - innerLen.toNat))]; $innerLoopTac:tactic)
        (fun hne2_k heq2_k => by
          have hpack_e : ($(d.UFlex) inF0 block $(d.ucPtr) inM0 ∗ $(d.restOwn) curM ∗ ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ heap curP curS) ⊢ E.errState { curM with uc := some inM0 } curP curS := by
            ipm enter as [hu, hr, hbp, hsp, hd, hh]; ipm have huo consuming hu by ($(d.uToOwn) inF0 block $(d.ucPtr) inM0); ipm have hm consuming [huo, hr] by (hPack curM inM0); dsimp only [E, ChEnv.errState]; ipm frame
          (try dsimp only [E, ChEnv.wp, ChEnv.C, ChEnv.physNeed, ChEnv.slotsNeed, ChEnv.errState, outCarry, outFldArgs, List.cons_append, List.nil_append] at hne2_k heq2_k hpack_e ⊢); clear * - hwt_tr8 hwt_lt hne2_k heq2_k hpack_e inF0 inM0 curM; prog_enter; prog_steps_block; split
          · have hwt_ne2 : wt_f ≠ .lengthDelimited := by
              intro h; subst h; dsimp only [WireType.toU32] at hwt_tr8; have hne : (keyVal &&& 7#64) ≠ 2#64 := bne_iff_ne.mp ‹_›; have h2 : (keyVal &&& 7#64) = 2#64 := by apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat hwt_tr8; simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this; change (keyVal &&& 7#64).toNat = 2; omega
              exact hne h2
            refine chCtx_elim_bupd_goal (by decide +kernel) fun _ => ?_; ipm enter as [hp0, ha48, huc, hrest, hcur, hd, hh]; ipm update [hbp', hsp'] consuming hcur by (prostSubCursorOwn_forget_slice bufPtrPtr slicePtr dataPtr bs rest); ipm have [ha8, [ha2, ha38]] consuming ha48 by (Entails.of_eq (ch_norm (uninit_48_for_err10_w16 $(d.errBuf))))
            ipm have hes consuming [huc, hrest, hbp', hsp', hd, hh] by hpack_e; ipm exit; prog_enter; prog_steps_block; ipm enter; ipm goal apply by (ch_norm (hne2_k hwt_ne2)); ipm frame; ipm goal apply by (ch_norm (ptsTo_wt_err10 $(d.errBuf) ((keyVal &&& 7#64).truncate 8))); ipm frame
          · have hwt_eq2 : wt_f = .lengthDelimited := by
              have heq : (keyVal &&& 7#64) = 2#64 := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr ‹_›)
              rw [heq] at hwt_tr8; cases wt_f <;> simp [WireType.toU32] at hwt_tr8 <;> rfl
            obtain ⟨sp, F, P_err, hcs, hPre, hres, herr_k⟩ := heq2_k hwt_eq2; prog_enter; prog_steps_block; refine Entails.trans hPre ?_; prog_ext_call hcs with F; { exact Entails.rfl }; intro rets
            rcases hres with herr_r | ⟨innerLen, innerRest0, hr_lt64, hok_r, hle_k, hgt_k⟩
            · refine Entails.trans (herr_r rets) ?_; ipm enter as [exists errPtr, [[pure hr, pure hne0], hp]]; subst hr; ipm exit
              prog_steps_block; prog_enter; prog_steps_block; prog_branch_true by simp [hne0]
              ipm enter; ipm goal apply by (herr_k errPtr hne0); ipm frame
            · refine Entails.trans (hok_r rets) ?_; ipm enter as [pure hr, [hp0, ha48, huc, hrest, hcur, hd, hh]]; subst hr; ipm exit
              prog_steps_block; ipm enter; ipm have [pure hcb, hbp, hsp, hlp] by (subCursor_expose_v5 bufPtrPtr slicePtr dataPtr bs innerRest0); ipm exit
              prog_enter; prog_steps_block
              suffices hre : ($preSlotT ∗ ptsToUninit $(d.errBuf) 48 ∗ $(d.UFlex) inF0 block $(d.ucPtr) inM0 ∗ $(d.restOwn) curM ∗ ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs innerRest0 ∗ ptsTo dataPtr dq bs ∗ heap curP curS) ⊢ _ by
                (try dsimp only at hre); ipm enter; ipm goal apply by hre; ipm frame
                ipm goal apply by (subCursor_reclose_v5 bufPtrPtr slicePtr dataPtr bs innerRest0 hcb.1 hcb.2.1 hcb.2.2.1 hcb.2.2.2.1 hcb.2.2.2.2.1 hcb.2.2.2.2.2); ipm frame
              (try dsimp only); $lenCheck:tactic)
    rcases hopt : curM.uc with _ | u0
    · (try dsimp only [E, ChEnv.wp, ChEnv.C, ChEnv.physNeed, ChEnv.slotsNeed, ChEnv.okState, outCarry, outFldArgs, List.cons_append, List.nil_append] at hmerge ⊢); clear * - hmerge hopt; $ucNone:tactic
    · $ucSome:tactic))
meta def mkDirTag1Tac (d : VarDesc) : Lean.MacroM (Lean.TSyntax `tactic) := do
  let openH ← if d.k == 10 then `(tactic| ipm have ⟨pure hb_m, huc_v, hr1, hr2⟩ from hyp hm) else `(tactic| ipm have ⟨pure hb_m, huc_v, hrest⟩ from hyp hm)
  `(tactic| (
    have hcall_uc : ∀ (uInit : $(d.U)) (FieldRest : SepProp), uInit = curM.uc.getD default → (mode = .canon → curM.uc = none) → (∀ u', ($(d.UOwn) block msgPtr .full u' ∗ FieldRest) ⊢ $(d.Own) block msgPtr .full { curM with uc := some u' }) → (E.preSlot ∗ ptsToUninit E.errBuf 48 ∗ $(d.UFlex) $(d.uFrInit) block msgPtr uInit ∗ FieldRest ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curP curS) ⊢
        E.wp .lengthDelimited $(d.bISt) (.int .w64 (keyVal &&& 7#64) :: outCarry rest0 len) := by
      intro uInit FieldRest hu_init hu_can hpack
      exact ch_outerSubMsg_gen E (fun b p _ u => $(d.UFlex) $(d.uFrInit) b p u) $(d.UOwn) $(d.umf) $(d.usc) $(d.uFrInit) 2 (by decide)
        $(d.symAuth) $(d.ccAuth) $(d.bISt) $(d.bOP) 9 outCarry (fun r0' l' wv => .int .w64 wv :: outCarry r0' l')
        msgPtr 1#32 (keyVal &&& 7#64) wt_f rest0 cur rest len curM curP curS uInit FieldRest
        (fun u' => { curM with uc := some u' }) hdv0 hlen_le hcur_le hgt hr_sub hdk1 hwt_tr8.symm
        (fun e he => by dsimp only [E]; subst hu_init; simp [$(d.mf):term, mergeOptMessage_err he, Bind.bind, Except.bind])
        (fun u' rest' hok => by dsimp only [E]; subst hu_init; simp [$(d.mf):term, mergeOptMessage_ok hok, Bind.bind, Except.bind])
        (fun hcan f' p s hsc => by
          dsimp only [E] at hcan hsc; have hnone := hu_can hcan; have hinit_eq : uInit = default := (by rw [hu_init, hnone]; rfl); subst hcan; subst hinit_eq
          rcases hmc : mergeMsgCanon $(d.umf) $(d.usc) wt_f $(d.uFrCanon) default rest 98 with _ | ⟨rf, p0, s0⟩
          · simp [$(d.sc):term, hnone, hmc] at hsc
          · simp [$(d.sc):term, hnone, hmc] at hsc; rcases hsc with ⟨hp0, hs0⟩; cases f'; subst hp0 hs0
            exact ⟨rfl, rf, by simpa only [beq_self_eq_true] using hmc⟩)
        hpack (fun _ _ hok => by have ⟨hlt_s, _⟩ := mergeMessage_suffix hok; have := decodeKey_length_lt hdk1; dsimp only [E] at hvec_cur ⊢; omega)
        hloop_eq hb
        (fun hcanS => hCall_auth msgPtr uInit rest curP curS wt_f (by have h1 := decodeVarint_length_lt hdv0; have h2 := decodeKey_length_lt hdk1; have h3 := E.hbs_max; dsimp only [E] at h1 h3; omega) hcanS)
        (fun sp F P_ok P_err hcs hres hok_k hpush_k => by
          (try dsimp only [E, ChEnv.wp, ChEnv.C, ChEnv.physNeed, ChEnv.slotsNeed, outCarry] at hok_k hpush_k ⊢); clear * - hcs hres hok_k hpush_k; prog_enter; prog_steps_block; prog_ext_call hcs with F; { exact Entails.rfl }
          intro rets; rcases hres with hok_r | herr_r
          · refine Entails.trans (hok_r rets) ?_; ipm enter as [pure hr, hp]; subst hr; ipm exit
            prog_steps_block; prog_enter; prog_term; try prog_term; ipm enter; ipm goal apply by hok_k; ipm frame
          · refine Entails.trans (herr_r rets) ?_; ipm enter as [exists errPtr, [[pure hr, pure hne0], ha8, hp]]; subst hr; ipm exit
            prog_steps_block; (prog_branch_true by simp [hne0]); prog_enter; prog_steps_block; ipm enter; ipm goal apply by (hpush_k errPtr _ _ _ _ hne0); ipm frame)
        (fun mErr boxPtr msgStr msgLen fldStr fldLen pa sa e hlin hmm hp hs hpa hsa => hOutPush hlin mErr boxPtr msgStr msgLen fldStr fldLen 2 (by decide) pa sa e hmm hp hs hpa hsa) hih
    rcases hopt : curM.uc with _ | u0
    · (try dsimp only [E, ChEnv.wp, ChEnv.C, ChEnv.physNeed, ChEnv.slotsNeed, ChEnv.okState, outCarry] at hcall_uc ⊢); clear * - hcall_uc hopt; ipm enter as [hc16, ha48, hm, hcur, hdata, hh]; unfold $(d.Own); $openH:tactic; rw [hopt]; dsimp only [$(d.UOpt):term]
      ipm have [exists tail, [pure ht_p, hniche, htail]] from hyp huc_v; ipm exit; prog_enter; prog_steps_block; prog_branch_false by decide
      prog_enter; prog_pure_n 1; ipm enter; ipm update u0 by (ptsToU64_to_uninit msgPtr vecNoneNicheWord)
      ipm update $(d.ucNonePat) by ($(d.ucNone) msgPtr tail ht_p.2); ipm exit; prog_steps_block; dsimp only [Val.encodeLE, Val.asInt]
      ipm enter; ipm goal apply by (hcall_uc default ($(d.restOwn) curM) (by rw [hopt]; rfl) (fun _ => hopt) (fun u' => by ipm enter as [hu, hr]; unfold $(d.Own) $(d.UOpt); (try dsimp only); ipm goal split; { exact hb_m }; ipm frame))
      (try dsimp only); ipm frame; ipm goal apply by ($(d.ucDef) (mode == .canon) block msgPtr ((tail.drop $(d.ucDrop)).take 40) ht_p.1 (by simp [ht_p.2])); ipm frame
    · have hlin := loopU_step_not_canon hgt hdk1 (by (try dsimp only [E]); simp [$(d.sc):term, hopt]) hb
      (try dsimp only [E, ChEnv.wp, ChEnv.C, ChEnv.physNeed, ChEnv.slotsNeed, ChEnv.okState, outCarry] at hcall_uc ⊢); clear * - hcall_uc hopt hlin; subst hlin; ipm enter as [hc16, ha48, hm, hcur, hdata, hh]; unfold $(d.Own); $openH:tactic; rw [hopt]; dsimp only [$(d.UOpt):term]; unfold $(d.UOwn)
      have hop := open_vec0_cap block msgPtr _ _ _ ($(d.UFlex) $(d.ucFrFalse) block msgPtr u0) (by unfold $(d.ucFlexId); simp only [MaybeZeroCapByteVecOwn, Bool.false_eq_true, ↓reduceIte]; exact Entails.rfl)
      ipm have [exists cap, [exists R, [pure hcap_r, hcap_p, hR]]] consuming huc_v by hop; ipm exit
      prog_enter; prog_steps_block; prog_branch_true by simp [pm_add1_ne0_of_cap hcap_r.1]
      ipm enter; ipm goal apply by (hcall_uc u0 ($(d.restOwn) curM) (by rw [hopt]; rfl) (fun h => nomatch h) (fun u' => by ipm enter as [hu, hr]; unfold $(d.Own) $(d.UOpt); (try dsimp only); ipm goal split; { exact hb_m }; ipm frame))
      (try dsimp only); ipm frame; ipm goal apply by hcap_r.2; ipm frame))
meta def mkInlOutLoopEntryTac (d : VarDesc) (fnL2 : Lean.Ident) : Lean.MacroM (Lean.TSyntax `tactic) := do
  let preSlotT ← if d.is144 then `(term| ptsTo (ab 0) .full (leBytes128 cst16Word)) else `(term| emp)
  let preSlotUT ← if d.is144 then `(term| ptsToUninit (ab 0) 16) else `(term| emp)
  let skipBranchOk ← if d.isDir then `(tactic| prog_steps_block) else if d.k == 4 then `(tactic| (prog_steps_block; (try prog_branch_false by decide)))
                     else `(tactic| (prog_steps_block; (try prog_branch_true by decide)))
  let skipBranchErr ← if d.isDir || d.k == 4 then `(tactic| (prog_steps_block; prog_branch_true by simp [hne0])) else `(tactic| (prog_steps_block; (prog_branch_false by simp [hne0]); prog_enter; prog_term; prog_term))
  let hvecMono ← if d.k == 4 then `(term| fun _ _ _ => trivial) else `(term| fun _ hn hv => by dsimp only [E] at hn hv ⊢; omega)
  let hvecInit ← if d.k == 4 then `(term| trivial) else `(term| hvec_max)
  let badWtArg ← if d.k == 0 || d.isDir then `(term| fun hlin e hmm hp hs hpa hsa => by
      have h := hErrStoreC .lengthDelimited hlin curM 3 (by decide) (leBytes64 (keyVal &&& 7#64)) (by simp) curP curS e hmm hp hs hpa hsa; simpa only [length_leBytes64] using h)
    else `(term| fun hlin e hmm hp hs hpa hsa => by
      have h := hErrFromC .lengthDelimited hlin curM (leBytes64 0x8000000000000003#64 ++ leBytes64 (keyVal &&& 7#64)) (by simp) (by simp) ⟨3, by decide, by rw [List.take_left' (by simp)] <;> decide⟩ curP curS e hmm hp hs hpa hsa
      simpa only [List.length_append, length_leBytes64, Nat.reduceAdd, Nat.reduceSub] using h)
  let badWtBody ← if d.k == 0 || d.isDir then `(tactic| (
      refine chCtx_elim_bupd_goal (by decide +kernel) fun _ => ?_
      ipm enter; ipm update [hbp', hsp'] by (prostSubCursorOwn_forget_slice bufPtrPtr slicePtr dataPtr bs rest)
      ipm have [ha8, [ha8b, ha32]] by (Entails.of_eq (ch_norm (uninit_48_for_err16 $(d.errBuf)))); ipm exit; prog_enter; prog_steps_block; (try dsimp only [Val.encodeLE, Val.asInt, Val.as64]); refine wpBlockTerm_args_eq (args2 := [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 3)]) (by decide +kernel) ?_
      ipm enter; ipm goal apply by (ch_norm (hbadwt_k hhi_eq hwt_ge)); ipm frame))
    else `(tactic| (
      refine chCtx_elim_bupd_goal (by decide +kernel) fun _ => ?_
      ipm enter; ipm update [hbp', hsp'] by (prostSubCursorOwn_forget_slice bufPtrPtr slicePtr dataPtr bs rest)
      ipm have [ha8, [ha8b, ha32]] by (Entails.of_eq (ch_norm (uninit_48_for_err16 $(d.errBuf)))); ipm exit; prog_enter; prog_steps_block; (try dsimp only [Val.encodeLE, Val.asInt, Val.as64])
      ipm enter; ipm goal apply by (ch_norm (hbadwt_k hhi_eq hwt_ge)); ipm frame <;>
        (ipm goal apply by (ch_norm (ptsTo_badwt_err16 $(d.errBuf) (keyVal &&& 7#64))); ipm frame)))
  let tag1Tac ← if d.isDir then mkDirTag1Tac d else mkInlTag1Tac d
  let outDispTac ← match d.k with
    | 0 | 10 => do
      let p1 ← if d.k == 0 then mkInlPolyTac d true 80 2 23 "sendingEk" else mkInlPolyTac d true 128 2 23 "sendingCt1"
      let p2 ← if d.k == 0 then mkInlPolyTac d false 136 3 19 "receivingCt1" else mkInlPolyTac d false 184 3 19 "receivingEk"
      `(tactic| (
        prog_enter; prog_steps_block; split
        · ch_tag_eq ht1Eq keyVal 1#32; have hdk1 : decodeKey cur = .ok ((1#32, wt_f), rest) := (by rwa [← ht1Eq]); $tag1Tac:tactic
        · ch_tag_ne ht1Ne keyVal 1#32; prog_enter; prog_steps_block; split
          · ch_tag_eq ht2Eq keyVal 2#32; have hdk_p : decodeKey cur = .ok ((BitVec.ofNat 32 2, wt_f), rest) := (by rwa [← ht2Eq]); $p1:tactic
          · ch_tag_ne ht2Ne keyVal 2#32; prog_enter; prog_steps_block; split
            · ch_tag_neb ht3Ne keyVal 3#32
              exact hOutSkip rest0 cur rest len keyVal curM curP curS wt_f hdv0 hlen_le hcur_le hgt hr_sub hvec_cur hdk hwt_tr8 (by simp [$(d.mf):term, ht1Ne, ht2Ne, ht3Ne] <;> (cases skipField wt_f (keyVal.truncate 32 >>> 3) rest 98 <;> rfl)) (by simp [$(d.sc):term, ht1Ne, ht2Ne, ht3Ne]) hloop_eq hb hih
            · ch_tag_eqb ht3Eq keyVal 3#32; have hdk_p : decodeKey cur = .ok ((BitVec.ofNat 32 3, wt_f), rest) := (by rwa [← ht3Eq]); $p2:tactic))
    | 4 => `(tactic| (
        prog_enter; prog_steps_block; split
        · ch_tag_neb ht1Ne keyVal 1#32
          exact hOutSkip rest0 cur rest len keyVal curM curP curS wt_f hdv0 hlen_le hcur_le hgt hr_sub hvec_cur hdk hwt_tr8 (by simp [$(d.mf):term, ht1Ne] <;> (cases skipField wt_f (keyVal.truncate 32 >>> 3) rest 98 <;> rfl)) (by simp [$(d.sc):term, ht1Ne]) hloop_eq hb hih
        · ch_tag_eqb ht1Eq keyVal 1#32; have hdk1 : decodeKey cur = .ok ((1#32, wt_f), rest) := (by rwa [← ht1Eq]); $tag1Tac:tactic))
    | _ => do
      let tag2 := if d.k == 8 then 3 else 2; let t2Lit := Lean.Syntax.mkNumLit (toString tag2)
      let p1 ← match d.k with
        | 1 => mkInlPolyTac d true 128 2 18 "sendingCt1" | 2 => mkInlPolyTac d true 104 2 18 "sendingHdr"
        | 3 => mkInlPolyTac d false 80 2 18 "receivingEk" | 5 => mkInlPolyTac d false 0 2 18 "receivingHdr"
        | 6 => mkInlPolyTac d true 0 2 18 "sendingCt2" | 7 => mkInlPolyTac d true 104 2 18 "sendingEk"
        | 8 => mkInlPolyTac d false 104 3 18 "receivingCt2" | _ => mkInlPolyTac d false 128 2 18 "receivingEk"
      `(tactic| (
        prog_enter; prog_steps_block; split
        · ch_tag_eq ht1Eq keyVal 1#32; have hdk1 : decodeKey cur = .ok ((1#32, wt_f), rest) := (by rwa [← ht1Eq]); $tag1Tac:tactic
        · ch_tag_ne ht1Ne keyVal 1#32; prog_enter; prog_steps_block; split
          · ch_tag_neb ht2Ne keyVal BitVec.ofNat 32 $t2Lit
            exact hOutSkip rest0 cur rest len keyVal curM curP curS wt_f hdv0 hlen_le hcur_le hgt hr_sub hvec_cur hdk hwt_tr8 (by simp [$(d.mf):term, ht1Ne, ht2Ne] <;> (cases skipField wt_f (keyVal.truncate 32 >>> 3) rest 98 <;> rfl)) (by simp [$(d.sc):term, ht1Ne, ht2Ne]) hloop_eq hb hih
          · ch_tag_eqb ht2Eq keyVal BitVec.ofNat 32 $t2Lit; have hdk_p : decodeKey cur = .ok ((BitVec.ofNat 32 $t2Lit, wt_f), rest) := (by rwa [← ht2Eq]); $p1:tactic))
  let roPreT ← if d.is144 then `(term| ptsTo (pl.atomAddr ($(d.roCst16Atom)).id) .discarded (leBytes128 cst16Word)) else `(term| emp)
  let b8Step ← if d.is144 then `(tactic| (prog_enter; prog_pure_n 9; refine wpOps_head_addr_eq hRo16 ?_; prog_steps_block; (try dsimp only [Val.encodeLE, Val.asInt, Val.as64]))) else `(tactic| (prog_enter; prog_steps_block))
  let entrySetup ← if d.is144 then `(tactic| (
      ipm enter as [pers hctx, ha64, hmsg, hbuf, hdata, hh]; ipm have [ha16, ha48] consuming ha64 by (Entails.of_eq (uninit_split_at (ab 0) 16 48 (by decide))); ipm have pers hro16 borrowing hctx by (Entails.trans h_ro_cst16 (ro_cst16_ptsTo $(d.roCst16Atom) pl))))
    else `(tactic| (
      ipm enter as [pers hctx, ha48, hmsg, hbuf, hdata, hh]; ipm have haEmp by (Entails.rfl (P := emp))))
  let entryNe2Arg ← if d.isDir then `(term| fun hlin e hmm hp hs hpa hsa => by
      have h := hErrStore wt hlin msg 6 (by decide) [wtVal.truncate 8, 2#8] (by simp) physAvail slotsAvail e hmm hp hs hpa hsa; simpa only [List.length_cons, List.length_nil] using h)
    else `(term| fun hlin e hmm hp hs hpa hsa => by
      have h := hErrFrom wt hlin msg (leBytes64 0x8000000000000006#64 ++ [wtVal.truncate 8, 2#8]) (by simp) (by simp)
        ⟨6, by decide, by rw [List.take_left' (by simp)] <;> decide⟩ physAvail slotsAvail e hmm hp hs hpa hsa
      simpa only [List.length_append, length_leBytes64, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, Nat.reduceSub] using h)
  let entryNe2Body ← if d.isDir then `(tactic| (
      refine wpBlockTerm_args_eq (args2 := [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 6)]) (by decide +kernel) ?_
      ipm enter; ipm have h16 by (ptsTo_encodeLE_w16_insert8_2 (ab 0 + 24#64) (wtVal.truncate 8))
      have hne := hne2_k hwt_ne2; simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, Nat.reduceSub, bv64_add16_8, bv64_add16_10] at hne; ipm goal apply by hne; ipm frame))
    else `(tactic| (
      ipm enter; ipm goal apply by (ch_norm (hne2_k hwt_ne2)); ipm frame
      ipm goal apply by (ch_norm (ptsTo_wt_err10 $(d.errBuf) (wtVal.truncate 8))); ipm frame))
  `(tactic| (
      have hOutSkip : ∀ (rest0 cur rest : List (BitVec 8)) (len keyVal : BitVec 64) (curM : $(d.M)) (curP curS : Nat) (wt_f : WireType) (hdv0 : decodeVarint bs = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length) (hcur_le : cur.length ≤ rest0.length) (hgt : rest0.length - len.toNat < cur.length)
          (hr_sub : rest = bs.drop (bs.length - rest.length)) (hvec_cur : E.vecOk curM cur.length deps.maxVecCap) (hdk : decodeKey cur = .ok (((keyVal.truncate 32) >>> 3, wt_f), rest)) (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
          (hmf_sk : $(d.mf) curM ((keyVal.truncate 32) >>> 3) wt_f rest 98 = do let r' ← skipField wt_f ((keyVal.truncate 32) >>> 3) rest 98; pure (curM, r')) (hsc_none : $(d.sc) () curM ((keyVal.truncate 32) >>> 3) wt_f rest = none) (hloop_eq : mergeLoopBin $(d.mf) (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 98 =
          mergeLoopBin $(d.mf) (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 98) (hb : LoopBudgetU mode $(d.mf) $(d.sc) deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 3 physAvail slotsAvail () msg bs 99 () curM cur (rest0.length - len.toNat) 98 curP curS) (hih : E.OuterIH $(d.bOL) outCarry rest0 len cur),
          E.okState curM rest curP curS ⊢ E.wp .lengthDelimited $(d.bOS) (outSkipArgs rest0 len (keyVal &&& 7#64) (BitVec.zeroExtend 64 (keyVal.truncate 32 >>> 3))) := by
        intro rest0 cur rest len keyVal curM curP curS wt_f hdv0 hlen_le hcur_le hgt hr_sub hvec_cur hdk hwt_tr8 hmf_sk hsc_none hloop_eq hb hih; exact ch_outSkip_gen E $(d.symSkip) $(d.ccSkip) $(d.bOS) $(d.bOL) $(d.bErrRet) outCarry outSkipArgs
          rest0 cur rest len curM curP curS (keyVal &&& 7#64) (BitVec.zeroExtend 64 (keyVal.truncate 32 >>> 3)) (keyVal.truncate 32 >>> 3) wt_f
          hdv0 hlen_le hcur_le hgt hr_sub hvec_cur ($hvecMono) hwt_tr8.symm (pm_tr32_zext64_eq _) hdk hsc_none hmf_sk hloop_eq hb
          (fun hlin => hCall_sk wt_f (keyVal.truncate 32 >>> 3) 98 rest curP curS hlin (by decide) (by have := decodeVarint_length_lt hdv0; have := decodeKey_length_lt hdk; omega))
          (fun sp F P_ok P_err hcs hres hok_k herr_k => by
            (try dsimp only [E, ChEnv.wp, ChEnv.C, ChEnv.physNeed, ChEnv.slotsNeed, outCarry, outSkipArgs, List.cons_append, List.nil_append] at hok_k herr_k ⊢); clear * - hcs hres hok_k herr_k; have hzw := pm_zext64_tr32_and7 keyVal; prog_enter; prog_steps_block; (try rw [hzw]); prog_ext_call hcs with F; { exact Entails.rfl }; intro rets
            rcases hres with hok_r | herr_r
            · refine Entails.trans (hok_r rets) ?_; ipm enter as [pure hr, hp]; subst hr; ipm exit; $skipBranchOk:tactic; ipm enter; ipm goal apply by hok_k; ipm frame
            · refine Entails.trans (herr_r rets) ?_; ipm enter as [exists errPtr, [[pure hr, pure hne0], hp]]; subst hr; ipm exit
              $skipBranchErr:tactic; ipm enter; ipm goal apply by (herr_k errPtr hne0); ipm frame)
          (fun hlin mErr bp pa' sa' e hmm hpa hsa => hErrRetC .lengthDelimited hlin mErr bp 0 (by decide) pa' sa' e hmm hpa hsa) hih
      have hOutLoop := fun rest0 len hdv0 hr0_sub hr0_le hlen_le fuel =>
        ch_outerLoop_gen E $(d.bOL) $(d.bOutDk) $(d.bOk) $(d.bErrRet) $(d.bErrStore) outCarry (show ProofLib.Core.V5.blockAbsorbsBupd $fnL2 16 $(d.bErrStore) true = true by decide +kernel)
          (fun c pa sa hlen hok => hCall_dv c pa sa hlen hok)
          hOk (fun hlin mErr bp pa' sa' e hmm hpa hsa => hErrRetC .lengthDelimited hlin mErr bp 0 (by decide) pa' sa' e hmm hpa hsa)
          (hErrStoreC .lengthDelimited)
          (fun rest0 cur len curM curP curS hlt64 hlim64 hok_k herr_k hdv_k => by
            (try dsimp only [E, ChEnv.wp, ChEnv.C, ChEnv.physNeed, ChEnv.slotsNeed, ChEnv.okState, outCarry, List.cons_append, List.nil_append] at hok_k herr_k hdv_k ⊢); clear * - hlt64 hlim64 hok_k herr_k hdv_k; ipm enter as [hc16, ha48, hmsg, hcur, hdata, hh]
            ipm have [pure hcb, hbp, hsp, hlp] consuming hcur by (subCursor_expose_v5 bufPtrPtr slicePtr dataPtr bs cur); ipm exit; prog_enter; prog_steps_block
            suffices hre : ($preSlotT ∗ ptsToUninit $(d.errBuf) 48 ∗ $(d.Own) block msgPtr .full curM ∗ ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap curP curS) ⊢ _ by
              ipm enter; ipm goal apply by hre; ipm frame
              ipm goal apply by (subCursor_reclose_v5 bufPtrPtr slicePtr dataPtr bs cur hcb.1 hcb.2.1 hcb.2.2.1 hcb.2.2.2.1 hcb.2.2.2.2.1 hcb.2.2.2.2.2); ipm frame
            split
            · have hle := pm_le_of_ule hlt64 hlim64 ‹_›; prog_enter; prog_term; prog_term; split
              · exact hok_k (pm_eq_of_beq64 hlt64 hlim64 ‹_›)
              · prog_enter; prog_steps_block; refine wpBlockTerm_args_eq (args2 := [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 8)]) (by decide +kernel) ?_; exact herr_k hle (pm_ne_of_not_beq64 hlt64 hlim64 (Bool.eq_false_iff.mpr ‹_›))
            · obtain ⟨sp, F, P_ok, P_err, hcs, hPre, hres, hok_c, herr_c⟩ := hdv_k (pm_gt_of_not_ule hlt64 hlim64 (Bool.eq_false_iff.mpr ‹_›)); prog_enter; prog_steps_block; refine Entails.trans hPre ?_; prog_ext_call hcs with F; { exact Entails.rfl }; intro rets
              rcases hres with ⟨keyVal, hok_r⟩ | herr_r
              · refine Entails.trans (hok_r rets) ?_; ipm enter as [pure hr, hp]; subst hr; ipm exit; prog_steps_block; ipm enter; ipm goal apply by (hok_c keyVal); ipm frame
              · refine Entails.trans (herr_r rets) ?_; ipm enter as [exists errPtr, [pure hr, hp]]; subst hr; ipm exit; prog_steps_block; ipm enter; ipm goal apply by (herr_c errPtr); ipm frame)
          (fun rest0 cur rest len keyVal curM curP curS hdv0 hlen_le hcur_le hgt hr_sub hvec_cur hdv_k hloop_eq hb hih => by
            exact ch_outDk_gen E $(d.bOutDk) $(d.bErrStore) (.int .w64 keyVal :: outCarry rest0 len) _ _ rest0 cur rest len keyVal curM curP curS hdv0 hlen_le hgt hdv_k hloop_eq hb (hErrStoreC .lengthDelimited) ($badWtArg)
              (fun hhi_k hbadwt_k htag0_k hdisp_k => by
                (try dsimp only [E, ChEnv.wp, ChEnv.C, ChEnv.physNeed, ChEnv.slotsNeed, ChEnv.okState, ChEnv.errState, outCarry, List.cons_append, List.nil_append] at hhi_k hbadwt_k htag0_k hdisp_k ⊢); clear * - hhi_k hbadwt_k htag0_k hdisp_k; prog_enter; prog_steps_block; split
                · have hhi_ne : keyVal >>> 32 ≠ 0#64 := bne_iff_ne.mp ‹_›; refine chCtx_elim_bupd_goal (by decide +kernel) fun _ => ?_
                  ipm enter; ipm update [hbp', hsp'] by (prostSubCursorOwn_forget_slice bufPtrPtr slicePtr dataPtr bs rest)
                  ipm have [ha8, [ha8b, ha32]] by (Entails.of_eq (ch_norm (uninit_48_for_err16 $(d.errBuf)))); ipm exit; prog_enter; prog_steps_block; (try dsimp only [Val.encodeLE, Val.asInt, Val.as64]); refine wpBlockTerm_args_eq (args2 := [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 4)]) (by decide +kernel) ?_
                  ipm enter; ipm goal apply by (ch_norm (hhi_k hhi_ne)); ipm frame
                · have hhi_eq : keyVal >>> 32 = 0#64 := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr ‹_›); prog_enter; prog_steps_block; split
                  · have hwt_ge : 6 ≤ (keyVal &&& 7#64).toNat := (by have h := ‹BitVec.ule 6#64 (keyVal &&& 7#64) = true›; simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_true_eq] at h; exact h); $badWtBody:tactic
                  · have hwt_lt : (keyVal &&& 7#64).toNat < 6 := (by have h := Bool.eq_false_iff.mpr ‹¬ BitVec.ule 6#64 (keyVal &&& 7#64) = true›; simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_false_iff_not] at h; omega); prog_enter; prog_steps_block; split
                    · have htag0 : keyVal.truncate 32 >>> 3 = 0#32 := eq_of_beq ‹_›; prog_enter; prog_steps_block; refine wpBlockTerm_args_eq (args2 := [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 5)]) (by decide +kernel) ?_; refine chCtx_elim_bupd_goal (by decide +kernel) fun _ => ?_
                      ipm enter; ipm update [hbp', hsp'] by (prostSubCursorOwn_forget_slice bufPtrPtr slicePtr dataPtr bs rest)
                      ipm have [ha8, ha40] by (Entails.of_eq (uninit_split_8 $(d.errBuf) 48 (by decide) (by decide)))
                      ipm goal apply by (by (try dsimp only [E, ChEnv.errState]); exact htag0_k hhi_eq hwt_lt htag0); ipm frame <;> (ipm goal apply by (ptsTo_nil_intro _) <;> ipm frame)
                    · exact hdisp_k hhi_eq hwt_lt (fun h0 => ‹¬ (_ = true)› (by rw [h0]; decide)))
              (fun wt_f hwt_tr8 hdk => by have hwt_lt : (keyVal &&& 7#64).toNat < 6 := pm_and7_lt6_of_tr8 keyVal wt_f hwt_tr8; (try dsimp only [E, ChEnv.wp, ChEnv.C, ChEnv.physNeed, ChEnv.slotsNeed, outCarry, outFldArgs, outSkipArgs, List.cons_append, List.nil_append]); $outDispTac:tactic))
          rest0 len hdv0 hr0_sub hr0_le hlen_le fuel
      have hEntry := ch_entry_gen E wt wtVal $(d.bOL) $(d.bErrRet) $(d.bErrStore) $roPreT _ outCarry hphys hslots hcan ($hvecInit) ($hvecMono) (fun pa sa hok => hCall_dv bs pa sa hbs_max hok) (fun hlin mErr bp pa' sa' e hmm hpa hsa => hErrRet wt hlin mErr bp 0 (by decide) pa' sa' e hmm hpa hsa) (hErrStore wt) ($entryNe2Arg)
        (fun rest0 len hwt hdv0 hr0_sub hr0_le hlen_le hvec0 hb0 => by subst hwt; exact hOutLoop rest0 len hdv0 hr0_sub hr0_le hlen_le rest0.length msg rest0 physAvail slotsAvail (Nat.le_refl _) (Nat.le_refl _) hr0_sub hvec0 rfl hb0)
        (fun hne2_k heq2_k => by
          (try dsimp only [E, ChEnv.wp, ChEnv.C, ChEnv.physNeed, ChEnv.slotsNeed, ChEnv.okState, ChEnv.errState, outCarry, List.cons_append, List.nil_append] at hne2_k heq2_k ⊢); clear * - hwt_tr hRo16 hne2_k heq2_k; prog_enter; prog_steps_block; split
          · have hwt_ne2 := pm_wt_ne2_of_tr32 hwt_tr (bne_iff_ne.mp ‹_›); refine chCtx_elim_bupd_goal (by decide +kernel) fun _ => ?_; ipm enter as [hro_u, ha16, ha48, hmsg, hbuf, hdata, hh]; ipm update [hbp', hsp'] consuming hbuf by (bufCursor_forget_slice bufPtrPtr slicePtr dataPtr bs)
            ipm have [ha8, [ha2, ha38]] consuming ha48 by (Entails.of_eq (ch_norm (uninit_48_for_err10_w16 $(d.errBuf)))); ipm exit; prog_enter; prog_steps_block; $entryNe2Body:tactic
          · have hwt_eq2 := pm_wt_eq2_of_tr32 hwt_tr (bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr ‹_›)); subst hwt_eq2; obtain ⟨sp, F, P_err, hcs, hPre, hres, herr_k⟩ := heq2_k rfl; prog_enter; prog_steps_block; refine Entails.trans hPre ?_; prog_ext_call hcs with F; { exact Entails.rfl }; intro rets
            rcases hres with herr_r | ⟨len, rest0, hr0_lt64, hok_r, hle_k, hgt_k⟩
            · refine Entails.trans (herr_r rets) ?_; ipm enter as [exists errPtr, [pure hr, hp]]; subst hr; ipm exit
              prog_steps_block; ipm enter; ipm goal apply by (herr_k errPtr); ipm frame
            · refine Entails.trans (hok_r rets) ?_; ipm enter as [pure hr, [hro16, ha16, ha48, hmsg, hcur, hdata, hh]]; subst hr; ipm exit
              prog_steps_block; ipm enter; ipm have [pure hcb, hbp, hsp, hlp] by (subCursor_expose_v5 bufPtrPtr slicePtr dataPtr bs rest0); ipm exit
              prog_enter; prog_steps_block
              suffices hre : ($roPreT ∗ $preSlotUT ∗ ptsToUninit $(d.errBuf) 48 ∗ $(d.Own) block msgPtr .full msg ∗ ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest0 ∗ ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail) ⊢ _ by
                ipm enter; ipm ctx norm; ipm goal apply by hre; ipm frame
                ipm goal apply by (subCursor_reclose_v5 bufPtrPtr slicePtr dataPtr bs rest0 hcb.1 hcb.2.1 hcb.2.2.1 hcb.2.2.2.1 hcb.2.2.2.2.1 hcb.2.2.2.2.2); ipm frame
              split
              · have hlen_le := pm_le_of_uge hr0_lt64 ‹_›; rw [pm_sub_len_eq hr0_lt64 hlen_le]
                $b8Step:tactic; ipm enter; ipm goal apply by (hle_k hlen_le); ipm frame
              · have hlen_gt := pm_lt_of_not_uge hr0_lt64 (Bool.eq_false_iff.mpr ‹_›); prog_enter; prog_steps_block; refine wpBlockTerm_args_eq (args2 := [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 7)]) (by decide +kernel) ?_; refine chCtx_elim_bupd_goal (by decide +kernel) fun _ => ?_; ipm enter as [hro_u, ha16, ha48, hmsg, hcur, hdata, hh]
                ipm update [hbp', hsp'] consuming hcur by (prostSubCursorOwn_forget_slice bufPtrPtr slicePtr dataPtr bs rest0); ipm have [ha8, ha40] consuming ha48 by (Entails.of_eq (uninit_split_8 $(d.errBuf) 48 (by decide) (by decide)))
                ipm goal apply by (by (try dsimp only [E, ChEnv.errState]); exact hgt_k hlen_gt); ipm frame <;> (ipm goal apply by (ptsTo_nil_intro _) <;> ipm frame))
      $entrySetup:tactic; ipm goal apply by hEntry; dsimp only [E]; ipm frame))
meta def mkInlVariantCmd (k : Nat) (topName fnL2 hints ccTable atom callOffs lowerSoundWith : Lean.Ident) : Lean.MacroM (Lean.TSyntax `command) := do
  let d ← mkVarDesc k
  let vecMaxTy ← match k with
    | 0 => `(term| Nat.max (optEncMax msg.sendingEk) (optDecMax msg.receivingCt1) + bs.length ≤ deps.maxVecCap)
    | 1 => `(term| optEncMax msg.sendingCt1 + bs.length ≤ deps.maxVecCap)
    | 2 => `(term| optEncMax msg.sendingHdr + bs.length ≤ deps.maxVecCap)
    | 3 => `(term| optDecMax msg.receivingEk + bs.length ≤ deps.maxVecCap)
    | 5 => `(term| optDecMax msg.receivingHdr + bs.length ≤ deps.maxVecCap)
    | 6 => `(term| optEncMax msg.sendingCt2 + bs.length ≤ deps.maxVecCap)
    | 7 => `(term| optEncMax msg.sendingEk + bs.length ≤ deps.maxVecCap)
    | 8 => `(term| optDecMax msg.receivingCt2 + bs.length ≤ deps.maxVecCap)
    | 9 => `(term| optDecMax msg.receivingEk + bs.length ≤ deps.maxVecCap)
    | 10 => `(term| Nat.max (optEncMax msg.sendingCt1) (optDecMax msg.receivingEk) + bs.length ≤ deps.maxVecCap)
    | _ => `(term| True)
  let mut topSig ← `(term|
    (hven_auth : AtomNoVeneers pl mergeAuthenticatorAtom.id authenticatorCallOffs) →
    AbiCallOk onExit (pl.atomAddr ($atom).id) ctx
      (prostMessageMergeUnifiedSpec $(d.Own) $(d.Own) $(d.mf) heap block wt 99 3 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail (msgPhysNeedU mode $(d.mf) $(d.sc) deps.stepPhys deps.errPhys 3 wt () msg bs 99) (msgSlotsNeedU mode $(d.mf) $(d.sc) deps.stepSlots deps.errSlots 3 wt () msg bs 99) (deps.stackNeedU 2 5600)))
  if d.hasPd then topSig ← `(term| (hven_pd : AtomNoVeneers pl mergePolyDecoderAtom.id polyDecoderCallOffs) → $topSig)
  if d.hasPe then topSig ← `(term| (hven_pe : AtomNoVeneers pl mergePolyEncoderAtom.id polyEncoderCallOffs) → $topSig)
  if d.isDir then topSig ← `(term| (hven_uc : AtomNoVeneers pl ($(d.ucAtom)).id $(d.ucOffs)) → $topSig)
  topSig ← `(term| (h_ro_cst8_48 : ctx ⊢ RODataAtomLoaded cst8_off48Atom pl) → (hven : AtomNoVeneers pl ($atom).id $callOffs) → $topSig)
  if d.is144 then topSig ← `(term| (h_ro_cst16 : ctx ⊢ RODataAtomLoaded $(d.roCst16Atom) pl) → $topSig)
  topSig ← `(term| (hcode_auth : ctx ⊢ CodeAtomLoaded mergeAuthenticatorAtom pl) → $topSig)
  if d.hasPd then topSig ← `(term| (hcode_pd : ctx ⊢ CodeAtomLoaded mergePolyDecoderAtom pl) → $topSig)
  if d.hasPe then topSig ← `(term| (hcode_pe : ctx ⊢ CodeAtomLoaded mergePolyEncoderAtom pl) → $topSig)
  if d.isDir then topSig ← `(term| (hcode_uc : ctx ⊢ CodeAtomLoaded $(d.ucAtom) pl) → $topSig)
  topSig ← `(term| (hcan : mode = .canon → (mergeMsgCanon $(d.mf) $(d.sc) wt () msg bs 99).isSome = true) → (hcode : ctx ⊢ CodeAtomLoaded $atom pl) → $topSig)
  if d.hasPoly then topSig ← `(term| (hvec_max : $vecMaxTy) → (hgrow_min : mode = .linear → 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots) → $topSig)
  let i_vm ← `(ident| hvec_max); let i_gm ← `(ident| hgrow_min); let i_cn ← `(ident| hcan); let i_cd ← `(ident| hcode); let i_cu ← `(ident| hcode_uc); let i_ce ← `(ident| hcode_pe)
  let i_cp ← `(ident| hcode_pd); let i_ca ← `(ident| hcode_auth); let i_r16 ← `(ident| h_ro_cst16); let i_r8 ← `(ident| h_ro_cst8_48); let i_v ← `(ident| hven); let i_vu ← `(ident| hven_uc); let i_ve ← `(ident| hven_pe); let i_vp ← `(ident| hven_pd); let i_va ← `(ident| hven_auth)
  let iIds : Array Lean.Ident := (if d.hasPoly then #[i_vm, i_gm] else #[]) ++ #[i_cn, i_cd] ++ (if d.isDir then #[i_cu] else #[]) ++ (if d.hasPe then #[i_ce] else #[]) ++ (if d.hasPd then #[i_cp] else #[]) ++ #[i_ca] ++ (if d.is144 then #[i_r16] else #[]) ++ #[i_r8, i_v] ++ (if d.isDir then #[i_vu] else #[]) ++ (if d.hasPe then #[i_ve] else #[]) ++ (if d.hasPd then #[i_vp] else #[]) ++ #[i_va]
  let introTerms : Array (Lean.TSyntax `term) := iIds.map (fun x => ⟨x.raw⟩)
  let bytesArm ← if d.hasBytes then `(term| (s = $(d.symBytes) ∧ c = 3 ∧ ∃ (fresh : Bool) (wt_f : WireType) (vecPtr : BitVec 64) (oldBs cur : List (BitVec 8)) (pa sa : Nat),
      cur.length ≤ deps.maxWireLen ∧ (mode = .canon → fresh = true ∧ ∃ nb r', mergeBytes wt_f cur = .ok (nb, r')) ∧
      sp = chBytesV5Spec 3 fresh heap block wt_f vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs cur pa sa (bytesCostP mode deps.bytesPhys wt_f cur) (bytesCostS mode deps.bytesSlots wt_f cur)))
    else `(term| False)
  let peArm ← if d.hasPe then `(term| (s = $(d.symPe) ∧ c = $(d.ccPoly) ∧ ∃ (subPtr : BitVec 64) (sInit : PolynomialEncoder) (cur : List (BitVec 8)) (pa sa : Nat) (wt_f : WireType),
      cur.length ≤ deps.maxWireLen ∧ sInit.pts.length + cur.length ≤ deps.maxVecCap ∧ sInit.polys.length + cur.length ≤ deps.maxVecCap ∧
      (mode = .canon → (mergeMsgCanon PolynomialEncoder.mergeField polyEncStepCanon wt_f () sInit cur 98).isSome = true) ∧
      sp = chSubV5 $(d.ccPoly) mode (fun b p _ u => PolyEncFlexOwn (mode == .canon) b p u) PolynomialEncoderPBOwn PolynomialEncoder.mergeField polyEncStepCanon heap block deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 98 1 wt_f () subPtr bufPtrPtr slicePtr dataPtr dq sInit bs cur pa sa))
    else `(term| False)
  let pdArm ← if d.hasPd then `(term| (s = $(d.symPd) ∧ c = $(d.ccPoly) ∧ ∃ (subPtr : BitVec 64) (sInit : PolynomialDecoder) (cur : List (BitVec 8)) (pa sa : Nat) (wt_f : WireType),
      cur.length ≤ deps.maxWireLen ∧ sInit.pts.length + cur.length ≤ deps.maxVecCap ∧
      (mode = .canon → (mergeMsgCanon PolynomialDecoder.mergeField polyDecStepCanon wt_f () sInit cur 98).isSome = true) ∧
      sp = chSubV5 $(d.ccPoly) mode (fun b p _ u => PolyDecFlexOwn (mode == .canon) b p u) PolynomialDecoderPBOwn PolynomialDecoder.mergeField polyDecStepCanon heap block deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 98 1 wt_f () subPtr bufPtrPtr slicePtr dataPtr dq sInit bs cur pa sa))
    else `(term| False)
  let bySnd ← if d.hasBytes then `(tactic| (
      rcases hby with ⟨hs, hc, fresh, wt_f, vecPtr, oldBs, cur, pa, sa, hlen, hcanB, hsp⟩; subst hs hc hsp
      ch_cc_eq hcc c hLk $ccTable, 3, 3, 1
      subst hcc; rw [show ext.symAddr $(d.symBytes) = pl.atomAddr bytesMergeAtom.id from rfl]; exact chBytesV5Spec_sound hSig (Nat.le_refl _) (sub_bytes_merge_u_ok deps fresh wt_f vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs cur pa sa hlen hcanB)))
    else `(tactic| cases hby)
  let peSnd ← if d.hasPe then `(tactic| (
      rcases hpe with ⟨hs, hc, subPtr, sInit, cur, pa, sa, wt_f, hlen, hpts, hpol, hcanS, hsp⟩; subst hs hc hsp
      ch_cc_eq hcc c hLk $ccTable, $(d.ccPoly), 3, 1
      subst hcc; rw [show ext.symAddr $(d.symPe) = pl.atomAddr mergePolyEncoderAtom.id from rfl]; exact chSubMsgV5Spec_sound hSig (Nat.le_refl _) (sub_message_merge_u_ok (merge_polynomial_encoder_unified_atom_ok deps subPtr bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) dq sInit cur pa sa wt_f hlen hpts hpol hgrow_min hcanS hcode_pe hven_pe))))
    else `(tactic| cases hpe)
  let pdSnd ← if d.hasPd then `(tactic| (
      rcases hpd with ⟨hs, hc, subPtr, sInit, cur, pa, sa, wt_f, hlen, hpts, hcanS, hsp⟩; subst hs hc hsp
      ch_cc_eq hcc c hLk $ccTable, $(d.ccPoly), 3, 1
      subst hcc; rw [show ext.symAddr $(d.symPd) = pl.atomAddr mergePolyDecoderAtom.id from rfl]; exact chSubMsgV5Spec_sound hSig (Nat.le_refl _) (sub_message_merge_u_ok (merge_polynomial_decoder_unified_atom_ok deps subPtr bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) dq sInit cur pa sa wt_f hlen hpts hgrow_min hcanS hcode_pd hven_pd))))
    else `(tactic| cases hpd)
  let allocaSz := Lean.Syntax.mkNumLit (if d.is144 then "64" else "48")
  let optBytesSym ← if d.hasBytes then `(term| some $(d.symBytes)) else `(term| (none : Option SymId))
  let bytesStkT ← if d.hasBytes then `(term| deps.bytesStack) else `(term| 0)
  let bytesStkLe ← if d.hasBytes then `(term| AutoArm64W1S3StepDefs.stackNeedU_bytes_le deps 2 5600 ($hints).frameSize (by dsimp only [$hints:term]; omega) (by dsimp only [$hints:term]; omega)) else `(term| Nat.zero_le _)
  let authStkT ← if d.isDir then `(term| deps.stackNeedU 1 5472) else `(term| deps.stackNeedU 0 5360)
  let authStkLe ← if d.isDir then `(term| AutoArm64W1S3StepDefs.stackNeedU_sub_le deps 1 2 5472 5600 ($hints).frameSize (by decide) (by dsimp only [$hints:term]; omega) (by dsimp only [$hints:term]; omega))
                  else `(term| AutoArm64W1S3StepDefs.stackNeedU_sub_le deps 0 2 5360 5600 ($hints).frameSize (by decide) (by dsimp only [$hints:term]; omega) (by dsimp only [$hints:term]; omega))
  let authArm ← if d.isDir then `(term| (s = $(d.symAuth) ∧ c = $(d.ccAuth) ∧ ∃ (uPtr : BitVec 64) (uInit : $(d.U)) (cur : List (BitVec 8)) (pa sa : Nat) (wt_f : WireType),
      cur.length ≤ deps.maxWireLen ∧ (mode = .canon → (mergeMsgCanon $(d.umf) $(d.usc) wt_f $(d.uFrInit) uInit cur 98).isSome = true) ∧
      sp = chSubV5 $(d.ccAuth) mode (fun b p _ u => $(d.UFlex) $(d.uFrInit) b p u) $(d.UOwn) $(d.umf) $(d.usc) heap block deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 98 2 wt_f $(d.uFrInit) uPtr bufPtrPtr slicePtr dataPtr dq uInit bs cur pa sa))
    else `(term| (s = $(d.symAuth) ∧ c = $(d.ccAuth) ∧ ∃ (subPtr : BitVec 64) (fr0 : Bool × Bool) (aInit : ProtoAuthenticator) (cur : List (BitVec 8)) (pa sa : Nat) (wt_f : WireType),
      cur.length ≤ deps.maxWireLen ∧ (mode = .canon → (mergeMsgCanon ProtoAuthenticator.mergeField authStepCanon wt_f fr0 aInit cur 97).isSome = true) ∧
      sp = chSubV5 $(d.ccAuth) mode (fun b p _ a => AuthFlexOwn fr0 b p a) ProtoAuthenticatorOwn ProtoAuthenticator.mergeField authStepCanon heap block deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 97 1 wt_f fr0 subPtr bufPtrPtr slicePtr dataPtr dq aInit bs cur pa sa))
  let authSnd ← if d.isDir then `(tactic| (
      rcases hau with ⟨hs, hc, uPtr, uInit, cur, pa, sa, wt_f, hlen, hcanS, hsp⟩; subst hs hc hsp
      ch_cc_eq hcc c hLk $ccTable, $(d.ccAuth), 3, 1
      subst hcc; rw [show ext.symAddr $(d.symAuth) = pl.atomAddr ($(d.ucAtom)).id from rfl]; exact chSubMsgV5Spec_sound hSig (Nat.le_refl _) (sub_message_merge_u_ok ($(d.ucMerge) deps uPtr bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) dq $(d.uFrInit) uInit cur pa sa wt_f hlen hcanS hcode_uc hcode_auth h_ro_cst8_48 hven_uc hven_auth))))
    else `(tactic| (
      rcases hau with ⟨hs, hc, subPtr, fr0, aInit, cur, pa, sa, wt_f, hlen, hcanA, hsp⟩; subst hs hc hsp
      ch_cc_eq hcc c hLk $ccTable, $(d.ccAuth), 3, 1
      subst hcc; rw [show ext.symAddr $(d.symAuth) = pl.atomAddr mergeAuthenticatorAtom.id from rfl]; exact chSubMsgV5Spec_sound hSig (Nat.le_refl _) (sub_message_merge_u_ok (merge_authenticator_unified_atom_ok deps subPtr bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) dq fr0 aInit cur pa sa wt_f hlen hcanA hcode_auth h_ro_cst8_48 hven_auth))))
  let hCallAuthTac ← if d.isDir then `(tactic| have hCall_auth : ∀ (uPtr : BitVec 64) (uInit : $(d.U)) (cur : List (BitVec 8)) (pa sa : Nat) (wt_f : WireType),
          cur.length ≤ deps.maxWireLen → (mode = .canon → (mergeMsgCanon $(d.umf) $(d.usc) wt_f $(d.uFrInit) uInit cur 98).isSome = true) →
          ext.calls $(d.symAuth) $(d.ccAuth) (chSubV5 $(d.ccAuth) mode (fun b p _ u => $(d.UFlex) $(d.uFrInit) b p u) $(d.UOwn) $(d.umf) $(d.usc) heap block deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 98 2 wt_f $(d.uFrInit) uPtr bufPtrPtr slicePtr dataPtr dq uInit bs cur pa sa) :=
        fun uPtr uInit cur pa sa wt_f hl hc => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, uPtr, uInit, cur, pa, sa, wt_f, hl, hc, rfl⟩)))))
    else `(tactic| have hCall_auth : ∀ (subPtr : BitVec 64) (fr0 : Bool × Bool) (aInit : ProtoAuthenticator) (cur : List (BitVec 8)) (pa sa : Nat) (wt_f : WireType),
          cur.length ≤ deps.maxWireLen → (mode = .canon → (mergeMsgCanon ProtoAuthenticator.mergeField authStepCanon wt_f fr0 aInit cur 97).isSome = true) →
          ext.calls $(d.symAuth) $(d.ccAuth) (chSubV5 $(d.ccAuth) mode (fun b p _ a => AuthFlexOwn fr0 b p a) ProtoAuthenticatorOwn ProtoAuthenticator.mergeField authStepCanon heap block deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 97 1 wt_f fr0 subPtr bufPtrPtr slicePtr dataPtr dq aInit bs cur pa sa) :=
        fun sp fr0 ai cur pa sa wf hl hc => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, sp, fr0, ai, cur, pa, sa, wf, hl, hc, rfl⟩)))))
  let lowApp ← if d.is144 then `(term| $lowerSoundWith onExit pl ctx envCtx (deps.stackNeedU 2 5600 - ($hints).frameSize) (fun d => stackOf d.sym) hcode hVenLoaded ?_ ?_ ?_ ?_) else `(term| $lowerSoundWith onExit pl ctx envCtx (deps.stackNeedU 2 5600 - ($hints).frameSize) (fun d => stackOf d.sym) hcode hVenLoaded ?_ ?_ ?_)
  let lowGot ← if d.is144 then `(tactic| (rw [hSym]; dsimp only [$hints:term]; simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]; dsimp only [ext, chSymAddr, chTargetBase, $hints:term, LinkPlacement.resolveTarget, LinkPlacement.targetBase]; (try simp only [bv64_add_ofInt_zero, bv64_sub_ofInt_zero, BitVec.add_zero, BitVec.sub_zero]) <;> rfl)) else `(tactic| skip)
  let lowerCall ← `(tactic| (
      refine arm64NoTpidrWith_mono_stackNeed hFrameLe ($lowApp)
      · dsimp only [$hints:term]; simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]; repeat (first | apply And.intro | exact hStackLeAll _ (by decide))
      · intro desc calleeCc sig sp hMem; revert calleeCc sig sp; revert desc hMem; dsimp only [$hints:term]; simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
        repeat (first | apply And.intro | (intro calleeCc sig sp hLk hSig hCall; refine ⟨rfl, ?_⟩; dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; (try simp only [bv64_add_ofInt_zero, BitVec.add_zero]); exact fnSpecAt_addr_eq rfl (hEnv _ _ calleeCc sig sp hLk hSig hCall)))
      · rw [hSym]; dsimp only [$hints:term]; simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
        repeat (first | apply And.intro | (dsimp only [ext, chSymAddr, chTargetBase, $hints:term, LinkPlacement.resolveTarget, LinkPlacement.targetBase]; (try simp only [bv64_add_ofInt_zero, BitVec.add_zero]) <;> rfl))
      $lowGot:tactic))
  let baseHelpers ← mkInlBaseHelpersTac d fnL2 hints; let outLoopEntry ← mkInlOutLoopEntryTac d fnL2
  `(
    set_option maxHeartbeats 1600000 in
    public theorem $topName {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp} (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
        (msg : $(d.M)) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) (wt : WireType) (hbs_max : bs.length ≤ deps.maxWireLen) : $topSig := by
      intro $introTerms*
      let stackOf : SymId → Nat := fun s =>
        if s == 100 then deps.stackNeedU 2 5600
        else if s == 0 then deps.varintStack
        else if s == 1 then if mode == .linear then 32 + deps.allocStack else 0
        else if s == $(d.symPush) then if mode == .linear then 176 + Nat.max deps.allocStack deps.reallocStack else 0
        else if s == $(d.symSkip) then if mode == .linear then deps.skipStack else 0
        else if ($optBytesSym : Option SymId).any (· == s) then $bytesStkT
        else if (some $(d.symAuth) : Option SymId).any (· == s) then $authStkT
        else deps.stackNeedU 0 5424
      have hStackLeAll : ∀ s : SymId, s ≠ 100 → stackOf s ≤ deps.stackNeedU 2 5600 - ($hints).frameSize :=
        ch_stackLeAll_gen deps ($hints).frameSize (by dsimp only [$hints:term]; omega) (by dsimp only [$hints:term]; omega)
          $(d.symPush) $(d.symSkip) $optBytesSym (some $(d.symAuth)) $bytesStkT $authStkT (deps.stackNeedU 0 5424)
          $bytesStkLe
          $authStkLe
          (AutoArm64W1S3StepDefs.stackNeedU_sub_le deps 0 2 5424 5600 ($hints).frameSize (by decide) (by dsimp only [$hints:term]; omega) (by dsimp only [$hints:term]; omega))
      let ext : Arm64EnvCtx :=
        { symAddr := chSymAddr $atom $hints pl 100, callConvs := $ccTable, callsInd := fun _ _ _ => False
          calls := fun s c sp => (s = 0 ∧ c = 1 ∧ ∃ (cur : List (BitVec 8)) (pa sa : Nat), cur.length ≤ deps.maxWireLen ∧ (mode = .linear ∨ ∃ val r, decodeVarint cur = .ok (val, r)) ∧ sp = chDvV5Spec heap block bufPtrPtr slicePtr dataPtr dq bs cur pa sa deps.varintPhys deps.varintSlots) ∨ (s = 1 ∧ c = 2 ∧ ∃ (kindPtr : BitVec 64) (initBytes : List (BitVec 8)) (pa sa : Nat),
              mode = .linear ∧ sp = chErrFromV5Spec heap block kindPtr initBytes 0 pa sa) ∨
            (s = $(d.symPush) ∧ c = 5 ∧ ∃ (selfPtr boxPtr : BitVec 64) (entry : ProstStackEntry) (k pa sa : Nat), mode = .linear ∧ sp = chErrPushV5Spec heap block selfPtr boxPtr entry k pa sa) ∨
            (s = $(d.symSkip) ∧ c = $(d.ccSkip) ∧ ∃ (wt_f : WireType) (tag : BitVec 32) (depth : Nat) (cur : List (BitVec 8)) (pa sa : Nat), mode = .linear ∧ depth ≤ 98 ∧ cur.length ≤ deps.maxWireLen ∧ sp = chSkipV5Spec $(d.ccSkip) heap block wt_f tag depth bufPtrPtr slicePtr dataPtr dq bs cur pa sa deps.skipPhys deps.skipSlots) ∨
            $authArm ∨
            $bytesArm ∨ $peArm ∨ $pdArm }
      have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv := by
        intro s cId c sig sp hCall hLk hSig; dsimp only [ext] at hCall hLk
        rcases hCall with hdv | hef | hep | hsk | hau | hby | hpe | hpd
        · rcases hdv with ⟨hs, hc, cur, pa, sa, hlen, hok, hsp⟩; subst hs hc hsp
          ch_cc_eq hcc c hLk $ccTable, 1, 1, 2
          subst hcc; rw [show ext.symAddr 0 = pl.atomAddr decodeVarintAtom.id from rfl]; exact chDvV5Spec_sound hSig (Nat.le_refl _) (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs cur pa sa hlen hok)
        · rcases hef with ⟨hs, hc, kp, ib, pa, sa, hlin, hsp⟩; subst hs hc hsp
          ch_cc_eq hcc c hLk $ccTable, 2, 1, 1
          subst hcc; rw [show ext.symAddr 1 = pl.symAddr extProstDecodeErrorFromSym from rfl]; exact chErrFromV5Spec_sound hSig (by subst hlin; exact Nat.le_refl _) (err_from_uninit_u_ok deps hlin kp ib 0 pa sa)
        · rcases hep with ⟨hs, hc, sp_, bp, en, k, pa, sa, hlin, hsp⟩; subst hs hc hsp
          ch_cc_eq hcc c hLk $ccTable, 5, 5, 0
          subst hcc; rw [show ext.symAddr $(d.symPush) = pl.symAddr extProstDecodeErrorPushSym from rfl]; exact chErrPushV5Spec_sound hSig (by subst hlin; exact Nat.le_refl _) (err_push_wrap_u_ok deps hlin sp_ bp en k pa sa)
        · rcases hsk with ⟨hs, hc, wt_f, tag, depth, cur, pa, sa, hlin, hd_le, hlen, hsp⟩; subst hs hc hsp
          ch_cc_eq hcc c hLk $ccTable, $(d.ccSkip), 4, 1
          subst hcc; rw [show ext.symAddr $(d.symSkip) = pl.atomAddr skipFieldAtom.id from rfl]; exact chSkipV5Spec_sound hSig (by subst hlin; exact Nat.le_refl _) (sub_skip_field_u_ok deps hlin wt_f tag depth bufPtrPtr slicePtr dataPtr dq bs cur pa sa hlen)
        · $authSnd:tactic
        · $bySnd:tactic
        · $peSnd:tactic
        · $pdSnd:tactic
      have hVenLoaded : ctx ⊢ AtomVeneersLoaded $atom pl := atomVeneersLoaded_of_atomNoVeneers hven (by decide +kernel)
      have hLower : ∀ (envCtx : Arm64EnvCtx), envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs → (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp), ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf s) .sysv = some sig →
          envCtx.calls s cId sp → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig sp)) → Arm64AbiLowerSoundTermNoTpidrWith onExit (ext.symAddr 100) ctx envCtx (aapcs64CallConv 3 1 0 0 false) (stackOf 100) .sysv (fun ab => ProofLib.Arm64.V4.FrameChunksAbLayout ($hints).frameSize ($hints).chunks ab) $fnL2 := by
        intro envCtx hSym _ _ hEnv
        have hFrameLe : ($hints).frameSize + (deps.stackNeedU 2 5600 - ($hints).frameSize) ≤ stackOf 100 := by have hfl := AutoArm64W1S3StepDefs.stackNeedU_frame_le deps 2 5600 ($hints).frameSize (by dsimp only [$hints:term]; omega) (by dsimp only [$hints:term]; omega); change ($hints).frameSize + (deps.stackNeedU 2 5600 - ($hints).frameSize) ≤ deps.stackNeedU 2 5600; omega
        rw [show ext.symAddr 100 = pl.atomAddr ($atom).id from rfl]; $lowerCall:tactic
      refine liftV5_prostMerge_abiCallOk $atom $fnL2 ext stackOf 100 $allocaSz rfl rfl rfl rfl rfl hExtSound (fun ab => ProofLib.Arm64.V4.FrameChunksAbLayout ($hints).frameSize ($hints).chunks ab) hLower ?_; intro ab wtVal hab0 hwt_tr hbs_lt62 hphys hslots; clear hExtSound hVenLoaded hLower hStackLeAll stackOf hcode hcode_auth h_ro_cst8_48 hven hven_auth
      $(← if d.is144 then `(tactic| have hRo16 : ext.symAddr 2 = pl.atomAddr ($(d.roCst16Atom)).id := rfl) else `(tactic| have hRo16 : True := trivial)):tactic
      have hCall_dv : ∀ (cur : List (BitVec 8)) (pa sa : Nat), cur.length ≤ deps.maxWireLen → (mode = .linear ∨ ∃ val r, decodeVarint cur = .ok (val, r)) → ext.calls 0 1 (chDvV5Spec heap block bufPtrPtr slicePtr dataPtr dq bs cur pa sa deps.varintPhys deps.varintSlots) := fun cur pa sa hl hok => Or.inl ⟨rfl, rfl, cur, pa, sa, hl, hok, rfl⟩
      have hCall_ef : ∀ (kindPtr : BitVec 64) (initBytes : List (BitVec 8)) (pa sa : Nat), mode = .linear → ext.calls 1 2 (chErrFromV5Spec heap block kindPtr initBytes 0 pa sa) := fun kp ib pa sa hlin => Or.inr (Or.inl ⟨rfl, rfl, kp, ib, pa, sa, hlin, rfl⟩)
      have hCall_ep : ∀ (selfPtr boxPtr : BitVec 64) (entry : ProstStackEntry) (k pa sa : Nat), mode = .linear → ext.calls $(d.symPush) 5 (chErrPushV5Spec heap block selfPtr boxPtr entry k pa sa) := fun sp bp en k pa sa hlin => Or.inr (Or.inr (Or.inl ⟨rfl, rfl, sp, bp, en, k, pa, sa, hlin, rfl⟩))
      have hCall_sk : ∀ (wt_f : WireType) (tag : BitVec 32) (depth : Nat) (cur : List (BitVec 8)) (pa sa : Nat), mode = .linear → depth ≤ 98 → cur.length ≤ deps.maxWireLen → ext.calls $(d.symSkip) $(d.ccSkip) (chSkipV5Spec $(d.ccSkip) heap block wt_f tag depth bufPtrPtr slicePtr dataPtr dq bs cur pa sa deps.skipPhys deps.skipSlots) :=
        fun wt_f tag dep cur pa sa hlin hd hl => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, wt_f, tag, dep, cur, pa, sa, hlin, hd, hl, rfl⟩)))
      $hCallAuthTac:tactic
      $(← if d.hasBytes then `(tactic| have hCall_bytes : ∀ (fresh : Bool) (wt_f : WireType) (vecPtr : BitVec 64) (oldBs cur : List (BitVec 8)) (pa sa : Nat),
          cur.length ≤ deps.maxWireLen → (mode = .canon → fresh = true ∧ ∃ nb r', mergeBytes wt_f cur = .ok (nb, r')) →
          ext.calls $(d.symBytes) 3 (chBytesV5Spec 3 fresh heap block wt_f vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs cur pa sa (bytesCostP mode deps.bytesPhys wt_f cur) (bytesCostS mode deps.bytesSlots wt_f cur)) :=
        fun fr wf vp ob cur pa sa hl hc => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, fr, wf, vp, ob, cur, pa, sa, hl, hc, rfl⟩)))))) else `(tactic| have hCall_bytes : True := trivial)):tactic
      $(← if d.hasPe then `(tactic| have hCall_pe : ∀ (subPtr : BitVec 64) (sInit : PolynomialEncoder) (cur : List (BitVec 8)) (pa sa : Nat) (wt_f : WireType),
          cur.length ≤ deps.maxWireLen → sInit.pts.length + cur.length ≤ deps.maxVecCap → sInit.polys.length + cur.length ≤ deps.maxVecCap →
          (mode = .canon → (mergeMsgCanon PolynomialEncoder.mergeField polyEncStepCanon wt_f () sInit cur 98).isSome = true) →
          ext.calls $(d.symPe) $(d.ccPoly) (chSubV5 $(d.ccPoly) mode (fun b p _ u => PolyEncFlexOwn (mode == .canon) b p u) PolynomialEncoderPBOwn PolynomialEncoder.mergeField polyEncStepCanon heap block deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 98 1 wt_f () subPtr bufPtrPtr slicePtr dataPtr dq sInit bs cur pa sa) :=
        fun sp si cur pa sa wf hl h1 h2 hc => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, sp, si, cur, pa, sa, wf, hl, h1, h2, hc, rfl⟩))))))) else `(tactic| have hCall_pe : True := trivial)):tactic
      $(← if d.hasPd then `(tactic| have hCall_pd : ∀ (subPtr : BitVec 64) (sInit : PolynomialDecoder) (cur : List (BitVec 8)) (pa sa : Nat) (wt_f : WireType),
          cur.length ≤ deps.maxWireLen → sInit.pts.length + cur.length ≤ deps.maxVecCap →
          (mode = .canon → (mergeMsgCanon PolynomialDecoder.mergeField polyDecStepCanon wt_f () sInit cur 98).isSome = true) →
          ext.calls $(d.symPd) $(d.ccPoly) (chSubV5 $(d.ccPoly) mode (fun b p _ u => PolyDecFlexOwn (mode == .canon) b p u) PolynomialDecoderPBOwn PolynomialDecoder.mergeField polyDecStepCanon heap block deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 98 1 wt_f () subPtr bufPtrPtr slicePtr dataPtr dq sInit bs cur pa sa) :=
        fun sp si cur pa sa wf hl h1 hc => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, sp, si, cur, pa, sa, wf, hl, h1, hc, rfl⟩))))))) else `(tactic| have hCall_pd : True := trivial)):tactic
      revert hRo16 hCall_dv hCall_ef hCall_ep hCall_sk hCall_auth hCall_bytes hCall_pe hCall_pd; generalize ext = ext_op; clear ext; revert ext_op; intro ext hRo16 hCall_dv hCall_ef hCall_ep hCall_sk hCall_auth hCall_bytes hCall_pe hCall_pd; $baseHelpers:tactic; $outLoopEntry:tactic
  )

set_option linter.unusedVariables false in
macro "def_v5_variant" kind:num topName:ident fnL2:ident hints:ident ccTable:ident atom:ident callOffs:ident lowerSoundWith:ident : command =>
  mkInlVariantCmd kind.getNat topName fnL2 hints ccTable atom callOffs lowerSoundWith

end LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedBase
