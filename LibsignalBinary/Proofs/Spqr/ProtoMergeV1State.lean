/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeV1Vec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeV1Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergePolyDec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergePolyEnc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoProtoChunkedEngine -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ProtoMergeUnchunked
import LibsignalBinary.Proofs.Spqr.ProtoMergeV1StateLoop
import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedV0
import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedV1
import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedV2
import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedV3
import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedV4
import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedV5
import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedV6
import LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedV7

/-!
# SPQR v1.6.0 `V1State` `prost::encoding::message::merge` Top-Level V5 Proof (`ProtoMergeV1State`)

Wires `ProtoMergeV1StateLoop.merge_v1_state_deps_v5_ok` with the 11 chunked merge contracts from
`ProtoMergeChunkedV0`..`ProtoMergeChunkedV7` and exports the public placement, loaded-context,
drop-dependency, stack-need, and top-level `AbiCallOk` contracts (`merge_v1_state_unified_atom_ok`,
`merge_v1_state_atom_ok`) for `mergeV1StateAtom` (`depth = 100`, `maxStack = 4`).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeV1State

open Arm64 (leBytes16 leBytes32 leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk AbiSpec MachineRegs SepProp SepPersistent Dfrac Entails emp ptsTo ptsToU64 ptsToUninit
  length_leBytes64 length_leBytes128
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_elim_left sepConj_elim_right
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_merge_step bupd_frame_l bupd_frame_r bupd_mono bupd_trans)
open AtomSep.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_extract_slice)
open AtomSep.ABI.V2 (AtomVeneersLoaded CallSig CallSpec FnSpecAt atomVeneersLoaded_of_relocs)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (PolynomialEncoder PolynomialDecoder V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr RECURSION_LIMIT decodeVarint decodeKey skipField mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (mergeLoopBin protoPrefixStep_v1State_mergeField)
open LibsignalBinary.Generated.Spqr (
  cst8_off48Atom cst16_off0Atom cst16_off10Atom cst16_off20Atom cst16_off30Atom
  cst16_off40Atom cst16_off50Atom cst16_off60Atom cst16_off70Atom)
open LibsignalBinary.Proofs.Wire.Prost (ProstStackEntry)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn SpqrByteVecSliceOwn
  SpqrNestedByteVecOwn ProtoAuthenticatorOwn ProtoPolyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (nicheMinus2Word
  OptProtoAuthenticatorOwn PolynomialEncoderPBOwn OptPolyEncoderPBOwn
  PolynomialDecoderPBOwn OptPolyDecoderPBOwn
  UnchunkedKeysUnsampledPBOwn OptUnchunkedKeysUnsampledPBOwn
  UnchunkedCt1SentPBOwn OptUnchunkedCt1SentPBOwn
  UnchunkedCt1SentEkReceivedPBOwn OptUnchunkedCt1SentEkReceivedPBOwn
  UnchunkedCt2SentPBOwn OptUnchunkedCt2SentPBOwn
  ChunkedKeysUnsampledPBOwn ChunkedKeysSampledPBOwn ChunkedHeaderSentPBOwn
  ChunkedCt1ReceivedPBOwn ChunkedEkSentCt1ReceivedPBOwn ChunkedNoHeaderReceivedPBOwn
  ChunkedHeaderReceivedPBOwn ChunkedCt1SampledPBOwn ChunkedEkReceivedCt1SampledPBOwn
  ChunkedCt1AcknowledgedPBOwn ChunkedCt2SampledPBOwn V1StatePBOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (dropGlueSpec)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn ProstDecodeErrOwn prostMessageMergeSpec)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (
  mergeAuthenticatorAtom mergePolyDecoderAtom mergePolyEncoderAtom
  mergeUnchunkedEkSentCt1ReceivedAtom mergeUnchunkedCt1SentAtom
  mergeChunkedKeysUnsampledAtom mergeChunkedKeysSampledAtom mergeChunkedHeaderSentAtom
  mergeChunkedCt1ReceivedAtom mergeChunkedEkSentCt1ReceivedAtom mergeChunkedNoHeaderReceivedAtom
  mergeChunkedHeaderReceivedAtom mergeChunkedCt1SampledAtom mergeChunkedEkRecvCt1SampledAtom
  mergeChunkedCt1AcknowledgedAtom mergeChunkedCt2SampledAtom
  mergeV1StateAtom mergeV1StateJtAtom decodeVarintAtom skipFieldAtom
  dropOptInnerStateAtom dropPolyEncoderPbAtom dropChunkedHeaderSentPbAtom
  dropChunkedCt1ReceivedPbAtom dropChunkedHeaderReceivedPbAtom dropChunkedNoHeaderReceivedPbAtom
  dropChunkedEkSentCt1ReceivedPbAtom dropUnchunkedCt1SentEkReceivedPbAtom
  ProstSubCursorOwn prostSubCursorOwn_init prostDecodeErrOwn_mono
  prostErrStepPhys prostErrStepSlots decodeVarint_suffix
  decodeKey_err_of_hi32 decodeKey_err_of_wt_ge6
  decodeKey_err_of_zero_tag decodeKey_ok_of_checks skipField_suffix mergeMessage_suffix
  mergePhysNeed mergeSlotsNeed)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (AtomNoVeneers SpqrProtoCodecDeps
  prostSubCursorOwn_finish_ok prostSubCursorOwn_forget_slice
  freeBlockNoRefundSpec prostErrFromUninitSpec prostErrPushWrapSpec
  subDecodeVarintSpec subSkipFieldSpec)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (optEncMax optDecMax v1InnerMaxVecLen v1MaxVecLen)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeMsgCanon
  msgPhysNeedU msgSlotsNeedU LoopBudgetU prostMessageMergeUnifiedSpec subMessageMergeUnifiedSpec
  SpqrProtoCodecDepsU
  loopBudgetU_init loopBudgetU_has_step_lin loopBudgetU_decode_varint_ok_or_lin
  loopU_exit_ok loopU_err_of_eof loopU_err_of_dk loopU_step_not_canon loopU_err_of_field
  loopU_ok_of_field
  sub_decode_varint_u_ok sub_skip_field_u_ok sub_message_merge_u_ok
  err_from_uninit_u_ok err_push_wrap_u_ok)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (
  chunkedKUStepCanon chunkedKSStepCanon chunkedHSStepCanon chunkedCRStepCanon
  chunkedESCRStepCanon chunkedNHRStepCanon chunkedHRStepCanon chunkedCSStepCanon
  chunkedERCSStepCanon chunkedCAStepCanon chunkedC2SStepCanon v1StateStepCanon
  spqrProtoCodecDepsToU need_ge_varint_u loopBudgetU_varint_le
  entry_err_wt_is_linear entry_dv_ok_or_lin entry_err_dv_is_linear entry_err_len_is_linear)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1Base (v1StateCallOffs v1DropContract V1MergeDepsU
  v1_sub_need_le_u v1_sub_ok_loopU v1_sub_err_rem_u)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1Vec (V1Word0Spec v1StatePBOwn_peek_word0_spec
  chunkedKeysSampled_eq_ct1Received unchunkedCt1Sent_eq_ct1SentEkReceived
  chunkedKS_mergeMessage_vec_le chunkedHS_mergeMessage_vec_le chunkedCR_mergeMessage_vec_le
  chunkedESCR_mergeMessage_vec_le chunkedNHR_mergeMessage_vec_le chunkedHR_mergeMessage_vec_le
  chunkedCS_mergeMessage_vec_le chunkedERCS_mergeMessage_vec_le chunkedCA_mergeMessage_vec_le
  chunkedC2S_mergeMessage_vec_le)
open LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch (authenticatorCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyDec (polyDecoderCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyEnc (polyEncoderCallOffs)
open LibsignalBinary.Proofs.Spqr.AutoProtoChunkedEngine (
  unchunkedEkSentCt1ReceivedCallOffs unchunkedCt1SentCallOffs
  chunkedCt1ReceivedCallOffs chunkedEkSentCt1ReceivedCallOffs
  chunkedCt1SampledCallOffs chunkedCt1AcknowledgedCallOffs
  chunkedKeysUnsampledCallOffs chunkedNoHeaderReceivedCallOffs chunkedCt2SampledCallOffs
  chunkedKeysSampledCallOffs chunkedHeaderSentCallOffs
  chunkedHeaderReceivedCallOffs chunkedEkRecvCt1SampledCallOffs)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedV0 (
  merge_chunked_ek_received_ct1_sampled_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedV1 (
  merge_chunked_header_sent_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedV2 (
  merge_chunked_keys_sampled_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedV3 (
  merge_chunked_ct2_sampled_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedV4 (
  merge_chunked_header_received_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedV5 (
  merge_chunked_no_header_received_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedV6 (
  merge_chunked_keys_unsampled_unified_atom_ok
  merge_chunked_ct1_sampled_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeChunkedV7 (
  merge_chunked_ct1_received_unified_atom_ok
  merge_chunked_ek_sent_ct1_received_unified_atom_ok
  merge_chunked_ct1_acknowledged_unified_atom_ok)

export LibsignalBinary.Proofs.Spqr.ProtoMergeV1Vec (merge_v1_vec_le)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1StateLoop (merge_v1_state_deps_v5_ok)


/-! ## 1. Placement, Local Code/Jump-Table Context, Cross-Module `.rodata`, & Drop Glue Bundles -/

/-- No-veneer invariants across `mergeV1StateAtom` and all 16 transitive `SpqrAtoms` merge callees. -/
public structure ProtoMergeV1Placement (pl : LinkPlacement) : Prop where
  ven_auth : AtomNoVeneers pl mergeAuthenticatorAtom.id authenticatorCallOffs := by decide
  ven_pd : AtomNoVeneers pl mergePolyDecoderAtom.id polyDecoderCallOffs := by decide
  ven_pe : AtomNoVeneers pl mergePolyEncoderAtom.id polyEncoderCallOffs := by decide
  ven_uc_escr : AtomNoVeneers pl mergeUnchunkedEkSentCt1ReceivedAtom.id
    unchunkedEkSentCt1ReceivedCallOffs := by decide
  ven_uc_cs : AtomNoVeneers pl mergeUnchunkedCt1SentAtom.id unchunkedCt1SentCallOffs := by decide
  ven_ku : AtomNoVeneers pl mergeChunkedKeysUnsampledAtom.id chunkedKeysUnsampledCallOffs := by decide
  ven_ks : AtomNoVeneers pl mergeChunkedKeysSampledAtom.id chunkedKeysSampledCallOffs := by decide
  ven_hs : AtomNoVeneers pl mergeChunkedHeaderSentAtom.id chunkedHeaderSentCallOffs := by decide
  ven_cr : AtomNoVeneers pl mergeChunkedCt1ReceivedAtom.id chunkedCt1ReceivedCallOffs := by decide
  ven_escr : AtomNoVeneers pl mergeChunkedEkSentCt1ReceivedAtom.id
    chunkedEkSentCt1ReceivedCallOffs := by decide
  ven_nhr : AtomNoVeneers pl mergeChunkedNoHeaderReceivedAtom.id
    chunkedNoHeaderReceivedCallOffs := by decide
  ven_hr : AtomNoVeneers pl mergeChunkedHeaderReceivedAtom.id chunkedHeaderReceivedCallOffs := by decide
  ven_cs : AtomNoVeneers pl mergeChunkedCt1SampledAtom.id chunkedCt1SampledCallOffs := by decide
  ven_ercs : AtomNoVeneers pl mergeChunkedEkRecvCt1SampledAtom.id
    chunkedEkRecvCt1SampledCallOffs := by decide
  ven_ca : AtomNoVeneers pl mergeChunkedCt1AcknowledgedAtom.id chunkedCt1AcknowledgedCallOffs := by decide
  ven_c2s : AtomNoVeneers pl mergeChunkedCt2SampledAtom.id chunkedCt2SampledCallOffs := by decide
  ven_v1 : AtomNoVeneers pl mergeV1StateAtom.id v1StateCallOffs := by decide

/-- Persistent `SpqrAtoms` code + local jump-table `.rodata` bundle for `V1State::merge`. -/
@[expose] public def ProtoMergeV1CodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded mergeAuthenticatorAtom pl ∗
  CodeAtomLoaded mergePolyDecoderAtom pl ∗
  CodeAtomLoaded mergePolyEncoderAtom pl ∗
  CodeAtomLoaded mergeUnchunkedEkSentCt1ReceivedAtom pl ∗
  CodeAtomLoaded mergeUnchunkedCt1SentAtom pl ∗
  CodeAtomLoaded mergeChunkedKeysUnsampledAtom pl ∗
  CodeAtomLoaded mergeChunkedKeysSampledAtom pl ∗
  CodeAtomLoaded mergeChunkedHeaderSentAtom pl ∗
  CodeAtomLoaded mergeChunkedCt1ReceivedAtom pl ∗
  CodeAtomLoaded mergeChunkedEkSentCt1ReceivedAtom pl ∗
  CodeAtomLoaded mergeChunkedNoHeaderReceivedAtom pl ∗
  CodeAtomLoaded mergeChunkedHeaderReceivedAtom pl ∗
  CodeAtomLoaded mergeChunkedCt1SampledAtom pl ∗
  CodeAtomLoaded mergeChunkedEkRecvCt1SampledAtom pl ∗
  CodeAtomLoaded mergeChunkedCt1AcknowledgedAtom pl ∗
  CodeAtomLoaded mergeChunkedCt2SampledAtom pl ∗
  CodeAtomLoaded mergeV1StateAtom pl ∗
  RODataAtomLoaded mergeV1StateJtAtom pl

public instance instSepPersistentProtoMergeV1CodeCtx (pl : LinkPlacement) :
    SepPersistent (ProtoMergeV1CodeCtx pl) := by
  unfold ProtoMergeV1CodeCtx; infer_instance

/-- Cross-module `SHF_MERGE` `.rodata` hypotheses used by `V1State`'s nested `chunked::*` callees. -/
public structure ProtoMergeV1CrossROData (pl : LinkPlacement) (ctx : SepProp) : Prop where
  h_ro_cst8_48 : ctx ⊢ RODataAtomLoaded cst8_off48Atom pl
  h_ro_cst16_0 : ctx ⊢ RODataAtomLoaded cst16_off0Atom pl
  h_ro_cst16_10 : ctx ⊢ RODataAtomLoaded cst16_off10Atom pl
  h_ro_cst16_20 : ctx ⊢ RODataAtomLoaded cst16_off20Atom pl
  h_ro_cst16_30 : ctx ⊢ RODataAtomLoaded cst16_off30Atom pl
  h_ro_cst16_40 : ctx ⊢ RODataAtomLoaded cst16_off40Atom pl
  h_ro_cst16_50 : ctx ⊢ RODataAtomLoaded cst16_off50Atom pl
  h_ro_cst16_60 : ctx ⊢ RODataAtomLoaded cst16_off60Atom pl
  h_ro_cst16_70 : ctx ⊢ RODataAtomLoaded cst16_off70Atom pl

/-- Parameterized `drop_glue` `AbiCallOk` contracts called when overwriting existing `oneof` variants. -/
public structure ProtoMergeV1DropDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (m : MallocngIface onExit pl)
    (dropInnerStack dropPolyEncStack dropChunkedStack : Nat) : Prop where
  drop_opt_inner_ok : v1DropContract onExit pl ctx m.Heap dropOptInnerStateAtom.id
    0xe0 dropInnerStack (V1StatePBOwn m.Block)
  drop_poly_enc_ok : v1DropContract onExit pl ctx m.Heap dropPolyEncoderPbAtom.id
    0x38 dropPolyEncStack (PolynomialEncoderPBOwn m.Block)
  drop_chunked_hs_ok : v1DropContract onExit pl ctx m.Heap dropChunkedHeaderSentPbAtom.id
    0xb0 dropChunkedStack (ChunkedHeaderSentPBOwn m.Block)
  drop_chunked_cr_ok : v1DropContract onExit pl ctx m.Heap dropChunkedCt1ReceivedPbAtom.id
    0xa0 dropChunkedStack (ChunkedCt1ReceivedPBOwn m.Block)
  drop_chunked_hr_ok : v1DropContract onExit pl ctx m.Heap dropChunkedHeaderReceivedPbAtom.id
    0x78 dropChunkedStack (ChunkedHeaderReceivedPBOwn m.Block)
  drop_chunked_nhr_ok : v1DropContract onExit pl ctx m.Heap dropChunkedNoHeaderReceivedPbAtom.id
    0x60 dropChunkedStack (ChunkedNoHeaderReceivedPBOwn m.Block)
  drop_chunked_escr_ok : v1DropContract onExit pl ctx m.Heap dropChunkedEkSentCt1ReceivedPbAtom.id
    0x90 dropChunkedStack (ChunkedEkSentCt1ReceivedPBOwn m.Block)
  drop_unchunked_cser_ok : v1DropContract onExit pl ctx m.Heap dropUnchunkedCt1SentEkReceivedPbAtom.id
    0x80 dropChunkedStack (UnchunkedCt1SentEkReceivedPBOwn m.Block)

/-- Unified `drop_glue` `AbiCallOk` contracts for `V1State::merge`. At `.canon`, only
`drop_opt_inner_ok` is called (on the `none` initial state); all error-path drop hooks are
guarded by `mode = .linear`. -/
public structure ProtoMergeV1DropDepsU (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (mode : BudgetMode) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (dropInnerStack dropPolyEncStack dropChunkedStack : Nat) : Prop where
  h_canon_dropInner : mode = .canon → dropInnerStack ≤ 5600
  drop_opt_inner_ok : v1DropContract onExit pl ctx heap dropOptInnerStateAtom.id
    0xe0 dropInnerStack (V1StatePBOwn block)
  drop_poly_enc_ok : mode = .linear → v1DropContract onExit pl ctx heap
    dropPolyEncoderPbAtom.id 0x38 dropPolyEncStack (PolynomialEncoderPBOwn block)
  drop_chunked_hs_ok : mode = .linear → v1DropContract onExit pl ctx heap
    dropChunkedHeaderSentPbAtom.id 0xb0 dropChunkedStack (ChunkedHeaderSentPBOwn block)
  drop_chunked_cr_ok : mode = .linear → v1DropContract onExit pl ctx heap
    dropChunkedCt1ReceivedPbAtom.id 0xa0 dropChunkedStack (ChunkedCt1ReceivedPBOwn block)
  drop_chunked_hr_ok : mode = .linear → v1DropContract onExit pl ctx heap
    dropChunkedHeaderReceivedPbAtom.id 0x78 dropChunkedStack (ChunkedHeaderReceivedPBOwn block)
  drop_chunked_nhr_ok : mode = .linear → v1DropContract onExit pl ctx heap
    dropChunkedNoHeaderReceivedPbAtom.id 0x60 dropChunkedStack (ChunkedNoHeaderReceivedPBOwn block)
  drop_chunked_escr_ok : mode = .linear → v1DropContract onExit pl ctx heap
    dropChunkedEkSentCt1ReceivedPbAtom.id 0x90 dropChunkedStack (ChunkedEkSentCt1ReceivedPBOwn block)
  drop_unchunked_cser_ok : mode = .linear → v1DropContract onExit pl ctx heap
    dropUnchunkedCt1SentEkReceivedPbAtom.id 0x80 dropChunkedStack (UnchunkedCt1SentEkReceivedPBOwn block)

/-- Stack budget required by `mergeV1StateAtom` (`0x330` frame + callee max). -/
@[expose] public def v1MergeStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (codec : SpqrProtoCodecDeps onExit pl ctx m)
    (dropInnerStack dropPolyEncStack dropChunkedStack : Nat) : Nat :=
  0x330 + Nat.max (codec.levelStackNeed 2)
    (Nat.max dropInnerStack (Nat.max dropPolyEncStack dropChunkedStack))

/-- Unified stack budget required by `mergeV1StateAtom` (`6416` at `.canon`, `v1MergeStackNeed` at `.linear`). -/
@[expose] public def v1MergeStackNeedU {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode} {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp}
    (codec : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (dropInnerStack dropPolyEncStack dropChunkedStack : Nat) : Nat :=
  0x330 + match mode with
    | .linear => Nat.max (codec.levelStackNeed 2)
        (Nat.max dropInnerStack (Nat.max dropPolyEncStack dropChunkedStack))
    | .canon => 5600

private theorem growVec_min_of_codec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (codec : SpqrProtoCodecDeps onExit pl ctx m) :
    1081344 ≤ codec.growVecPhys ∧ 36 ≤ codec.growVecSlots :=
  ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
   Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)⟩

/-! ## 6. Unified & Legacy Top-Level `AbiCallOk` Theorems -/

/-- Verified unified `0-sorry` `AbiCallOk` contract for `prost::encoding::message::merge<V1State>`
(`mergeV1StateAtom`, `depth = 100`, `maxStack = 4`). -/
public theorem merge_v1_state_unified_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (codec : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (dropInnerStack dropPolyEncStack dropChunkedStack : Nat)
    (wt : WireType) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (msg : V1State) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : ProtoMergeV1Placement pl)
    (hctx : ctx ⊢ ProtoMergeV1CodeCtx pl)
    (hro : ProtoMergeV1CrossROData pl ctx)
    (hdrops : ProtoMergeV1DropDepsU onExit pl ctx mode heap block
      dropInnerStack dropPolyEncStack dropChunkedStack)
    (hbs_max : bs.length ≤ codec.maxWireLen)
    (hvec_init : v1MaxVecLen msg + bs.length ≤ codec.maxVecCap)
    (hgrow_min : mode = .linear → 1081344 ≤ codec.growVecPhys ∧ 36 ≤ codec.growVecSlots)
    (hcan : mode = .canon →
      (mergeMsgCanon V1State.mergeField v1StateStepCanon wt () msg bs 100).isSome = true) :
    AbiCallOk onExit (pl.atomAddr mergeV1StateAtom.id) ctx
      (prostMessageMergeUnifiedSpec V1StatePBOwn V1StatePBOwn V1State.mergeField
        heap block wt 100 4 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (msgPhysNeedU mode V1State.mergeField v1StateStepCanon codec.stepPhys codec.errPhys 4 wt () msg bs 100)
        (msgSlotsNeedU mode V1State.mergeField v1StateStepCanon codec.stepSlots codec.errSlots 4 wt () msg bs 100)
        (v1MergeStackNeedU codec dropInnerStack dropPolyEncStack dropChunkedStack)) := by
  let gc {P : SepProp} (h : ProtoMergeV1CodeCtx pl ⊢ P) : ctx ⊢ P := Entails.trans hctx h
  have c_auth : ctx ⊢ CodeAtomLoaded mergeAuthenticatorAtom pl := gc (by unfold ProtoMergeV1CodeCtx; sep_cancel)
  have c_pd : ctx ⊢ CodeAtomLoaded mergePolyDecoderAtom pl := gc (by unfold ProtoMergeV1CodeCtx; sep_cancel)
  have c_pe : ctx ⊢ CodeAtomLoaded mergePolyEncoderAtom pl := gc (by unfold ProtoMergeV1CodeCtx; sep_cancel)
  have c_uc_escr : ctx ⊢ CodeAtomLoaded mergeUnchunkedEkSentCt1ReceivedAtom pl := gc (by unfold ProtoMergeV1CodeCtx; sep_cancel)
  have c_uc_cs : ctx ⊢ CodeAtomLoaded mergeUnchunkedCt1SentAtom pl := gc (by unfold ProtoMergeV1CodeCtx; sep_cancel)
  let deps : V1MergeDepsU onExit pl ctx mode heap block :=
    { codec, dropInnerStack, dropPolyEncStack, dropChunkedStack,
      h_canon_dropInner := hdrops.h_canon_dropInner,
      h_code_v1 := gc (by unfold ProtoMergeV1CodeCtx; sep_cancel),
      h_ro_jt := gc (by unfold ProtoMergeV1CodeCtx; sep_cancel),
      h_ven_v1 := hpl.ven_v1,
      drop_opt_inner_ok := hdrops.drop_opt_inner_ok,
      drop_poly_enc_ok := hdrops.drop_poly_enc_ok,
      drop_chunked_hs_ok := hdrops.drop_chunked_hs_ok,
      drop_chunked_cr_ok := hdrops.drop_chunked_cr_ok,
      drop_chunked_hr_ok := hdrops.drop_chunked_hr_ok,
      drop_chunked_nhr_ok := hdrops.drop_chunked_nhr_ok,
      drop_chunked_escr_ok := hdrops.drop_chunked_escr_ok,
      drop_unchunked_cser_ok := hdrops.drop_unchunked_cser_ok,
      merge_ku_ok := fun wt' mp bp sp dp dq' v bs' pa sa hb hc =>
        merge_chunked_keys_unsampled_unified_atom_ok codec mp bp sp dp dq' v bs' pa sa wt' hb hc
          (gc (by unfold ProtoMergeV1CodeCtx; sep_cancel)) c_auth hro.h_ro_cst8_48 hpl.ven_ku hpl.ven_auth,
      merge_ks_ok := fun wt' mp bp sp dp dq' v bs' pa sa hb hv hc =>
        merge_chunked_keys_sampled_unified_atom_ok codec mp bp sp dp dq' v bs' pa sa wt' hb hv hgrow_min hc
          (gc (by unfold ProtoMergeV1CodeCtx; sep_cancel)) c_pe c_auth hro.h_ro_cst16_30 hro.h_ro_cst8_48 hpl.ven_ks hpl.ven_pe hpl.ven_auth,
      merge_hs_ok := fun wt' mp bp sp dp dq' v bs' pa sa hb hv hc =>
        merge_chunked_header_sent_unified_atom_ok codec mp bp sp dp dq' v bs' pa sa wt' hb hv hgrow_min hc
          (gc (by unfold ProtoMergeV1CodeCtx; sep_cancel)) c_pe c_pd c_auth hro.h_ro_cst16_10 hro.h_ro_cst8_48
          hpl.ven_hs hpl.ven_pe hpl.ven_pd hpl.ven_auth,
      merge_cr_ok := fun wt' mp bp sp dp dq' v bs' pa sa hb hv hc =>
        merge_chunked_ct1_received_unified_atom_ok codec mp bp sp dp dq' v bs' pa sa wt' hb hv hgrow_min hc
          (gc (by unfold ProtoMergeV1CodeCtx; sep_cancel)) c_uc_escr c_pe c_auth hro.h_ro_cst16_20 hro.h_ro_cst8_48
          hpl.ven_cr hpl.ven_uc_escr hpl.ven_pe hpl.ven_auth,
      merge_escr_ok := fun wt' mp bp sp dp dq' v bs' pa sa hb hv hc =>
        merge_chunked_ek_sent_ct1_received_unified_atom_ok codec mp bp sp dp dq' v bs' pa sa wt' hb hv hgrow_min hc
          (gc (by unfold ProtoMergeV1CodeCtx; sep_cancel)) c_uc_escr c_pd c_auth hro.h_ro_cst16_60 hro.h_ro_cst8_48
          hpl.ven_escr hpl.ven_uc_escr hpl.ven_pd hpl.ven_auth,
      merge_nhr_ok := fun wt' mp bp sp dp dq' v bs' pa sa hb hv hc =>
        merge_chunked_no_header_received_unified_atom_ok codec mp bp sp dp dq' v bs' pa sa wt' hb hv hgrow_min hc
          (gc (by unfold ProtoMergeV1CodeCtx; sep_cancel)) c_pd c_auth hro.h_ro_cst8_48 hpl.ven_nhr hpl.ven_pd hpl.ven_auth,
      merge_hr_ok := fun wt' mp bp sp dp dq' v bs' pa sa hb hv hc =>
        merge_chunked_header_received_unified_atom_ok codec mp bp sp dp dq' v bs' pa sa wt' hb hv hgrow_min hc
          (gc (by unfold ProtoMergeV1CodeCtx; sep_cancel)) c_pd c_auth hro.h_ro_cst16_40 hro.h_ro_cst8_48 hpl.ven_hr hpl.ven_pd hpl.ven_auth,
      merge_cs_ok := fun wt' mp bp sp dp dq' v bs' pa sa hb hv hc =>
        merge_chunked_ct1_sampled_unified_atom_ok codec mp bp sp dp dq' v bs' pa sa wt' hb hv hgrow_min hc
          (gc (by unfold ProtoMergeV1CodeCtx; sep_cancel)) c_uc_cs c_pe c_pd c_auth hro.h_ro_cst16_0 hro.h_ro_cst8_48
          hpl.ven_cs hpl.ven_uc_cs hpl.ven_pe hpl.ven_pd hpl.ven_auth,
      merge_ercs_ok := fun wt' mp bp sp dp dq' v bs' pa sa hb hv hc =>
        merge_chunked_ek_received_ct1_sampled_unified_atom_ok codec mp bp sp dp dq' v bs' pa sa wt' hb hv hgrow_min hc
          (gc (by unfold ProtoMergeV1CodeCtx; sep_cancel)) c_pe c_auth hro.h_ro_cst16_70 hro.h_ro_cst8_48 hpl.ven_ercs hpl.ven_pe hpl.ven_auth,
      merge_ca_ok := fun wt' mp bp sp dp dq' v bs' pa sa hb hv hc =>
        merge_chunked_ct1_acknowledged_unified_atom_ok codec mp bp sp dp dq' v bs' pa sa wt' hb hv hgrow_min hc
          (gc (by unfold ProtoMergeV1CodeCtx; sep_cancel)) c_uc_cs c_pd c_auth hro.h_ro_cst16_50 hro.h_ro_cst8_48
          hpl.ven_ca hpl.ven_uc_cs hpl.ven_pd hpl.ven_auth,
      merge_c2s_ok := fun wt' mp bp sp dp dq' v bs' pa sa hb hv hc =>
        merge_chunked_ct2_sampled_unified_atom_ok codec mp bp sp dp dq' v bs' pa sa wt' hb hv hgrow_min hc
          (gc (by unfold ProtoMergeV1CodeCtx; sep_cancel)) c_pe c_auth hro.h_ro_cst8_48 hpl.ven_c2s hpl.ven_pe hpl.ven_auth }
  have hst : deps.stackNeedU = v1MergeStackNeedU codec dropInnerStack dropPolyEncStack dropChunkedStack := by cases mode <;> rfl
  rw [← hst]
  exact merge_v1_state_deps_v5_ok deps wt msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail hbs_max hvec_init hcan

/-- Verified `0-sorry` `AbiCallOk` contract matching `prostMessageMergeSpec` for
`prost::encoding::message::merge<V1State>` (`mergeV1StateAtom`, `depth = 100`, `maxStack = 4`). -/
public theorem merge_v1_state_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (codec : SpqrProtoCodecDeps onExit pl ctx m)
    (dropInnerStack dropPolyEncStack dropChunkedStack : Nat)
    (wt : WireType) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (msg : V1State) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : ProtoMergeV1Placement pl)
    (hctx : ctx ⊢ ProtoMergeV1CodeCtx pl)
    (hro : ProtoMergeV1CrossROData pl ctx)
    (hdrops : ProtoMergeV1DropDeps onExit pl ctx m dropInnerStack dropPolyEncStack dropChunkedStack)
    (hbs_max : bs.length ≤ codec.maxWireLen)
    (hvec_init : v1MaxVecLen msg + bs.length ≤ codec.maxVecCap) :
    AbiCallOk onExit (pl.atomAddr mergeV1StateAtom.id) ctx
      (prostMessageMergeSpec V1StatePBOwn V1State.mergeField
        m.Heap m.Block wt 100 4 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (mergePhysNeed V1State.mergeField codec.stepPhys codec.errPhys 4 wt msg bs 100)
        (mergeSlotsNeed V1State.mergeField codec.stepSlots codec.errSlots 4 wt msg bs 100)
        (v1MergeStackNeed codec dropInnerStack dropPolyEncStack dropChunkedStack)) := by
  exact merge_v1_state_unified_atom_ok (spqrProtoCodecDepsToU codec)
    dropInnerStack dropPolyEncStack dropChunkedStack wt msgPtr bufPtrPtr slicePtr dataPtr dq
    msg bs physAvail slotsAvail hpl hctx hro
    { h_canon_dropInner := fun h => nomatch h
      drop_opt_inner_ok := hdrops.drop_opt_inner_ok
      drop_poly_enc_ok := fun _ => hdrops.drop_poly_enc_ok
      drop_chunked_hs_ok := fun _ => hdrops.drop_chunked_hs_ok
      drop_chunked_cr_ok := fun _ => hdrops.drop_chunked_cr_ok
      drop_chunked_hr_ok := fun _ => hdrops.drop_chunked_hr_ok
      drop_chunked_nhr_ok := fun _ => hdrops.drop_chunked_nhr_ok
      drop_chunked_escr_ok := fun _ => hdrops.drop_chunked_escr_ok
      drop_unchunked_cser_ok := fun _ => hdrops.drop_unchunked_cser_ok }
    hbs_max hvec_init (fun _ => growVec_min_of_codec codec) (fun h => nomatch h)

end LibsignalBinary.Proofs.Spqr.ProtoMergeV1State
