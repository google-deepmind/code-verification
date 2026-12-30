/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public meta import ProofLib.Arm64.V5
public import ProofLib.Arm64
public import ProofLib.Arm64.V5
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs
public import LibsignalBinary.Proofs.Spqr.StatesDefs
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase
public import LibsignalBinary.Proofs.Spqr.ProtoMergeV1Vec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeV1Base
public import LibsignalBinary.Proofs.Spqr.ProtoMergeV1Copy -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergePolyDec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergePolyEnc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoProtoChunkedEngine -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
public import GeneratedLean.VDec.SpqrV5MergeV1StateDecomp -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# SPQR v1.6.0 `V1State` Merge Shared V5 Setup, Helpers, & Arm Macros (`ProtoMergeV1StateBase`)

Shared `MidProg` / `MidBlockCtx` setup, callee bridges, shared exit blocks, direct error-drop
helpers, and `def_v1_fast_arm` / `def_v1_tagged_arm` generators for `ProtoMergeV1StateArms*` and
`ProtoMergeV1StateLoop` (zero dependency on `ProtoMergeChunked*`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeV1StateBase

open Arm64 (leBytes16 leBytes32 leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk AbiSpec MachineRegs SepProp SepPersistent Dfrac Entails emp ptsTo ptsToU64 ptsToUninit
  length_leBytes64 length_leBytes128
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_elim_left sepConj_elim_right
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_merge_step bupd_frame_l bupd_frame_r bupd_mono bupd_trans)
open AtomSep.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_extract_slice)
open AtomSep.ABI.V2 (AtomVeneersLoaded CallSig CallSpec FnSpecAt atomVeneersLoaded_of_relocs)
open ProofLib.V4 (AllocaId CallConv CallConvId SymId Val V4CallSpec)
open ProofLib.Arm64.V4 (Arm64AtomCalleeDesc Arm64EnvCtx Arm64Loc FrameChunksAbLayout
  aapcs64CallConv callConvToCallSig? arm64V4Arch)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidBlockCtx MidProg midAllocaRes wpProgCall)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked arm64ProgLinked_empty
  abiCallOk_of_wpProgCall_gpr aapcs64GprVals ptsToU64_to_uninit)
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
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1Copy (qChunk u64At ptsToQ ptsTo_eq_ptsToQ
  ptsTo_eq_ptsToQ_u64 ptsTo_56_ku uninitChunks ptsToUninit_eq_chunks)
open LibsignalBinary.Proofs.Spqr.ProtoMergeReloc (
  relocatable_chunkedKeysUnsampled relocatable_chunkedKeysSampled relocatable_chunkedHeaderSent
  relocatable_chunkedCt1Received relocatable_chunkedEkSentCt1Received
  relocatable_chunkedNoHeaderReceived relocatable_chunkedHeaderReceived
  relocatable_chunkedCt1Sampled relocatable_chunkedEkReceivedCt1Sampled
  relocatable_chunkedCt1Acknowledged relocatable_chunkedCt2Sampled)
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
open GeneratedLean.VDec.SpqrV5MergeV1StateDecomp (
  spqrMergeV1State_cc spqrMergeV1State_ccTable spqrMergeV1State_hints
  spqrMergeV1State_l2 spqrMergeV1State_lowerSoundWith)


attribute [local irreducible] qChunk u64At


/-! ## 2. V5 `MidProg` / `Arm64EnvCtx` / `MidBlockCtx` Setup, Callee Bridges, & Shared Exit Blocks -/

@[expose] def v1SymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr decodeVarintAtom.id
  | 1 => pl.symAddr Defs.extProstDecodeErrorFromSym
  | 2 => pl.atomAddr mergeV1StateJtAtom.id
  | 3 => pl.atomAddr skipFieldAtom.id
  | 4 => pl.atomAddr mergeV1StateAtom.id
  | 5 => pl.atomAddr mergeChunkedKeysUnsampledAtom.id
  | 6 => pl.atomAddr mergeChunkedEkSentCt1ReceivedAtom.id
  | 7 => pl.atomAddr mergeChunkedCt1AcknowledgedAtom.id
  | 8 => pl.atomAddr mergeChunkedHeaderSentAtom.id
  | 9 => pl.atomAddr mergeChunkedCt1ReceivedAtom.id
  | 10 => pl.atomAddr mergeChunkedCt1SampledAtom.id
  | 11 => pl.atomAddr mergeChunkedKeysSampledAtom.id
  | 12 => pl.atomAddr mergeChunkedNoHeaderReceivedAtom.id
  | 13 => pl.atomAddr mergeChunkedHeaderReceivedAtom.id
  | 14 => pl.atomAddr mergeChunkedCt2SampledAtom.id
  | 15 => pl.atomAddr mergeChunkedEkRecvCt1SampledAtom.id
  | 16 => pl.atomAddr dropChunkedEkSentCt1ReceivedPbAtom.id
  | 17 => pl.atomAddr dropUnchunkedCt1SentEkReceivedPbAtom.id
  | 18 => pl.symAddr Defs.extRustDeallocSym
  | 19 => pl.atomAddr dropChunkedHeaderSentPbAtom.id
  | 20 => pl.atomAddr dropOptInnerStateAtom.id
  | 21 => pl.atomAddr dropPolyEncoderPbAtom.id
  | 22 => pl.atomAddr dropChunkedCt1ReceivedPbAtom.id
  | 23 => pl.atomAddr dropChunkedNoHeaderReceivedPbAtom.id
  | 24 => pl.atomAddr dropChunkedHeaderReceivedPbAtom.id
  | 25 => pl.atomAddr { unit := "spqr", idx := 381 }
  | 26 => pl.atomAddr { unit := "spqr", idx := 382 }
  | 27 => pl.symAddr Defs.extProstDecodeErrorPushSym
  | 100 => pl.atomAddr mergeV1StateAtom.id
  | _ => 0#64

@[expose] def v1StackOf (mcs : Nat) (s : SymId) : Nat :=
  if s == 100 then spqrMergeV1State_hints.frameSize + mcs else mcs

@[expose] def v1EnvCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (mcs : Nat) : Arm64EnvCtx where
  symAddr := v1SymAddr pl
  callConvs := spqrMergeV1State_ccTable
  calls := fun sym ccId sp =>
    ∃ (cc : CallConv Arm64Loc) (sig : CallSig),
      spqrMergeV1State_ccTable.lookup ccId = some cc ∧
      callConvToCallSig? cc (v1StackOf mcs sym) .sysv = some sig ∧
      (ctx ⊢ FnSpecAt onExit (v1SymAddr pl sym) (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig sp))
  callsInd := fun _ _ _ => False

@[expose] def v1Prog : MidProg :=
  MidProg.add MidProg.empty 100
    { fn := spqrMergeV1State_l2
      cc := 0
      abPred := FrameChunksAbLayout spqrMergeV1State_hints.frameSize spqrMergeV1State_hints.chunks }

theorem v1Prog_lookup :
    v1Prog.fns 100 = some
      { fn := spqrMergeV1State_l2
        cc := 0
        abPred := FrameChunksAbLayout spqrMergeV1State_hints.frameSize spqrMergeV1State_hints.chunks } :=
  MidProg.lookup_add_eq _ _ _

theorem v1_atomVeneersLoaded {pl : LinkPlacement} {ctx : SepProp}
    (hven : AtomNoVeneers pl mergeV1StateAtom.id v1StateCallOffs) :
    ctx ⊢ AtomVeneersLoaded mergeV1StateAtom pl := by
  have hall : (mergeV1StateAtom.relocs.all fun r =>
      !(r.kind == .call26 || r.kind == .jump26) || v1StateCallOffs.contains r.offset) = true := by
    decide +kernel
  have hemp : emp ⊢ AtomVeneersLoaded mergeV1StateAtom pl :=
    atomVeneersLoaded_of_relocs fun r hr hkind => by
      have h1 := List.all_eq_true.mp hall r hr
      have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
        rcases hkind with h | h <;> simp [h]
      simp [hk] at h1
      exact ProtoMergeStep.veneerAt_of_all hven h1
  exact Entails.trans (Entails.of_eq (AtomSep.sepConj_emp ctx).symm)
    (Entails.trans (sepConj_elim_right ctx emp) hemp)

theorem v1ExtSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (mcs : Nat) :
    Arm64ExtSound onExit ctx (v1EnvCtx onExit pl ctx mcs) (v1StackOf mcs) .sysv := by
  intro s cId c sig sp ⟨c', sig', hc', hsig', hfn⟩ hc hsig
  dsimp only [v1EnvCtx] at hc ⊢
  rw [hc] at hc'; cases hc'; rw [hsig] at hsig'; cases hsig'; exact hfn

theorem v1ProgLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (mcs : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded mergeV1StateAtom pl)
    (hven : AtomNoVeneers pl mergeV1StateAtom.id v1StateCallOffs) :
    Arm64ProgLinked onExit ctx v1Prog (v1EnvCtx onExit pl ctx mcs) (v1StackOf mcs) .sysv := by
  refine (arm64ProgLinked_empty (v1ExtSound mcs)).add (cc := spqrMergeV1State_cc) rfl ?_
  intro envCtx hSym hInd hCc hCalls
  have hLower := spqrMergeV1State_lowerSoundWith onExit pl ctx envCtx mcs
    (fun d => v1StackOf mcs d.sym) hcode (v1_atomVeneersLoaded hven)
    (fun d hd => by
      simp only [spqrMergeV1State_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact Nat.le_refl _)
    (fun desc calleeCc sig spec hmem hlu hsig hcall => by
      simp only [spqrMergeV1State_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨rfl, by
          have hfn := hCalls _ _ calleeCc sig spec hlu hsig hcall
          dsimp only [v1EnvCtx, v1SymAddr] at hfn
          simp only [LinkPlacement.resolveTarget_atom_zero, LinkPlacement.resolveTarget_sym_zero]
          exact hfn⟩)
    (fun desc hmem => by
      simp only [spqrMergeV1State_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl <;>
        (rw [hSym]; dsimp only [v1EnvCtx, v1SymAddr]; simp only [LinkPlacement.resolveTarget_atom_zero]; rfl))
    (fun desc hmem => by
      simp only [spqrMergeV1State_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl
      rw [hSym]; dsimp only [v1EnvCtx, v1SymAddr]
      simp only [LinkPlacement.resolveTarget_atom_zero, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
  exact hLower

/-! ### V5 Callee `calls` Bridges (`sym 0, 1, 3, 5..24, 27`) -/

theorem v1_call_decodeVarint {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mcs : Nat}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (bufPtrPtr slicePtr basePtr : BitVec 64) (dq : Dfrac) (baseBs cur : List (BitVec 8))
    (pa sa physNeed slotsNeed stk : Nat) (hstk : stk ≤ mcs)
    (hok : AbiCallOk onExit (pl.atomAddr decodeVarintAtom.id) ctx
      (subDecodeVarintSpec heap block bufPtrPtr slicePtr basePtr dq baseBs cur pa sa physNeed slotsNeed stk)) :
    (v1EnvCtx onExit pl ctx mcs).calls 0 1
      (mkV4GprSpec 1 1 2
        (fun xs => match xs with
          | [x0] => ⌜x0 = bufPtrPtr ∧ physNeed ≤ pa ∧ slotsNeed ≤ sa⌝ ∗
              ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur ∗ ptsTo basePtr dq baseBs ∗ heap pa sa
          | _ => ⌜False⌝)
        (fun _ rs => match rs with
          | [r0, r1] =>
            match decodeVarint cur with
            | .ok (val, cur') =>
              ⌜r0 = 0#64 ∧ r1 = val⌝ ∗
              ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur' ∗ ptsTo basePtr dq baseBs ∗ heap pa sa
            | .error _ =>
              ∃ₛ pa' sa' : Nat, ⌜r0 = 1#64 ∧ pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa'⌝ ∗
                ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo basePtr dq baseBs ∗
                ProstDecodeErrOwn block r1 0 ∗ heap pa' sa'
          | _ => ⌜False⌝)) := by
  refine ⟨_, CallSig.c 1 2 mcs .sysv, rfl, rfl, ?_⟩
  exact FnSpecAt.ofAbiCallOk hstk
    (fun rb => by dsimp only [aapcs64GprVals, subDecodeVarintSpec]; exact Entails.refl _)
    (fun rb _ => by dsimp only [aapcs64GprVals, subDecodeVarintSpec]; exact Entails.refl _) hok

theorem v1_call_errFrom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mcs : Nat}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (kindPtr : BitVec 64) (initBytes : List (BitVec 8)) (maxStack pa sa allocStack : Nat)
    (hstk : 32 + allocStack ≤ mcs)
    (hok : AbiCallOk onExit (pl.symAddr Defs.extProstDecodeErrorFromSym) ctx
      (prostErrFromUninitSpec heap block kindPtr initBytes maxStack pa sa allocStack)) :
    (v1EnvCtx onExit pl ctx mcs).calls 1 2
      (mkV4GprSpec 2 1 1
        (fun xs => match xs with
          | [x0] =>
            ⌜x0 = kindPtr ∧ kindPtr.toNat + 48 ≤ 2 ^ 64 ∧ initBytes.length ≤ 48 ∧ 8 ≤ initBytes.length ∧
              (∃ k : Nat, k < 11 ∧ initBytes.take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k)) ∧
              prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa⌝ ∗
            ptsTo kindPtr .full initBytes ∗
            ptsToUninit (kindPtr + BitVec.ofNat 64 initBytes.length) (48 - initBytes.length) ∗ heap pa sa
          | _ => ⌜False⌝)
        (fun _ rs => match rs with
          | [r0] =>
            ptsToUninit kindPtr 48 ∗ ProstDecodeErrOwn block r0 maxStack ∗
            heap (pa - prostErrStepPhys) (sa - prostErrStepSlots)
          | _ => ⌜False⌝)) := by
  refine ⟨_, CallSig.c 1 1 mcs .sysv, rfl, rfl, ?_⟩
  exact FnSpecAt.ofAbiCallOk hstk
    (fun rb => by dsimp only [aapcs64GprVals, prostErrFromUninitSpec]; exact Entails.refl _)
    (fun rb _ => by dsimp only [aapcs64GprVals, prostErrFromUninitSpec]; exact Entails.refl _) hok

theorem v1_call_skipField {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mcs : Nat}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (wt : WireType) (tag : BitVec 32) (depth : Nat) (bufPtrPtr slicePtr basePtr : BitVec 64)
    (dq : Dfrac) (baseBs cur : List (BitVec 8)) (pa sa physNeed slotsNeed stk : Nat)
    (hstk : stk ≤ mcs)
    (hok : AbiCallOk onExit (pl.atomAddr skipFieldAtom.id) ctx
      (subSkipFieldSpec heap block wt tag depth bufPtrPtr slicePtr basePtr dq baseBs cur pa sa physNeed slotsNeed stk)) :
    (v1EnvCtx onExit pl ctx mcs).calls 3 3
      (mkV4GprSpec 3 4 1
        (fun xs => match xs with
          | [x0, x1, x2, x3] =>
            ⌜x0.truncate 8 = wt.toU32.truncate 8 ∧ x1.truncate 32 = tag ∧ x2 = bufPtrPtr ∧
              x3.truncate 32 = BitVec.ofNat 32 depth ∧ depth < 2 ^ 32 ∧ physNeed ≤ pa ∧ slotsNeed ≤ sa⌝ ∗
            ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur ∗ ptsTo basePtr dq baseBs ∗ heap pa sa
          | _ => ⌜False⌝)
        (fun _ rs => match rs with
          | [r0] =>
            match skipField wt tag cur depth with
            | .ok cur' =>
              ⌜r0 = 0#64⌝ ∗ ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur' ∗
              ptsTo basePtr dq baseBs ∗ heap pa sa
            | .error _ =>
              ∃ₛ pa' sa' : Nat, ⌜pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa'⌝ ∗
                ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo basePtr dq baseBs ∗
                ProstDecodeErrOwn block r0 0 ∗ heap pa' sa'
          | _ => ⌜False⌝)) := by
  refine ⟨_, CallSig.c 4 1 mcs .sysv, rfl, rfl, ?_⟩
  exact FnSpecAt.ofAbiCallOk hstk
    (fun rb => by dsimp only [aapcs64GprVals, subSkipFieldSpec]; exact Entails.refl _)
    (fun rb _ => by dsimp only [aapcs64GprVals, subSkipFieldSpec]; exact Entails.refl _) hok

theorem v1_call_subMerge {M : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mcs : Nat}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (sym : SymId) (msgOwn : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → M → SepProp)
    (mergeField : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8)))
    (wt : WireType) (depth maxStack : Nat) (msgPtr bufPtrPtr slicePtr basePtr : BitVec 64)
    (dq : Dfrac) (msg : M) (baseBs cur : List (BitVec 8)) (pa sa physNeed slotsNeed stk : Nat)
    (hstk : stk ≤ mcs) (hsym : sym ≠ 100)
    (hok : AbiCallOk onExit (v1SymAddr pl sym) ctx
      (subMessageMergeUnifiedSpec msgOwn msgOwn mergeField heap block wt depth maxStack
        msgPtr bufPtrPtr slicePtr basePtr dq msg baseBs cur pa sa physNeed slotsNeed stk)) :
    (v1EnvCtx onExit pl ctx mcs).calls sym 4
      (mkV4GprSpec 4 3 1
        (fun xs => match xs with
          | [x0, x1, x2] =>
            ⌜x0.truncate 8 = wt.toU32.truncate 8 ∧ x1 = msgPtr ∧ x2 = bufPtrPtr ∧
              depth ≤ RECURSION_LIMIT ∧ cur.length < 2 ^ 62 ∧ physNeed ≤ pa ∧ slotsNeed ≤ sa⌝ ∗
            msgOwn block msgPtr .full msg ∗
            ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur ∗ ptsTo basePtr dq baseBs ∗ heap pa sa
          | _ => ⌜False⌝)
        (fun _ rs => match rs with
          | [r0] =>
            match mergeMessage mergeField wt msg cur depth with
            | .ok (msg', cur') =>
              ∃ₛ pa' sa' : Nat, ⌜r0 = 0#64 ∧ pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa'⌝ ∗
                msgOwn block msgPtr .full msg' ∗
                ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur' ∗ ptsTo basePtr dq baseBs ∗ heap pa' sa'
            | .error _ =>
              ∃ₛ mErr : M, ∃ₛ pa' sa' : Nat, ⌜pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa'⌝ ∗
                msgOwn block msgPtr .full mErr ∗
                ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo basePtr dq baseBs ∗
                ProstDecodeErrOwn block r0 maxStack ∗ heap pa' sa'
          | _ => ⌜False⌝)) := by
  refine ⟨_, CallSig.c 3 1 mcs .sysv, rfl, by simp [v1StackOf, hsym]; rfl, ?_⟩
  exact FnSpecAt.ofAbiCallOk hstk
    (fun rb => by dsimp only [aapcs64GprVals, subMessageMergeUnifiedSpec]; exact Entails.refl _)
    (fun rb _ => by dsimp only [aapcs64GprVals, subMessageMergeUnifiedSpec]; exact Entails.refl _) hok

theorem matchGprList_zero_entails {xs : List Val} {P : SepProp} :
    ProofLib.Arm64.V4.Bridges.matchGprList 0 xs (fun _ => P) ⊢ ⌜xs = []⌝ ∗ P := by
  cases xs with
  | nil =>
    dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
    ipm enter as h; ipm goal split; · exact rfl
    ipm goal exact h
  | cons _ _ => ipm enter as [pure hf]; exact hf.elim

theorem matchGprList_const_entails {n : Nat} {xs : List Val} {P : SepProp} :
    ProofLib.Arm64.V4.Bridges.matchGprList n xs (fun _ => P) ⊢ P := by
  induction n generalizing xs with
  | zero => cases xs with
    | nil => exact Entails.refl _
    | cons _ _ => ipm enter as [pure hf]; exact hf.elim
  | succ n ih => cases xs with
    | nil => ipm enter as [pure hf]; exact hf.elim
    | cons v vs => cases v with
      | int w _ => cases w <;> first | exact ih | (ipm enter as [pure hf]; exact hf.elim)
      | _ => ipm enter as [pure hf]; exact hf.elim

theorem v1_calls_void_post {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mcs : Nat} {sym : SymId} {ccId nArgs : Nat}
    {preFn : List (BitVec 64) → SepProp} {postProp : SepProp}
    (h : (v1EnvCtx onExit pl ctx mcs).calls sym ccId (mkV4GprSpec ccId nArgs 0 preFn (fun _ _ => postProp))) :
    (v1EnvCtx onExit pl ctx mcs).calls sym ccId
      { cc := ccId
        pre := (mkV4GprSpec ccId nArgs 0 preFn (fun _ _ => postProp)).pre
        post := fun _ rets => ⌜rets = []⌝ ∗ postProp } := by
  rcases h with ⟨cc, sig, hcc, hsig, hfn⟩
  have habi := AtomSep.ABI.V2.abiCallOk_of_fnSpecAt hfn
  refine ⟨cc, sig, hcc, hsig, AtomSep.ABI.V2.fnSpecAt_of_abiCallOk
    (AbiCallOk.conseq
      (spec := (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig (mkV4GprSpec ccId nArgs 0 preFn (fun _ _ => postProp))).toAbiSpec)
      (Nat.le_refl _) (fun _ => Entails.refl _) (fun rb rb' => ?_) habi)⟩
  dsimp only [ProofLib.Arm64.V4.V4CallSpec.toCallSpec, CallSpec.toAbiSpec, mkV4GprSpec]
  exact Entails.trans matchGprList_const_entails matchGprList_zero_entails

theorem v1_call_dropGlue {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mcs : Nat} {heap : Nat → Nat → SepProp}
    (sym : SymId) (ptr : BitVec 64) (sz : Nat) (ownP : SepProp) (pa sa stk : Nat)
    (hstk : stk ≤ mcs) (hsym : sym ≠ 100)
    (hok : AbiCallOk onExit (v1SymAddr pl sym) ctx (dropGlueSpec heap ptr sz ownP pa sa stk)) :
    (v1EnvCtx onExit pl ctx mcs).calls sym 5
      { cc := 5
        pre := (mkV4GprSpec 5 1 0
          (fun xs => match xs with
            | [x0] => ⌜x0 = ptr ∧ ptr.toNat + sz ≤ 2 ^ 64⌝ ∗ ownP ∗ heap pa sa
            | _ => ⌜False⌝)
          (fun _ _ => ∃ₛ pa' : Nat, ⌜pa ≤ pa'⌝ ∗ ptsToUninit ptr sz ∗ heap pa' sa)).pre
        post := fun _ rets => ⌜rets = []⌝ ∗ ∃ₛ pa' : Nat, ⌜pa ≤ pa'⌝ ∗ ptsToUninit ptr sz ∗ heap pa' sa } := by
  apply v1_calls_void_post
  refine ⟨_, CallSig.c 1 0 mcs .sysv, rfl, by simp [v1StackOf, hsym]; rfl, ?_⟩
  exact FnSpecAt.ofAbiCallOk hstk
    (fun rb => by dsimp only [aapcs64GprVals, dropGlueSpec]; exact Entails.refl _)
    (fun rb _ => by dsimp only [aapcs64GprVals, dropGlueSpec]; exact Entails.refl _) hok

theorem v1_call_dealloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mcs : Nat}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (ptr : BitVec 64) (req pa sa freeStack : Nat) (hstk : freeStack ≤ mcs)
    (hok : AbiCallOk onExit (pl.symAddr Defs.extRustDeallocSym) ctx
      (freeBlockNoRefundSpec heap block ptr req pa sa freeStack)) :
    (v1EnvCtx onExit pl ctx mcs).calls 18 6
      { cc := 6
        pre := (mkV4GprSpec 6 3 0
          (fun xs => match xs with
            | [x0, _, _] => ⌜x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap pa sa
            | _ => ⌜False⌝)
          (fun _ _ => heap pa sa)).pre
        post := fun _ rets => ⌜rets = []⌝ ∗ heap pa sa } := by
  apply v1_calls_void_post
  refine ⟨_, CallSig.c 3 0 mcs .sysv, rfl, rfl, ?_⟩
  exact FnSpecAt.ofAbiCallOk hstk
    (fun rb => by dsimp only [aapcs64GprVals, freeBlockNoRefundSpec]; exact Entails.refl _)
    (fun rb _ => by dsimp only [aapcs64GprVals, freeBlockNoRefundSpec]; exact Entails.refl _) hok

theorem v1_call_errPush {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mcs : Nat}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (selfPtr boxPtr : BitVec 64) (entry : ProstStackEntry) (k pa sa allocStack reallocStack : Nat)
    (hstk : 176 + Nat.max allocStack reallocStack ≤ mcs)
    (hok : AbiCallOk onExit (pl.symAddr Defs.extProstDecodeErrorPushSym) ctx
      (prostErrPushWrapSpec heap block selfPtr boxPtr entry k pa sa allocStack reallocStack)) :
    (v1EnvCtx onExit pl ctx mcs).calls 27 7
      { cc := 7
        pre := (mkV4GprSpec 7 5 0
          (fun xs => match xs with
            | [x0, x1, x2, x3, x4] =>
              ⌜x0 = selfPtr ∧ x1 = entry.msgPtr ∧ x2 = entry.msgLen ∧
                x3 = entry.fieldPtr ∧ x4 = entry.fieldLen ∧ k ≤ 5 ∧
                prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa⌝ ∗
              ptsToU64 selfPtr .full boxPtr ∗ ProstDecodeErrOwn block boxPtr k ∗ heap pa sa
            | _ => ⌜False⌝)
          (fun _ _ =>
            ∃ₛ pa' sa' : Nat, ⌜pa - prostErrStepPhys ≤ pa' ∧ sa - prostErrStepSlots ≤ sa'⌝ ∗
              ptsToU64 selfPtr .full boxPtr ∗ ProstDecodeErrOwn block boxPtr (k + 1) ∗ heap pa' sa')).pre
        post := fun _ rets => ⌜rets = []⌝ ∗
          ∃ₛ pa' sa' : Nat, ⌜pa - prostErrStepPhys ≤ pa' ∧ sa - prostErrStepSlots ≤ sa'⌝ ∗
            ptsToU64 selfPtr .full boxPtr ∗ ProstDecodeErrOwn block boxPtr (k + 1) ∗ heap pa' sa' } := by
  apply v1_calls_void_post
  refine ⟨_, CallSig.c 5 0 mcs .sysv, rfl, rfl, ?_⟩
  exact FnSpecAt.ofAbiCallOk hstk
    (fun rb => by dsimp only [aapcs64GprVals, prostErrPushWrapSpec]; exact Entails.refl _)
    (fun rb _ => by dsimp only [aapcs64GprVals, prostErrPushWrapSpec]; exact Entails.refl _) hok

/-! ### `MidBlockCtx`, Bundles, & Memory/BitVec Helpers -/

abbrev v1MidCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (mcs : Nat) (ab : AllocaId → BitVec 64)
    (post : List Val → SepProp) : MidBlockCtx arm64V4Arch .erased :=
  { prog := v1Prog
    ext := v1EnvCtx onExit pl ctx mcs
    cfg := { tlsBase := 0#64 }
    onExit := fun o _ => onExit o
    fn := spqrMergeV1State_l2
    ab := ab
    post := post }

@[expose] def v1PostFn (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (msg : V1State) (bs : List (BitVec 8)) (physAvail slotsAvail physNeed slotsNeed : Nat) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | _, [r0] =>
    match mergeMessage V1State.mergeField wt msg bs 100 with
    | .ok (msg', rest) =>
      ∃ₛ (pa' sa' : Nat),
        ⌜r0 = 0#64 ∧ physAvail - physNeed ≤ pa' ∧ slotsAvail - slotsNeed ≤ sa'⌝ ∗
        V1StatePBOwn block msgPtr .full msg' ∗
        ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) rest ∗
        ptsTo dataPtr dq bs ∗ heap pa' sa'
    | .error _ =>
      ∃ₛ (mErr : V1State) (pa' sa' : Nat),
        ⌜physAvail - physNeed ≤ pa' ∧ slotsAvail - slotsNeed ≤ sa'⌝ ∗
        V1StatePBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block r0 4 ∗ heap pa' sa'
  | _, _ => ⌜False⌝

abbrev v1Post (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (msg : V1State) (bs : List (BitVec 8)) (physAvail slotsAvail physNeed slotsNeed : Nat)
    (ab : AllocaId → BitVec 64) (xs : List (BitVec 64)) : List Val → SepProp :=
  fun rets =>
    |==> (midAllocaRes arm64V4Arch.logic spqrMergeV1State_l2.allocas ab ∗
      (∃ₛ (rs : List (BitVec 64)), ⌜rets = rs.map (Val.int .w64) ∧ rs.length = 1⌝ ∗
        v1PostFn heap block wt msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail physNeed slotsNeed xs rs))

abbrev V1Wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode} {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp}
    (deps : V1MergeDepsU onExit pl ctx mode heap block)
    (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (msg : V1State) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (ab : AllocaId → BitVec 64) (wt : WireType) (xs : List (BitVec 64))
    (bid : Nat) (args : List Val) : SepProp :=
  (v1MidCtx onExit pl ctx deps.calleeStackU ab
    (v1Post heap block wt msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      (msgPhysNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys 4 wt () msg bs 100)
      (msgSlotsNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepSlots deps.codec.errSlots 4 wt () msg bs 100)
      ab xs)).wpBlk bid args

abbrev V1ErrRes (block : BitVec 64 → Nat → SepProp)
    (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (mErr : V1State) (boxPtr : BitVec 64) : SepProp :=
  V1StatePBOwn block msgPtr .full mErr ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
  ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block boxPtr 3

abbrev v1B110Args (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (msgPtr bufPtrPtr slicePtr boxPtr : BitVec 64) (rest0 : List (BitVec 8)) (len : BitVec 64) : List Val :=
  [.int .w64 (ab 0 + 720#64), .int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr,
   .int .w64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .int .w64 0x8000000000000000#64,
   .int .w64 vecNoneNicheWord, .int .w64 (pl.atomAddr mergeV1StateJtAtom.id),
   .int .w64 (ab 0 + 240#64), .int .w64 nicheMinus2Word, .int .w64 boxPtr]

abbrev v1B109Args (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (msgPtr bufPtrPtr slicePtr boxPtr : BitVec 64) (rest0 : List (BitVec 8)) (len : BitVec 64) : List Val :=
  [.int .w64 (ab 0 + 720#64), .int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr,
   .int .w64 (BitVec.ofNat 64 (rest0.length - len.toNat)),
   .int .w64 (pl.atomAddr mergeV1StateJtAtom.id),
   .int .w64 (ab 0 + 240#64), .int .w64 nicheMinus2Word, .int .w64 boxPtr]

abbrev v1B108Args (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (msgPtr bufPtrPtr slicePtr boxPtr : BitVec 64) (rest0 : List (BitVec 8)) (len : BitVec 64) : List Val :=
  [.int .w64 (ab 0 + 720#64), .int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr,
   .int .w64 (BitVec.ofNat 64 (rest0.length - len.toNat)),
   .int .w64 (pl.atomAddr mergeV1StateJtAtom.id), .int .w64 boxPtr]

abbrev v1LoopArgs (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (msgPtr bufPtrPtr slicePtr : BitVec 64) (rest0 : List (BitVec 8)) (len : BitVec 64) : List Val :=
  [.int .w64 (ab 0 + 720#64), .int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr,
   .int .w64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .int .w64 0x8000000000000000#64,
   .int .w64 vecNoneNicheWord, .int .w64 (pl.atomAddr mergeV1StateJtAtom.id),
   .int .w64 (ab 0 + 240#64), .int .w64 nicheMinus2Word]

abbrev v1FastArgs (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (msgPtr bufPtrPtr slicePtr : BitVec 64) (rest0 : List (BitVec 8)) (len : BitVec 64)
    (wt_f : WireType) (word0 : BitVec 64) : List Val :=
  [.int .w64 (wt_f.toU32.setWidth 64), .int .w64 (ab 0 + 720#64), .int .w64 bufPtrPtr, .int .w64 msgPtr,
   .int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 (rest0.length - len.toNat)),
   .int .w64 0x8000000000000000#64, .int .w64 vecNoneNicheWord,
   .int .w64 (pl.atomAddr mergeV1StateJtAtom.id), .int .w64 (ab 0 + 240#64),
   .int .w64 nicheMinus2Word, .int .w64 word0]

abbrev v1SlowArgs11 (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (msgPtr bufPtrPtr slicePtr : BitVec 64) (rest0 : List (BitVec 8)) (len : BitVec 64)
    (wt_f : WireType) : List Val :=
  [.int .w64 (wt_f.toU32.setWidth 64), .int .w64 (ab 0 + 720#64), .int .w64 bufPtrPtr, .int .w64 msgPtr,
   .int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 (rest0.length - len.toNat)),
   .int .w64 0x8000000000000000#64, .int .w64 vecNoneNicheWord,
   .int .w64 (pl.atomAddr mergeV1StateJtAtom.id), .int .w64 (ab 0 + 240#64),
   .int .w64 nicheMinus2Word]

abbrev v1SlowArgs10 (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (msgPtr bufPtrPtr slicePtr : BitVec 64) (rest0 : List (BitVec 8)) (len : BitVec 64)
    (wt_f : WireType) : List Val :=
  [.int .w64 (wt_f.toU32.setWidth 64), .int .w64 (ab 0 + 720#64), .int .w64 bufPtrPtr, .int .w64 msgPtr,
   .int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 (rest0.length - len.toNat)),
   .int .w64 vecNoneNicheWord, .int .w64 (pl.atomAddr mergeV1StateJtAtom.id),
   .int .w64 (ab 0 + 240#64), .int .w64 nicheMinus2Word]

abbrev v1SlowArgs7 (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (msgPtr bufPtrPtr slicePtr : BitVec 64) (rest0 : List (BitVec 8)) (len : BitVec 64)
    (wt_f : WireType) : List Val :=
  [.int .w64 (wt_f.toU32.setWidth 64), .int .w64 (ab 0 + 720#64), .int .w64 bufPtrPtr, .int .w64 msgPtr,
   .int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 (rest0.length - len.toNat)),
   .int .w64 (pl.atomAddr mergeV1StateJtAtom.id)]

section V1Bundles
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} {mode : BudgetMode} {heap : Nat → Nat → SepProp}
  {block : BitVec 64 → Nat → SepProp}
  (deps : V1MergeDepsU onExit pl ctx mode heap block)

structure V1ErrRem (msg : V1State) (bs : List (BitVec 8))
    (physAvail slotsAvail pa sa : Nat) (e : DecodeErr) : Prop where
  hlin : mode = .linear
  hmm : mergeMessage V1State.mergeField .lengthDelimited msg bs 100 = .error e
  hp_s : prostErrStepPhys ≤ pa
  hs_s : prostErrStepSlots ≤ sa
  hpa' : physAvail - msgPhysNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys 4 .lengthDelimited () msg bs 100 ≤ pa - prostErrStepPhys
  hsa' : slotsAvail - msgSlotsNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepSlots deps.codec.errSlots 4 .lengthDelimited () msg bs 100 ≤ sa - prostErrStepSlots

structure V1OkStep (msg : V1State) (bs rest0 : List (BitVec 8)) (len : BitVec 64)
    (physAvail slotsAvail : Nat) (cur : List (BitVec 8))
    (nextM : V1State) (nextCur : List (BitVec 8)) (nextP nextS : Nat) : Prop where
  hlt : nextCur.length < cur.length
  hle : nextCur.length ≤ rest0.length
  hvec : v1MaxVecLen nextM + nextCur.length ≤ deps.codec.maxVecCap
  hloop : mergeLoopBin V1State.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 99 =
    mergeLoopBin V1State.mergeField (nextCur.length - (rest0.length - len.toNat)) nextM nextCur (rest0.length - len.toNat) 99
  hb : LoopBudgetU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys
    deps.codec.stepSlots deps.codec.errSlots 4 physAvail slotsAvail () msg bs 100 ()
    nextM nextCur (rest0.length - len.toNat) 99 nextP nextS

structure V1LoopCtx (msg : V1State) (bs rest0 : List (BitVec 8)) (len : BitVec 64)
    (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64)
    (curM : V1State) (cur rest : List (BitVec 8)) (tag : BitVec 32) (wt_f : WireType)
    (curPhys curSlots : Nat) : Prop where
  hab0 : (ab 0).toNat + 720 ≤ 2 ^ 64
  hbs_max : bs.length ≤ deps.codec.maxWireLen
  hdv0 : decodeVarint bs = .ok (len, rest0)
  hr0_le : rest0.length ≤ bs.length
  hlen_le : len.toNat ≤ rest0.length
  hcur_le : cur.length ≤ rest0.length
  hvec_cur : v1MaxVecLen curM + cur.length ≤ deps.codec.maxVecCap
  hgt : rest0.length - len.toNat < cur.length
  hlt_dv : rest.length < cur.length
  hdk : decodeKey cur = .ok ((tag, wt_f), rest)
  hloop_eq : mergeLoopBin V1State.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 99 =
    mergeLoopBin V1State.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 99
  hb : LoopBudgetU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys
    deps.codec.stepSlots deps.codec.errSlots 4 physAvail slotsAvail () msg bs 100 ()
    curM cur (rest0.length - len.toNat) 99 curPhys curSlots

@[expose] def V1LoopIH (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (msg : V1State) (bs rest0 : List (BitVec 8)) (len : BitVec 64)
    (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64) (xs : List (BitVec 64))
    (cur : List (BitVec 8)) : Prop :=
  ∀ (nextM : V1State) (nextCur : List (BitVec 8)) (nextP nextS : Nat),
    V1OkStep deps msg bs rest0 len physAvail slotsAvail cur nextM nextCur nextP nextS →
    (ctx ∗ |==> ptsToUninit (ab 0) 720 ∗ V1StatePBOwn block msgPtr .full nextM ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs nextCur ∗ ptsTo dataPtr dq bs ∗
      heap nextP nextS) ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
      .lengthDelimited xs 9 (v1LoopArgs pl ab msgPtr bufPtrPtr slicePtr rest0 len)

end V1Bundles

theorem V1ErrRem.mono_phys {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode} {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp} {deps : V1MergeDepsU onExit pl ctx mode heap block}
    {msg : V1State} {bs : List (BitVec 8)} {physAvail slotsAvail pa pa' sa : Nat} {e : DecodeErr}
    (h : V1ErrRem deps msg bs physAvail slotsAvail pa sa e) (hle : pa ≤ pa') :
    V1ErrRem deps msg bs physAvail slotsAvail pa' sa e := by
  rcases h with ⟨hlin, hmm, hp_s, hs_s, hpa', hsa'⟩
  exact ⟨hlin, hmm, by omega, hs_s, by omega, hsa'⟩

theorem add_bnd_v5 {p : BitVec 64} {off sz : Nat} (h : p.toNat + (off + sz) ≤ 2 ^ 64) :
    (p + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have h1 : (p + BitVec.ofNat 64 off).toNat = (p.toNat + off % 2 ^ 64) % 2 ^ 64 := by
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  rcases Nat.lt_or_eq_of_le (show off ≤ 2 ^ 64 by omega) with h2 | rfl
  · rw [Nat.mod_eq_of_lt h2] at h1
    rcases Nat.lt_or_eq_of_le (show p.toNat + off ≤ 2 ^ 64 by omega) with hlt | heq
    · rw [Nat.mod_eq_of_lt hlt] at h1; omega
    · have hsz0 : sz = 0 := by omega
      subst hsz0; exact Nat.le_of_lt (BitVec.isLt _)
  · have hsz0 : sz = 0 := by omega
    subst hsz0; exact Nat.le_of_lt (BitVec.isLt _)

theorem uninit_split_at (p : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64) :
    ptsToUninit p (m + n) = (ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n) :=
  (ptsToUninit_merge_step (base := p) (m := m) (n := n) h).symm

theorem uninit_rejoin_at (p : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64) :
    (ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n) ⊢ ptsToUninit p (m + n) :=
  Entails.of_eq (ptsToUninit_merge_step (base := p) (m := m) (n := n) h)

theorem uninit_split_eq (p : BitVec 64) (m n tot : Nat) (hsum : m + n = tot) (hb : tot ≤ 2 ^ 64) :
    ptsToUninit p tot = (ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n) := by
  subst hsum; exact uninit_split_at p m n hb

theorem uninit_rejoin_eq (p : BitVec 64) (m n tot : Nat) (hsum : m + n = tot) (hb : tot ≤ 2 ^ 64) :
    (ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n) ⊢ ptsToUninit p tot :=
  Entails.of_eq (uninit_split_eq p m n tot hsum hb).symm

theorem uninit_rejoin_off (base : BitVec 64) (off a b : Nat) (hab : a + b ≤ 2 ^ 64) :
    (ptsToUninit (base + BitVec.ofNat 64 off) a ∗ ptsToUninit (base + BitVec.ofNat 64 (off + a)) b) ⊢
      ptsToUninit (base + BitVec.ofNat 64 off) (a + b) := by
  have h := ptsToUninit_merge_step (base := base + BitVec.ofNat 64 off) (m := a) (n := b) hab
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
  exact Entails.of_eq h

theorem uninit_rejoin_off' (p : BitVec 64) (off m n off2 tot : Nat)
    (hoff : off + m = off2) (hsum : m + n = tot) (hb : tot ≤ 2 ^ 64) :
    (ptsToUninit (p + BitVec.ofNat 64 off) m ∗ ptsToUninit (p + BitVec.ofNat 64 off2) n) ⊢
      ptsToUninit (p + BitVec.ofNat 64 off) tot := by
  subst hoff; subst hsum; exact uninit_rejoin_off p off m n hb

theorem uninit_720_for_err (p : BitVec 64) :
    ptsToUninit p 720 = (ptsToUninit p 240 ∗ ptsToUninit (p + 240#64) 48 ∗ ptsToUninit (p + 288#64) 432) := by
  have h1 := uninit_split_at p 240 480 (by decide)
  have h2 := uninit_split_at (p + 240#64) 48 432 (by decide)
  rw [BitVec.add_assoc] at h2
  rw [show (240#64 + 48#64 : BitVec 64) = 288#64 from rfl] at h2
  rw [h1, h2]

theorem uninit_720_rejoin_err (p : BitVec 64) :
    (ptsToUninit p 240 ∗ ptsToUninit (p + 240#64) 48 ∗ ptsToUninit (p + 288#64) 432) ⊢ ptsToUninit p 720 :=
  Entails.of_eq (uninit_720_for_err p).symm

theorem uninit_720_for_slow (p : BitVec 64) :
    ptsToUninit p 720 = (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 224 ∗
      ptsToUninit (p + 240#64) 240 ∗ ptsToUninit (p + 480#64) 240) := by
  have h1 := uninit_split_at p 16 704 (by decide)
  have h2 := uninit_split_at (p + 16#64) 224 480 (by decide)
  have h3 := uninit_split_at (p + 240#64) 240 240 (by decide)
  rw [BitVec.add_assoc] at h2 h3
  rw [show (16#64 + 224#64 : BitVec 64) = 240#64 from rfl] at h2
  rw [show (240#64 + 240#64 : BitVec 64) = 480#64 from rfl] at h3
  rw [h1, h2, h3]

theorem uninit_720_rejoin_slow (p : BitVec 64) :
    (ptsToUninit p 240 ∗ ptsToUninit (p + 240#64) 240 ∗ ptsToUninit (p + 480#64) 240) ⊢ ptsToUninit p 720 := by
  have h1 := uninit_split_at p 240 480 (by decide)
  have h2 := uninit_split_at (p + 240#64) 240 240 (by decide)
  rw [BitVec.add_assoc, show (240#64 + 240#64 : BitVec 64) = 480#64 from rfl] at h2
  rw [h1, h2]; exact Entails.refl _

theorem uninit_48_for_err8 (p : BitVec 64) :
    ptsToUninit p 48 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 40) :=
  uninit_split_at p 8 40 (by decide)

theorem uninit_48_for_err10 (p : BitVec 64) :
    ptsToUninit p 48 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 2 ∗ ptsToUninit (p + 10#64) 38) := by
  have h1 := uninit_split_at p 8 40 (by decide)
  have h2 := uninit_split_at (p + 8#64) 2 38 (by decide)
  rw [BitVec.add_assoc, show (8#64 + 2#64 : BitVec 64) = 10#64 from rfl] at h2
  rw [h1, h2]

theorem uninit_48_for_err16 (p : BitVec 64) :
    ptsToUninit p 48 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 32) := by
  have h1 := uninit_split_at p 8 40 (by decide)
  have h2 := uninit_split_at (p + 8#64) 8 32 (by decide)
  rw [BitVec.add_assoc, show (8#64 + 8#64 : BitVec 64) = 16#64 from rfl] at h2
  rw [h1, h2]

theorem v1_uninit_256_32_eq (p w : BitVec 64) :
    ptsToUninit (p + 256#64) 32 =
      ptsToUninit (p + BitVec.ofNat 64 (240 + (8 + (leBytes64 w).length))) (40 - (leBytes64 w).length) := by
  rw [length_leBytes64]

theorem ptsTo_raw_to_uninit (p : BitVec 64) (bs : List (BitVec 8)) {n : Nat} (hlen : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  simpa [hlen] using ptsTo_uninit_of_full p bs

theorem ptsTo_u64_to_uninit (p w : BitVec 64) :
    ptsTo p .full (leBytes64 w) ⊢ |==> ptsToUninit p 8 :=
  ptsTo_raw_to_uninit p (leBytes64 w) (length_leBytes64 w)

theorem ptsTo_nil_intro (p : BitVec 64) : emp ⊢ ptsTo p .full [] :=
  Entails.of_eq (AtomSep.ptsTo_nil p .full).symm

theorem ptsTo_56_ku_to_uninit (p : BitVec 64) (raw : List (BitVec 8)) (hlen : raw.length = 56) :
    (ptsToU64 p .full (u64At raw 0) ∗
     ptsToU64 (p + 8#64) .full (u64At raw 8) ∗
     ptsToU64 (p + 0x10#64) .full (u64At raw 16) ∗
     ptsToU64 (p + 0x18#64) .full (u64At raw 24) ∗
     ptsToU64 (p + 0x20#64) .full (u64At raw 32) ∗
     ptsTo (p + 0x28#64) .full (leBytes128 (word128OfBytesLE (raw.drop 40) 0))) ⊢
      |==> ptsToUninit p 56 := by
  rw [← ptsTo_56_ku p raw hlen]
  exact ptsTo_raw_to_uninit p raw hlen

theorem pm_errKind_tail_ok (k : Nat) (hk : k < 11) (tailBs : List (BitVec 8)) (ht : tailBs.length ≤ 40) :
    let init := leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) ++ tailBs
    init.length ≤ 48 ∧ 8 ≤ init.length ∧
      ∃ k' < 11, init.take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k') := by
  dsimp only
  have hl8 := length_leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k)
  refine ⟨by simp [hl8]; omega, by simp [hl8], k, hk, ?_⟩
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

theorem pm_err_ptr_ne_zero {block : BitVec 64 → Nat → SepProp} {errPtr : BitVec 64} {k : Nat} :
    ProstDecodeErrOwn block errPtr k ⊢ ⌜errPtr ≠ 0#64⌝ ∗ ProstDecodeErrOwn block errPtr k := by
  unfold ProstDecodeErrOwn
  ipm enter as exists kindBytes, exists cap, exists es, [pure h, hinner]
  ipm goal split
  · exact h.1
  ipm goal exists kindBytes; ipm goal exists cap; ipm goal exists es
  ipm goal split; · exact h
  ipm frame!

theorem forget_bufCursor (bufPtrPtr slicePtr dataPtr : BitVec 64) (bs : List (BitVec 8)) :
    ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ⊢
      |==> (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16) :=
  Entails.trans (prostSubCursorOwn_init bufPtrPtr slicePtr dataPtr bs)
    (prostSubCursorOwn_forget_slice bufPtrPtr slicePtr dataPtr bs bs)

theorem bv64_add_const_norm (p : BitVec 64) (a b : Nat) :
    (p + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem bv64_ofNat_add8_sub8 (p : BitVec 64) (k : Nat) :
    p + BitVec.ofNat 64 (k + 8) + 0xfffffffffffffff8#64 = p + BitVec.ofNat 64 k := by
  rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.add_assoc,
      show BitVec.ofNat 64 8 + 0xfffffffffffffff8#64 = 0#64 by decide, BitVec.add_zero]

theorem v1_loopBudgetU_mono_phys {M F : Type} {mode : BudgetMode}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)}
    {Cp Ep Cs Es k physAvail slotsAvail : Nat}
    {f0 : F} {m0 : M} {bs0 : List (BitVec 8)} {depth : Nat}
    {curF : F} {curM : M} {cur : List (BitVec 8)} {limit depth' pa1 pa2 sa : Nat}
    (hle : pa1 ≤ pa2)
    (hb : LoopBudgetU mode mf sc Cp Ep Cs Es k physAvail slotsAvail f0 m0 bs0 depth curF curM cur limit depth' pa1 sa) :
    LoopBudgetU mode mf sc Cp Ep Cs Es k physAvail slotsAvail f0 m0 bs0 depth curF curM cur limit depth' pa2 sa := by
  cases mode with
  | linear =>
    dsimp only [LoopBudgetU] at hb ⊢
    rcases hb with ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    unfold ProtoMergeStep.LoopBudget at h1 ⊢
    cases hml : mergeLoopBin mf (cur.length - limit) curM cur limit depth' <;>
      rw [hml] at h1 <;> exact Nat.le_trans h1 hle
  | canon =>
    rcases hb with ⟨finF, totP, totS, remP, remS, h1, h2, h3, h4⟩
    exact ⟨finF, totP, totS, remP, remS, h1, h2, Nat.le_trans h3 hle, h4⟩

theorem V1OkStep.mono_phys {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode} {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp} {deps : V1MergeDepsU onExit pl ctx mode heap block}
    {msg : V1State} {bs rest0 : List (BitVec 8)} {len : BitVec 64}
    {physAvail slotsAvail : Nat} {cur : List (BitVec 8)}
    {nextM : V1State} {nextCur : List (BitVec 8)} {p1 p2 sa : Nat}
    (hle : p1 ≤ p2)
    (h : V1OkStep deps msg bs rest0 len physAvail slotsAvail cur nextM nextCur p1 sa) :
    V1OkStep deps msg bs rest0 len physAvail slotsAvail cur nextM nextCur p2 sa :=
  ⟨h.hlt, h.hle, h.hvec, h.hloop, v1_loopBudgetU_mono_phys hle h.hb⟩

theorem v1_word0_add2_eq_iff {cur : Option V1State.InnerState} {w0 : BitVec 64}
    (hspec : V1Word0Spec cur w0) :
    (w0 + 2#64 == 0#64) = true ↔ cur = none := by
  cases cur with
  | none =>
    dsimp only [V1Word0Spec] at hspec; subst hspec; simp [nicheMinus2Word]
  | some st =>
    dsimp only [V1Word0Spec] at hspec
    cases st <;> dsimp only [ProtoMergeV1Vec.v1TagWord] at hspec
    all_goals first
      | (subst hspec; simp only [beq_iff_eq]; exact ⟨fun h => absurd h (by decide), fun h => nomatch h⟩)
      | (simp only [beq_iff_eq]; exact ⟨fun h => absurd h hspec.1, fun h => nomatch h⟩)

theorem v1_word0_eq_tag_isSome {cur : Option V1State.InnerState} {w0 tagW : BitVec 64}
    (hspec : V1Word0Spec cur w0) (hcs_sle : tagW.sle 0x800000000000000a#64 = true)
    (heq : w0 = tagW) : ∃ st, cur = some st ∧ ProtoMergeV1Vec.v1TagWord st = some tagW := by
  subst heq
  cases cur with
  | none =>
    dsimp only [V1Word0Spec] at hspec; subst hspec; exact absurd hcs_sle (by decide)
  | some st =>
    dsimp only [V1Word0Spec] at hspec
    rcases htw : ProtoMergeV1Vec.v1TagWord st with _ | tw
    · rw [htw] at hspec; exact absurd hcs_sle (by rw [hspec.2]; decide)
    · rw [htw] at hspec; subst hspec; exact ⟨st, rfl, htw⟩

theorem v1_word0_cs_sle_iff {cur : Option V1State.InnerState} {w0 : BitVec 64}
    (hspec : V1Word0Spec cur w0) (hne_none : cur ≠ none) :
    w0.sle 0x800000000000000a#64 = false ↔ ∃ v, cur = some (.ct1Sampled v) := by
  cases cur with
  | none => exact absurd rfl hne_none
  | some st =>
    dsimp only [V1Word0Spec] at hspec
    cases st <;> dsimp only [ProtoMergeV1Vec.v1TagWord] at hspec
    all_goals first
      | (subst hspec; constructor <;> intro h <;> first | exact absurd h (by decide) | (rcases h with ⟨_, h⟩; cases h))
      | (exact ⟨fun _ => ⟨_, rfl⟩, fun _ => hspec.2⟩)

theorem v1_tag_ge60_not_range {keyVal : BitVec 64}
    (hhi : keyVal >>> 32 = 0#64) (hge : 96#64 ≤ keyVal) :
    (((keyVal.truncate 32) >>> 3 ≥ 1#32) && ((keyVal.truncate 32) >>> 3 ≤ 11#32)) = false := by
  have h12 : ¬ ((keyVal.truncate 32) >>> 3 ≤ 11#32) := by bv_omega
  simp [h12]

theorem v1_tag_cases_lt60 {keyVal : BitVec 64}
    (hhi : keyVal >>> 32 = 0#64) (hne0 : (keyVal.truncate 32) >>> 3 ≠ 0#32)
    (hlt : ¬ (96#64 ≤ keyVal)) :
    let t := (keyVal.truncate 32) >>> 3
    t = 1#32 ∨ t = 2#32 ∨ t = 3#32 ∨ t = 4#32 ∨ t = 5#32 ∨ t = 6#32 ∨
      t = 7#32 ∨ t = 8#32 ∨ t = 9#32 ∨ t = 10#32 ∨ t = 11#32 := by
  dsimp only
  have hbounds : 1 ≤ ((keyVal.truncate 32) >>> 3).toNat ∧ ((keyVal.truncate 32) >>> 3).toNat ≤ 11 := by bv_omega
  have hdisj : ((keyVal.truncate 32) >>> 3).toNat = 1 ∨ ((keyVal.truncate 32) >>> 3).toNat = 2 ∨
      ((keyVal.truncate 32) >>> 3).toNat = 3 ∨ ((keyVal.truncate 32) >>> 3).toNat = 4 ∨
      ((keyVal.truncate 32) >>> 3).toNat = 5 ∨ ((keyVal.truncate 32) >>> 3).toNat = 6 ∨
      ((keyVal.truncate 32) >>> 3).toNat = 7 ∨ ((keyVal.truncate 32) >>> 3).toNat = 8 ∨
      ((keyVal.truncate 32) >>> 3).toNat = 9 ∨ ((keyVal.truncate 32) >>> 3).toNat = 10 ∨
      ((keyVal.truncate 32) >>> 3).toNat = 11 := by omega
  rcases hdisj with h | h | h | h | h | h | h | h | h | h | h <;>
    repeat (first | (left; exact BitVec.eq_of_toNat_eq (by simpa using h)) | (exact BitVec.eq_of_toNat_eq (by simpa using h)) | right)

theorem cap_add1_ne_zero {cap : Nat} (hcap : cap < 2 ^ 63) :
    BitVec.ofNat 64 cap + 1#64 ≠ 0#64 := by bv_omega

theorem cap_add2_ne_zero {cap : Nat} (hcap : cap < 2 ^ 63) :
    BitVec.ofNat 64 cap + 2#64 ≠ 0#64 := by bv_omega

theorem cap_add2_not_lt2 {cap : Nat} (hcap : cap < 2 ^ 63) :
    ¬ (BitVec.ofNat 64 cap + 2#64 < 2#64) := by bv_omega

theorem cap_add2_ult2_false {cap : Nat} (hcap : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap + 2#64).ult 2#64 = false := by
  simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem ofNat_eq_zero_of_lt64 {n : Nat} (hn : n < 2 ^ 64) (h : BitVec.ofNat 64 n = 0#64) : n = 0 := by
  have h1 := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at h1; exact h1

theorem wp_if_split {P A B : SepProp} {c : Bool}
    (ht : c = true → P ⊢ A) (hf : c = false → P ⊢ B) :
    P ⊢ (if c = true then A else B) := by
  cases c with
  | true => exact ht rfl
  | false => exact hf rfl

theorem entails_unpack_void_ret {P Q R : SepProp} {rets : List Val}
    (h : rets = [] → (P ∗ Q) ⊢ R) :
    ((⌜rets = []⌝ ∗ P) ∗ Q) ⊢ R := by
  ipm enter as [[pure hr, hp], hq]
  ipm goal apply by h hr
  ipm frame!

theorem entails_unpack_drop_ret {Q R : SepProp} {rets : List Val} {pa : Nat}
    {P : Nat → SepProp}
    (h : rets = [] → ∀ pa', pa ≤ pa' → (P pa' ∗ Q) ⊢ R) :
    ((⌜rets = []⌝ ∗ ∃ₛ pa' : Nat, ⌜pa ≤ pa'⌝ ∗ P pa') ∗ Q) ⊢ R := by
  ipm enter as [[pure hr, exists pa', [pure hle, hp]], hq]
  ipm goal apply by h hr pa' hle
  ipm frame!

theorem bupd_rejoin_lr {P Q R : SepProp} (h : (P ∗ Q) ⊢ R) : (|==> P ∗ |==> Q) ⊢ |==> R := by
  ipm enter as [hp, hq]
  ipm update hp from hyp hp; ipm update hq from hyp hq
  ipm update intro; ipm goal apply by h; ipm frame!

theorem bupd_rejoin_l {P Q R : SepProp} (h : (P ∗ Q) ⊢ R) : (|==> P ∗ Q) ⊢ |==> R := by
  ipm enter as [hp, hq]
  ipm update hp from hyp hp
  ipm update intro; ipm goal apply by h; ipm frame!

theorem bupd_rejoin_r {P Q R : SepProp} (h : (P ∗ Q) ⊢ R) : (P ∗ |==> Q) ⊢ |==> R := by
  ipm enter as [hp, hq]
  ipm update hq from hyp hq
  ipm update intro; ipm goal apply by h; ipm frame!

theorem bupd_rejoin_3m {P Q S R : SepProp} (h : (P ∗ Q ∗ S) ⊢ R) :
    (P ∗ |==> Q ∗ S) ⊢ |==> R := by
  ipm enter as [hp, hq, hs]
  ipm update hq from hyp hq
  ipm update intro; ipm goal apply by h; ipm frame!

theorem bupd_rejoin_3lr {P Q S R : SepProp} (h : (P ∗ Q ∗ S) ⊢ R) :
    (|==> P ∗ |==> Q ∗ S) ⊢ |==> R := by
  ipm enter as [hp, hq, hs]
  ipm update hp from hyp hp; ipm update hq from hyp hq
  ipm update intro; ipm goal apply by h; ipm frame!

theorem bupd_rejoin_3all {P Q S R : SepProp} (h : (P ∗ Q ∗ S) ⊢ R) :
    (|==> P ∗ |==> Q ∗ |==> S) ⊢ |==> R := by
  ipm enter as [hp, hq, hs]
  ipm update hp from hyp hp; ipm update hq from hyp hq; ipm update hs from hyp hs
  ipm update intro; ipm goal apply by h; ipm frame!

theorem ipm_cut_eq {A B Q : SepProp} (heq : A = B) : (A ∗ (B -∗ Q)) ⊢ Q := by
  subst heq; ipm enter as [ha, hw]; ipm goal apply hyp hw; ipm goal exact ha

theorem ipm_cut_ent {A B Q : SepProp} (h : A ⊢ B) : (A ∗ (B -∗ Q)) ⊢ Q := by
  ipm enter as [ha, hw]; ipm have hb consuming ha by h; ipm goal apply hyp hw; ipm goal exact hb

theorem uninit_split_8 (p : BitVec 64) (tot : Nat) (h8 : 8 ≤ tot) (hb : tot ≤ 2 ^ 64) :
    ptsToUninit p tot = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) (tot - 8)) :=
  uninit_split_eq p 8 (tot - 8) tot (by omega) hb

theorem v1_b125_elimBupd {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode} {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp} (deps : V1MergeDepsU onExit pl ctx mode heap block)
    {msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64} {dq : Dfrac}
    {msg : V1State} {bs : List (BitVec 8)} {physAvail slotsAvail : Nat}
    {ab : AllocaId → BitVec 64} {xs : List (BitVec 64)} {args : List Val} :
    AtomSep.IPM.ElimBupd (V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
      .lengthDelimited xs 125 args) := by
  dsimp only [V1Wp, v1MidCtx, MidBlockCtx.wpBlk]
  exact ⟨ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs (fuel := 4) (postBupd := false)
    (fun h => nomatch h) (by decide)⟩

theorem v1_b5_elimBupd {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode} {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp} (deps : V1MergeDepsU onExit pl ctx mode heap block)
    {msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64} {dq : Dfrac}
    {msg : V1State} {bs : List (BitVec 8)} {physAvail slotsAvail : Nat}
    {ab : AllocaId → BitVec 64} {wt : WireType} {xs : List (BitVec 64)} {args : List Val} :
    AtomSep.IPM.ElimBupd (V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
      wt xs 5 args) := by
  dsimp only [V1Wp, v1MidCtx, MidBlockCtx.wpBlk]
  exact ⟨ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs (fuel := 4) (postBupd := false)
    (fun h => nomatch h) (by decide)⟩

theorem v1_progArch_symAddr (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (mcs : Nat) (s : SymId) :
    (ProofLib.Core.V5.progArch arm64V4Arch .erased v1Prog (v1EnvCtx onExit pl ctx mcs) { tlsBase := 0#64 }
      (fun o _ => onExit o)).symAddr (v1EnvCtx onExit pl ctx mcs) s = v1SymAddr pl s := rfl

theorem v1_wt_ne2 {wtVal : BitVec 64} {wt : WireType}
    (htr : wtVal.truncate 8 = wt.toU32.truncate 8)
    (hne : (wtVal.truncate 32 &&& 0xff#32) ≠ 2#32) : wt ≠ .lengthDelimited := by
  intro h; subst h; apply hne
  have h1 := congrArg BitVec.toNat htr
  simp only [WireType.toU32, BitVec.truncate, BitVec.toNat_setWidth] at h1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.truncate, BitVec.toNat_setWidth]
  have h255 : (0xff#32 : BitVec 32).toNat = 2 ^ 8 - 1 := rfl
  rw [h255, Nat.and_two_pow_sub_one_eq_mod]
  simpa [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 8 ∣ 2 ^ 32)] using h1

theorem v1_wt_eq2 {wtVal : BitVec 64} {wt : WireType}
    (htr : wtVal.truncate 8 = wt.toU32.truncate 8)
    (heq : (wtVal.truncate 32 &&& 0xff#32) = 2#32) : wt = .lengthDelimited := by
  have h1 := congrArg BitVec.toNat htr
  have h2 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_and, BitVec.truncate, BitVec.toNat_setWidth] at h2
  have h255 : (0xff#32 : BitVec 32).toNat = 2 ^ 8 - 1 := rfl
  rw [h255, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 8 ∣ 2 ^ 32)] at h2
  rw [BitVec.truncate, BitVec.toNat_setWidth] at h1
  cases wt <;> simp only [WireType.toU32, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1 h2 <;> (try rfl) <;> omega

/-! ### Shared Exit Blocks (`B6`, `B5`, `B125`, `B110`, `B109`, `B108`) -/

section V1StateCore

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : V1MergeDepsU onExit pl ctx mode heap block)
  {msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64} {dq : Dfrac}
  {msg : V1State} {bs : List (BitVec 8)}
  {physAvail slotsAvail : Nat} {ab : AllocaId → BitVec 64} {xs : List (BitVec 64)}

omit [SepPersistent ctx] in
theorem v1_b6_ok_bupd (hab0 : (ab 0).toNat + 720 ≤ 2 ^ 64)
    (msg' : V1State) (cur : List (BitVec 8)) (curPhys curSlots : Nat)
    (hmm : mergeMessage V1State.mergeField .lengthDelimited msg bs 100 = .ok (msg', cur))
    (hpa' : physAvail - msgPhysNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys 4 .lengthDelimited () msg bs 100 ≤ curPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepSlots deps.codec.errSlots 4 .lengthDelimited () msg bs 100 ≤ curSlots) :
    (ctx ∗ |==> ptsToUninit (ab 0) 720 ∗ V1StatePBOwn block msgPtr .full msg' ∗
      ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) cur ∗
      ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab .lengthDelimited xs
      6 [.int .w64 0#64] := by
  prog_steps_block; dsimp only [v1Post]
  ipm enter as [hctx, ha, hm, hbuf, hd, hh]
  ipm update ha from hyp ha
  v5_ipm_do prog_reclaim
  ipm goal exists [0#64]; ipm goal split; · exact ⟨rfl, rfl⟩
  dsimp only [v1PostFn]; rw [hmm]; dsimp only
  ipm goal exists curPhys; ipm goal exists curSlots
  ipm goal split; · exact ⟨rfl, hpa', hsa'⟩
  ipm frame!

omit [SepPersistent ctx] in
theorem v1_b6_ok (hab0 : (ab 0).toNat + 720 ≤ 2 ^ 64)
    (msg' : V1State) (cur : List (BitVec 8)) (curPhys curSlots : Nat)
    (hmm : mergeMessage V1State.mergeField .lengthDelimited msg bs 100 = .ok (msg', cur))
    (hpa' : physAvail - msgPhysNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys 4 .lengthDelimited () msg bs 100 ≤ curPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepSlots deps.codec.errSlots 4 .lengthDelimited () msg bs 100 ≤ curSlots) :
    (ctx ∗ ptsToUninit (ab 0) 720 ∗ V1StatePBOwn block msgPtr .full msg' ∗
      ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) cur ∗
      ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab .lengthDelimited xs
      6 [.int .w64 0#64] := by
  prog_steps_block; dsimp only [v1Post]; prog_reclaim
  ipm enter as [_, hm, hbuf, hd, hh]
  ipm goal exists [0#64]; ipm goal split; · exact ⟨rfl, rfl⟩
  dsimp only [v1PostFn]; rw [hmm]; dsimp only
  ipm goal exists curPhys; ipm goal exists curSlots
  ipm goal split; · exact ⟨rfl, hpa', hsa'⟩
  ipm frame!

omit [SepPersistent ctx] in
theorem v1_b6_err (hab0 : (ab 0).toNat + 720 ≤ 2 ^ 64)
    (hlin : mode = .linear) (wt : WireType) (mErr : V1State)
    (boxPtr : BitVec 64) (k : Nat) (hk : k ≤ 4) (pa' sa' : Nat) (e : DecodeErr)
    (hmm : mergeMessage V1State.mergeField wt msg bs 100 = .error e)
    (hpa' : physAvail - msgPhysNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys 4 wt () msg bs 100 ≤ pa')
    (hsa' : slotsAvail - msgSlotsNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepSlots deps.codec.errSlots 4 wt () msg bs 100 ≤ sa') :
    (ctx ∗ ptsToUninit (ab 0) 720 ∗ V1StatePBOwn block msgPtr .full mErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
      ProstDecodeErrOwn block boxPtr k ∗ heap pa' sa') ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab wt xs
      6 [.int .w64 boxPtr] := by
  subst hlin
  prog_steps_block; dsimp only [v1Post]; prog_reclaim
  ipm enter as [_, hm, hb, hs, hd, herr, hh]
  ipm have herr4 consuming herr by prostDecodeErrOwn_mono block boxPtr hk
  ipm goal exists [boxPtr]; ipm goal split; · exact ⟨rfl, rfl⟩
  dsimp only [v1PostFn]; rw [hmm]; dsimp only
  ipm goal exists mErr; ipm goal exists pa'; ipm goal exists sa'
  ipm goal split; · exact ⟨hpa', hsa'⟩
  ipm frame!

theorem v1_b5_err (hlin : mode = .linear) (wt : WireType) (mErr : V1State)
    (k : Nat) (hk : k < 11) (tailBs : List (BitVec 8)) (ht : tailBs.length ≤ 40)
    (pa sa : Nat) (e : DecodeErr) (hab0 : (ab 0).toNat + 720 ≤ 2 ^ 64)
    (hmm : mergeMessage V1State.mergeField wt msg bs 100 = .error e)
    (hp_e : deps.codec.errPhys ≤ pa) (hs_e : deps.codec.errSlots ≤ sa)
    (hpa' : physAvail - msgPhysNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepPhys deps.codec.errPhys 4 wt () msg bs 100 ≤ pa - deps.codec.errPhys)
    (hsa' : slotsAvail - msgSlotsNeedU mode V1State.mergeField v1StateStepCanon deps.codec.stepSlots deps.codec.errSlots 4 wt () msg bs 100 ≤ sa - deps.codec.errSlots) :
    (ctx ∗ ptsToUninit (ab 0) 240 ∗ ptsToUninit (ab 0 + 240#64) 8 ∗
      ptsTo (ab 0 + 248#64) .full tailBs ∗
      ptsToUninit (ab 0 + BitVec.ofNat 64 (240 + (8 + tailBs.length))) (40 - tailBs.length) ∗
      ptsToUninit (ab 0 + 288#64) 432 ∗ V1StatePBOwn block msgPtr .full mErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab wt xs
      5 [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 k)] := by
  subst hlin
  have hep_b := deps.codec.errPhys_bounds; have hes_b := deps.codec.errSlots_bounds
  have hstk := deps.codec.baseCalleeStack_bounds; have hcb := deps.calleeStackU_bounds
  have hab240 : (ab 0 + 240#64).toNat + 48 ≤ 2 ^ 64 := add_bnd_v5 (off := 240) (sz := 48) (by omega)
  let init := leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) ++ tailBs
  have hkt := pm_errKind_tail_ok k hk tailBs ht
  have hcall1 := v1_call_errFrom (mcs := deps.calleeStackU) (ab 0 + 240#64) init 0 pa sa deps.codec.allocStack
    (by have := hcb.2.2.2.1 rfl; omega)
    (err_from_uninit_u_ok deps.codec rfl (ab 0 + 240#64) init 0 pa sa)
  prog_steps_block
  have hjoin : (ptsTo (ab 0 + 240#64) .full (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k)) ∗
      ptsTo (ab 0 + 248#64) .full tailBs) = ptsTo (ab 0 + 240#64) .full init := by
    have h := ptsTo_append (addr := ab 0 + 240#64) (dq := .full)
      (bs1 := leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k)) (bs2 := tailBs)
      (by rw [length_leBytes64]; omega)
    rw [length_leBytes64, BitVec.add_assoc, show (240#64 + 8#64 : BitVec 64) = 248#64 from rfl] at h
    exact h.symm
  have hrem_eq : (ab 0 + 240#64) + BitVec.ofNat 64 init.length = ab 0 + BitVec.ofNat 64 (240 + (8 + tailBs.length)) := by
    dsimp only [init]; rw [List.length_append, length_leBytes64, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hlen_eq : 48 - init.length = 40 - tailBs.length := by
    dsimp only [init]; rw [List.length_append, length_leBytes64]; omega
  dsimp only [ProofLib.V4.Val.encodeLE]
  ipm enter as [hw8, hctx, ha0, htail, hrem, ha288, hm, hb, hs, hd, hh]
  ipm have hinit consuming [hw8, htail] by Entails.of_eq hjoin
  rw [← hrem_eq, ← hlen_eq] at *
  v5_ipm_do (prog_ext_call! hcall1 => retF)
  · exact ⟨rfl, hab240, hkt.1, hkt.2.1, hkt.2.2, by omega, by omega⟩
  v5_ipm_do prog_steps_block
  ipm exit
  ipm enter as [pers _hemp, [[[[[[[[[ha48', herr], hh'], hctx], ha0], ha288], hm], hb], hs], hd]]
  ipm have ha720 consuming [ha0, ha48', ha288] by uninit_720_rejoin_err (ab 0)
  v5_ipm_apply (v1_b6_err deps hab0 rfl wt mErr retF 0 (by decide)
    (pa - prostErrStepPhys) (sa - prostErrStepSlots) e hmm (by omega) (by omega))

theorem v1_b125_err (hab0 : (ab 0).toNat + 720 ≤ 2 ^ 64)
    (mErr : V1State) (boxPtr : BitVec 64) {pa sa : Nat} {e : DecodeErr}
    (herr : V1ErrRem deps msg bs physAvail slotsAvail pa sa e) :
    (ctx ∗ ptsToUninit (ab 0) 720 ∗ heap pa sa ∗ V1ErrRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs mErr boxPtr) ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab .lengthDelimited xs
      125 [.int .w64 boxPtr] := by
  rcases herr with ⟨rfl, hmm, hp_s, hs_s, hpa', hsa'⟩
  have hstk := deps.codec.baseCalleeStack_bounds; have hcb := deps.calleeStackU_bounds
  let entry : ProstStackEntry := ⟨v1SymAddr pl 25, 7#64, v1SymAddr pl 26, 11#64⟩
  have hcall27 := v1_call_errPush (mcs := deps.calleeStackU) (ab 0 + 240#64) boxPtr entry 3 pa sa
    deps.codec.allocStack deps.codec.reallocStack (by have := hcb.2.2.2.1 rfl; omega)
    (err_push_wrap_u_ok deps.codec rfl (ab 0 + 240#64) boxPtr entry 3 pa sa)
  dsimp only [V1ErrRes]
  rw [uninit_720_for_err (ab 0), uninit_48_for_err8 (ab 0 + 240#64)]
  prog_steps_block
  rw [v1_progArch_symAddr, v1_progArch_symAddr]
  dsimp only [ProofLib.V4.Val.encodeLE]
  have hu64 : ptsTo (ab 0 + 240#64) .full (leBytes64 boxPtr) = ptsToU64 (ab 0 + 240#64) .full boxPtr := rfl
  rw [hu64]
  prog_ext_call hcall27 with
    (ctx ∗ ptsToUninit (ab 0) 240 ∗ ptsToUninit (ab 0 + 240#64 + 8#64) 40 ∗ ptsToUninit (ab 0 + 288#64) 432 ∗
     V1StatePBOwn block msgPtr .full mErr ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
     ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs)
  · dsimp only [mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
    ipm enter as [hbox, hctx, [ha0, ha40, ha288], hh, hm, hb, hs, hd, herr]
    ipm goal split left [hbox, herr, hh]
    · ipm goal split; · exact ⟨rfl, rfl, rfl, rfl, rfl, by decide, hp_s, hs_s⟩
      ipm frame!
    · ipm frame!
  intro rets
  ipm enter as [[pure hrets, exists pa', exists sa', [pure hpe, hbox, herr', hh']], hctx, ha0, ha40, ha288, hm, hb, hs, hd]
  subst hrets
  v5_ipm_do prog_steps_block
  ipm update hu8 consuming hbox by ptsToU64_to_uninit (ab 0 + 240#64) boxPtr
  ipm have ha48 consuming [hu8, ha40] by Entails.of_eq (uninit_48_for_err8 (ab 0 + 240#64)).symm
  ipm have ha720 consuming [ha0, ha48, ha288] by uninit_720_rejoin_err (ab 0)
  v5_ipm_apply (v1_b6_err deps hab0 rfl .lengthDelimited mErr boxPtr 4 (by decide) pa' sa' e hmm
    (by omega) (by omega))

section V1LoopScope
variable (rest0 : List (BitVec 8)) (len : BitVec 64)

omit [SepPersistent ctx] in
theorem v1_b110_ok_bupd (cur nextCur : List (BitVec 8)) (nextM : V1State) (nextP nextS : Nat)
    (hok : V1OkStep deps msg bs rest0 len physAvail slotsAvail cur nextM nextCur nextP nextS)
    (hih : V1LoopIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab xs cur) :
    (ctx ∗ |==> ptsToUninit (ab 0) 720 ∗ V1StatePBOwn block msgPtr .full nextM ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs nextCur ∗ ptsTo dataPtr dq bs ∗ heap nextP nextS) ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
      .lengthDelimited xs 110 (v1B110Args pl ab msgPtr bufPtrPtr slicePtr 0#64 rest0 len) := by
  prog_steps_block; prog_steps_block; exact hih nextM nextCur nextP nextS hok

omit [SepPersistent ctx] in
theorem v1_b110_ok (cur nextCur : List (BitVec 8)) (nextM : V1State) (nextP nextS : Nat)
    (hok : V1OkStep deps msg bs rest0 len physAvail slotsAvail cur nextM nextCur nextP nextS)
    (hih : V1LoopIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab xs cur) :
    (ctx ∗ ptsToUninit (ab 0) 720 ∗ V1StatePBOwn block msgPtr .full nextM ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs nextCur ∗ ptsTo dataPtr dq bs ∗ heap nextP nextS) ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
      .lengthDelimited xs 110 (v1B110Args pl ab msgPtr bufPtrPtr slicePtr 0#64 rest0 len) := by
  ipm enter as [hctx, ha, hm, hcur, hd, hh]
  ipm have ha_b consuming ha by AtomSep.bupd_intro (ptsToUninit (ab 0) 720)
  v5_ipm_apply (v1_b110_ok_bupd deps rest0 len cur nextCur nextM nextP nextS hok hih)

omit [SepPersistent ctx] in
theorem v1_b109_ok_bupd (cur nextCur : List (BitVec 8)) (nextM : V1State) (nextP nextS : Nat)
    (hok : V1OkStep deps msg bs rest0 len physAvail slotsAvail cur nextM nextCur nextP nextS)
    (hih : V1LoopIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab xs cur) :
    (ctx ∗ |==> ptsToUninit (ab 0) 720 ∗ V1StatePBOwn block msgPtr .full nextM ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs nextCur ∗ ptsTo dataPtr dq bs ∗ heap nextP nextS) ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
      .lengthDelimited xs 109 (v1B109Args pl ab msgPtr bufPtrPtr slicePtr 0#64 rest0 len) := by
  prog_steps_block; exact v1_b110_ok_bupd deps rest0 len cur nextCur nextM nextP nextS hok hih

omit [SepPersistent ctx] in
theorem v1_b108_ok_bupd (cur nextCur : List (BitVec 8)) (nextM : V1State) (nextP nextS : Nat)
    (hok : V1OkStep deps msg bs rest0 len physAvail slotsAvail cur nextM nextCur nextP nextS)
    (hih : V1LoopIH deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab xs cur) :
    (ctx ∗ |==> ptsToUninit (ab 0) 720 ∗ V1StatePBOwn block msgPtr .full nextM ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs nextCur ∗ ptsTo dataPtr dq bs ∗ heap nextP nextS) ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
      .lengthDelimited xs 108 (v1B108Args pl ab msgPtr bufPtrPtr slicePtr 0#64 rest0 len) := by
  prog_steps_block; exact v1_b109_ok_bupd deps rest0 len cur nextCur nextM nextP nextS hok hih

theorem v1_b110_err_bupd (hab0 : (ab 0).toNat + 720 ≤ 2 ^ 64)
    (mErr : V1State) (boxPtr : BitVec 64) {pa sa : Nat} {e : DecodeErr}
    (herr : V1ErrRem deps msg bs physAvail slotsAvail pa sa e) :
    (ctx ∗ |==> ptsToUninit (ab 0) 720 ∗ heap pa sa ∗ V1ErrRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs mErr boxPtr) ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
      .lengthDelimited xs 110 (v1B110Args pl ab msgPtr bufPtrPtr slicePtr boxPtr rest0 len) := by
  dsimp only [V1ErrRes]
  ipm enter as [pers hctx, ha, hh, hm, hb, hs, hd, herrP]
  ipm have [pure hne0, herrP] consuming herrP by pm_err_ptr_ne_zero (block := block) (errPtr := boxPtr) (k := 3)
  v5_ipm_do prog_steps_block
  v5_ipm_do (prog_branch_true by simpa using hne0)
  have := v1_b125_elimBupd deps (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr)
    (dataPtr := dataPtr) (dq := dq) (msg := msg) (bs := bs) (physAvail := physAvail)
    (slotsAvail := slotsAvail) (ab := ab) (xs := xs) (args := [.int .w64 boxPtr])
  ipm update ha from hyp ha
  v5_ipm_apply (v1_b125_err deps hab0 mErr boxPtr herr)
  dsimp only [V1ErrRes]; ipm frame!

theorem v1_b110_err (hab0 : (ab 0).toNat + 720 ≤ 2 ^ 64)
    (mErr : V1State) (boxPtr : BitVec 64) {pa sa : Nat} {e : DecodeErr}
    (herr : V1ErrRem deps msg bs physAvail slotsAvail pa sa e) :
    (ctx ∗ ptsToUninit (ab 0) 720 ∗ heap pa sa ∗ V1ErrRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs mErr boxPtr) ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
      .lengthDelimited xs 110 (v1B110Args pl ab msgPtr bufPtrPtr slicePtr boxPtr rest0 len) := by
  ipm enter as [pers hctx, ha, hh, hres]
  ipm have ha_b consuming ha by AtomSep.bupd_intro (ptsToUninit (ab 0) 720)
  v5_ipm_apply (v1_b110_err_bupd deps rest0 len hab0 mErr boxPtr herr)

theorem v1_b109_err_bupd (hab0 : (ab 0).toNat + 720 ≤ 2 ^ 64)
    (mErr : V1State) (boxPtr : BitVec 64) {pa sa : Nat} {e : DecodeErr}
    (herr : V1ErrRem deps msg bs physAvail slotsAvail pa sa e) :
    (ctx ∗ |==> ptsToUninit (ab 0) 720 ∗ heap pa sa ∗ V1ErrRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs mErr boxPtr) ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
      .lengthDelimited xs 109 (v1B109Args pl ab msgPtr bufPtrPtr slicePtr boxPtr rest0 len) := by
  prog_steps_block
  exact v1_b110_err_bupd deps rest0 len hab0 mErr boxPtr herr

theorem v1_b109_err (hab0 : (ab 0).toNat + 720 ≤ 2 ^ 64)
    (mErr : V1State) (boxPtr : BitVec 64) {pa sa : Nat} {e : DecodeErr}
    (herr : V1ErrRem deps msg bs physAvail slotsAvail pa sa e) :
    (ctx ∗ ptsToUninit (ab 0) 720 ∗ heap pa sa ∗ V1ErrRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs mErr boxPtr) ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
      .lengthDelimited xs 109 (v1B109Args pl ab msgPtr bufPtrPtr slicePtr boxPtr rest0 len) := by
  prog_steps_block
  exact v1_b110_err deps rest0 len hab0 mErr boxPtr herr

theorem v1_b108_err_bupd (hab0 : (ab 0).toNat + 720 ≤ 2 ^ 64)
    (mErr : V1State) (boxPtr : BitVec 64) {pa sa : Nat} {e : DecodeErr}
    (herr : V1ErrRem deps msg bs physAvail slotsAvail pa sa e) :
    (ctx ∗ |==> ptsToUninit (ab 0) 720 ∗ heap pa sa ∗ V1ErrRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs mErr boxPtr) ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
      .lengthDelimited xs 108 (v1B108Args pl ab msgPtr bufPtrPtr slicePtr boxPtr rest0 len) := by
  prog_steps_block
  exact v1_b109_err_bupd deps rest0 len hab0 mErr boxPtr herr

theorem v1_b108_err (hab0 : (ab 0).toNat + 720 ≤ 2 ^ 64)
    (mErr : V1State) (boxPtr : BitVec 64) {pa sa : Nat} {e : DecodeErr}
    (herr : V1ErrRem deps msg bs physAvail slotsAvail pa sa e) :
    (ctx ∗ ptsToUninit (ab 0) 720 ∗ heap pa sa ∗ V1ErrRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs mErr boxPtr) ⊢
    V1Wp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
      .lengthDelimited xs 108 (v1B108Args pl ab msgPtr bufPtrPtr slicePtr boxPtr rest0 len) := by
  prog_steps_block
  exact v1_b109_err deps rest0 len hab0 mErr boxPtr herr

/-! ## 3. Error-Drop Helpers (`ESCR`, `HS`, `KS`/`CR`, `NHR`, `HR`, `ERCS`, `KU`, `C2S`, `CA`, `CS`) -/

theorem v1_drop_one_byteVec (p : BitVec 64) (bs : List (BitVec 8)) :
    SpqrByteVecOwn block p .full bs ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜cap < 2 ^ 63 ∧ bs.length ≤ cap ∧ (cap ≠ 0 → bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64)⌝ ∗
        ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full bufPtr ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        (if cap = 0 then emp else ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap) := by
  unfold SpqrByteVecOwn
  ipm enter as exists cap, exists bufPtr, [pure h, hc, hp, hl, hr]
  ipm goal exists cap; ipm goal exists bufPtr
  ipm goal split; · exact ⟨h.2.2.1, h.2.1, fun _ => ⟨h.2.2.2.1, h.2.2.2.2⟩⟩
  ipm frame!

theorem v1_byteVec_hdr24_to_uninit_at (base : BitVec 64) (off : Nat) (c ptr l : BitVec 64) :
    (ptsToU64 (base + BitVec.ofNat 64 off) .full c ∗
     ptsToU64 (base + BitVec.ofNat 64 (off + 8)) .full ptr ∗
     ptsToU64 (base + BitVec.ofNat 64 (off + 16)) .full l) ⊢
      |==> ptsToUninit (base + BitVec.ofNat 64 off) 24 := by
  let p := base + BitVec.ofNat 64 off
  have h8 : base + BitVec.ofNat 64 (off + 8) = p + 8#64 := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have h16 : base + BitVec.ofNat 64 (off + 16) = p + 16#64 := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [h8, h16]
  ipm enter as [hc, hp, hl]
  ipm update uc consuming hc by ptsToU64_to_uninit p c
  ipm update up consuming hp by ptsToU64_to_uninit (p + 8#64) ptr
  ipm update ul consuming hl by ptsToU64_to_uninit (p + 16#64) l
  ipm have u16 consuming [uc, up] by uninit_rejoin_at p 8 8 (by decide)
  ipm have u24 consuming [u16, ul] by uninit_rejoin_at p 16 8 (by decide)
  ipm update intro; ipm frame!

theorem v1_byteVec_buf_to_uninit (bufPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (hle : bs.length ≤ cap) (hcap : cap < 2 ^ 63) :
    (ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
      |==> ptsToUninit bufPtr cap := by
  ipm enter as [hb, hu]
  ipm update hb_u consuming hb by ptsTo_uninit_of_full bufPtr bs
  have hm := ptsToUninit_merge_step (base := bufPtr) (m := bs.length) (n := cap - bs.length) (by omega)
  rw [Nat.add_sub_of_le hle] at hm
  ipm have hall consuming [hb_u, hu] by Entails.of_eq hm
  ipm update intro; ipm frame!

theorem v1_niche_none_to_uninit_at (base : BitVec 64) (off : Nat) (w : BitVec 64)
    (t : List (BitVec 8)) (sz : Nat) (ht : t.length = sz - 8) (h8 : 8 ≤ sz) (hsz : sz ≤ 2 ^ 64) :
    (ptsToU64 (base + BitVec.ofNat 64 off) .full w ∗ ptsTo ((base + BitVec.ofNat 64 off) + 8#64) .full t) ⊢
      |==> ptsToUninit (base + BitVec.ofNat 64 off) sz := by
  let p := base + BitVec.ofNat 64 off
  ipm enter as [hw, htl]
  ipm update u8 consuming hw by ptsToU64_to_uninit p w
  ipm update ut consuming htl by ptsTo_raw_to_uninit (p + 8#64) t ht
  have hm := ptsToUninit_merge_step (base := p) (m := 8) (n := sz - 8) (by omega)
  rw [Nat.add_sub_of_le h8] at hm
  ipm have hall consuming [u8, ut] by Entails.of_eq hm
  ipm update intro; ipm frame!

theorem v1_polyenc_peek_word0 (p : BitVec 64) (enc : PolynomialEncoder) :
    PolynomialEncoderPBOwn block p .full enc ⊢
      ∃ₛ cap : Nat, ⌜cap < 2 ^ 63⌝ ∗ ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
        (ptsToU64 p .full (BitVec.ofNat 64 cap) -∗ PolynomialEncoderPBOwn block p .full enc) := by
  unfold PolynomialEncoderPBOwn Defs.ProtoPolyEncoderOwn SpqrNestedByteVecOwn
  ipm enter as exists pad, [pure h1, h2, h3, h4, h5]
  ipm have exists cap, exists bufPtr, [pure hc, hcap, hptr, hlen, hrest] from hyp h2
  ipm goal exists cap; ipm goal split; · exact (by omega : cap < 2 ^ 63)
  ipm goal split left [hcap]; · ipm frame!
  ipm intro hcap'
  ipm goal exists pad; ipm goal split; · exact h1
  ipm goal split right [h3, h4, h5]
  · ipm goal exists cap; ipm goal exists bufPtr; ipm goal split; · exact hc
    ipm frame!
  · ipm frame!

theorem v1_uc_cser_peek_word0 (p : BitVec 64) (u : V1State.Unchunked.Ct1SentEkReceived) :
    UnchunkedCt1SentEkReceivedPBOwn block p .full u ⊢
      ∃ₛ cap : Nat, ⌜cap < 2 ^ 63⌝ ∗ ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
        (ptsToU64 p .full (BitVec.ofNat 64 cap) -∗ UnchunkedCt1SentEkReceivedPBOwn block p .full u) := by
  unfold UnchunkedCt1SentEkReceivedPBOwn SpqrByteVecOwn
  ipm enter as [pure h1, h2, h3, h4, h5, h6]
  ipm have exists cap, exists bufPtr, [pure hc, hcap, hptr, hlen, hrest] from hyp h2
  ipm goal exists cap; ipm goal split; · exact hc.2.2.1
  ipm goal split left [hcap]; · ipm frame!
  ipm intro hcap'
  ipm goal split; · exact h1
  ipm goal split right [h3, h4, h5, h6]
  · ipm goal exists cap; ipm goal exists bufPtr; ipm goal split; · exact hc
    ipm frame!
  · ipm frame!

theorem v1_polydec_tail_to_uninit_at (base : BitVec 64) (off : Nat) (a b : BitVec 32)
    (c : BitVec 8) (pad : List (BitVec 8)) (hpad : pad.length = 7) :
    (AtomSep.ptsToU32 ((base + BitVec.ofNat 64 off) + 24#64) .full a ∗
      AtomSep.ptsToU32 ((base + BitVec.ofNat 64 off) + 28#64) .full b ∗
      AtomSep.ptsToU8 ((base + BitVec.ofNat 64 off) + 32#64) .full c ∗
      ptsTo ((base + BitVec.ofNat 64 off) + 33#64) .full pad) ⊢
      |==> ptsToUninit (base + BitVec.ofNat 64 (off + 24)) 16 := by
  let p := base + BitVec.ofNat 64 off
  have h24 : base + BitVec.ofNat 64 (off + 24) = p + 24#64 := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [h24]
  ipm enter as [ha, hb, hc, hp]
  unfold AtomSep.ptsToU32 AtomSep.ptsToU8
  ipm update ua consuming ha by ptsTo_raw_to_uninit (p + 24#64) (leBytes32 a) (AtomSep.length_leBytes32 a)
  ipm update ub consuming hb by ptsTo_raw_to_uninit (p + 28#64) (leBytes32 b) (AtomSep.length_leBytes32 b)
  ipm update uc consuming hc by ptsTo_raw_to_uninit (p + 32#64) [c] rfl
  ipm update up consuming hp by ptsTo_raw_to_uninit (p + 33#64) pad hpad
  ipm have uab consuming [ua, ub] by uninit_rejoin_off p 24 4 4 (by decide)
  ipm have ucp consuming [uc, up] by uninit_rejoin_off p 32 1 7 (by decide)
  ipm have u16 consuming [uab, ucp] by uninit_rejoin_off p 24 8 8 (by decide)
  ipm update intro; ipm frame!

set_option hygiene false in
macro "v1_free_bv" capVar:ident ptrVar:ident bsTerm:term "," hcpTerm:term "," hrHyp:ident ","
    paTerm:term "," saTerm:term "," _hhHyp:ident "," contTac:tactic : tactic => do
  let v_deps := Lean.mkIdent `deps
  let v_hcb := Lean.mkIdent `hcb
  `(tactic| (
    v5_ipm_do (refine wp_if_split (fun hzr_bv => ?_) (fun hzr_bv => ?_))
    · have hc0 : $capVar = 0 := ofNat_eq_zero_of_lt64 (by omega) (by simpa using hzr_bv)
      simp only [hc0, ↓reduceIte]
      $contTac:tactic
    · have hc_ne : $capVar ≠ 0 := fun h => by subst h; simp at hzr_bv
      simp only [hc_ne, ↓reduceIte]
      ipm have [hb_bv, hu_bv, hblk_bv] from hyp $hrHyp
      have hcall18 := v1_call_dealloc (mcs := ($v_deps).calleeStackU) $ptrVar $capVar $paTerm $saTerm
        ($v_deps).codec.freeStack (by have := ($v_hcb).2.2.2.1 rfl; have := ($v_deps).codec.baseCalleeStack_bounds; omega)
        (($v_deps).codec.dealloc_ok rfl $ptrVar $capVar $paTerm $saTerm)
      v5_ipm_do prog_steps_block
      ipm update hu_bv_all consuming [hb_bv, hu_bv] by
        v1_byteVec_buf_to_uninit $ptrVar $bsTerm $capVar ($hcpTerm).2.1 ($hcpTerm).1
      have _hne_ptr := (($hcpTerm).2.2 hc_ne).1
      v5_ipm_do (prog_ext_call! hcall18; intro rets; apply entails_unpack_void_ret; rintro rfl; dsimp only [List.reverse_nil, List.nil_append]; prog_term)
      $contTac:tactic))

set_option hygiene false in
macro "v1_drop_opt_niche" kind:num off:num offBV:term:max optTerm:term "," paVar:ident "," saVar:ident ","
    habSub:ident "," hsub:ident "," _hh:ident "=>" huOut:ident paOut:ident hpaOut:ident ";" contTac:tactic : tactic => do
  let v_ab := Lean.mkIdent `ab; let v_deps := Lean.mkIdent `deps; let v_hcb := Lean.mkIdent `hcb
  let huOutPat ← `(ipmPat| $huOut:ident)
  let k := kind.getNat
  let szLit := Lean.Syntax.mkNumLit (if k == 0 then "56" else "128")
  let symLit := Lean.Syntax.mkNumLit (if k == 0 then "21" else "17")
  let optOwn ← match k with
    | 0 => `(ident| OptPolyEncoderPBOwn)
    | 1 => `(ident| OptUnchunkedCt1SentEkReceivedPBOwn)
    | _ => `(ident| OptUnchunkedCt1SentPBOwn)
  let peekLem ← if k == 0 then `(ident| v1_polyenc_peek_word0) else `(ident| v1_uc_cser_peek_word0)
  let dropFld ← if k == 0 then `(ident| drop_poly_enc_ok) else `(ident| drop_unchunked_cser_ok)
  let stkFld ← if k == 0 then `(ident| dropPolyEncStack) else `(ident| dropChunkedStack)
  let hstkPrf ← if k == 0 then `(term| ($v_hcb).2.2.2.2.1 rfl) else `(term| ($v_hcb).2.2.2.2.2 rfl)
  let somePrep ← match k with
    | 2 => `(tactic| (rw [unchunkedCt1Sent_eq_ct1SentEkReceived] at *
                      let v' : V1State.Unchunked.Ct1SentEkReceived := { es := v.hdr, ek := v.es, ct1 := v.ct1, auth := v.auth, epoch := v.epoch }))
    | _ => `(tactic| (let v' := v))
  `(tactic| (
    rcases hopt_c : $optTerm with _ | v
    · dsimp only [$optOwn:ident]
      ipm have exists t, [pure ht, hw, htl] from hyp $hsub
      v5_ipm_do prog_steps_block
      try v5_ipm_do (prog_branch_true by simp [vecNoneNicheWord])
      ipm have $huOutPat consuming [hw, htl] by
        v1_niche_none_to_uninit_at ($v_ab 0) $off vecNoneNicheWord t $szLit ht.2 (by decide) (by decide)
      let $paOut := $paVar; have $hpaOut : $paVar ≤ $paOut := Nat.le_refl _
      $contTac:tactic
    · dsimp only [$optOwn:ident]; $somePrep:tactic
      ipm have exists cap, [pure hcap, hcap_r, hsub_re] consuming $hsub by $peekLem ($v_ab 0 + $offBV) v'
      v5_ipm_do prog_steps_block
      v5_ipm_do (prog_branch_false by simpa using cap_add1_ne_zero hcap)
      ipm have hsub_full from hyp hsub_re with [hyp hcap_r]
      have hcall_d := v1_call_dropGlue (mcs := ($v_deps).calleeStackU) $symLit ($v_ab 0 + $offBV) $szLit _
        $paVar $saVar ($v_deps).$stkFld $hstkPrf (by decide) (($v_deps).$dropFld rfl ($v_ab 0 + $offBV) v' $paVar $saVar)
      v5_ipm_do prog_steps_block
      have _habSub := $habSub
      v5_ipm_do (prog_ext_call! hcall_d; intro rets; apply entails_unpack_drop_ret; rintro rfl $paOut $hpaOut; dsimp only [List.reverse_nil, List.nil_append]; prog_term)
      ipm have $huOutPat by AtomSep.bupd_intro (ptsToUninit ($v_ab 0 + $offBV) $szLit)
      $contTac:tactic))

set_option hygiene false in
macro "v1_drop_opt_pd" off:num offBV:term:max off8:num off24:num off40:num remSz:num dropPdThm:ident
    optTerm:term "," hpaLe:term "," haPre:ident "," hpd:ident "," haPost:ident : tactic => do
  let v_ab := Lean.mkIdent `ab; let v_deps := Lean.mkIdent `deps
  let v_rest0 := Lean.mkIdent `rest0; let v_len := Lean.mkIdent `len
  let v_hab0 := Lean.mkIdent `hab0; let v_curM := Lean.mkIdent `curM
  let v_boxPtr := Lean.mkIdent `boxPtr; let v_herr := Lean.mkIdent `herr
  `(tactic| (
    rcases hpd_c : $optTerm with _ | dec
    · dsimp only [OptPolyDecoderPBOwn]
      ipm have exists t, [pure ht, hw, htl] from hyp $hpd
      v5_ipm_do prog_steps_block
      try v5_ipm_do (prog_branch_true by simp [vecNoneNicheWord])
      ipm have hu40 consuming [hw, htl] by
        v1_niche_none_to_uninit_at ($v_ab 0) $off vecNoneNicheWord t 40 ht.2 (by decide) (by decide)
      ipm have ha_l consuming [$haPre, hu40] by bupd_rejoin_lr (uninit_rejoin_at ($v_ab 0) $off 40 (by decide))
      ipm have ha720 consuming [ha_l, $haPost] by bupd_rejoin_lr (uninit_rejoin_at ($v_ab 0) $off40 $remSz (by decide))
      v5_ipm_apply (v1_b109_err_bupd $v_deps $v_rest0 $v_len $v_hab0 $v_curM $v_boxPtr (($v_herr).mono_phys $hpaLe))
    · dsimp only [OptPolyDecoderPBOwn, PolynomialDecoderPBOwn, ProtoPolyDecoderOwn, SpqrNestedByteVecOwn]
      ipm have exists pad, [pure hbpd, [exists ocap, exists obuf, [pure hocp, hcap, hptr, hlen, hrest]], ht1, ht2, ht3, ht4] from hyp $hpd
      v5_ipm_do prog_steps_block
      v5_ipm_do (refine wp_if_split (fun heq => ?_) (fun _ => ?_))
      · exfalso; exact cap_add1_ne_zero (by omega : ocap < 2 ^ 63) (by simpa using heq)
      · ipm have hu8 consuming hcap by ptsToU64_to_uninit ($v_ab 0 + $offBV) (BitVec.ofNat 64 ocap)
        ipm have ha_p8 consuming [$haPre, hu8] by bupd_rejoin_lr (uninit_rejoin_eq ($v_ab 0) $off 8 $off8 (by decide) (by decide))
        ipm have hu16 consuming [ht1, ht2, ht3, ht4] by v1_polydec_tail_to_uninit_at ($v_ab 0) $off _ _ _ pad hbpd.2
        ipm have ha_tail consuming [hu16, $haPost] by bupd_rejoin_lr (uninit_rejoin_off ($v_ab 0) $off24 16 $remSz (by decide))
        v5_ipm_apply ($dropPdThm $v_deps $v_rest0 $v_len $v_hab0 $v_curM dec $v_boxPtr ocap obuf
          hocp.2.2.1 hocp.2.1 (fun _ => hocp.2.2.2.1) (fun _ => hocp.2.2.2.2.2) (($v_herr).mono_phys $hpaLe))
        try simp only [Nat.reduceAdd, bv64_add_const_norm]
        try ipm frame!))

set_option hygiene false in
set_option linter.unusedVariables false in
local macro "def_v1_drop_direct" thmName:ident bid:num dropSym:num dropField:ident
    sz:num subTy:term:max subOwn:ident isIcf:num : command => do
  let d := Lean.mkIdent `deps
  let ownPrep ← if isIcf.getNat == 1 then
      `(tactic| (rw [chunkedKeysSampled_eq_ct1Received] at *))
    else `(tactic| skip)
  let dropArg ← if isIcf.getNat == 1 then
      `(term| { uc := mSub.uc.map (fun u => { dk := u.ek, ct1 := u.dk, auth := u.auth, epoch := u.epoch }), sendingEk := mSub.sendingHdr })
    else `(term| mSub)
  `(
    theorem $thmName (hab0 : (ab 0).toNat + 720 ≤ 2 ^ 64)
        (curM : V1State) (mSub : $subTy) (boxPtr : BitVec 64) {pa sa : Nat} {e : DecodeErr}
        (herr : V1ErrRem $d msg bs physAvail slotsAvail pa sa e) :
        (ctx ∗ |==> ptsToUninit (ab 0) 240 ∗ $subOwn block (ab 0 + 240#64) .full mSub ∗
          |==> ptsToUninit (ab 0 + BitVec.ofNat 64 (240 + $sz)) (240 - $sz) ∗ ptsToUninit (ab 0 + 480#64) 240 ∗
          heap pa sa ∗ V1ErrRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs curM boxPtr) ⊢
        V1Wp $d msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
          .lengthDelimited xs $bid (v1B110Args pl ab msgPtr bufPtrPtr slicePtr boxPtr rest0 len) := by
      have hlin := herr.hlin; subst hlin
      have hcb := ($d).calleeStackU_bounds
      have hab_sub : (ab 0 + 240#64).toNat + $sz ≤ 2 ^ 64 := add_bnd_v5 (off := 240) (sz := $sz) (by omega)
      have hcall := v1_call_dropGlue (mcs := ($d).calleeStackU) $dropSym (ab 0 + 240#64) $sz _
        pa sa ($d).dropChunkedStack (hcb.2.2.2.2.2 rfl) (by decide)
        (($d).$dropField rfl (ab 0 + 240#64) $dropArg pa sa)
      $ownPrep:tactic
      prog_steps_block
      prog_ext_call! hcall
      intro rets
      ipm enter as [[pure hrets, exists pa', [pure hpa_ge, hu_sub, hh']], pers hctx, ha0, ha_rem, ha480, hres]
      subst hrets
      v5_ipm_do prog_term
      ipm have ha240 consuming [hu_sub, ha_rem] by bupd_rejoin_r (uninit_rejoin_off (ab 0) 240 $sz (240 - $sz) (by decide))
      ipm have ha720 consuming [ha0, ha240, ha480] by bupd_rejoin_3lr (uninit_720_rejoin_slow (ab 0))
      v5_ipm_apply (v1_b110_err_bupd $d rest0 len hab0 curM boxPtr (herr.mono_phys hpa_ge))
  )

def_v1_drop_direct v1_drop_escr 50 16 drop_chunked_escr_ok 144 V1State.Chunked.EkSentCt1Received ChunkedEkSentCt1ReceivedPBOwn 0
def_v1_drop_direct v1_drop_hs   61 19 drop_chunked_hs_ok   176 V1State.Chunked.HeaderSent        ChunkedHeaderSentPBOwn        0
def_v1_drop_direct v1_drop_cr   82 22 drop_chunked_cr_ok   160 V1State.Chunked.Ct1Received       ChunkedCt1ReceivedPBOwn       0
def_v1_drop_direct v1_drop_ks   82 22 drop_chunked_cr_ok   160 V1State.Chunked.KeysSampled       ChunkedKeysSampledPBOwn       1
def_v1_drop_direct v1_drop_nhr  84 23 drop_chunked_nhr_ok   96 V1State.Chunked.NoHeaderReceived  ChunkedNoHeaderReceivedPBOwn  0
def_v1_drop_direct v1_drop_hr   86 24 drop_chunked_hr_ok   120 V1State.Chunked.HeaderReceived    ChunkedHeaderReceivedPBOwn    0

/-! ## 4. All 11 Jump-Table Tag Arms (`v1_arm_ks..c2s`, `v1_arm_ku`) -/

theorem v1_niche_init_2 {p : BitVec 64} {w1 w2 : BitVec 64} {a b : List (BitVec 8)}
    {sz sz1 t1 sz2 t2 : Nat} (hb : p.toNat + sz ≤ 2 ^ 64) (hsum : sz1 + sz2 = sz)
    (ha : a.length = t1) (hb_l : b.length = t2) :
    (ptsTo p .full (leBytes64 w1) ∗ ptsTo (p + 8#64) .full a ∗
     ptsTo (p + BitVec.ofNat 64 sz1) .full (leBytes64 w2) ∗
     ptsTo (p + BitVec.ofNat 64 (sz1 + 8)) .full b) ⊢
    (⌜p.toNat + sz ≤ 2 ^ 64⌝ ∗
      (∃ₛ t : List (BitVec 8), ⌜p.toNat + sz1 ≤ 2 ^ 64 ∧ t.length = t1⌝ ∗ ptsToU64 p .full w1 ∗ ptsTo (p + 8#64) .full t) ∗
      (∃ₛ t : List (BitVec 8), ⌜(p + BitVec.ofNat 64 sz1).toNat + sz2 ≤ 2 ^ 64 ∧ t.length = t2⌝ ∗
        ptsToU64 (p + BitVec.ofNat 64 sz1) .full w2 ∗ ptsTo ((p + BitVec.ofNat 64 sz1) + 8#64) .full t)) := by
  have hb1 : p.toNat + sz1 ≤ 2 ^ 64 := by omega
  have hb2 : (p + BitVec.ofNat 64 sz1).toNat + sz2 ≤ 2 ^ 64 := add_bnd_v5 (off := sz1) (sz := sz2) (by omega)
  ipm enter as [hw1, ha_p, hw2, hb_p]
  ipm goal split; · exact hb
  ipm goal split left [hw1, ha_p]
  · ipm goal exists a; ipm goal split; · exact ⟨hb1, ha⟩
    unfold AtomSep.ptsToU64; ipm frame!
  · ipm goal exists b; ipm goal split; · exact ⟨hb2, hb_l⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; unfold AtomSep.ptsToU64; ipm frame!

theorem v1_niche_init_3 {p : BitVec 64} {a b c : List (BitVec 8)}
    {sz sz1 t1 sz2 t2 o3 sz3 t3 : Nat} (hb : p.toNat + sz ≤ 2 ^ 64) (ho3 : sz1 + sz2 = o3) (hsum : o3 + sz3 = sz)
    (ha : a.length = t1) (hb_l : b.length = t2) (hc : c.length = t3) :
    (ptsTo p .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (p + 8#64) .full a ∗
     ptsTo (p + BitVec.ofNat 64 sz1) .full (leBytes64 vecNoneNicheWord) ∗
     ptsTo (p + BitVec.ofNat 64 (sz1 + 8)) .full b ∗
     ptsTo (p + BitVec.ofNat 64 o3) .full (leBytes64 vecNoneNicheWord) ∗
     ptsTo (p + BitVec.ofNat 64 (o3 + 8)) .full c) ⊢
    (⌜p.toNat + sz ≤ 2 ^ 64⌝ ∗
      (∃ₛ t : List (BitVec 8), ⌜p.toNat + sz1 ≤ 2 ^ 64 ∧ t.length = t1⌝ ∗ ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full t) ∗
      (∃ₛ t : List (BitVec 8), ⌜(p + BitVec.ofNat 64 sz1).toNat + sz2 ≤ 2 ^ 64 ∧ t.length = t2⌝ ∗
        ptsToU64 (p + BitVec.ofNat 64 sz1) .full vecNoneNicheWord ∗ ptsTo ((p + BitVec.ofNat 64 sz1) + 8#64) .full t) ∗
      (∃ₛ t : List (BitVec 8), ⌜(p + BitVec.ofNat 64 o3).toNat + sz3 ≤ 2 ^ 64 ∧ t.length = t3⌝ ∗
        ptsToU64 (p + BitVec.ofNat 64 o3) .full vecNoneNicheWord ∗ ptsTo ((p + BitVec.ofNat 64 o3) + 8#64) .full t)) := by
  have hb1 : p.toNat + sz1 ≤ 2 ^ 64 := by omega
  have hb2 : (p + BitVec.ofNat 64 sz1).toNat + sz2 ≤ 2 ^ 64 := add_bnd_v5 (off := sz1) (sz := sz2) (by omega)
  have hb3 : (p + BitVec.ofNat 64 o3).toNat + sz3 ≤ 2 ^ 64 := add_bnd_v5 (off := o3) (sz := sz3) (by omega)
  ipm enter as [hw1, ha_p, hw2, hb_p, hw3, hc_p]
  ipm goal split; · exact hb
  ipm goal split left [hw1, ha_p]
  · ipm goal exists a; ipm goal split; · exact ⟨hb1, ha⟩
    unfold AtomSep.ptsToU64; ipm frame!
  ipm goal split left [hw2, hb_p]
  · ipm goal exists b; ipm goal split; · exact ⟨hb2, hb_l⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; unfold AtomSep.ptsToU64; ipm frame!
  · ipm goal exists c; ipm goal split; · exact ⟨hb3, hc⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; unfold AtomSep.ptsToU64; ipm frame!

theorem v1_niche_init_2_eq {p : BitVec 64} {w1 w2 : BitVec 64} {a b : List (BitVec 8)}
    {sz sz1 t1 sz2 t2 : Nat} {Q : SepProp} (hb : p.toNat + sz ≤ 2 ^ 64) (hsum : sz1 + sz2 = sz)
    (ha : a.length = t1) (hb_l : b.length = t2)
    (hQ : (⌜p.toNat + sz ≤ 2 ^ 64⌝ ∗
      (∃ₛ t : List (BitVec 8), ⌜p.toNat + sz1 ≤ 2 ^ 64 ∧ t.length = t1⌝ ∗ ptsToU64 p .full w1 ∗ ptsTo (p + 8#64) .full t) ∗
      (∃ₛ t : List (BitVec 8), ⌜(p + BitVec.ofNat 64 sz1).toNat + sz2 ≤ 2 ^ 64 ∧ t.length = t2⌝ ∗
        ptsToU64 (p + BitVec.ofNat 64 sz1) .full w2 ∗ ptsTo ((p + BitVec.ofNat 64 sz1) + 8#64) .full t)) = Q) :
    (ptsTo p .full (leBytes64 w1) ∗ ptsTo (p + 8#64) .full a ∗
     ptsTo (p + BitVec.ofNat 64 sz1) .full (leBytes64 w2) ∗
     ptsTo (p + BitVec.ofNat 64 (sz1 + 8)) .full b) ⊢ Q := by
  rw [← hQ]; exact v1_niche_init_2 hb hsum ha hb_l

theorem v1_niche_init_3_eq {p : BitVec 64} {a b c : List (BitVec 8)}
    {sz sz1 t1 sz2 t2 o3 sz3 t3 : Nat} {Q : SepProp} (hb : p.toNat + sz ≤ 2 ^ 64) (ho3 : sz1 + sz2 = o3) (hsum : o3 + sz3 = sz)
    (ha : a.length = t1) (hb_l : b.length = t2) (hc : c.length = t3)
    (hQ : (⌜p.toNat + sz ≤ 2 ^ 64⌝ ∗
      (∃ₛ t : List (BitVec 8), ⌜p.toNat + sz1 ≤ 2 ^ 64 ∧ t.length = t1⌝ ∗ ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full t) ∗
      (∃ₛ t : List (BitVec 8), ⌜(p + BitVec.ofNat 64 sz1).toNat + sz2 ≤ 2 ^ 64 ∧ t.length = t2⌝ ∗
        ptsToU64 (p + BitVec.ofNat 64 sz1) .full vecNoneNicheWord ∗ ptsTo ((p + BitVec.ofNat 64 sz1) + 8#64) .full t) ∗
      (∃ₛ t : List (BitVec 8), ⌜(p + BitVec.ofNat 64 o3).toNat + sz3 ≤ 2 ^ 64 ∧ t.length = t3⌝ ∗
        ptsToU64 (p + BitVec.ofNat 64 o3) .full vecNoneNicheWord ∗ ptsTo ((p + BitVec.ofNat 64 o3) + 8#64) .full t)) = Q) :
    (ptsTo p .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (p + 8#64) .full a ∗
     ptsTo (p + BitVec.ofNat 64 sz1) .full (leBytes64 vecNoneNicheWord) ∗
     ptsTo (p + BitVec.ofNat 64 (sz1 + 8)) .full b ∗
     ptsTo (p + BitVec.ofNat 64 o3) .full (leBytes64 vecNoneNicheWord) ∗
     ptsTo (p + BitVec.ofNat 64 (o3 + 8)) .full c) ⊢ Q := by
  rw [← hQ]; exact v1_niche_init_3 hb ho3 hsum ha hb_l hc

set_option hygiene false in
macro "v1_unpack_ptsToQ" hq:ident qN:num : tactic => do
  let n := qN.getNat
  let mut tacs : Array (Lean.TSyntax `tactic) := #[← `(tactic| dsimp only [ptsToQ])]
  let mut cur := hq
  for i in [:n] do
    let hElem ← `(ipmPat| $(Lean.mkIdent (Lean.Name.mkSimple s!"_hq_{i}")):ident)
    if i + 1 == n then
      tacs := tacs.push (← `(tactic| ipm have [$hElem, _] from hyp $cur))
    else
      let nextId := Lean.mkIdent (Lean.Name.mkSimple s!"_hqr_{i}")
      let hRest ← `(ipmPat| $nextId:ident)
      tacs := tacs.push (← `(tactic| ipm have [$hElem, $hRest] from hyp $cur))
      cur := nextId
  tacs := tacs.push (← `(tactic| simp only [Nat.reduceMul, Nat.reduceAdd, BitVec.add_assoc, BitVec.add_zero, BitVec.reduceAdd, AtomSep.ptsToU64]))
  tacs.foldrM (fun t acc => `(tactic| ($t; $acc))) (← `(tactic| skip))

theorem v1_sub_post_err_id {M : Type} {P : M → Nat → Nat → SepProp} :
    (∃ₛ m : M, ∃ₛ pa sa : Nat, P m pa sa) ⊢ (∃ₛ m : M, ∃ₛ pa sa : Nat, P m pa sa) :=
  Entails.refl _

theorem v1_sub_post_ok_id {P : Nat → Nat → SepProp} :
    (∃ₛ pa sa : Nat, P pa sa) ⊢ (∃ₛ pa sa : Nat, P pa sa) :=
  Entails.refl _

theorem v1_pack_ex3 {A B : SepProp} {f : List (BitVec 8) → Prop} {g : List (BitVec 8) → SepProp}
    (tl : List (BitVec 8)) (hf : f tl) :
    (A ∗ B ∗ g tl) ⊢ (∃ₛ t : List (BitVec 8), ⌜f t⌝ ∗ A ∗ B ∗ g t) := by
  ipm enter as [ha, hb, hg]
  ipm goal exists tl; ipm goal split; · exact hf
  ipm frame!

theorem v1_pack_ex3_eq {A B Q : SepProp} {f : List (BitVec 8) → Prop} {g : List (BitVec 8) → SepProp}
    (tl : List (BitVec 8)) (hf : f tl)
    (hQ : (∃ₛ t : List (BitVec 8), ⌜f t⌝ ∗ A ∗ B ∗ g t) = Q) :
    (A ∗ B ∗ g tl) ⊢ Q := by
  rw [← hQ]; exact v1_pack_ex3 tl hf

theorem v1_pack_errRes (block : BitVec 64 → Nat → SepProp)
    (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (mErr : V1State) (boxPtr : BitVec 64) :
    (V1StatePBOwn block msgPtr .full mErr ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
     ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block boxPtr 3) ⊢
    V1ErrRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs mErr boxPtr :=
  Entails.refl _

@[expose] def uninitQ (p : BitVec 64) : Nat → Nat → SepProp
  | 0, _ => emp
  | k + 1, off => ptsToUninit (p + BitVec.ofNat 64 off) 16 ∗ uninitQ p k (off + 16)

theorem ptsToUninit_eq_uninitQ (p : BitVec 64) (k off : Nat) (hk : 16 * k ≤ 2 ^ 64) :
    ptsToUninit (p + BitVec.ofNat 64 off) (16 * k) = uninitQ p k off := by
  induction k generalizing off with
  | zero => simp [uninitQ]
  | succ k ih =>
    rw [show 16 * (k + 1) = 16 + 16 * k by omega, uninit_split_at _ 16 (16 * k) (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
    simp only [uninitQ, ih (off + 16) (by omega)]

theorem ptsToUninit_eq_uninitQ0 (p : BitVec 64) (k : Nat) (hk : 16 * k ≤ 2 ^ 64) :
    ptsToUninit p (16 * k) = uninitQ p k 0 := by
  have h := ptsToUninit_eq_uninitQ p k 0 hk
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h

theorem ptsToUninit_eq_uninitQ_u64 (p : BitVec 64) (k : Nat) (hk : 16 * k + 8 ≤ 2 ^ 64) :
    ptsToUninit p (16 * k + 8) = (uninitQ p k 0 ∗ ptsToUninit (p + BitVec.ofNat 64 (16 * k)) 8) := by
  rw [uninit_split_at p (16 * k) 8 hk, ptsToUninit_eq_uninitQ0 p k (by omega)]

set_option hygiene false in
macro "v1_unpack_uninitQ" hq:ident qN:num : tactic => do
  let n := qN.getNat
  let mut tacs : Array (Lean.TSyntax `tactic) := #[← `(tactic| dsimp only [uninitQ])]
  let mut cur := hq
  for i in [:n] do
    let hElem ← `(ipmPat| $(Lean.mkIdent (Lean.Name.mkSimple s!"_huq_{i}")):ident)
    if i + 1 == n then
      tacs := tacs.push (← `(tactic| ipm have [$hElem, _] from hyp $cur))
    else
      let nextId := Lean.mkIdent (Lean.Name.mkSimple s!"_huqr_{i}")
      let hRest ← `(ipmPat| $nextId:ident)
      tacs := tacs.push (← `(tactic| ipm have [$hElem, $hRest] from hyp $cur))
      cur := nextId
  tacs := tacs.push (← `(tactic| simp only [Nat.reduceMul, Nat.reduceAdd, BitVec.add_assoc, BitVec.add_zero, BitVec.reduceAdd]))
  tacs.foldrM (fun t acc => `(tactic| ($t; $acc))) (← `(tactic| skip))

set_option hygiene false in
macro "v1_fold_raw_eq" dst:term "," raw:term "," qN:num "," has8:num "," hlen:term "as" hOut:ident : tactic => do
  let pOut ← `(ipmPat| $hOut:ident)
  let eqTerm ← if has8.getNat == 0 then
    `(term| (ptsTo_eq_ptsToQ $dst $raw $qN (by decide) $hlen).symm)
  else
    `(term| (ptsTo_eq_ptsToQ_u64 $dst $raw $qN (by decide) $hlen).symm)
  `(tactic| (
    ipm goal apply by ipm_cut_eq $eqTerm
    dsimp only [ptsToQ, ProofLib.V4.Val.encodeLE]
    simp only [Nat.reduceMul, Nat.reduceAdd, BitVec.add_assoc, BitVec.add_zero, BitVec.reduceAdd, AtomSep.ptsToU64]
    ipm frame; ipm intro $pOut))

set_option hygiene false in
macro "v1_fold_raw_uninit" dst:term "," raw:term "," qN:num "," has8:num "," hlen:term "as" hOut:ident : tactic => do
  let pOut ← `(ipmPat| $hOut:ident)
  let eqTerm ← if has8.getNat == 0 then
    `(term| (ptsTo_eq_ptsToQ $dst $raw $qN (by decide) $hlen).symm)
  else
    `(term| (ptsTo_eq_ptsToQ_u64 $dst $raw $qN (by decide) $hlen).symm)
  `(tactic| (
    ipm goal apply by ipm_cut_ent (Entails.trans (Entails.of_eq $eqTerm) (ptsTo_raw_to_uninit $dst $raw $hlen))
    dsimp only [ptsToQ, ProofLib.V4.Val.encodeLE]
    simp only [Nat.reduceMul, Nat.reduceAdd, BitVec.add_assoc, BitVec.add_zero, BitVec.reduceAdd, AtomSep.ptsToU64]
    ipm frame; ipm intro $pOut))


set_option hygiene false in
set_option linter.unusedVariables false in
macro "def_v1_fast_arm"
    thmName:ident slowThmName:ident tagLit:term:max tagWord:term:max
    bFirst:num subSym:num fastMode:num msgEndOff:num
    subMf:term:max subSc:ident subOwn:ident ctor:ident mergeField:ident vecLem:ident : command => do
  let d := Lean.mkIdent `deps
  let fm := fastMode.getNat
  let matchTagTac ← if fm == 2 then
      `(tactic| (
        v5_ipm_do prog_steps_block
        v5_ipm_do (refine wp_if_split (fun hle_cs => ?_) (fun hle_cs => ?_))
        · have hne_ctor : ∀ v, curM.innerState ≠ some (.$ctor v) := fun v hv => by
            have hfalse := (v1_word0_cs_sle_iff hword0 hne_none).mpr ⟨v, hv⟩; simp [hfalse] at hle_cs
          v5_ipm_apply ($slowThmName $d rest0 len curM cur rest wt_f curPhys curSlots hctxL hih hne_ctor)
        have hex : ∃ v0, curM.innerState = some (.$ctor v0) := (v1_word0_cs_sle_iff hword0 hne_none).mp (by simpa using hle_cs)))
    else
      `(tactic| (
        v5_ipm_do prog_steps_block
        v5_ipm_do (refine wp_if_split (fun hne_tw => ?_) (fun hne_tw => ?_))
        · have hne_ctor : ∀ v, curM.innerState ≠ some (.$ctor v) := fun v hv => by
            rw [hv] at hword0; dsimp only [V1Word0Spec, ProtoMergeV1Vec.v1TagWord] at hword0; subst hword0; simp at hne_tw
          v5_ipm_apply ($slowThmName $d rest0 len curM cur rest wt_f curPhys curSlots hctxL hih hne_ctor)
        have htw_eq : word0 = $tagWord := by simpa using hne_tw
        obtain ⟨st, hst, htw⟩ := v1_word0_eq_tag_isSome hword0 (by decide) htw_eq
        have hex : ∃ v0, curM.innerState = some (.$ctor v0) := by
          cases st with | $ctor v0 => exact ⟨v0, hst⟩ | _ => exact absurd htw (by dsimp only [ProtoMergeV1Vec.v1TagWord]; decide)))
  let subPtr ← if fm == 2 then `(term| msgPtr) else `(term| msgPtr + 8#64)
  let unpackHmTac ← if fm == 2 then `(tactic| (unfold V1StatePBOwn; rw [hst]; dsimp only))
    else `(tactic| (unfold V1StatePBOwn; rw [hst]; dsimp only; ipm have exists tl, [pure htl, htag_w, hsub_in, htl_p] from hyp hm))
  let mkCallSub ← if fm == 1 then
      `(tactic| (
          have hcall_sub := v1_call_subMerge (onExit := onExit) (pl := pl) (ctx := ctx) (mcs := deps.calleeStackU)
            $subSym $subOwn $subMf wt_f 99 3 $subPtr bufPtrPtr slicePtr dataPtr dq v0 bs rest curPhys curSlots
            (msgPhysNeedU .linear $subMf $subSc deps.codec.stepPhys deps.codec.errPhys 3 wt_f () v0 rest 99)
            (msgSlotsNeedU .linear $subMf $subSc deps.codec.stepSlots deps.codec.errSlots 3 wt_f () v0 rest 99)
            (deps.codec.stackNeedU 2 5600) hcb.1 (by decide)
            (sub_message_merge_u_ok (deps.$mergeField wt_f $subPtr bufPtrPtr slicePtr
              (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) dq v0 rest curPhys curSlots (by omega) hsp_can))))
    else
      `(tactic| (
          have hcall_sub := v1_call_subMerge (onExit := onExit) (pl := pl) (ctx := ctx) (mcs := deps.calleeStackU)
            $subSym $subOwn $subMf wt_f 99 3 $subPtr bufPtrPtr slicePtr dataPtr dq v0 bs rest curPhys curSlots
            (msgPhysNeedU .linear $subMf $subSc deps.codec.stepPhys deps.codec.errPhys 3 wt_f () v0 rest 99)
            (msgSlotsNeedU .linear $subMf $subSc deps.codec.stepSlots deps.codec.errSlots 3 wt_f () v0 rest 99)
            (deps.codec.stackNeedU 2 5600) hcb.1 (by decide)
            (sub_message_merge_u_ok (deps.$mergeField wt_f $subPtr bufPtrPtr slicePtr
              (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) dq v0 rest curPhys curSlots (by omega)
              (by dsimp only [v1MaxVecLen, v1InnerMaxVecLen] at hvec_cur; rw [hst] at hvec_cur; dsimp only at hvec_cur ⊢; omega) hsp_can))))
  let mkHvec' ← if fm == 1 then
      `(tactic| have hvec' : v1MaxVecLen { curM with innerState := some (.$ctor v') } + rest'.length ≤ deps.codec.maxVecCap := by
        dsimp only [v1MaxVecLen, v1InnerMaxVecLen] at hvec_cur ⊢; omega)
    else
      `(tactic| have hvec' : v1MaxVecLen { curM with innerState := some (.$ctor v') } + rest'.length ≤ deps.codec.maxVecCap := by
        have hv := $vecLem hsub
        dsimp only [v1MaxVecLen, v1InnerMaxVecLen] at hvec_cur ⊢; rw [hst] at hvec_cur; dsimp only at hvec_cur; omega)
  let buildMsgErrTac ← if fm == 2 then
      `(tactic| (
        ipm have hm_err consuming hsub_e by
          (show $subOwn block msgPtr .full mSub ⊢ V1StatePBOwn block msgPtr .full { curM with innerState := some (.$ctor mSub) } from Entails.refl _)))
    else
      `(tactic| (
        ipm have hm_err consuming [htag_w, hsub_e, htl_p] by
          v1_pack_ex3_eq (A := ptsToU64 msgPtr .full $tagWord) (B := $subOwn block (msgPtr + 8#64) .full mSub)
            (g := fun t => ptsTo (msgPtr + BitVec.ofNat 64 $msgEndOff) .full t)
            (Q := V1StatePBOwn block msgPtr .full { curM with innerState := some (.$ctor mSub) }) tl htl rfl))
  let buildMsgOkTac ← if fm == 2 then
      `(tactic| (
        ipm have hm_ok consuming hsub_ok by
          (show $subOwn block msgPtr .full v' ⊢ V1StatePBOwn block msgPtr .full { curM with innerState := some (.$ctor v') } from Entails.refl _)))
    else
      `(tactic| (
        ipm have hm_ok consuming [htag_w, hsub_ok, htl_p] by
          v1_pack_ex3_eq (A := ptsToU64 msgPtr .full $tagWord) (B := $subOwn block (msgPtr + 8#64) .full v')
            (g := fun t => ptsTo (msgPtr + BitVec.ofNat 64 $msgEndOff) .full t)
            (Q := V1StatePBOwn block msgPtr .full { curM with innerState := some (.$ctor v') }) tl htl rfl))
  `(
    public theorem $thmName (curM : V1State) (cur rest : List (BitVec 8)) (wt_f : WireType) (word0 : BitVec 64)
        (curPhys curSlots : Nat)
        (hctxL : V1LoopCtx $d msg bs rest0 len physAvail slotsAvail ab curM cur rest $tagLit wt_f curPhys curSlots)
        (hword0 : V1Word0Spec curM.innerState word0)
        (hih : V1LoopIH $d msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab xs cur) :
        (ctx ∗ ptsToUninit (ab 0) 720 ∗ V1StatePBOwn block msgPtr .full curM ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
        V1Wp $d msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
          .lengthDelimited xs $bFirst (v1FastArgs pl ab msgPtr bufPtrPtr slicePtr rest0 len wt_f word0) := by
      have hcb := ($d).calleeStackU_bounds; have hmax_lt := ($d).codec.h_maxWireLen_lt
      have hwt_tr8 : wt_f.toU32.truncate 8 = (wt_f.toU32.setWidth 64).truncate 8 := by cases wt_f <;> decide
      ipm enter as [pers hctx, ha720, hm, hcur, hdata, hh]
      v5_ipm_do prog_steps_block
      v5_ipm_do (refine wp_if_split (fun heq_n2 => ?_) (fun heq_n2 => ?_))
      · have hnone : curM.innerState = none := (v1_word0_add2_eq_iff hword0).mp (by simpa using heq_n2)
        v5_ipm_apply ($slowThmName $d rest0 len curM cur rest wt_f curPhys curSlots hctxL hih (fun _ h => by rw [hnone] at h; cases h))
      · have hne_none : curM.innerState ≠ none := fun h => by
          have := (v1_word0_add2_eq_iff hword0).mpr h; simp [this] at heq_n2
        $matchTagTac:tactic
        rcases hex with ⟨v0, hst⟩
        rcases hctxL with ⟨hab0, hbs_max, hdv0, hr0_le, hlen_le, hcur_le, hvec_cur, hgt, hlt_dv, hdk, hloop_eq, hb⟩
        have hlin : mode = .linear := loopU_step_not_canon hgt hdk (by simp [v1StateStepCanon, hst]) hb
        subst hlin
        have hmf_eq : ∀ d, V1State.mergeField curM $tagLit wt_f rest d =
            (mergeMessage $subMf wt_f v0 rest d >>= fun (v', rest') => .ok ({ curM with innerState := some (.$ctor v') }, rest')) := by
          intro d; unfold V1State.mergeField V1State.InnerState.merge
          simp [hst, Bind.bind, Except.bind]; cases mergeMessage $subMf wt_f v0 rest d <;> rfl
        have ⟨hsp_p, hsp_s, hsp_can, hcan_eq⟩ := v1_sub_need_le_u $d msg bs physAvail slotsAvail
          $subSc hgt hdk hmf_eq (fun h => nomatch h) hb
        $unpackHmTac:tactic
        $mkCallSub:tactic
        v5_ipm_do prog_steps_block
        v5_ipm_do (prog_ext_call! hcall_sub => retSub)
        · exact ⟨hwt_tr8.symm, rfl, rfl, by decide, by omega, hsp_p, hsp_s⟩
        rcases hsub : mergeMessage $subMf wt_f v0 rest 99 with esub | ⟨v', rest'⟩
        · dsimp only
          ipm have exists mSub, exists pa', exists sa', [pure hpe, hsub_e, hb', hs', hd', herr, hh'] by v1_sub_post_err_id
          obtain ⟨_, e, hmm, hp_s, hs_s, hpa_rem, hsa_rem⟩ := v1_sub_err_rem_u $d msg bs physAvail slotsAvail
            (subSc := $subSc) hdv0 hlen_le hgt hdk (hmf_eq 99) hsub hloop_eq hb hpe.1 hpe.2
          v5_ipm_do prog_steps_block
          $buildMsgErrTac:tactic
          ipm have hres consuming [hm_err, hb', hs', hd', herr] by
            v1_pack_errRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs { curM with innerState := some (.$ctor mSub) } retSub
          v5_ipm_apply (v1_b110_err $d rest0 len hab0 { curM with innerState := some (.$ctor mSub) } retSub ⟨rfl, hmm, hp_s, hs_s, hpa_rem, hsa_rem⟩)
        · dsimp only
          ipm have exists pa', exists sa', [pure hpe, hsub_ok, hcur', hd', hh'] by v1_sub_post_ok_id
          have ⟨hlt_s, _⟩ := mergeMessage_suffix hsub
          $mkHvec':tactic
          have ⟨hloop', hb'⟩ := v1_sub_ok_loopU $d msg bs physAvail slotsAvail hgt hdk (hmf_eq 99) hsub hcan_eq hpe.2.1 hpe.2.2 hloop_eq hb
          v5_ipm_do prog_steps_block
          rw [hpe.1]
          $buildMsgOkTac:tactic
          v5_ipm_apply (v1_b110_ok $d rest0 len cur rest' { curM with innerState := some (.$ctor v') } pa' sa' ⟨by omega, by omega, hvec', hloop', hb'⟩ hih)
  )

set_option hygiene false in
set_option linter.unusedVariables false in
macro "def_v1_tagged_arm"
    thmName:ident tagLit:term:max tagWord:term:max
    innerSz:num tailSz:num qN:num has8:num
    bFirst:num bSlow:num subSym:num isNeZero:num slowArity:num okExtraJumps:num
    nicheKind:num o2:num t1:num t2:num o3:num t3:num
    subTy:term:max subMf:term:max subSc:ident subOwn:ident subVec:term:max
    ctor:ident mergeField:ident relocLem:ident vecLem:ident dropErrName:ident : command => do
  let d := Lean.mkIdent `deps
  let inN := innerSz.getNat
  let isCs := inN == 224
  let isArity10 := slowArity.getNat == 10
  let fastModeLit := Lean.Syntax.mkNumLit (if isCs then "2" else "0")
  let padSz := Lean.Syntax.mkNumLit (toString (224 - inN))
  let errSz := Lean.Syntax.mkNumLit (toString (inN + 8))
  let errRemSz := Lean.Syntax.mkNumLit (toString (240 - (inN + 8)))
  let relocRemSz := Lean.Syntax.mkNumLit (toString (240 - inN))
  let errSpOff := Lean.Syntax.mkNumLit (toString (240 + inN))
  let errEndOff := Lean.Syntax.mkNumLit (toString (240 + inN + 8))
  let relocEndOff := Lean.Syntax.mkNumLit (toString (480 + inN))
  let sz2Lit := Lean.Syntax.mkNumLit (toString (inN - o2.getNat))
  let sz2Hs := Lean.Syntax.mkNumLit (toString (o3.getNat - o2.getNat))
  let sz3Hs := Lean.Syntax.mkNumLit (toString (inN - o3.getNat))
  let msgEndOff := Lean.Syntax.mkNumLit (toString (8 + inN))
  let slowThmName := Lean.mkIdent (Lean.Name.mkSimple s!"{thmName.getId}_slow")
  let slowArgs ← if isArity10 then
      `(term| v1SlowArgs10 pl ab msgPtr bufPtrPtr slicePtr rest0 len wt_f)
    else
      `(term| v1SlowArgs11 pl ab msgPtr bufPtrPtr slicePtr rest0 len wt_f)
  let splitInTac ← if isCs then `(tactic| skip)
    else `(tactic| (ipm have [ha0, ha_pad] consuming ha0 by Entails.of_eq (uninit_split_eq (ab 0 + 16#64) $innerSz $padSz 224 (by decide) (by decide))))
  let initDefTac ← match nicheKind.getNat with
    | 0 =>
      `(tactic| (
        $splitInTac:tactic
        ipm have ha_ch consuming ha0 by Entails.of_eq (ptsToUninit_eq_chunks (ab 0 + 16#64) [8, $t1, 8, $t2] (by decide))
        dsimp only [uninitChunks]
        ipm have [hc0, hc1, hc2, hc3, _] from hyp ha_ch
        simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.add_zero, BitVec.reduceAdd]
        v5_ipm_do prog_steps_block
        ipm update exists ta, [pure hta, hta_p] from hyp hc1
        ipm update exists tb, [pure htb, htb_p] from hyp hc3
        have hdef_ent := v1_niche_init_2_eq (p := ab 0 + 16#64) (w1 := vecNoneNicheWord) (w2 := vecNoneNicheWord)
          (sz := $innerSz) (sz1 := $o2) (t1 := $t1) (sz2 := $sz2Lit) (t2 := $t2)
          (Q := $subOwn block (ab 0 + 16#64) .full default)
          (add_bnd_v5 (off := 16) (sz := $innerSz) (by omega)) (by decide) hta htb rfl
        ipm goal apply by ipm_cut_ent hdef_ent
        dsimp only [ProofLib.V4.Val.encodeLE, nicheMinus2Word, vecNoneNicheWord]
        simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.add_zero, BitVec.reduceAdd]
        ipm frame; ipm intro hdef))
    | 1 =>
      `(tactic| (
        $splitInTac:tactic
        ipm have ha_ch consuming ha0 by Entails.of_eq (ptsToUninit_eq_chunks (ab 0 + 16#64) [8, $t1, 8, $t2] (by decide))
        dsimp only [uninitChunks]
        ipm have [hc0, hc1, hc2, hc3, _] from hyp ha_ch
        simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.add_zero, BitVec.reduceAdd]
        v5_ipm_do prog_steps_block
        ipm update exists ta, [pure hta, hta_p] from hyp hc1
        ipm update exists tb, [pure htb, htb_p] from hyp hc3
        have hdef_ent := v1_niche_init_2_eq (p := ab 0 + 16#64) (w1 := vecNoneNicheWord) (w2 := nicheMinus2Word)
          (sz := $innerSz) (sz1 := $o2) (t1 := $t1) (sz2 := $sz2Lit) (t2 := $t2)
          (Q := $subOwn block (ab 0 + 16#64) .full default)
          (add_bnd_v5 (off := 16) (sz := $innerSz) (by omega)) (by decide) hta htb rfl
        ipm goal apply by ipm_cut_ent hdef_ent
        dsimp only [ProofLib.V4.Val.encodeLE, nicheMinus2Word, vecNoneNicheWord]
        simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.add_zero, BitVec.reduceAdd]
        ipm frame; ipm intro hdef))
    | _ =>
      `(tactic| (
        $splitInTac:tactic
        ipm have ha_ch consuming ha0 by Entails.of_eq (ptsToUninit_eq_chunks (ab 0 + 16#64) [8, $t1, 8, $t2, 8, $t3] (by decide))
        dsimp only [uninitChunks]
        ipm have [hc0, hc1, hc2, hc3, hc4, hc5, _] from hyp ha_ch
        simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.add_zero, BitVec.reduceAdd]
        v5_ipm_do prog_steps_block
        ipm update exists ta, [pure hta, hta_p] from hyp hc1
        ipm update exists tb, [pure htb, htb_p] from hyp hc3
        ipm update exists tc, [pure htc, htc_p] from hyp hc5
        have hdef_ent := v1_niche_init_3_eq (p := ab 0 + 16#64)
          (sz := $innerSz) (sz1 := $o2) (t1 := $t1) (sz2 := $sz2Hs) (t2 := $t2)
          (o3 := $o3) (sz3 := $sz3Hs) (t3 := $t3)
          (Q := $subOwn block (ab 0 + 16#64) .full default)
          (add_bnd_v5 (off := 16) (sz := $innerSz) (by omega)) (by decide) (by decide) hta htb htc rfl
        ipm goal apply by ipm_cut_ent hdef_ent
        dsimp only [ProofLib.V4.Val.encodeLE, nicheMinus2Word, vecNoneNicheWord]
        simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.add_zero, BitVec.reduceAdd]
        ipm frame; ipm intro hdef))
  let splitSrcTac ← if has8.getNat == 0 then
      `(tactic| (
        ipm have hq_src consuming hraw_p by Entails.of_eq (ptsTo_eq_ptsToQ (ab 0 + 16#64) raw $qN (by decide) hraw.1)
        v1_unpack_ptsToQ hq_src $qN))
    else
      `(tactic| (
        ipm have [hq_src, hu64_src] consuming hraw_p by Entails.of_eq (ptsTo_eq_ptsToQ_u64 (ab 0 + 16#64) raw $qN (by decide) hraw.1)
        v1_unpack_ptsToQ hq_src $qN))
  let splitErrDstTac ← if has8.getNat == 0 then
      `(tactic| (
        ipm have [he_dst, he_rem] consuming ha240 by Entails.of_eq (uninit_split_eq (ab 0 + 240#64) $errSz $errRemSz 240 (by decide) (by decide))
        ipm have [he_in, he_sp] consuming he_dst by Entails.of_eq (uninit_split_eq (ab 0 + 240#64) $innerSz 8 $errSz (by decide) (by decide))
        ipm have he_in_q consuming he_in by Entails.of_eq (ptsToUninit_eq_uninitQ0 (ab 0 + 240#64) $qN (by decide))
        v1_unpack_uninitQ he_in_q $qN))
    else
      `(tactic| (
        ipm have [he_dst, he_rem] consuming ha240 by Entails.of_eq (uninit_split_eq (ab 0 + 240#64) $errSz $errRemSz 240 (by decide) (by decide))
        ipm have [he_in, he_sp] consuming he_dst by Entails.of_eq (uninit_split_eq (ab 0 + 240#64) $innerSz 8 $errSz (by decide) (by decide))
        ipm have [he_in_q, he_in_8] consuming he_in by Entails.of_eq (ptsToUninit_eq_uninitQ_u64 (ab 0 + 240#64) $qN (by decide))
        v1_unpack_uninitQ he_in_q $qN))
  let reclaimErrDstTac ←
      `(tactic| (
        v1_fold_raw_uninit (ab 0 + 240#64), raw, $qN, $has8, hraw.1 as hu_ed
        ipm have hu_sp by ptsTo_u64_to_uninit (ab 0 + BitVec.ofNat 64 $errSpOff) msgPtr
        ipm have hu_ed8 consuming [hu_ed, hu_sp] by bupd_rejoin_lr (uninit_rejoin_off' (ab 0) 240 $innerSz 8 $errSpOff $errSz (by decide) (by decide) (by decide))
        ipm have ha240' consuming [hu_ed8, he_rem] by bupd_rejoin_l (uninit_rejoin_off' (ab 0) 240 $errSz $errRemSz $errEndOff 240 (by decide) (by decide) (by decide))))
  let errBranchTac ← if isNeZero.getNat == 1 then
      `(tactic| (v5_ipm_do (prog_branch_true by simpa using hne0)))
    else
      `(tactic| (v5_ipm_do (prog_branch_false by simpa using hne0)))
  let okBranchTac ← if isNeZero.getNat == 1 then
      `(tactic| (v5_ipm_do (prog_branch_false by simp [hpe.1])))
    else
      `(tactic| (v5_ipm_do (prog_branch_true by simp [hpe.1])))
  let errFinishTac ← if isCs then
      `(tactic| (
        ipm have ha0' consuming [ha16, hu_src] by bupd_rejoin_r (uninit_rejoin_at (ab 0) 16 224 (by decide))
        ipm have hu_sp by ptsTo_u64_to_uninit (ab 0 + 464#64) msgPtr
        ipm have hu16 consuming [hu_sp, he_rem] by bupd_rejoin_l (uninit_rejoin_off' (ab 0) 464 8 8 472 16 (by decide) (by decide) (by decide))
        ipm have ha464 consuming [hu16, ha480] by bupd_rejoin_l (uninit_rejoin_off' (ab 0) 464 16 240 480 256 (by decide) (by decide) (by decide))))
    else
      `(tactic| (
        ipm have hu224 consuming [hu_src, ha_pad] by bupd_rejoin_l (uninit_rejoin_off' (ab 0) 16 $innerSz $padSz (16 + $innerSz) 224 (by decide) (by decide) (by decide))
        ipm have ha0' consuming [ha16, hu224] by bupd_rejoin_r (uninit_rejoin_at (ab 0) 16 224 (by decide))
        ipm have hu_sp by ptsTo_u64_to_uninit (ab 0 + BitVec.ofNat 64 $errSpOff) msgPtr
        ipm have he_tail consuming [hu_sp, he_rem] by bupd_rejoin_l (uninit_rejoin_off' (ab 0) $errSpOff 8 $errRemSz $errEndOff $relocRemSz (by decide) (by decide) (by decide))))
  let relocStepsTac ← match okExtraJumps.getNat with
    | 0 => `(tactic| v5_ipm_do prog_steps_block)
    | _ => `(tactic| (v5_ipm_do prog_steps_block; v5_ipm_do prog_steps_block))
  let okExitThm := if isArity10 then Lean.mkIdent `v1_b109_ok_bupd else Lean.mkIdent `v1_b110_ok_bupd
  let splitRelocDstTac ← if has8.getNat == 0 then
      `(tactic| (
        ipm have [hr_dst, hr_rem] consuming ha480 by Entails.of_eq (uninit_split_eq (ab 0 + 480#64) $innerSz $relocRemSz 240 (by decide) (by decide))
        ipm have hr_dst_q consuming hr_dst by Entails.of_eq (ptsToUninit_eq_uninitQ0 (ab 0 + 480#64) $qN (by decide))
        v1_unpack_uninitQ hr_dst_q $qN))
    else
      `(tactic| (
        ipm have [hr_dst, hr_rem] consuming ha480 by Entails.of_eq (uninit_split_eq (ab 0 + 480#64) $innerSz $relocRemSz 240 (by decide) (by decide))
        ipm have [hr_dst_q, hr_dst_8] consuming hr_dst by Entails.of_eq (ptsToUninit_eq_uninitQ_u64 (ab 0 + 480#64) $qN (by decide))
        v1_unpack_uninitQ hr_dst_q $qN))
  let splitMsgInTac ← if has8.getNat == 0 then
      `(tactic| (
        ipm have hm_in_q consuming hm_in by Entails.of_eq (ptsToUninit_eq_uninitQ0 (msgPtr + 8#64) $qN (by decide))
        v1_unpack_uninitQ hm_in_q $qN))
    else
      `(tactic| (
        ipm have [hm_in_q, hm_in_8] consuming hm_in by Entails.of_eq (ptsToUninit_eq_uninitQ_u64 (msgPtr + 8#64) $qN (by decide))
        v1_unpack_uninitQ hm_in_q $qN))
  let okFinishTac ← if isCs then
      `(tactic| (
        v1_fold_raw_eq (ab 0 + 16#64), raw, $qN, $has8, hraw.1 as hraw_src_re
        $reclaimErrDstTac:tactic
        rw [hpe.1]
        v5_ipm_apply (v1_arm_cs_b106_ok $d rest0 len hb_msg curM cur rest' v' pa' sa' ⟨by omega, by omega, hvec', hloop', hb'⟩ hih raw H hraw)))
    else
      `(tactic| (
        $reclaimErrDstTac:tactic
        $splitRelocDstTac:tactic
        v5_ipm_do prog_steps_block
        v1_fold_raw_uninit (ab 0 + 16#64), raw, $qN, $has8, hraw.1 as hu_src
        ipm have hu224 consuming [hu_src, ha_pad] by bupd_rejoin_l (uninit_rejoin_off' (ab 0) 16 $innerSz $padSz (16 + $innerSz) 224 (by decide) (by decide) (by decide))
        ipm have ha0' consuming [ha16, hu224] by bupd_rejoin_r (uninit_rejoin_at (ab 0) 16 224 (by decide))
        have hcall20 := v1_call_dropGlue (onExit := onExit) (pl := pl) (ctx := ctx) (mcs := deps.calleeStackU)
          (heap := heap) 20 msgPtr 224 (V1StatePBOwn block msgPtr .full curM) pa' sa' deps.dropInnerStack
          hcb.2.1 (by decide) (deps.drop_opt_inner_ok msgPtr curM pa' sa')
        v5_ipm_do (
          prog_ext_call! hcall20
          intro rets; apply entails_unpack_drop_ret; rintro rfl pa2 hpa2
          dsimp only [List.reverse_nil, List.nil_append])
        ipm have [hm_tag, hm_216] by Entails.of_eq (uninit_split_eq msgPtr 8 216 224 (by decide) (by decide))
        ipm have [hm_in, hm_tl] consuming hm_216 by Entails.of_eq (uninit_split_eq (msgPtr + 8#64) $innerSz $tailSz 216 (by decide) (by decide))
        v5_ipm_do (prog_steps_block 1)
        ipm update exists tl_m, [pure htl_m, htl_mp] from hyp hm_tl
        $splitMsgInTac:tactic
        $relocStepsTac:tactic
        v1_fold_raw_uninit (ab 0 + 480#64), raw, $qN, $has8, hraw.1 as hu_rl
        ipm have ha480' consuming [hu_rl, hr_rem] by bupd_rejoin_l (uninit_rejoin_off' (ab 0) 480 $innerSz $relocRemSz $relocEndOff 240 (by decide) (by decide) (by decide))
        ipm have ha720' consuming [ha0', ha240', ha480'] by bupd_rejoin_3all (uninit_720_rejoin_slow (ab 0))
        v1_fold_raw_eq (msgPtr + 8#64), raw, $qN, $has8, hraw.1 as hraw_m
        ipm have hsub_m consuming [hraw_m, hH] by hraw.2 (msgPtr + 8#64) (add_bnd_v5 (off := 8) (sz := $innerSz) (by omega))
        try simp only [BitVec.ofNat_eq_ofNat, BitVec.reduceSub]
        try rw [v1_hs_tag_eq]
        ipm have hm_tag_r by Entails.refl (ptsTo msgPtr .full (leBytes64 $tagWord))
        ipm have hm_fin consuming [hm_tag_r, hsub_m, htl_mp] by
          v1_pack_ex3_eq (A := ptsToU64 msgPtr .full $tagWord) (B := $subOwn block (msgPtr + 8#64) .full v')
            (g := fun t => ptsTo (msgPtr + BitVec.ofNat 64 $msgEndOff) .full t)
            (Q := V1StatePBOwn block msgPtr .full { curM with innerState := some (.$ctor v') }) tl_m ⟨hb_msg, htl_m⟩ rfl
        rw [hpe.1]
        v5_ipm_apply ($okExitThm $d rest0 len cur rest' { curM with innerState := some (.$ctor v') } pa2 sa'
          ⟨by omega, by omega, hvec', hloop', v1_loopBudgetU_mono_phys hpa2 hb'⟩ hih)))
  `(
    private theorem $slowThmName (curM : V1State) (cur rest : List (BitVec 8)) (wt_f : WireType)
        (curPhys curSlots : Nat)
        (hctxL : V1LoopCtx $d msg bs rest0 len physAvail slotsAvail ab curM cur rest $tagLit wt_f curPhys curSlots)
        (hih : V1LoopIH $d msgPtr bufPtrPtr slicePtr dataPtr dq msg bs rest0 len physAvail slotsAvail ab xs cur)
        (hne_ctor : ∀ v, curM.innerState ≠ some (.$ctor v)) :
        (ctx ∗ ptsToUninit (ab 0) 720 ∗ V1StatePBOwn block msgPtr .full curM ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
        V1Wp $d msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab
          .lengthDelimited xs $bSlow $slowArgs := by
      rcases hctxL with ⟨hab0, hbs_max, hdv0, hr0_le, hlen_le, hcur_le, hvec_cur, hgt, hlt_dv, hdk, hloop_eq, hb⟩
      have hcb := ($d).calleeStackU_bounds; have hmax_lt := ($d).codec.h_maxWireLen_lt
      have hwt_tr8 : wt_f.toU32.truncate 8 = (wt_f.toU32.setWidth 64).truncate 8 := by cases wt_f <;> decide
      have hmf_eq : ∀ d, V1State.mergeField curM $tagLit wt_f rest d =
          (mergeMessage $subMf wt_f default rest d >>= fun (v', rest') => .ok ({ curM with innerState := some (.$ctor v') }, rest')) := by
        intro d; unfold V1State.mergeField V1State.InnerState.merge
        cases hst : curM.innerState with
        | none => simp [Bind.bind, Except.bind]; cases mergeMessage $subMf wt_f default rest d <;> rfl
        | some st => cases st <;> (simp_all [Bind.bind, Except.bind]; try (cases mergeMessage $subMf wt_f default rest d <;> rfl))
      have hcan_sc : mode = .canon → ∀ f' p s, v1StateStepCanon () curM $tagLit wt_f rest = some (f', p, s) →
          f' = () ∧ ∃ rf, mergeMsgCanon $subMf $subSc wt_f () default rest 99 = some (rf, p, s) := by
        intro _ f' p s hsc
        cases hst : curM.innerState with
        | none => simp [v1StateStepCanon, hst] at hsc; split at hsc <;> simp_all
        | some _ => simp [v1StateStepCanon, hst] at hsc
      have ⟨hsp_p, hsp_s, hsp_can, hcan_eq⟩ := v1_sub_need_le_u $d msg bs physAvail slotsAvail
        $subSc hgt hdk hmf_eq hcan_sc hb
      have hcall_sub := v1_call_subMerge (onExit := onExit) (pl := pl) (ctx := ctx) (mcs := deps.calleeStackU)
        $subSym $subOwn $subMf wt_f 99 3 (ab 0 + 16#64) bufPtrPtr slicePtr dataPtr dq default bs rest curPhys curSlots
        (msgPhysNeedU mode $subMf $subSc deps.codec.stepPhys deps.codec.errPhys 3 wt_f () default rest 99)
        (msgSlotsNeedU mode $subMf $subSc deps.codec.stepSlots deps.codec.errSlots 3 wt_f () default rest 99)
        (deps.codec.stackNeedU 2 5600) hcb.1 (by decide)
        (sub_message_merge_u_ok (deps.$mergeField wt_f (ab 0 + 16#64) bufPtrPtr slicePtr
          (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) dq default rest curPhys curSlots
          (by omega) (by change ($subVec default) + rest.length ≤ _; rw [show ($subVec default) = 0 from rfl]; omega) hsp_can))
      ipm enter as [pers hctx, ha720, hm, hcur, hdata, hh]
      ipm have exists w_p, exists Rest_p, [pure hpk, hw_p, hR_p] consuming hm by v1StatePBOwn_peek_word0_spec block msgPtr curM
      have hb_msg : msgPtr.toNat + 0xe0 ≤ 2 ^ 64 := hpk.1
      ipm have hm consuming [hw_p, hR_p] by hpk.2.2
      ipm have [ha16, ha0, ha240, ha480] consuming ha720 by Entails.of_eq (uninit_720_for_slow (ab 0))
      $initDefTac:tactic
      v5_ipm_do (prog_ext_call! hcall_sub => retSub)
      · exact ⟨hwt_tr8.symm, rfl, rfl, by decide, by omega, hsp_p, hsp_s⟩
      rcases hsub : mergeMessage $subMf wt_f default rest 99 with esub | ⟨v', rest'⟩
      · dsimp only
        ipm have exists mSub, exists pa', exists sa', [pure hpe, hsub_e, hb', hs', hd', herr, hh'] by v1_sub_post_err_id
        ipm have [pure hne0, herr] consuming herr by pm_err_ptr_ne_zero (block := block) (errPtr := retSub) (k := 3)
        obtain ⟨hlin, e, hmm, hp_s, hs_s, hpa_rem, hsa_rem⟩ := v1_sub_err_rem_u $d msg bs physAvail slotsAvail
          (subSc := $subSc) hdv0 hlen_le hgt hdk (hmf_eq 99) hsub hloop_eq hb hpe.1 hpe.2
        subst hlin
        ipm have exists raw, exists H, [pure hraw, hraw_p, hH] consuming hsub_e by
          $relocLem block mSub (ab 0 + 16#64) (add_bnd_v5 (off := 16) (sz := $innerSz) (by omega))
        $splitSrcTac:tactic; $splitErrDstTac:tactic
        v5_ipm_do prog_steps_block
        $errBranchTac:tactic
        v1_fold_raw_uninit (ab 0 + 16#64), raw, $qN, $has8, hraw.1 as hu_src
        v1_fold_raw_eq (ab 0 + 240#64), raw, $qN, $has8, hraw.1 as hraw_dst
        ipm have hsub_dst consuming [hraw_dst, hH] by hraw.2 (ab 0 + 240#64) (add_bnd_v5 (off := 240) (sz := $innerSz) (by omega))
        $errFinishTac:tactic
        ipm have hres consuming [hm, hb', hs', hd', herr] by
          v1_pack_errRes block msgPtr bufPtrPtr slicePtr dataPtr dq bs curM retSub
        v5_ipm_apply ($dropErrName $d rest0 len hab0 curM mSub retSub ⟨rfl, hmm, hp_s, hs_s, hpa_rem, hsa_rem⟩)
      · dsimp only
        ipm have exists pa', exists sa', [pure hpe, hsub_ok, hcur', hd', hh'] by v1_sub_post_ok_id
        have ⟨hlt_s, _⟩ := mergeMessage_suffix hsub
        have hvec' : v1MaxVecLen { curM with innerState := some (.$ctor v') } + rest'.length ≤ ($d).codec.maxVecCap := by
          have hv := $vecLem hsub; have hdef0 : ($subVec (default : $subTy)) = 0 := rfl
          change ($subVec v') + rest'.length ≤ ($subVec (default : $subTy)) + rest.length at hv
          rw [hdef0] at hv; change ($subVec v') + rest'.length ≤ ($d).codec.maxVecCap; omega
        have ⟨hloop', hb'⟩ := v1_sub_ok_loopU $d msg bs physAvail slotsAvail hgt hdk (hmf_eq 99) hsub hcan_eq hpe.2.1 hpe.2.2 hloop_eq hb
        ipm have exists raw, exists H, [pure hraw, hraw_p, hH] consuming hsub_ok by
          $relocLem block v' (ab 0 + 16#64) (add_bnd_v5 (off := 16) (sz := $innerSz) (by omega))
        $splitSrcTac:tactic; $splitErrDstTac:tactic
        v5_ipm_do prog_steps_block
        $okBranchTac:tactic
        $okFinishTac:tactic

    def_v1_fast_arm $thmName $slowThmName $tagLit $tagWord $bFirst $subSym $fastModeLit $msgEndOff
      $subMf $subSc $subOwn $ctor $mergeField $vecLem
  )

theorem v1_hs_tag_eq :
    ProofLib.V4.bvInsertBits 48 16 4#64 0x8000#64 - 2#64 = 0x8000000000000002#64 := by decide

end V1LoopScope
end V1StateCore

end LibsignalBinary.Proofs.Spqr.ProtoMergeV1StateBase
