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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5MergePolyEncDecomp
import LibsignalBinary.Proofs.SpqrV1.Prost.MessageMerge.Append
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.RawVec
import LibsignalBinary.Proofs.Spqr.ProtoMergeLoop
import LibsignalBinary.Proofs.Spqr.ProtoMergePolyVec
import LibsignalBinary.Proofs.Spqr.PoolAlloc4b1
import LibsignalBinary.Proofs.Common.FastSep

/-!
# SPQR v1.6.0 `PolynomialEncoder` `prost::encoding::message::merge` Proof (`ProtoMergePolyEnc`)

ProofLib V5 (`MidProg` / `Arm64ProgLinked` + `wpProgCall`) verification of `mergePolyEncoderAtom`
(`depth = 98`, `maxStack = 1`, `frameSize = 160`, `alloca 0:80` = 8B pad + 24B local `Vec<u8>` + 48B `DecodeErrorKind`).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ProtoMergePolyEnc
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiCallOk Entails emp
  ptsTo ptsToU32 ptsToU64 ptsToUninit ptsTo_append length_leBytes64
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_relocs)
open ProofLib.V4 (AllocaId BlockId SymId Val wpBlockTerm wpFnTerm)
open ProofLib.Arm64.V4 (
  Arm64CallCfg Arm64EnvCtx FrameChunksAbLayout arm64V4Arch aapcs64CallConv callConvToCallSig?
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec matchGprList)
open ProofLib.Core.V5 (MidProg progArch midAllocaRes)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked arm64ProgLinked_empty arm64ProgLinked_add
  arm64NoTpidrWith_mono_stackNeed fnSpecAt_of_abiCallOk_gpr abiCallOk_of_wpProgCall_gpr
  wpProgOps_call_ext_gpr0 wpProgOps_call_ext_gpr1 wpProgOps_call_ext_gpr1_bupd wpProgOps_call_ext_gpr2
)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (PolynomialEncoder pbToProtoPolyEncoder)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType DecodeErr decodeVarint decodeKey checkWireType skipField
  mergeUint32 mergeBytes mergeRepeatedBytes mergeMessage
)
open CryptoVerification.SpqrV1.Prost.MessageMerge (
  mergeLoopBin protoPrefixStep_polynomialEncoder_mergeField
)
open LibsignalBinary.Proofs.Wire.Prost (ProstStackEntry)
open LibsignalBinary.Proofs.Spqr.Defs (
  extRustDeallocSym extProstDecodeErrorFromSym extProstDecodeErrorPushSym extGrowOneVecU8Sym
  SpqrByteVecOwn SpqrByteVecSliceOwn
)
open LibsignalBinary.Proofs.Spqr.RawVec (rawVecGrowOneCap)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (PolynomialEncoderPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn ProstDecodeErrOwn prostMessageMergeSpec)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (
  mergePolyEncoderAtom decodeVarintAtom skipFieldAtom bytesMergeAtom
  decodeVarint_suffix mergeBytes_suffix skipField_suffix
  decodeKey_err_of_hi32 decodeKey_err_of_wt_ge6 decodeKey_err_of_zero_tag decodeKey_ok_of_checks
  ProstSubCursorOwn prostSubCursorOwn_init
  prostErrStepPhys prostErrStepSlots prostDecodeErrOwn_mono mergePhysNeed mergeSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (
  AtomNoVeneers veneerAt_of_all SpqrProtoCodecDeps prostSubCursorOwn_forget_slice
  prostSubCursorOwn_finish_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLoop (
  mergeRepeatedBytes_ne mergeRepeatedBytes_err mergeRepeatedBytes_ok
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc4b1 (polyCapAt)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyVec (
  nestedVec_ne_iff_lt nestedVec_eq_of_not_ne elem_slot_bound polyEnc_pts_bound_step
  polyEnc_polys_bound_step mergeMessage_count_le uninit_24_split_8_8_8
  spqrByteVecOwn_empty_unpack scratch24_hdr_to_uninit spqrByteVecOwn_unpack_q_u64
  scratch24_q_u64_to_uninit madd_len24 add_len1 nestedVecBody_eq_ent uninit_push_slot_split_madd
)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (
  BudgetMode mergeMsgCanon msgPhysNeedU msgSlotsNeedU LoopBudgetU
  loopBudgetU_init loopBudgetU_has_step_lin loopBudgetU_decode_varint_ok_or_lin
  loopU_exit_ok loopU_err_of_eof loopU_err_of_dk
  loopU_err_of_field loopU_step_not_canon loopU_step_canon_info loopU_ok_of_field
  polyCapAt_succ_of_lt polyCapAt_succ_of_eq polyCapAt_eq_self_iff
  MaybeZeroCapByteVecOwn MaybeExactNestedByteVecOwn maybeZeroCapByteVec_of_words
  PolyEncFlexOwn polyEncFlexOwn_to_own
  prostMessageMergeUnifiedSpec bytesCostP bytesCostS growVecCostP growVecCostS
  SpqrProtoCodecDepsU err_from_uninit_u_ok err_push_wrap_u_ok
  sub_decode_varint_u_ok sub_skip_field_u_ok sub_bytes_merge_u_ok
)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (
  spqrProtoCodecDepsToU stackNeedU_frame_le stackNeedU_varint_le stackNeedU_bytes_le stackNeedU_growVec_le
  need_ge_varint_u loopBudgetU_varint_le entry_dv_ok_or_lin
  entry_err_wt_is_linear entry_err_dv_is_linear entry_err_len_is_linear sub_len_bv_u
  maybeExactNestedByteVec_open maybeExactNestedByteVec_push
  polyEncStepCanon
)
open GeneratedLean.VDec.SpqrV5MergePolyEncDecomp (
  spqrMergePolyEnc_cc spqrMergePolyEnc_ccTable spqrMergePolyEnc_hints
  spqrMergePolyEnc_l2 spqrMergePolyEnc_lowerSoundWith
)

@[expose] public def polyEncoderCallOffs : List Nat :=
  [0x34, 0x74, 0xb4, 0x108, 0x124, 0x168, 0x184, 0x1b8, 0x1d8, 0x258, 0x294, 0x2b8, 0x2d8, 0x31c, 0x344]

/-! ## 1. Pure `mergeMessage` `pts` & `polys` Length-Bound Preservation -/

private theorem polyEnc_mergeField_len_step (m : PolynomialEncoder) (tag : BitVec 32)
    (wt : WireType) (rest : List (BitVec 8)) (d : Nat)
    (m' : PolynomialEncoder) (rest' : List (BitVec 8))
    (hok : PolynomialEncoder.mergeField m tag wt rest d = .ok (m', rest')) :
    m'.pts.length + rest'.length ≤ m.pts.length + rest.length + 1 ∧
      m'.polys.length + rest'.length ≤ m.polys.length + rest.length + 1 := by
  have hle := (protoPrefixStep_polynomialEncoder_mergeField m tag wt d).length_le hok
  unfold PolynomialEncoder.mergeField at hok
  by_cases h1 : tag == 1#32
  · simp only [h1, ↓reduceIte] at hok
    rcases hm : mergeUint32 wt rest with _ | ⟨_, _⟩ <;> simp [hm, Bind.bind, Except.bind] at hok
    rcases hok with ⟨rfl, rfl⟩; dsimp only; omega
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h2 : tag == 2#32
    · simp only [h2, ↓reduceIte] at hok; unfold mergeRepeatedBytes at hok
      rcases hm : mergeBytes wt rest with _ | ⟨_, _⟩ <;> simp [hm, Bind.bind, Except.bind] at hok
      rcases hok with ⟨rfl, rfl⟩; have ⟨hlt, _⟩ := mergeBytes_suffix hm
      dsimp only; rw [List.length_append, List.length_singleton]; omega
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases h3 : tag == 3#32
      · simp only [h3, ↓reduceIte] at hok; unfold mergeRepeatedBytes at hok
        rcases hm : mergeBytes wt rest with _ | ⟨_, _⟩ <;> simp [hm, Bind.bind, Except.bind] at hok
        rcases hok with ⟨rfl, rfl⟩; have ⟨hlt, _⟩ := mergeBytes_suffix hm
        dsimp only; rw [List.length_append, List.length_singleton]; omega
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hok
        rcases hm : skipField wt tag rest d with _ | _ <;> simp [hm, Bind.bind, Except.bind] at hok
        rcases hok with ⟨rfl, rfl⟩; omega

public theorem polyEnc_mergeMessage_pts_le {wt : WireType} {m m' : PolynomialEncoder}
    {bs rest' : List (BitVec 8)} {d : Nat}
    (hok : mergeMessage PolynomialEncoder.mergeField wt m bs d = .ok (m', rest')) :
    m'.pts.length + rest'.length ≤ m.pts.length + bs.length :=
  mergeMessage_count_le protoPrefixStep_polynomialEncoder_mergeField
    (fun m t w r d m' r' h => (polyEnc_mergeField_len_step m t w r d m' r' h).1) hok

public theorem polyEnc_mergeMessage_polys_le {wt : WireType} {m m' : PolynomialEncoder}
    {bs rest' : List (BitVec 8)} {d : Nat}
    (hok : mergeMessage PolynomialEncoder.mergeField wt m bs d = .ok (m', rest')) :
    m'.polys.length + rest'.length ≤ m.polys.length + bs.length :=
  mergeMessage_count_le protoPrefixStep_polynomialEncoder_mergeField
    (fun m t w r d m' r' h => (polyEnc_mergeField_len_step m t w r d m' r' h).2) hok

public theorem polyEnc_mergeMessage_pts_polys_le {wt : WireType} {m m' : PolynomialEncoder}
    {bs rest' : List (BitVec 8)} {d : Nat}
    (hok : mergeMessage PolynomialEncoder.mergeField wt m bs d = .ok (m', rest')) :
    m'.pts.length + rest'.length ≤ m.pts.length + bs.length ∧
      m'.polys.length + rest'.length ≤ m.polys.length + bs.length :=
  ⟨polyEnc_mergeMessage_pts_le hok, polyEnc_mergeMessage_polys_le hok⟩

/-! ## 2. ProofLib V5 External Call Specs, Pure Helpers, & `MidProg` -/

private def peProg : MidProg :=
  MidProg.empty.add 99 {
    cc := 0
    abPred := FrameChunksAbLayout spqrMergePolyEnc_hints.frameSize spqrMergePolyEnc_hints.chunks
    fn := spqrMergePolyEnc_l2
  }

private def peSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr decodeVarintAtom.id
  | 1 => pl.symAddr extProstDecodeErrorFromSym
  | 2 => pl.atomAddr bytesMergeAtom.id
  | 3 => pl.symAddr extGrowOneVecU8Sym
  | 4 => pl.atomAddr skipFieldAtom.id
  | 7 => pl.symAddr extRustDeallocSym
  | 10 => pl.symAddr extProstDecodeErrorPushSym
  | 99 => pl.atomAddr mergePolyEncoderAtom.id
  | s =>
    match spqrMergePolyEnc_hints.syms.find? (fun d => d.sym == s) with
    | some d => pl.resolveTarget d.target d.addend
    | none => 0#64

private theorem pe_resolveTarget_atom0 (pl : LinkPlacement) (id : AtomSep.ObjLink.AtomId) :
    pl.resolveTarget (.atom id 0) 0 = pl.atomAddr id := by
  simp [AtomSep.ObjLink.LinkPlacement.resolveTarget]

private theorem pe_resolveTarget_sym0 (pl : LinkPlacement) (s : String) :
    pl.resolveTarget (.sym s false) 0 = pl.symAddr s := by
  simp [AtomSep.ObjLink.LinkPlacement.resolveTarget]

private def peStackOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block) : SymId → Nat
  | 0 => deps.varintStack
  | 1 => if mode = .linear then 32 + deps.allocStack else 0
  | 2 => deps.bytesStack
  | 3 => deps.growVecStack
  | 4 => if mode = .linear then deps.skipStack else 0
  | 7 => if mode = .linear then deps.freeStack else 0
  | 10 => if mode = .linear then 176 + Nat.max deps.allocStack deps.reallocStack else 0
  | 99 => deps.stackNeedU 0 5424
  | _ => 0

private def peDvPre (heap : Nat → Nat → SepProp) (bufPtrPtr slicePtr basePtr : BitVec 64)
    (dq : Dfrac) (baseBs cur : List (BitVec 8)) (pa sa physNeed slotsNeed : Nat) :
    List (BitVec 64) → SepProp
  | [x0] =>
    ⌜x0 = bufPtrPtr ∧ physNeed ≤ pa ∧ slotsNeed ≤ sa⌝ ∗
      ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur ∗
      ptsTo basePtr dq baseBs ∗ heap pa sa
  | _ => ⌜False⌝

private def peDvPost (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bufPtrPtr slicePtr basePtr : BitVec 64) (dq : Dfrac) (baseBs cur : List (BitVec 8))
    (pa sa physNeed slotsNeed : Nat) : List (BitVec 64) → List (BitVec 64) → SepProp
  | _, [r0, r1] =>
    match decodeVarint cur with
    | .ok (val, cur') =>
      ⌜r0 = 0#64 ∧ r1 = val⌝ ∗ ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur' ∗
        ptsTo basePtr dq baseBs ∗ heap pa sa
    | .error _ =>
      ∃ₛ pa' sa', ⌜r0 = 1#64 ∧ pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa'⌝ ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
        ptsTo basePtr dq baseBs ∗ ProstDecodeErrOwn block r1 0 ∗ heap pa' sa'
  | _, _ => ⌜False⌝

private def peErrFromPre (heap : Nat → Nat → SepProp) (kindPtr : BitVec 64)
    (initBytes : List (BitVec 8)) (pa sa : Nat) : List (BitVec 64) → SepProp
  | [x0] =>
    ⌜x0 = kindPtr ∧ kindPtr.toNat + 48 ≤ 2 ^ 64 ∧ initBytes.length ≤ 48 ∧ 8 ≤ initBytes.length ∧
      (∃ k < 11, List.take 8 initBytes = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k)) ∧
      prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa⌝ ∗
      ptsTo kindPtr .full initBytes ∗
      ptsToUninit (kindPtr + BitVec.ofNat 64 initBytes.length) (48 - initBytes.length) ∗ heap pa sa
  | _ => ⌜False⌝

private def peErrFromPost (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (kindPtr : BitVec 64) (maxStack pa sa : Nat) : List (BitVec 64) → List (BitVec 64) → SepProp
  | _, [r0] =>
    ptsToUninit kindPtr 48 ∗ ProstDecodeErrOwn block r0 maxStack ∗
      heap (pa - prostErrStepPhys) (sa - prostErrStepSlots)
  | _, _ => ⌜False⌝

private def peBytesPre (fresh : Bool) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (wt : WireType) (vecPtr bufPtrPtr slicePtr basePtr : BitVec 64)
    (dq : Dfrac) (oldBs baseBs cur : List (BitVec 8)) (pa sa physNeed slotsNeed : Nat) :
    List (BitVec 64) → SepProp
  | [x0, x1, x2] =>
    ⌜x0.truncate 8 = wt.toU32.truncate 8 ∧ x1 = vecPtr ∧ x2 = bufPtrPtr ∧
      cur.length < 2 ^ 62 ∧ physNeed ≤ pa ∧ slotsNeed ≤ sa⌝ ∗
      MaybeZeroCapByteVecOwn fresh block vecPtr oldBs ∗
      ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur ∗
      ptsTo basePtr dq baseBs ∗ heap pa sa
  | _ => ⌜False⌝

private def peBytesPost (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (vecPtr bufPtrPtr slicePtr basePtr : BitVec 64) (dq : Dfrac)
    (oldBs baseBs cur : List (BitVec 8)) (pa sa physNeed slotsNeed : Nat) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | _, [r0] =>
    match mergeBytes wt cur with
    | .ok (newBs, cur') =>
      ∃ₛ pa' sa', ⌜r0 = 0#64 ∧ pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa'⌝ ∗
        SpqrByteVecOwn block vecPtr .full newBs ∗
        ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur' ∗
        ptsTo basePtr dq baseBs ∗ heap pa' sa'
    | .error _ =>
      ∃ₛ pa' sa', ⌜pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa'⌝ ∗
        SpqrByteVecOwn block vecPtr .full oldBs ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
        ptsTo basePtr dq baseBs ∗ ProstDecodeErrOwn block r0 0 ∗ heap pa' sa'
  | _, _ => ⌜False⌝

private def peGrowPre (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (vecs : List (List (BitVec 8))) (pa sa growPhys growSlots : Nat) :
    List (BitVec 64) → SepProp
  | [x0] =>
    ⌜x0 = hdrPtr ∧ hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bufPtr ≠ 0#64 ∧
      bufPtr.toNat + vecs.length * 24 ≤ 2 ^ 64 ∧ growPhys ≤ pa ∧ growSlots ≤ sa⌝ ∗
      ptsToU64 hdrPtr .full (BitVec.ofNat 64 vecs.length) ∗
      ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      (if vecs.length = 0 then emp else SpqrByteVecSliceOwn block bufPtr .full vecs ∗ block bufPtr (vecs.length * 24)) ∗
      heap pa sa
  | _ => ⌜False⌝

private def peGrowPost (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (vecs : List (List (BitVec 8))) (pa sa growPhys growSlots : Nat) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | _, [] =>
    have newCap := rawVecGrowOneCap vecs.length
    ∃ₛ newPtr pa' sa',
      ⌜vecs.length < newCap ∧ newCap * 24 < 2 ^ 63 ∧ newPtr ≠ 0#64 ∧ newPtr.toNat % 8 = 0 ∧
        newPtr.toNat + newCap * 24 ≤ 2 ^ 64 ∧ pa - growPhys ≤ pa' ∧ sa - growSlots ≤ sa'⌝ ∗
      ptsToU64 hdrPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (hdrPtr + 8#64) .full newPtr ∗
      SpqrByteVecSliceOwn block newPtr .full vecs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 (vecs.length * 24)) ((newCap - vecs.length) * 24) ∗
      block newPtr (newCap * 24) ∗ heap pa' sa'
  | _, _ => ⌜False⌝

private def peSkipPre (heap : Nat → Nat → SepProp) (wt : WireType) (tag : BitVec 32) (depth : Nat)
    (bufPtrPtr slicePtr basePtr : BitVec 64) (dq : Dfrac) (baseBs cur : List (BitVec 8))
    (pa sa physNeed slotsNeed : Nat) : List (BitVec 64) → SepProp
  | [x0, x1, x2, x3] =>
    ⌜x0.truncate 8 = wt.toU32.truncate 8 ∧ x1.truncate 32 = tag ∧ x2 = bufPtrPtr ∧
      x3.truncate 32 = BitVec.ofNat 32 depth ∧ depth < 2 ^ 32 ∧ physNeed ≤ pa ∧ slotsNeed ≤ sa⌝ ∗
      ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur ∗
      ptsTo basePtr dq baseBs ∗ heap pa sa
  | _ => ⌜False⌝

private def peSkipPost (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (tag : BitVec 32) (depth : Nat) (bufPtrPtr slicePtr basePtr : BitVec 64)
    (dq : Dfrac) (baseBs cur : List (BitVec 8)) (pa sa physNeed slotsNeed : Nat) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | _, [r0] =>
    match skipField wt tag cur depth with
    | .ok cur' =>
      ⌜r0 = 0#64⌝ ∗ ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur' ∗
        ptsTo basePtr dq baseBs ∗ heap pa sa
    | .error _ =>
      ∃ₛ pa' sa', ⌜pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa'⌝ ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
        ptsTo basePtr dq baseBs ∗ ProstDecodeErrOwn block r0 0 ∗ heap pa' sa'
  | _, _ => ⌜False⌝

private def peFreePre (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req pa sa : Nat) : List (BitVec 64) → SepProp
  | [x0, _, _] => ⌜x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap pa sa
  | _ => ⌜False⌝

private def peFreePost (heap : Nat → Nat → SepProp) (pa sa : Nat) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | _, [] => heap pa sa
  | _, _ => ⌜False⌝

private def peErrPushPre (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr boxPtr : BitVec 64) (entry : ProstStackEntry) (k pa sa : Nat) :
    List (BitVec 64) → SepProp
  | [x0, x1, x2, x3, x4] =>
    ⌜x0 = selfPtr ∧ x1 = entry.msgPtr ∧ x2 = entry.msgLen ∧ x3 = entry.fieldPtr ∧
      x4 = entry.fieldLen ∧ k ≤ 5 ∧ prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa⌝ ∗
      ptsToU64 selfPtr .full boxPtr ∗ ProstDecodeErrOwn block boxPtr k ∗ heap pa sa
  | _ => ⌜False⌝

private def peErrPushPost (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr boxPtr : BitVec 64) (k pa sa : Nat) : List (BitVec 64) → List (BitVec 64) → SepProp
  | _, [] =>
    ∃ₛ pa' sa', ⌜pa - prostErrStepPhys ≤ pa' ∧ sa - prostErrStepSlots ≤ sa'⌝ ∗
      ptsToU64 selfPtr .full boxPtr ∗ ProstDecodeErrOwn block boxPtr (k + 1) ∗ heap pa' sa'
  | _, _ => ⌜False⌝

private def peMainPre (mode : BudgetMode) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (wt : WireType)
    (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (msg : PolynomialEncoder)
    (bs : List (BitVec 8)) (physAvail slotsAvail physNeed slotsNeed : Nat) :
    List (BitVec 64) → SepProp
  | [x0, x1, x2] =>
    ⌜x0.truncate 8 = wt.toU32.truncate 8 ∧ x1 = msgPtr ∧ x2 = bufPtrPtr ∧
      98 ≤ CryptoVerification.LibsignalSpqrV1.Proto.RECURSION_LIMIT ∧
      bs.length < 2 ^ 62 ∧ physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
      PolyEncFlexOwn (mode == .canon) block msgPtr msg ∗
      ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
      ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail
  | _ => ⌜False⌝

private def peMainPost (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (msg : PolynomialEncoder) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed : Nat) : List (BitVec 64) → List (BitVec 64) → SepProp
  | _, [r0] =>
    match mergeMessage PolynomialEncoder.mergeField wt msg bs 98 with
    | .ok (msg', bs') =>
      ∃ₛ pa' sa', ⌜r0 = 0#64 ∧ physAvail - physNeed ≤ pa' ∧ slotsAvail - slotsNeed ≤ sa'⌝ ∗
        PolynomialEncoderPBOwn block msgPtr .full msg' ∗
        ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
        ptsTo dataPtr dq bs ∗ heap pa' sa'
    | .error _ =>
      ∃ₛ mErr pa' sa', ⌜physAvail - physNeed ≤ pa' ∧ slotsAvail - slotsNeed ≤ sa'⌝ ∗
        PolynomialEncoderPBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block r0 1 ∗ heap pa' sa'
  | _, _ => ⌜False⌝

private def peExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    Arm64EnvCtx where
  symAddr := peSymAddr pl
  callConvs := spqrMergePolyEnc_ccTable
  calls := fun sym cc spec =>
    (sym = 0 ∧ cc = 1 ∧ ∃ cur pa sa, cur.length ≤ deps.maxWireLen ∧
      (mode = .linear ∨ ∃ v r, decodeVarint cur = .ok (v, r)) ∧
      spec = mkV4GprSpec 1 1 2
        (peDvPre heap bufPtrPtr slicePtr dataPtr dq bs cur pa sa deps.varintPhys deps.varintSlots)
        (peDvPost heap block bufPtrPtr slicePtr dataPtr dq bs cur pa sa deps.varintPhys deps.varintSlots)) ∨
    (sym = 1 ∧ cc = 2 ∧ mode = .linear ∧ ∃ kindPtr initBytes maxStack pa sa,
      spec = mkV4GprSpec 2 1 1
        (peErrFromPre heap kindPtr initBytes pa sa)
        (peErrFromPost heap block kindPtr maxStack pa sa)) ∨
    (sym = 2 ∧ cc = 3 ∧ ∃ fresh wt vecPtr oldBs cur pa sa, cur.length ≤ deps.maxWireLen ∧
      (mode = .canon → fresh = true ∧ ∃ newBs cur', mergeBytes wt cur = .ok (newBs, cur')) ∧
      spec = mkV4GprSpec 3 3 1
        (peBytesPre fresh heap block wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs cur pa sa
          (bytesCostP mode deps.bytesPhys wt cur) (bytesCostS mode deps.bytesSlots wt cur))
        (peBytesPost heap block wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs cur pa sa
          (bytesCostP mode deps.bytesPhys wt cur) (bytesCostS mode deps.bytesSlots wt cur))) ∨
    (sym = 3 ∧ cc = 4 ∧ ∃ hdrPtr bufPtr vecs pa sa, vecs.length ≤ deps.maxVecCap ∧
      (mode = .canon → vecs.length = 0 ∨ vecs.length = 4 ∨ vecs.length = 8) ∧
      spec = mkV4GprSpec 4 1 0
        (peGrowPre heap block hdrPtr bufPtr vecs pa sa
          (growVecCostP mode deps.growVecPhys vecs.length) (growVecCostS mode deps.growVecSlots vecs.length))
        (peGrowPost heap block hdrPtr vecs pa sa
          (growVecCostP mode deps.growVecPhys vecs.length) (growVecCostS mode deps.growVecSlots vecs.length))) ∨
    (sym = 4 ∧ cc = 5 ∧ mode = .linear ∧ ∃ wt tag depth cur pa sa, cur.length ≤ deps.maxWireLen ∧
      spec = mkV4GprSpec 5 4 1
        (peSkipPre heap wt tag depth bufPtrPtr slicePtr dataPtr dq bs cur pa sa deps.skipPhys deps.skipSlots)
        (peSkipPost heap block wt tag depth bufPtrPtr slicePtr dataPtr dq bs cur pa sa deps.skipPhys deps.skipSlots)) ∨
    (sym = 7 ∧ cc = 6 ∧ mode = .linear ∧ ∃ ptr req pa sa,
      spec = mkV4GprSpec 6 3 0
        (peFreePre heap block ptr req pa sa)
        (peFreePost heap pa sa)) ∨
    (sym = 10 ∧ cc = 7 ∧ mode = .linear ∧ ∃ selfPtr boxPtr entry k pa sa,
      spec = mkV4GprSpec 7 5 0
        (peErrPushPre heap block selfPtr boxPtr entry k pa sa)
        (peErrPushPost heap block selfPtr boxPtr k pa sa))
  callsInd := fun _ _ _ => False

private theorem pe_atomVeneersLoaded {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hven : AtomNoVeneers pl mergePolyEncoderAtom.id polyEncoderCallOffs) :
    ctx ⊢ AtomVeneersLoaded mergePolyEncoderAtom pl := by
  have hemp : emp ⊢ AtomVeneersLoaded mergePolyEncoderAtom pl :=
    atomVeneersLoaded_of_relocs fun r hr hk => by
      have hoff : r.offset ∈ polyEncoderCallOffs := by
        revert r hr hk; decide
      exact veneerAt_of_all hven hoff
  ipm enter as _
  v5_ipm_apply hemp

private theorem pe_extSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] {mode : BudgetMode} {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hgrow_min : mode = .linear → 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots) :
    Arm64ExtSound onExit ctx (peExt deps bufPtrPtr slicePtr dataPtr dq bs) (peStackOf deps) .sysv := by
  intro s cId c sig sp hcall hcc hsig
  rcases hcall with
    ⟨rfl, rfl, cur, pa, sa, hcur, hok, rfl⟩ |
    ⟨rfl, rfl, hlin, kindPtr, initBytes, maxStack, pa, sa, rfl⟩ |
    ⟨rfl, rfl, fresh, wt, vecPtr, oldBs, cur, pa, sa, hcur, hcan, rfl⟩ |
    ⟨rfl, rfl, hdrPtr, bufPtr, vecs, pa, sa, hmax, hcan, rfl⟩ |
    ⟨rfl, rfl, hlin, wt, tag, depth, cur, pa, sa, hcur, rfl⟩ |
    ⟨rfl, rfl, hlin, ptr, req, pa, sa, rfl⟩ |
    ⟨rfl, rfl, hlin, selfPtr, boxPtr, entry, k, pa, sa, rfl⟩
  · have hc : c = aapcs64CallConv 1 2 0 0 false :=
      Option.some.inj ((show (peExt deps bufPtrPtr slicePtr dataPtr dq bs).callConvs.lookup 1 =
        some (aapcs64CallConv 1 2 0 0 false) from rfl).symm.trans hcc).symm
    subst hc
    have hsg : sig = AtomSep.ABI.V2.CallSig.c 1 2 (peStackOf deps 0) .sysv :=
      Option.some.inj ((show callConvToCallSig? (aapcs64CallConv 1 2 0 0 false) (peStackOf deps 0) .sysv =
        some (AtomSep.ABI.V2.CallSig.c 1 2 (peStackOf deps 0) .sysv) from rfl).symm.trans hsig).symm
    subst hsg
    have hok' := sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs cur pa sa hcur hok
    simpa [peExt, peSymAddr, BitVec.add_zero] using
      fnSpecAt_of_abiCallOk_gpr (ccId := 1) (nArgs := 1) (nRets := 2) (stackNeed := peStackOf deps 0)
        (preFn := peDvPre heap bufPtrPtr slicePtr dataPtr dq bs cur pa sa deps.varintPhys deps.varintSlots)
        (postFn := peDvPost heap block bufPtrPtr slicePtr dataPtr dq bs cur pa sa deps.varintPhys deps.varintSlots)
        (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hok'
  · subst hlin
    have hc : c = aapcs64CallConv 1 1 0 0 false :=
      Option.some.inj ((show (peExt deps bufPtrPtr slicePtr dataPtr dq bs).callConvs.lookup 2 =
        some (aapcs64CallConv 1 1 0 0 false) from rfl).symm.trans hcc).symm
    subst hc
    have hsg : sig = AtomSep.ABI.V2.CallSig.c 1 1 (peStackOf deps 1) .sysv :=
      Option.some.inj ((show callConvToCallSig? (aapcs64CallConv 1 1 0 0 false) (peStackOf deps 1) .sysv =
        some (AtomSep.ABI.V2.CallSig.c 1 1 (peStackOf deps 1) .sysv) from rfl).symm.trans hsig).symm
    subst hsg
    have hok' := err_from_uninit_u_ok deps rfl kindPtr initBytes maxStack pa sa
    simpa [peExt, peSymAddr, peStackOf, BitVec.add_zero] using
      fnSpecAt_of_abiCallOk_gpr (ccId := 2) (nArgs := 1) (nRets := 1) (stackNeed := 32 + deps.allocStack)
        (preFn := peErrFromPre heap kindPtr initBytes pa sa)
        (postFn := peErrFromPost heap block kindPtr maxStack pa sa)
        (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hok'
  · have hc : c = aapcs64CallConv 3 1 0 0 false :=
      Option.some.inj ((show (peExt deps bufPtrPtr slicePtr dataPtr dq bs).callConvs.lookup 3 =
        some (aapcs64CallConv 3 1 0 0 false) from rfl).symm.trans hcc).symm
    subst hc
    have hsg : sig = AtomSep.ABI.V2.CallSig.c 3 1 (peStackOf deps 2) .sysv :=
      Option.some.inj ((show callConvToCallSig? (aapcs64CallConv 3 1 0 0 false) (peStackOf deps 2) .sysv =
        some (AtomSep.ABI.V2.CallSig.c 3 1 (peStackOf deps 2) .sysv) from rfl).symm.trans hsig).symm
    subst hsg
    have hok' := sub_bytes_merge_u_ok deps fresh wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs cur pa sa hcur hcan
    simpa [peExt, peSymAddr, BitVec.add_zero] using
      fnSpecAt_of_abiCallOk_gpr (ccId := 3) (nArgs := 3) (nRets := 1) (stackNeed := peStackOf deps 2)
        (preFn := peBytesPre fresh heap block wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs cur pa sa
          (bytesCostP mode deps.bytesPhys wt cur) (bytesCostS mode deps.bytesSlots wt cur))
        (postFn := peBytesPost heap block wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs cur pa sa
          (bytesCostP mode deps.bytesPhys wt cur) (bytesCostS mode deps.bytesSlots wt cur))
        (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hok'
  · have hc : c = aapcs64CallConv 1 0 0 0 false :=
      Option.some.inj ((show (peExt deps bufPtrPtr slicePtr dataPtr dq bs).callConvs.lookup 4 =
        some (aapcs64CallConv 1 0 0 0 false) from rfl).symm.trans hcc).symm
    subst hc
    have hsg : sig = AtomSep.ABI.V2.CallSig.c 1 0 (peStackOf deps 3) .sysv :=
      Option.some.inj ((show callConvToCallSig? (aapcs64CallConv 1 0 0 0 false) (peStackOf deps 3) .sysv =
        some (AtomSep.ABI.V2.CallSig.c 1 0 (peStackOf deps 3) .sysv) from rfl).symm.trans hsig).symm
    subst hsg
    have hok' := deps.grow_vec_ok hdrPtr bufPtr vecs pa sa hmax hgrow_min hcan
    simpa [peExt, peSymAddr, BitVec.add_zero] using
      fnSpecAt_of_abiCallOk_gpr (ccId := 4) (nArgs := 1) (nRets := 0) (stackNeed := peStackOf deps 3)
        (preFn := peGrowPre heap block hdrPtr bufPtr vecs pa sa
          (growVecCostP mode deps.growVecPhys vecs.length) (growVecCostS mode deps.growVecSlots vecs.length))
        (postFn := peGrowPost heap block hdrPtr vecs pa sa
          (growVecCostP mode deps.growVecPhys vecs.length) (growVecCostS mode deps.growVecSlots vecs.length))
        (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hok'
  · subst hlin
    have hc : c = aapcs64CallConv 4 1 0 0 false :=
      Option.some.inj ((show (peExt deps bufPtrPtr slicePtr dataPtr dq bs).callConvs.lookup 5 =
        some (aapcs64CallConv 4 1 0 0 false) from rfl).symm.trans hcc).symm
    subst hc
    have hsg : sig = AtomSep.ABI.V2.CallSig.c 4 1 (peStackOf deps 4) .sysv :=
      Option.some.inj ((show callConvToCallSig? (aapcs64CallConv 4 1 0 0 false) (peStackOf deps 4) .sysv =
        some (AtomSep.ABI.V2.CallSig.c 4 1 (peStackOf deps 4) .sysv) from rfl).symm.trans hsig).symm
    subst hsg
    have hok' := sub_skip_field_u_ok deps rfl wt tag depth bufPtrPtr slicePtr dataPtr dq bs cur pa sa hcur
    simpa [peExt, peSymAddr, peStackOf, BitVec.add_zero] using
      fnSpecAt_of_abiCallOk_gpr (ccId := 5) (nArgs := 4) (nRets := 1) (stackNeed := deps.skipStack)
        (preFn := peSkipPre heap wt tag depth bufPtrPtr slicePtr dataPtr dq bs cur pa sa deps.skipPhys deps.skipSlots)
        (postFn := peSkipPost heap block wt tag depth bufPtrPtr slicePtr dataPtr dq bs cur pa sa deps.skipPhys deps.skipSlots)
        (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hok'
  · subst hlin
    have hc : c = aapcs64CallConv 3 0 0 0 false :=
      Option.some.inj ((show (peExt deps bufPtrPtr slicePtr dataPtr dq bs).callConvs.lookup 6 =
        some (aapcs64CallConv 3 0 0 0 false) from rfl).symm.trans hcc).symm
    subst hc
    have hsg : sig = AtomSep.ABI.V2.CallSig.c 3 0 (peStackOf deps 7) .sysv :=
      Option.some.inj ((show callConvToCallSig? (aapcs64CallConv 3 0 0 0 false) (peStackOf deps 7) .sysv =
        some (AtomSep.ABI.V2.CallSig.c 3 0 (peStackOf deps 7) .sysv) from rfl).symm.trans hsig).symm
    subst hsg
    have hok' := deps.dealloc_ok rfl ptr req pa sa
    simpa [peExt, peSymAddr, peStackOf, BitVec.add_zero] using
      fnSpecAt_of_abiCallOk_gpr (ccId := 6) (nArgs := 3) (nRets := 0) (stackNeed := deps.freeStack)
        (preFn := peFreePre heap block ptr req pa sa)
        (postFn := peFreePost heap pa sa)
        (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hok'
  · subst hlin
    have hc : c = aapcs64CallConv 5 0 0 0 false :=
      Option.some.inj ((show (peExt deps bufPtrPtr slicePtr dataPtr dq bs).callConvs.lookup 7 =
        some (aapcs64CallConv 5 0 0 0 false) from rfl).symm.trans hcc).symm
    subst hc
    have hsg : sig = AtomSep.ABI.V2.CallSig.c 5 0 (peStackOf deps 10) .sysv :=
      Option.some.inj ((show callConvToCallSig? (aapcs64CallConv 5 0 0 0 false) (peStackOf deps 10) .sysv =
        some (AtomSep.ABI.V2.CallSig.c 5 0 (peStackOf deps 10) .sysv) from rfl).symm.trans hsig).symm
    subst hsg
    have hok' := err_push_wrap_u_ok deps rfl selfPtr boxPtr entry k pa sa
    simpa [peExt, peSymAddr, peStackOf, BitVec.add_zero] using
      fnSpecAt_of_abiCallOk_gpr (ccId := 7) (nArgs := 5) (nRets := 0)
        (stackNeed := 176 + Nat.max deps.allocStack deps.reallocStack)
        (preFn := peErrPushPre heap block selfPtr boxPtr entry k pa sa)
        (postFn := peErrPushPost heap block selfPtr boxPtr k pa sa)
        (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hok'

private theorem pe_progLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] {mode : BudgetMode} {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hgrow_min : mode = .linear → 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots)
    (hcode : ctx ⊢ CodeAtomLoaded mergePolyEncoderAtom pl)
    (hven : AtomNoVeneers pl mergePolyEncoderAtom.id polyEncoderCallOffs) :
    Arm64ProgLinked onExit ctx peProg (peExt deps bufPtrPtr slicePtr dataPtr dq bs) (peStackOf deps) .sysv := by
  have hExtSound := pe_extSound deps bufPtrPtr slicePtr dataPtr dq bs hgrow_min
  have hVenLoaded := pe_atomVeneersLoaded (ctx := ctx) hven
  have hFrame := stackNeedU_frame_le deps 0 5424 160 (by decide) (by decide)
  have hDvStk := stackNeedU_varint_le deps 0 5424 160 (by decide) (by decide)
  have hBmStk := stackNeedU_bytes_le deps 0 5424 160 (by decide) (by decide)
  have hGrStk := stackNeedU_growVec_le deps 0 5424 160 (by decide) (by decide)
  have hBase := deps.baseCalleeStack_bounds
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExtSound) (cc := spqrMergePolyEnc_cc) (by rfl) ?_
  intro envCtx hSym hInd hCc hEnv
  have hLo := spqrMergePolyEnc_lowerSoundWith onExit pl ctx envCtx
    (deps.stackNeedU 0 5424 - 160) (fun d => peStackOf deps d.sym) hcode hVenLoaded
    (by
      intro d hd
      simp only [spqrMergePolyEnc_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hDvStk
      · cases mode <;> simp only [peStackOf, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed, ↓reduceIte, reduceCtorEq] <;> omega
      · exact hBmStk
      · exact hGrStk
      · cases mode <;> simp only [peStackOf, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed, ↓reduceIte, reduceCtorEq] <;> omega
      · cases mode <;> simp only [peStackOf, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed, ↓reduceIte, reduceCtorEq] <;> omega
      · cases mode <;> simp only [peStackOf, SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed, ↓reduceIte, reduceCtorEq] <;> omega)
    (by
      intro desc calleeCc sig spec hmem hlu hsg hcal
      simp only [spqrMergePolyEnc_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨rfl, by
          have h := hEnv _ _ calleeCc sig spec hlu hsg hcal
          try rw [pe_resolveTarget_atom0]
          try rw [pe_resolveTarget_sym0]
          exact h⟩)
    (by
      intro desc hmem
      simp only [spqrMergePolyEnc_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl <;> (rw [hSym]; rfl))
  exact arm64NoTpidrWith_mono_stackNeed
    (show spqrMergePolyEnc_hints.frameSize + (deps.stackNeedU 0 5424 - 160) ≤ peStackOf deps 99 by
      change 160 + (deps.stackNeedU 0 5424 - 160) ≤ deps.stackNeedU 0 5424; omega) hLo

/-! ## 3. Pure & Separation-Logic Helpers + Abstract `PeExtCalls` -/

private theorem pe_uninit_split_80 (p : BitVec 64) :
    ptsToUninit p 80 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 24 ∗ ptsToUninit (p + 32#64) 48) := by
  have h1 := AtomSep.ptsToUninit_split p 8 72 (by decide)
  have h2 := AtomSep.ptsToUninit_split (p + 8#64) 24 48 (by decide)
  rw [BitVec.add_assoc] at h2
  change ptsToUninit p (8 + 72) = _
  rw [h1, show (72 : Nat) = 24 + 48 from rfl, h2]
  rfl

private theorem pe_uninit_48_split_8 (p : BitVec 64) :
    ptsToUninit p 48 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 40) :=
  AtomSep.ptsToUninit_split p 8 40 (by decide)

private theorem pe_uninit_48_split_16 (p : BitVec 64) :
    ptsToUninit p 48 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 32) := by
  have h1 := AtomSep.ptsToUninit_split p 8 40 (by decide)
  have h2 := AtomSep.ptsToUninit_split (p + 8#64) 8 32 (by decide)
  rw [BitVec.add_assoc] at h2
  change ptsToUninit p (8 + 40) = _
  rw [h1, show (40 : Nat) = 8 + 32 from rfl, h2]
  rfl

private theorem pe_uninit_48_for_err16 (p : BitVec 64) :
    ptsToUninit p 48 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 2 ∗ ptsToUninit (p + 10#64) 38) := by
  have h1 := AtomSep.ptsToUninit_split p 8 40 (by decide)
  have h2 := AtomSep.ptsToUninit_split (p + 8#64) 2 38 (by decide)
  rw [BitVec.add_assoc] at h2
  change ptsToUninit p (8 + 40) = _
  rw [h1, show (40 : Nat) = 2 + 38 from rfl, h2]
  rfl

private theorem pe_uninit_48_for_err10 (p : BitVec 64) :
    ptsToUninit p 48 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 1 ∗ ptsToUninit (p + 9#64) 1 ∗ ptsToUninit (p + 10#64) 38) := by
  have h1 := pe_uninit_48_for_err16 p
  have h2 := AtomSep.ptsToUninit_split (p + 8#64) 1 1 (by decide)
  rw [BitVec.add_assoc] at h2
  rw [h1, show (2 : Nat) = 1 + 1 from rfl, h2]
  simp only [AtomSep.sepConj_assoc]
  rfl

private theorem pe_bv64_add32_8 (p : BitVec 64) : (p + 32#64) + 8#64 = p + 40#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem pe_bv64_add32_9 (p : BitVec 64) : (p + 32#64) + 9#64 = p + 41#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem pe_bv64_add32_10 (p : BitVec 64) : (p + 32#64) + 10#64 = p + 42#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem pe_bv64_add32_16 (p : BitVec 64) : (p + 32#64) + 16#64 = p + 48#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem pe_bv64_add24_8 (p : BitVec 64) : (p + 0x18#64) + 8#64 = p + 0x20#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem pe_bv64_add24_16 (p : BitVec 64) : (p + 0x18#64) + 16#64 = p + 0x28#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem pe_bv64_add8_8 (p : BitVec 64) : (p + 8#64) + 8#64 = p + 16#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem pe_bv64_add8_16 (p : BitVec 64) : (p + 8#64) + 16#64 = p + 24#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem pe_join2_b8 (p : BitVec 64) (b0 b1 : BitVec 8) :
    (ptsTo (p + 8#64) .full [b0] ∗ ptsTo (p + 9#64) .full [b1]) ⊢
      ptsTo (p + 8#64) .full [b0, b1] := by
  have h := @ptsTo_append (p + 8#64) .full [b0] [b1] (by simp)
  rw [List.length_singleton, List.cons_append, List.nil_append, BitVec.add_assoc,
    show (8#64 : BitVec 64) + BitVec.ofNat 64 1 = 9#64 from rfl] at h
  exact Entails.of_eq h.symm

private theorem pe_reclaim_u64_40 (p w : BitVec 64) :
    (ptsToU64 p .full w ∗ ptsToUninit (p + 8#64) 40) ⊢ |==> ptsToUninit p 48 := by
  rw [pe_uninit_48_split_8 p]
  ipm enter as [h1, h2]
  ipm update h1' consuming h1 by AtomSep.ptsToU64_to_uninit p w
  ipm frame!

private theorem pe_errKind_tail_ok (k : Nat) (hk : k < 11) (tailBs : List (BitVec 8))
    (ht : tailBs.length ≤ 40) :
    let init := leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) ++ tailBs
    init.length ≤ 48 ∧ 8 ≤ init.length ∧
      ∃ k' < 11, List.take 8 init = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k') := by
  dsimp only
  rw [List.length_append, length_leBytes64]
  refine ⟨by omega, by omega, k, hk, ?_⟩
  rw [List.take_append_of_le_length (by rw [length_leBytes64]), List.take_of_length_le (by rw [length_leBytes64])]

private theorem pe_err_ptr_ne_zero {block : BitVec 64 → Nat → SepProp} {errPtr : BitVec 64} {k : Nat} :
    ProstDecodeErrOwn block errPtr k ⊢ ⌜errPtr ≠ 0#64⌝ ∗ ProstDecodeErrOwn block errPtr k := by
  unfold ProstDecodeErrOwn
  ipm enter as ⟨kindBytes, cap, es, [pure hp, hinner]⟩
  ipm goal split
  · exact hp.1
  · ipm goal exists kindBytes, cap, es
    ipm goal split
    · exact hp
    · ipm goal exact hinner

private theorem pe_and7_eq_wt_u64 {key : BitVec 64} {wt : WireType}
    (hlt : (key &&& 7#64).toNat < 6) (htr : wt.toU32.truncate 8 = (key &&& 7#64).truncate 8) :
    key &&& 7#64 = wt.toU32.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  have h1 := congrArg BitVec.toNat htr
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth] at h1 ⊢
  have hwt : wt.toU32.toNat < 6 := by cases wt <;> decide
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
  rw [Nat.mod_eq_of_lt (by omega)]
  exact h1.symm

private theorem pe_wt_eq0 {key : BitVec 64} {wt : WireType}
    (hlt : (key &&& 7#64).toNat < 6) (htr : wt.toU32.truncate 8 = (key &&& 7#64).truncate 8)
    (hz : key &&& 7#64 = 0#64) : wt = .varint := by
  have heq := pe_and7_eq_wt_u64 hlt htr
  rw [hz] at heq
  cases wt <;> simp [WireType.toU32] at heq ⊢

private theorem pe_wt_ne0 {key : BitVec 64} {wt : WireType}
    (hlt : (key &&& 7#64).toNat < 6) (htr : wt.toU32.truncate 8 = (key &&& 7#64).truncate 8)
    (hnz : key &&& 7#64 ≠ 0#64) : wt ≠ .varint := by
  intro h; subst h
  have heq := pe_and7_eq_wt_u64 hlt htr
  exact hnz (by simpa [WireType.toU32] using heq)

private theorem pe_allocas : spqrMergePolyEnc_l2.allocas = [{ size := 80, align := 16 }] := rfl

private theorem pe_midAllocaRes_eq (ab : AllocaId → BitVec 64) :
    midAllocaRes arm64V4Arch.logic spqrMergePolyEnc_l2.allocas ab =
      (⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 80 ∗ emp) := by
  rw [pe_allocas]; rfl

private theorem polyEncFlexOwn_unpack (exact : Bool) (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (m : PolynomialEncoder) :
    PolyEncFlexOwn exact block p m ⊢
      ∃ₛ pad : List (BitVec 8), ⌜p.toNat + 56 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
        MaybeExactNestedByteVecOwn exact block p m.pts ∗
        MaybeExactNestedByteVecOwn exact block (p + 0x18#64) m.polys ∗
        ptsToU32 (p + 0x30#64) .full m.idx ∗ ptsTo (p + 0x34#64) .full pad := Entails.rfl

private structure PeExtCalls {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (ext : Arm64EnvCtx) : Prop where
  dv : ∀ cur pa sa, cur.length ≤ deps.maxWireLen →
    (mode = .linear ∨ ∃ v r, decodeVarint cur = .ok (v, r)) →
    ext.calls 0 1 (mkV4GprSpec 1 1 2
      (peDvPre heap bufPtrPtr slicePtr dataPtr dq bs cur pa sa deps.varintPhys deps.varintSlots)
      (peDvPost heap block bufPtrPtr slicePtr dataPtr dq bs cur pa sa deps.varintPhys deps.varintSlots))
  errFrom : mode = .linear → ∀ kindPtr initBytes maxStack pa sa,
    ext.calls 1 2 (mkV4GprSpec 2 1 1
      (peErrFromPre heap kindPtr initBytes pa sa)
      (peErrFromPost heap block kindPtr maxStack pa sa))
  bytes : ∀ fresh wt vecPtr oldBs cur pa sa, cur.length ≤ deps.maxWireLen →
    (mode = .canon → fresh = true ∧ ∃ newBs cur', mergeBytes wt cur = .ok (newBs, cur')) →
    ext.calls 2 3 (mkV4GprSpec 3 3 1
      (peBytesPre fresh heap block wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs cur pa sa
        (bytesCostP mode deps.bytesPhys wt cur) (bytesCostS mode deps.bytesSlots wt cur))
      (peBytesPost heap block wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs cur pa sa
        (bytesCostP mode deps.bytesPhys wt cur) (bytesCostS mode deps.bytesSlots wt cur)))
  grow : ∀ hdrPtr bufPtr vecs pa sa, vecs.length ≤ deps.maxVecCap →
    (mode = .canon → vecs.length = 0 ∨ vecs.length = 4 ∨ vecs.length = 8) →
    ext.calls 3 4 (mkV4GprSpec 4 1 0
      (peGrowPre heap block hdrPtr bufPtr vecs pa sa
        (growVecCostP mode deps.growVecPhys vecs.length) (growVecCostS mode deps.growVecSlots vecs.length))
      (peGrowPost heap block hdrPtr vecs pa sa
        (growVecCostP mode deps.growVecPhys vecs.length) (growVecCostS mode deps.growVecSlots vecs.length)))
  skip : mode = .linear → ∀ wt tag depth cur pa sa, cur.length ≤ deps.maxWireLen →
    ext.calls 4 5 (mkV4GprSpec 5 4 1
      (peSkipPre heap wt tag depth bufPtrPtr slicePtr dataPtr dq bs cur pa sa deps.skipPhys deps.skipSlots)
      (peSkipPost heap block wt tag depth bufPtrPtr slicePtr dataPtr dq bs cur pa sa deps.skipPhys deps.skipSlots))
  free : mode = .linear → ∀ ptr req pa sa,
    ext.calls 7 6 (mkV4GprSpec 6 3 0
      (peFreePre heap block ptr req pa sa)
      (peFreePost heap pa sa))
  errPush : mode = .linear → ∀ selfPtr boxPtr entry k pa sa,
    ext.calls 10 7 (mkV4GprSpec 7 5 0
      (peErrPushPre heap block selfPtr boxPtr entry k pa sa)
      (peErrPushPost heap block selfPtr boxPtr k pa sa))

private theorem peExtCalls_of_peExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode} {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    PeExtCalls deps bufPtrPtr slicePtr dataPtr dq bs (peExt deps bufPtrPtr slicePtr dataPtr dq bs) where
  dv cur pa sa h1 h2 := Or.inl ⟨rfl, rfl, cur, pa, sa, h1, h2, rfl⟩
  errFrom hlin k i m pa sa := Or.inr <| Or.inl ⟨rfl, rfl, hlin, k, i, m, pa, sa, rfl⟩
  bytes fr wt v o cur pa sa h1 h2 := Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, fr, wt, v, o, cur, pa, sa, h1, h2, rfl⟩
  grow h b vs pa sa h1 h2 := Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, h, b, vs, pa, sa, h1, h2, rfl⟩
  skip hlin wt t d cur pa sa h1 := Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, hlin, wt, t, d, cur, pa, sa, h1, rfl⟩
  free hlin p r pa sa := Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, hlin, p, r, pa, sa, rfl⟩
  errPush hlin s b e k pa sa := Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨rfl, rfl, hlin, s, b, e, k, pa, sa, rfl⟩

/-! ## 4. Clean-Room V5 Block Proofs (Abstract `ext`) -/

section PolynomialEncoderV5

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
  {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
  (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
  (msg : PolynomialEncoder) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
  (ext : arm64V4Arch.EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)

private abbrev pePhysNeed (wt : WireType) : Nat :=
  msgPhysNeedU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepPhys deps.errPhys 1 wt () msg bs 98

private abbrev peSlotsNeed (wt : WireType) : Nat :=
  msgSlotsNeedU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepSlots deps.errSlots 1 wt () msg bs 98

private abbrev PePost (wt : WireType) : List Val → SepProp :=
  fun rets =>
    |==> (midAllocaRes arm64V4Arch.logic spqrMergePolyEnc_l2.allocas ab ∗
      matchGprList 1 rets (peMainPost heap block wt msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
        physAvail slotsAvail (pePhysNeed deps msg bs wt) (peSlotsNeed deps msg bs wt) []))

private abbrev PeWp (wt : WireType) (bid : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (progArch arm64V4Arch .erased peProg ext cfg (fun o _ => onExit o)) .erased ext cfg
    spqrMergePolyEnc_l2 ab (PePost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab wt)
    (PePost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab wt)
    (fun o _ => onExit o) bid args

private theorem wp_pe_7 (wt : WireType) (mErr : PolynomialEncoder)
    (boxPtr : BitVec 64) (pa sa : Nat) (e : DecodeErr)
    (hab0 : (ab 0).toNat + 80 ≤ 2 ^ 64)
    (hmm : mergeMessage PolynomialEncoder.mergeField wt msg bs 98 = .error e)
    (hpa : physAvail - pePhysNeed deps msg bs wt ≤ pa)
    (hsa : slotsAvail - peSlotsNeed deps msg bs wt ≤ sa) :
    (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24 ∗ ptsToUninit (ab 0 + 32#64) 48 ∗
      PolynomialEncoderPBOwn block msgPtr .full mErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
      ProstDecodeErrOwn block boxPtr 1 ∗ heap pa sa) ⊢
    PeWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ext cfg ab wt 7 [.int .w64 boxPtr] := by
  prog_enter; prog_steps
  dsimp only [PePost, matchGprList, peMainPost]
  rw [pe_midAllocaRes_eq, hmm]; dsimp only
  refine Entails.trans ?_ (AtomSep.bupd_intro _)
  rw [pe_uninit_split_80 (ab 0)]
  ipm enter as [h8, h24, h48, hm, hb, hs, hd, herr, hh]
  ipm frame
  ipm goal split
  · exact hab0
  · ipm goal exists mErr, pa, sa
    ipm goal split
    · exact ⟨hpa, hsa⟩
    · ipm frame!

private theorem wp_pe_ok (wt : WireType) (mOk : PolynomialEncoder) (rem : List (BitVec 8))
    (pa sa : Nat) (hab0 : (ab 0).toNat + 80 ≤ 2 ^ 64)
    (hmm : mergeMessage PolynomialEncoder.mergeField wt msg bs 98 = .ok (mOk, rem))
    (hpa : physAvail - pePhysNeed deps msg bs wt ≤ pa)
    (hsa : slotsAvail - peSlotsNeed deps msg bs wt ≤ sa) :
    (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24 ∗ ptsToUninit (ab 0 + 32#64) 48 ∗
      PolynomialEncoderPBOwn block msgPtr .full mOk ∗
      ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - rem.length)) rem ∗
      ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    PeWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ext cfg ab wt 35 [] := by
  prog_enter; prog_steps
  dsimp only [PePost, matchGprList, peMainPost]
  rw [pe_midAllocaRes_eq, hmm]; dsimp only
  refine Entails.trans ?_ (AtomSep.bupd_intro _)
  rw [pe_uninit_split_80 (ab 0)]
  ipm enter as [h8, h24, h48, hm, hbuf, hd, hh]
  ipm frame
  ipm goal split
  · exact hab0
  · ipm goal exists pa, sa
    ipm goal split
    · exact ⟨rfl, hpa, hsa⟩
    · ipm frame!

private theorem wp_pe_6 (hext : PeExtCalls deps bufPtrPtr slicePtr dataPtr dq bs ext)
    (hlin : mode = .linear) (wt : WireType) (mErr : PolynomialEncoder)
    (k : Nat) (hk : k < 11) (tailBs : List (BitVec 8)) (ht : tailBs.length ≤ 40)
    (pa sa : Nat) (e : DecodeErr) (hab0 : (ab 0).toNat + 80 ≤ 2 ^ 64)
    (hmm : mergeMessage PolynomialEncoder.mergeField wt msg bs 98 = .error e)
    (hp_e : deps.errPhys ≤ pa) (hs_e : deps.errSlots ≤ sa)
    (hpa' : physAvail - pePhysNeed deps msg bs wt ≤ pa - deps.errPhys)
    (hsa' : slotsAvail - peSlotsNeed deps msg bs wt ≤ sa - deps.errSlots)
    (Pcur : SepProp) (hcur : Pcur ⊢ |==> (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16)) :
    (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24 ∗
      ptsTo (ab 0 + 32#64) .full (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k)) ∗
      ptsTo (ab 0 + 40#64) .full tailBs ∗
      ptsToUninit (ab 0 + BitVec.ofNat 64 (32 + (8 + tailBs.length))) (40 - tailBs.length) ∗
      PolynomialEncoderPBOwn block msgPtr .full mErr ∗
      Pcur ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    PeWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ext cfg ab wt 6 [] := by
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hab32 : (ab 0 + 32#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (32#64).toNat = 32 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  let init := leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) ++ tailBs
  have hkt := pe_errKind_tail_ok k hk tailBs ht
  have hinit_len : init.length = 8 + tailBs.length := by
    dsimp only [init]; rw [List.length_append, length_leBytes64]
  have hrem_addr : (ab 0 + 32#64) + BitVec.ofNat 64 init.length =
      ab 0 + BitVec.ofNat 64 (32 + (8 + tailBs.length)) := by
    rw [hinit_len, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
  have hrem_len : 48 - init.length = 40 - tailBs.length := by omega
  have hjoin : (ptsTo (ab 0 + 32#64) .full (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k)) ∗
      ptsTo (ab 0 + 40#64) .full tailBs) ⊢ ptsTo (ab 0 + 32#64) .full init := by
    have h := @ptsTo_append (ab 0 + 32#64) .full
      (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k)) tailBs (by rw [length_leBytes64]; omega)
    rw [length_leBytes64, show (ab 0 + 32#64) + BitVec.ofNat 64 8 = ab 0 + 40#64 from pe_bv64_add32_8 (ab 0)] at h
    exact Entails.of_eq h.symm
  prog_enter; prog_pure_n 1
  refine wpProgOps_call_ext_gpr1_bupd
    (F := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24 ∗
      PolynomialEncoderPBOwn block msgPtr .full mErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs)
    (xs := [ab 0 + 32#64]) rfl (hext.errFrom hlin (ab 0 + 32#64) init 1 pa sa) rfl rfl ?_ ?_
  · dsimp only [peErrFromPre]
    rw [hrem_addr, hrem_len]
    ipm enter as [h8, h24, hk0, htail, hrem, hm, hpc, hd, hh]
    ipm update [hb, hs] consuming hpc by hcur
    ipm have hinit consuming [hk0, htail] by hjoin
    ipm update intro
    ipm frame!
    exact ⟨by omega, hkt.1, hkt.2.1, hkt.2.2, by omega, by omega⟩
  · intro retFrom
    dsimp only [peErrFromPost]
    prog_pure_n 2; prog_term; prog_term
    refine Entails.trans (by sep_perm) (wp_pe_7 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
      physAvail slotsAvail ext cfg ab wt mErr retFrom
      (pa - prostErrStepPhys) (sa - prostErrStepSlots) e hab0 hmm (by omega) (by omega))

private theorem wp_pe_4 (hext : PeExtCalls deps bufPtrPtr slicePtr dataPtr dq bs ext)
    (hlin : mode = .linear) (wt : WireType) (mErr : PolynomialEncoder)
    (k : Nat) (hk : k < 11) (tailBs : List (BitVec 8)) (ht : tailBs.length ≤ 40)
    (pa sa : Nat) (e : DecodeErr) (hab0 : (ab 0).toNat + 80 ≤ 2 ^ 64)
    (hmm : mergeMessage PolynomialEncoder.mergeField wt msg bs 98 = .error e)
    (hp_e : deps.errPhys ≤ pa) (hs_e : deps.errSlots ≤ sa)
    (hpa' : physAvail - pePhysNeed deps msg bs wt ≤ pa - deps.errPhys)
    (hsa' : slotsAvail - peSlotsNeed deps msg bs wt ≤ sa - deps.errSlots)
    (Pcur : SepProp) (hcur : Pcur ⊢ |==> (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16)) :
    (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24 ∗ ptsToUninit (ab 0 + 32#64) 8 ∗
      ptsTo (ab 0 + 40#64) .full tailBs ∗
      ptsToUninit (ab 0 + BitVec.ofNat 64 (32 + (8 + tailBs.length))) (40 - tailBs.length) ∗
      PolynomialEncoderPBOwn block msgPtr .full mErr ∗
      Pcur ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    PeWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ext cfg ab
      wt 4 [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 k)] := by
  prog_enter; prog_pure_n 1; prog_store; prog_term; prog_term
  refine Entails.trans (by sep_perm) (wp_pe_6 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
    physAvail slotsAvail ext cfg ab hext hlin wt mErr k hk tailBs ht pa sa e hab0 hmm hp_e hs_e hpa' hsa' Pcur hcur)

private theorem pe_condBr_true {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop} {bid : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {cVar : ProofLib.V4.VarId} {tb eb : BlockId}
    {tArgs eArgs : List ProofLib.V4.VarId} {env : List Val} {P : SepProp}
    (hTrue : (ProofLib.V4.envGet env cVar).asBool = true)
    (h : P ⊢ jump tb (ProofLib.V4.envGetList env tArgs)) :
    P ⊢ ProofLib.V4.wpTerm (progArch arm64V4Arch .erased peProg envCtx cfg (fun o _ => onExit o))
      .erased envCtx bid jump post tailPost (.condBr cVar tb tArgs eb eArgs) env :=
  ProofLib.V4.Tactics.wpTerm_condBr_true_erased (A := progArch arm64V4Arch .erased peProg envCtx cfg (fun o _ => onExit o)) hTrue h

private theorem pe_condBr_false {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop} {bid : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {cVar : ProofLib.V4.VarId} {tb eb : BlockId}
    {tArgs eArgs : List ProofLib.V4.VarId} {env : List Val} {P : SepProp}
    (hFalse : (ProofLib.V4.envGet env cVar).asBool = false)
    (h : P ⊢ jump eb (ProofLib.V4.envGetList env eArgs)) :
    P ⊢ ProofLib.V4.wpTerm (progArch arm64V4Arch .erased peProg envCtx cfg (fun o _ => onExit o))
      .erased envCtx bid jump post tailPost (.condBr cVar tb tArgs eb eArgs) env :=
  ProofLib.V4.Tactics.wpTerm_condBr_false_erased (A := progArch arm64V4Arch .erased peProg envCtx cfg (fun o _ => onExit o)) hFalse h

private theorem pe_condBr_split {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop} {bid : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {cVar : ProofLib.V4.VarId} {tb eb : BlockId}
    {tArgs eArgs : List ProofLib.V4.VarId} {env : List Val} {P : SepProp}
    (ht : (ProofLib.V4.envGet env cVar).asBool = true → P ⊢ jump tb (ProofLib.V4.envGetList env tArgs))
    (hf : (ProofLib.V4.envGet env cVar).asBool = false → P ⊢ jump eb (ProofLib.V4.envGetList env eArgs)) :
    P ⊢ ProofLib.V4.wpTerm (progArch arm64V4Arch .erased peProg envCtx cfg (fun o _ => onExit o))
      .erased envCtx bid jump post tailPost (.condBr cVar tb tArgs eb eArgs) env := by
  cases hc : (ProofLib.V4.envGet env cVar).asBool
  · exact pe_condBr_false hc (hf hc)
  · exact pe_condBr_true hc (ht hc)

private theorem wp_pe_push_err (hext : PeExtCalls deps bufPtrPtr slicePtr dataPtr dq bs ext)
    (hlin : mode = .linear) (blkId : BlockId) (hblk : blkId = 41 ∨ blkId = 46 ∨ blkId = 49)
    (mErr : PolynomialEncoder) (boxPtr : BitVec 64) (pa sa : Nat) (e : DecodeErr)
    (hab0 : (ab 0).toNat + 80 ≤ 2 ^ 64)
    (hmm : mergeMessage PolynomialEncoder.mergeField .lengthDelimited msg bs 98 = .error e)
    (hp_s : prostErrStepPhys ≤ pa) (hs_s : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - pePhysNeed deps msg bs .lengthDelimited ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - peSlotsNeed deps msg bs .lengthDelimited ≤ sa - prostErrStepSlots)
    (P24 : SepProp) (h24 : P24 ⊢ |==> ptsToUninit (ab 0 + 8#64) 24) :
    (ptsToUninit (ab 0) 8 ∗ P24 ∗ ptsToUninit (ab 0 + 32#64) 48 ∗
      PolynomialEncoderPBOwn block msgPtr .full mErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
      ProstDecodeErrOwn block boxPtr 0 ∗ heap pa sa) ⊢
    PeWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ext cfg ab
      .lengthDelimited blkId [.int .w64 boxPtr] := by
  rw [pe_uninit_48_split_8 (ab 0 + 32#64), pe_bv64_add32_8 (ab 0)]
  have hcall51 : ∀ (msgStr msgLen fldStr fldLen : BitVec 64),
      (ptsTo (ab 0 + 32#64) .full (leBytes64 boxPtr) ∗
        ptsToUninit (ab 0) 8 ∗ P24 ∗
        ptsToUninit (ab 0 + 40#64) 40 ∗ PolynomialEncoderPBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block boxPtr 0 ∗ heap pa sa) ⊢
      ProofLib.V4.wpOps (progArch arm64V4Arch .erased peProg ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o)
        [.call 10 7 [4, 3, 2, 1, 0], .pure (.allocaAddr 0 32) [], .load .w64 0]
        [.int .w64 fldLen, .int .w64 fldStr, .int .w64 msgLen, .int .w64 msgStr, .int .w64 (ab 0 + 32#64)]
        (fun env' => ProofLib.V4.wpTerm (progArch arm64V4Arch .erased peProg ext cfg (fun o _ => onExit o)) .erased ext 51
          (PeWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ext cfg ab .lengthDelimited)
          (PePost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab .lengthDelimited)
          (PePost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab .lengthDelimited)
          (.br 7 [0]) env') := by
    intro msgStr msgLen fldStr fldLen
    let entry : ProstStackEntry := ⟨msgStr, msgLen, fldStr, fldLen⟩
    refine wpProgOps_call_ext_gpr0
      (F := ptsToUninit (ab 0) 8 ∗ P24 ∗
        ptsToUninit (ab 0 + 40#64) 40 ∗ PolynomialEncoderPBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs)
      (xs := [ab 0 + 32#64, msgStr, msgLen, fldStr, fldLen]) rfl
      (hext.errPush hlin (ab 0 + 32#64) boxPtr entry 0 pa sa) rfl rfl ?_ ?_
    · dsimp only [peErrPushPre, entry]
      ipm enter as [hbox, h8, hp24, h40, hm, hb, hs, hd, herr, hh]
      ipm frame!
    · dsimp only [peErrPushPost]
      ipm enter as [⟨pa', sa', [pure hpe, hbox, herr, hh]⟩, [h8, hp24, h40, hm, hb, hs, hd]]
      ipm exit
      prog_steps
      dsimp only [PePost, matchGprList, peMainPost]
      rw [pe_midAllocaRes_eq, hmm]; dsimp only
      have hrecl : (ptsToU64 (ab 0 + 32#64) .full boxPtr ∗ ptsToUninit (ab 0 + 40#64) 40) ⊢
          |==> ptsToUninit (ab 0 + 32#64) 48 := by
        rw [← pe_bv64_add32_8 (ab 0)]; exact pe_reclaim_u64_40 (ab 0 + 32#64) boxPtr
      rw [pe_uninit_split_80 (ab 0)]
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU64 (ab 0 + 32#64) .full boxPtr ∗ ptsToUninit (ab 0 + 40#64) 40) ∗
        (ptsToUninit (ab 0) 8 ∗ P24 ∗ PolynomialEncoderPBOwn block msgPtr .full mErr ∗
         ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
         ProstDecodeErrOwn block boxPtr 1 ∗ heap pa' sa')) ?_
      ipm enter as [[hbox, h40], [h8, hp24, hm, hb, hs, hd, herr, hh]]
      ipm update h48 consuming [hbox, h40] by hrecl
      ipm update hu24 consuming hp24 by h24
      ipm update intro
      ipm frame
      ipm goal split
      · exact hab0
      · ipm goal exists mErr, pa', sa'
        ipm goal split
        · exact ⟨by omega, by omega⟩
        · ipm frame!
  rcases hblk with rfl | rfl | rfl <;> (
    prog_enter; prog_steps
    exact Entails.trans (by sep_perm) (hcall51 _ _ _ _))

private theorem wp_pe_dealloc_err (hext : PeExtCalls deps bufPtrPtr slicePtr dataPtr dq bs ext)
    (hlin : mode = .linear) (isPts : Bool) (mErr : PolynomialEncoder)
    (boxPtr : BitVec 64) (pa sa : Nat) (e : DecodeErr)
    (hab0 : (ab 0).toNat + 80 ≤ 2 ^ 64)
    (hmm : mergeMessage PolynomialEncoder.mergeField .lengthDelimited msg bs 98 = .error e)
    (hp_s : prostErrStepPhys ≤ pa) (hs_s : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - pePhysNeed deps msg bs .lengthDelimited ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - peSlotsNeed deps msg bs .lengthDelimited ≤ sa - prostErrStepSlots) :
    (ptsToUninit (ab 0) 8 ∗ SpqrByteVecOwn block (ab 0 + 8#64) .full [] ∗
      ptsToUninit (ab 0 + 32#64) 48 ∗ PolynomialEncoderPBOwn block msgPtr .full mErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
      ProstDecodeErrOwn block boxPtr 0 ∗ heap pa sa) ⊢
    PeWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ext cfg ab
      .lengthDelimited (if isPts then 47 else 44) [.int .w64 boxPtr] := by
  ipm enter as [h8, hsc, h48, hm, hb, hs, hd, herr, hh]
  ipm have ⟨cap, scPtr, [pure hsc_p, hcap, hptr, hlen, hbody]⟩ consuming hsc by spqrByteVecOwn_empty_unpack block (ab 0)
  rcases hsc_p with ⟨hab24, hcap63, hsc_nz⟩
  ipm exit
  by_cases hcap0 : cap = 0
  · subst hcap0; simp only [↓reduceIte]
    cases isPts <;> (
      simp only [Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_pure_n 1; prog_load; prog_pure_n 2; prog_term
      refine pe_condBr_true rfl ?_
      simp only [ProofLib.V4.Tactics.envGetList_cons, ProofLib.V4.Tactics.envGetList_nil, ProofLib.V4.Tactics.envGet_zero, ProofLib.V4.Tactics.envGet_succ]
      exact Entails.trans (by sep_perm) (wp_pe_push_err deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
        physAvail slotsAvail ext cfg ab hext hlin _ (by decide) mErr boxPtr pa sa e hab0 hmm hp_s hs_s hpa' hsa'
        (P24 := ptsToU64 (ab 0 + 8#64) .full 0#64 ∗ ptsToU64 (ab 0 + 16#64) .full scPtr ∗ ptsToU64 (ab 0 + 24#64) .full 0#64)
        (h24 := scratch24_hdr_to_uninit (ab 0) 0#64 scPtr 0#64 hab24)))
  · simp only [hcap0, ↓reduceIte]
    have hcap_bv_ne : (BitVec.ofNat 64 cap == 0#64) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h; apply hcap0
      have hto := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hto; exact hto
    cases isPts <;> (
      simp only [Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_pure_n 1; prog_load; prog_pure_n 2; prog_term
      refine pe_condBr_false (by simpa using hcap_bv_ne) ?_
      simp only [ProofLib.V4.Tactics.envGetList_cons, ProofLib.V4.Tactics.envGetList_nil,
        ProofLib.V4.Tactics.envGet_zero, ProofLib.V4.Tactics.envGet_succ]
      prog_enter; prog_pure_n 1; prog_load; prog_pure_n 6
      refine wpProgOps_call_ext_gpr0
        (F := ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (ab 0 + 16#64) .full scPtr ∗ ptsToU64 (ab 0 + 24#64) .full 0#64 ∗
          ptsToUninit (ab 0 + 32#64) 48 ∗ PolynomialEncoderPBOwn block msgPtr .full mErr ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
          ProstDecodeErrOwn block boxPtr 0)
        (xs := [scPtr, BitVec.ofNat 64 cap, 1#64]) rfl (hext.free hlin scPtr cap pa sa) rfl rfl ?_ ?_
      · dsimp only [peFreePre]
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToUninit scPtr cap ∗ block scPtr cap ∗ heap pa sa) ∗
          (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 cap) ∗
           ptsToU64 (ab 0 + 16#64) .full scPtr ∗ ptsToU64 (ab 0 + 24#64) .full 0#64 ∗
           ptsToUninit (ab 0 + 32#64) 48 ∗ PolynomialEncoderPBOwn block msgPtr .full mErr ∗
           ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
           ProstDecodeErrOwn block boxPtr 0)) ?_
        ipm enter as [[hbu, hblk, hh], hF]
        ipm frame!
      · dsimp only [peFreePost]
        prog_pure_n 2; prog_term; prog_term
        exact Entails.trans (by sep_perm) (wp_pe_push_err deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
          physAvail slotsAvail ext cfg ab hext hlin _ (by decide) mErr boxPtr pa sa e hab0 hmm hp_s hs_s hpa' hsa'
          (P24 := ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ab 0 + 16#64) .full scPtr ∗ ptsToU64 (ab 0 + 24#64) .full 0#64)
          (h24 := scratch24_hdr_to_uninit (ab 0) (BitVec.ofNat 64 cap) scPtr 0#64 hab24)))

private theorem wp_pe_wt_err (hext : PeExtCalls deps bufPtrPtr slicePtr dataPtr dq bs ext)
    (hlin : mode = .linear) (blkId : BlockId) (hblk : blkId = 40 ∨ blkId = 42 ∨ blkId = 43)
    (mErr : PolynomialEncoder) (wtRaw : BitVec 64) (rest : List (BitVec 8))
    (pa sa : Nat) (e : DecodeErr) (hab0 : (ab 0).toNat + 80 ≤ 2 ^ 64)
    (hmm : mergeMessage PolynomialEncoder.mergeField .lengthDelimited msg bs 98 = .error e)
    (hp_e : deps.errPhys + prostErrStepPhys ≤ pa) (hs_e : deps.errSlots + prostErrStepSlots ≤ sa)
    (hpa' : physAvail - pePhysNeed deps msg bs .lengthDelimited ≤ pa - deps.errPhys - prostErrStepPhys)
    (hsa' : slotsAvail - peSlotsNeed deps msg bs .lengthDelimited ≤ sa - deps.errSlots - prostErrStepSlots) :
    (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24 ∗ ptsToUninit (ab 0 + 32#64) 48 ∗
      PolynomialEncoderPBOwn block msgPtr .full mErr ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    PeWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ext cfg ab
      .lengthDelimited blkId [.int .w64 wtRaw] := by
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hab32 : (ab 0 + 32#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (32#64).toNat = 32 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  rw [pe_uninit_48_for_err10 (ab 0 + 32#64), pe_bv64_add32_8, pe_bv64_add32_9, pe_bv64_add32_10]
  have hcallFrom : ∀ (expB : BitVec 8) (nextBlk : BlockId) (hnext : nextBlk = 41 ∨ nextBlk = 46 ∨ nextBlk = 49),
      (ptsTo (ab 0 + 32#64) .full (leBytes64 0x8000000000000006#64) ∗
        ptsTo (ab 0 + 40#64) .full [wtRaw.truncate 8] ∗
        ptsTo (ab 0 + 41#64) .full [expB] ∗
        ptsToUninit (ab 0 + 42#64) 38 ∗
        ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24 ∗
        PolynomialEncoderPBOwn block msgPtr .full mErr ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
      ProofLib.V4.wpOps (progArch arm64V4Arch .erased peProg ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o)
        (if nextBlk = 41 then [.call 1 2 [6], .pure (.const .w64 0#64) [], .pure (.bin .or .w64) [0, 1]] else [.call 1 2 [3]])
        (if nextBlk = 41 then
          [.int .w64 (ab 0 + 32#64), .int .w8 0#8, .int .w64 0#64, .int .w64 (ab 0 + 41#64),
           .int .w64 0x8000000000000006#64, .int .w64 0x8000#64, .int .w64 (ab 0 + 32#64),
           .int .w8 (wtRaw.truncate 8), .int .w64 (ab 0 + 40#64), .int .w64 6#64, .int .w64 wtRaw]
         else
          [.int .w64 (ab 0 + 32#64), .int .w8 2#8, .int .w64 (ab 0 + 41#64), .int .w64 (ab 0 + 32#64),
           .int .w64 0x8000000000000006#64, .int .w64 0x8000#64, .int .w64 2#64, .int .w32 2#32,
           .int .w8 (wtRaw.truncate 8), .int .w64 (ab 0 + 40#64), .int .w64 6#64, .int .w64 wtRaw])
        (fun env' => ProofLib.V4.wpTerm (progArch arm64V4Arch .erased peProg ext cfg (fun o _ => onExit o)) .erased ext
          (if nextBlk = 41 then 40 else if nextBlk = 49 then 42 else 43)
          (PeWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ext cfg ab .lengthDelimited)
          (PePost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab .lengthDelimited)
          (PePost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab .lengthDelimited)
          (.br nextBlk [0]) env') := by
    intro expB nextBlk hnext
    let tail2 : List (BitVec 8) := [wtRaw.truncate 8, expB]
    let init := leBytes64 0x8000000000000006#64 ++ tail2
    have hkt := pe_errKind_tail_ok 6 (by decide) tail2 (by simp [tail2])
    have hjoin2 : (ptsTo (ab 0 + 40#64) .full [wtRaw.truncate 8] ∗ ptsTo (ab 0 + 41#64) .full [expB]) ⊢
        ptsTo (ab 0 + 40#64) .full tail2 := by
      have h := pe_join2_b8 (ab 0 + 32#64) (wtRaw.truncate 8) expB
      rw [pe_bv64_add32_8, pe_bv64_add32_9] at h; exact h
    have hjoin : (ptsTo (ab 0 + 32#64) .full (leBytes64 0x8000000000000006#64) ∗
        ptsTo (ab 0 + 40#64) .full tail2) ⊢ ptsTo (ab 0 + 32#64) .full init := by
      have h := @ptsTo_append (ab 0 + 32#64) .full (leBytes64 0x8000000000000006#64) tail2 (by simp [tail2])
      rw [length_leBytes64, show (ab 0 + 32#64) + BitVec.ofNat 64 8 = ab 0 + 40#64 from pe_bv64_add32_8 (ab 0)] at h
      exact Entails.of_eq h.symm
    rcases hnext with rfl | rfl | rfl <;> (
      simp only [↓reduceIte, show (46 : BlockId) ≠ 41 by decide, show (49 : BlockId) ≠ 41 by decide,
        show (46 : BlockId) ≠ 49 by decide]
      refine wpProgOps_call_ext_gpr1_bupd
        (F := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24 ∗
          PolynomialEncoderPBOwn block msgPtr .full mErr ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs)
        (xs := [ab 0 + 32#64]) rfl (hext.errFrom hlin (ab 0 + 32#64) init 0 pa sa) rfl rfl ?_ ?_
      · dsimp only [peErrFromPre]
        have hlen : init.length = 10 := by simp [init, tail2]
        rw [hlen, show (ab 0 + 32#64) + BitVec.ofNat 64 10 = ab 0 + 42#64 from pe_bv64_add32_10 (ab 0)]
        ipm enter as [hk0, hb0, hb1, h38, h8, h24, hm, hcur, hd, hh]
        ipm update [hbp, hsp] consuming hcur by prostSubCursorOwn_forget_slice bufPtrPtr slicePtr dataPtr bs rest
        ipm have ht2 consuming [hb0, hb1] by hjoin2
        ipm have hinit consuming [hk0, ht2] by hjoin
        ipm update intro
        ipm frame!
        exact ⟨by omega, hkt.2.2, by omega, by omega⟩
      · intro retF
        dsimp only [peErrFromPost]
        try prog_pure_n 2
        prog_term; prog_term
        refine Entails.trans (by sep_perm) (wp_pe_push_err deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
          physAvail slotsAvail ext cfg ab hext hlin _ (by decide) mErr retF
          (pa - prostErrStepPhys) (sa - prostErrStepSlots) e hab0 hmm (by omega) (by omega) (by omega) (by omega)
          _ (AtomSep.bupd_intro _)))
  rcases hblk with rfl | rfl | rfl
  · prog_enter; prog_pure_n 3; prog_store; prog_pure_n 6; prog_store; prog_pure_n 1; prog_store
    simp only [ProofLib.V4.Tactics.val_encodeLE_w64, ProofLib.V4.Tactics.val_encodeLE_w8]
    exact Entails.trans (by sep_perm) (hcallFrom 0#8 41 (Or.inl rfl))
  · prog_enter; prog_pure_n 3; prog_store; prog_pure_n 7; prog_store; prog_pure_n 1; prog_store
    simp only [ProofLib.V4.Tactics.val_encodeLE_w64, ProofLib.V4.Tactics.val_encodeLE_w8]
    exact Entails.trans (by sep_perm) (hcallFrom 2#8 49 (Or.inr (Or.inr rfl)))
  · prog_enter; prog_pure_n 3; prog_store; prog_pure_n 7; prog_store; prog_pure_n 1; prog_store
    simp only [ProofLib.V4.Tactics.val_encodeLE_w64, ProofLib.V4.Tactics.val_encodeLE_w8]
    exact Entails.trans (by sep_perm) (hcallFrom 2#8 46 (Or.inr (Or.inl rfl)))

private theorem polyEncFlexOwn_focus (isPts : Bool) (exact : Bool) (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (m : PolynomialEncoder) :
    PolyEncFlexOwn exact block p m ⊢
      ∃ₛ pad : List (BitVec 8), ⌜p.toNat + 56 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
        MaybeExactNestedByteVecOwn exact block (if isPts then p else p + 0x18#64) (if isPts then m.pts else m.polys) ∗
        MaybeExactNestedByteVecOwn exact block (if isPts then p + 0x18#64 else p) (if isPts then m.polys else m.pts) ∗
        ptsToU32 (p + 0x30#64) .full m.idx ∗ ptsTo (p + 0x34#64) .full pad := by
  cases isPts <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · ipm enter as h
    ipm have ⟨pad, [pure hb, h1, h2, h3, h4]⟩ consuming h by polyEncFlexOwn_unpack exact block p m
    ipm goal exists pad
    ipm goal split
    · exact hb
    · ipm frame!
  · exact polyEncFlexOwn_unpack exact block p m

private theorem polyEncFlexOwn_refold (isPts : Bool) (exact : Bool) (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (m : PolynomialEncoder) (nb : List (BitVec 8)) (pad : List (BitVec 8))
    (hb : p.toNat + 56 ≤ 2 ^ 64 ∧ pad.length = 4) :
    (MaybeExactNestedByteVecOwn exact block (if isPts then p else p + 0x18#64)
        ((if isPts then m.pts else m.polys) ++ [nb]) ∗
      MaybeExactNestedByteVecOwn exact block (if isPts then p + 0x18#64 else p)
        (if isPts then m.polys else m.pts) ∗
      ptsToU32 (p + 0x30#64) .full m.idx ∗ ptsTo (p + 0x34#64) .full pad) ⊢
    PolyEncFlexOwn exact block p
      (if isPts then { m with pts := m.pts ++ [nb] } else { m with polys := m.polys ++ [nb] }) := by
  cases isPts <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> (
    ipm enter as [h1, h2, h3, h4]
    unfold PolyEncFlexOwn; dsimp only [pbToProtoPolyEncoder]
    ipm goal exists pad
    ipm goal split
    · exact hb
    · ipm frame!)

private theorem wp_pe_u32_arm (hext : PeExtCalls deps bufPtrPtr slicePtr dataPtr dq bs ext)
    (rest0 : List (BitVec 8)) (len : BitVec 64)
    (hab0 : (ab 0).toNat + 80 ≤ 2 ^ 64) (hbs_max : bs.length ≤ deps.maxWireLen)
    (hdv0 : decodeVarint bs = .ok (len, rest0)) (hr0_le : rest0.length ≤ bs.length)
    (hlen_le : len.toNat ≤ rest0.length) (curM : PolynomialEncoder)
    (cur rest : List (BitVec 8)) (keyVal : BitVec 64) (wt_f : WireType) (curPhys curSlots : Nat)
    (hcur_le : cur.length ≤ rest0.length)
    (hpts_cur : curM.pts.length + cur.length ≤ deps.maxVecCap)
    (hpolys_cur : curM.polys.length + cur.length ≤ deps.maxVecCap)
    (hgt : rest0.length - len.toNat < cur.length) (hlt_dv : rest.length < cur.length)
    (hwt_lt : (keyVal &&& 7#64).toNat < 6)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey cur = .ok ((1#32, wt_f), rest))
    (hloop_eq : mergeLoopBin PolynomialEncoder.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 97 =
      mergeLoopBin PolynomialEncoder.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 97)
    (hb : LoopBudgetU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail () msg bs 98 () curM cur (rest0.length - len.toNat) 97 curPhys curSlots)
    (hih : ∀ (m' : PolynomialEncoder) (c' : List (BitVec 8)) (p' s' : Nat),
      c'.length < cur.length → c'.length ≤ rest0.length →
      m'.pts.length + c'.length ≤ deps.maxVecCap → m'.polys.length + c'.length ≤ deps.maxVecCap →
      mergeLoopBin PolynomialEncoder.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 97 =
        mergeLoopBin PolynomialEncoder.mergeField (c'.length - (rest0.length - len.toNat)) m' c' (rest0.length - len.toNat) 97 →
      LoopBudgetU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail () msg bs 98 () m' c' (rest0.length - len.toNat) 97 p' s' →
      (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24 ∗ ptsToUninit (ab 0 + 32#64) 48 ∗
        PolyEncFlexOwn (mode == .canon) block msgPtr m' ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs c' ∗ ptsTo dataPtr dq bs ∗ heap p' s') ⊢
      PeWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ext cfg ab
        .lengthDelimited 9 [.int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr,
          .int .w64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .int .w64 1#64, .int .w64 24#64]) :
    (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24 ∗ ptsToUninit (ab 0 + 32#64) 48 ∗
      PolyEncFlexOwn (mode == .canon) block msgPtr curM ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
    PeWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ext cfg ab
      .lengthDelimited 27
      [.int .w64 (keyVal &&& 7#64), .int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr,
        .int .w64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .int .w64 1#64, .int .w64 24#64] := by
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  prog_enter; prog_pure_n 2; prog_term
  refine pe_condBr_split ?_ ?_ <;> (
    intro hwt_br
    simp only [ProofLib.V4.Tactics.envGetList_cons, ProofLib.V4.Tactics.envGetList_nil,
      ProofLib.V4.Tactics.envGet_zero, ProofLib.V4.Tactics.envGet_succ, ProofLib.V4.Val.asBool] at hwt_br ⊢)
  · have hwt_ne0 := pe_wt_ne0 hwt_lt hwt_tr8 (by simpa using hwt_br)
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field protoPrefixStep_polynomialEncoder_mergeField
      hdv0 hlen_le hgt hdk (show PolynomialEncoder.mergeField curM 1#32 wt_f rest 97 = .error (.unexpectedWireType .varint wt_f) by
        simp [PolynomialEncoder.mergeField, mergeUint32, checkWireType, Bind.bind, Except.bind, Ne.symm hwt_ne0]) hloop_eq hb
    subst hlin
    ipm enter as [h8, h24, h48, hmsg, hcur, hd, hh]
    ipm have hm_own consuming hmsg by polyEncFlexOwn_to_own false block msgPtr curM
    ipm exit
    refine Entails.trans (by sep_perm) (wp_pe_wt_err deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
      physAvail slotsAvail ext cfg ab hext rfl 40 (Or.inl rfl) curM (keyVal &&& 7#64) rest
      curPhys curSlots e hab0 hmm (by omega) (by omega)
      (by dsimp only [pePhysNeed]; omega) (by dsimp only [peSlotsNeed]; omega))
  · have hwt0 := pe_wt_eq0 hwt_lt hwt_tr8 (by simpa using hwt_br); subst hwt0
    have ⟨hdv_p, hdv_s⟩ := loopBudgetU_varint_le deps hgt hb
    have hdv_can : mode = .linear ∨ ∃ v r, decodeVarint rest = .ok (v, r) := by
      cases mode with
      | linear => exact Or.inl rfl
      | canon =>
        obtain ⟨_, _, _, _, _, _, hmf_ok, _, _⟩ := loopU_step_canon_info hgt hdk hb
        rcases hdv : decodeVarint rest with _ | ⟨v, r⟩
        · simp [PolynomialEncoder.mergeField, mergeUint32, checkWireType, Bind.bind, Except.bind, hdv] at hmf_ok
        · exact Or.inr ⟨v, r, rfl⟩
    prog_enter; prog_pure_n 2
    refine wpProgOps_call_ext_gpr2
      (F := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24 ∗ ptsToUninit (ab 0 + 32#64) 48 ∗
        PolyEncFlexOwn (mode == .canon) block msgPtr curM)
      (xs := [bufPtrPtr]) rfl (hext.dv rest curPhys curSlots (by omega) hdv_can) rfl rfl ?_ ?_
    · dsimp only [peDvPre]
      ipm enter as [h8, h24, h48, hmsg, hcur, hd, hh]
      ipm frame!
    · intro ret0 ret1
      dsimp only [peDvPost]
      rcases hdv_v : decodeVarint rest with edv | ⟨v, rest'⟩
      · ipm enter as [⟨pa', sa', [pure hpe, hb', hs', hd', herr, hh']⟩, [h8, h24, h48, hmsg]]
        rcases hpe with ⟨hret_dv, hpa_dv, hsa_dv⟩
        ipm have [pure hne0, herr] consuming herr by pe_err_ptr_ne_zero
        obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field protoPrefixStep_polynomialEncoder_mergeField
          hdv0 hlen_le hgt hdk (show PolynomialEncoder.mergeField curM 1#32 .varint rest 97 = .error edv by
            simp [PolynomialEncoder.mergeField, mergeUint32, checkWireType, Bind.bind, Except.bind, hdv_v]) hloop_eq hb
        subst hlin
        ipm have hm_own consuming hmsg by polyEncFlexOwn_to_own false block msgPtr curM
        ipm exit
        prog_pure_n 6; prog_term
        refine pe_condBr_false (by simp [hret_dv]) ?_
        simp only [ProofLib.V4.Tactics.envGetList_cons, ProofLib.V4.Tactics.envGetList_nil, ProofLib.V4.Tactics.envGet_zero, ProofLib.V4.Tactics.envGet_succ]
        prog_enter; prog_pure_n 2; prog_term
        refine pe_condBr_true (by simpa using hne0) ?_
        simp only [ProofLib.V4.Tactics.envGetList_cons, ProofLib.V4.Tactics.envGetList_nil, ProofLib.V4.Tactics.envGet_zero, ProofLib.V4.Tactics.envGet_succ]
        refine Entails.trans (by sep_perm) (wp_pe_push_err deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
          physAvail slotsAvail ext cfg ab hext rfl 41 (Or.inl rfl) curM ret1 pa' sa' e hab0 hmm
          (by omega) (by omega) (by dsimp only [pePhysNeed]; omega) (by dsimp only [peSlotsNeed]; omega) _ (AtomSep.bupd_intro _))
      · ipm enter as [[pure hpok, hcur', hd', hh'], [h8, h24, h48, hmsg]]
        have ⟨hlt_v, _⟩ := decodeVarint_suffix hdv_v
        have ⟨hloop', hb'⟩ := loopU_ok_of_field protoPrefixStep_polynomialEncoder_mergeField hgt hdk
          (show PolynomialEncoder.mergeField curM 1#32 .varint rest 97 = .ok ({ curM with idx := v.truncate 32 }, rest') by
            simp [PolynomialEncoder.mergeField, mergeUint32, checkWireType, Bind.bind, Except.bind, hdv_v])
          (costP := 0) (costS := 0) (nextF := ())
          (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩) (fun _ => by simp [polyEncStepCanon])
          (Nat.le_refl _) (Nat.le_refl _) hloop_eq hb
        ipm have ⟨pad, [pure hbp, hpts, hpolys, hidx, hpad]⟩ consuming hmsg by
          polyEncFlexOwn_unpack (mode == .canon) block msgPtr curM
        ipm exit
        prog_pure_n 6; prog_term
        refine pe_condBr_true (by simp [hpok.1]) ?_
        simp only [ProofLib.V4.Tactics.envGetList_cons, ProofLib.V4.Tactics.envGetList_nil, ProofLib.V4.Tactics.envGet_zero, ProofLib.V4.Tactics.envGet_succ]
        rw [hpok.2]
        prog_enter; prog_pure_n 3; prog_store; prog_term; prog_term
        simp only [ProofLib.V4.Tactics.val_encodeLE_w32]
        refine Entails.trans ?_ (hih { curM with idx := v.truncate 32 } rest' curPhys curSlots
          (by omega) (by omega) (by dsimp only; omega) (by dsimp only; omega) hloop' hb')
        ipm enter as [hidx, _hemp, [[[[[[[[hcur', hd'], hh'], h8], h24], h48], hpts], hpolys], hpad]]
        ipm frame
        unfold PolyEncFlexOwn; dsimp only [pbToProtoPolyEncoder]
        ipm goal exists pad
        ipm goal split
        · exact hbp
        · ipm frame!

private theorem pe_wt_eq2 {key : BitVec 64} {wt : WireType}
    (hlt : (key &&& 7#64).toNat < 6) (htr : wt.toU32.truncate 8 = (key &&& 7#64).truncate 8)
    (hz : key &&& 7#64 = 2#64) : wt = .lengthDelimited := by
  have heq := pe_and7_eq_wt_u64 hlt htr
  rw [hz] at heq
  cases wt <;> simp [WireType.toU32] at heq ⊢

private theorem pe_wt_ne2 {key : BitVec 64} {wt : WireType}
    (hlt : (key &&& 7#64).toNat < 6) (htr : wt.toU32.truncate 8 = (key &&& 7#64).truncate 8)
    (hnz : key &&& 7#64 ≠ 2#64) : wt ≠ .lengthDelimited := by
  intro h; subst h
  have heq := pe_and7_eq_wt_u64 hlt htr
  exact hnz (by simpa [WireType.toU32] using heq)

private theorem wp_pe_vec_push (isPts : Bool) (limVal : BitVec 64)
    (hab0 : (ab 0).toNat + 80 ≤ 2 ^ 64)
    (cap : Nat) (bufPtr : BitVec 64) (vs : List (List (BitVec 8))) (newBs : List (BitVec 8))
    (hhdr24 : (if isPts then msgPtr else msgPtr + 0x18#64).toNat + 24 ≤ 2 ^ 64)
    (hlt_cap : vs.length < cap) (hcap63 : cap * 24 < 2 ^ 63)
    (hbnz : bufPtr ≠ 0#64) (hal8 : bufPtr.toNat % 8 = 0)
    (hbbnd : bufPtr.toNat + cap * 24 ≤ 2 ^ 64)
    (hex : (mode == .canon) = true → cap = polyCapAt (vs.length + 1) ∧ vs.length < 16)
    (R : SepProp)
    (hcont :
      (ptsToUninit (ab 0 + 8#64) 24 ∗
        MaybeExactNestedByteVecOwn (mode == .canon) block (if isPts then msgPtr else msgPtr + 0x18#64) (vs ++ [newBs]) ∗ R) ⊢
      PeWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ext cfg ab
        .lengthDelimited 9 [.int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr,
          .int .w64 limVal, .int .w64 1#64, .int .w64 24#64]) :
    (SpqrByteVecOwn block (ab 0 + 8#64) .full newBs ∗
      ptsToU64 (if isPts then msgPtr else msgPtr + 0x18#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 ((if isPts then msgPtr else msgPtr + 0x18#64) + 8#64) .full bufPtr ∗
      ptsToU64 ((if isPts then msgPtr else msgPtr + 0x18#64) + 16#64) .full (BitVec.ofNat 64 vs.length) ∗
      SpqrByteVecSliceOwn block bufPtr .full vs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (vs.length * 24)) ((cap - vs.length) * 24) ∗
      block bufPtr (cap * 24) ∗ R) ⊢
    PeWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ext cfg ab
      .lengthDelimited (if isPts then 26 else 21)
      [.int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr, .int .w64 limVal,
        .int .w64 1#64, .int .w64 24#64, .int .w64 (BitVec.ofNat 64 vs.length)] := by
  have hab24 : (ab 0 + 8#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (8#64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  ipm enter as [hsc, hcap, hptr, hlen, hsl, hun, hblk, hR]
  ipm have ⟨q0, wLen, B, [pure hfold, hq0, hwLen, hB]⟩ consuming hsc by
    spqrByteVecOwn_unpack_q_u64 block (ab 0) newBs
  ipm have [hu16, hu8, hrem] consuming hun by uninit_push_slot_split_madd bufPtr hlt_cap hbbnd
  ipm exit
  cases isPts <;> simp only [Bool.false_eq_true, ↓reduceIte] at hhdr24 hcont ⊢ <;> (
    try rw [pe_bv64_add24_8 msgPtr, pe_bv64_add24_16 msgPtr]
    prog_enter; prog_pure_n 2; prog_load
    prog_pure_n 1; prog_load
    prog_pure_n 3; prog_load
    prog_pure_n 2; prog_store
    prog_pure_n 2; prog_store
    prog_pure_n 2
    simp only [ProofLib.V4.Tactics.val_encodeLE_w128, ProofLib.V4.Tactics.val_encodeLE_w64]
    have : ∀ (env : List Val) (k : List Val → SepProp), AtomSep.IPM.ElimBupd
        (ProofLib.V4.wpOps (progArch arm64V4Arch .erased peProg ext cfg (fun o _ => onExit o))
          .erased ext cfg ab (fun o _ => onExit o) [ProofLib.V4.Op.store .w64 0 4] env k) :=
      fun env k => ProofLib.Core.V5.instElimBupdWpOpsStore
        (progArch arm64V4Arch .erased peProg ext cfg (fun o _ => onExit o))
        ext cfg ab (fun o _ => onExit o) .w64 0 4 [] env k
    ipm enter as [hw_dst, hq_dst, _hemp, [[[[[[[[[hcap, hptr], hlen], hsl], hblk], hR], hq0], hwLen], hB], hrem]]
    ipm update hab24' consuming [hq0, hwLen] by scratch24_q_u64_to_uninit (ab 0) q0 wLen hab24
    ipm exit
    prog_store; prog_term; prog_term
    simp only [ProofLib.V4.Tactics.val_encodeLE_w64]
    refine Entails.trans ?_ hcont
    rw [madd_len24 bufPtr vs.length, add_len1 vs.length]
    try rw [← pe_bv64_add24_8 msgPtr, ← pe_bv64_add24_16 msgPtr]
    ipm enter as [hlen', _hemp, [[[[[[[[[[hw_dst, hq_dst], _hemp2], hcap], hptr], hsl], hblk], hR], hB], hrem], hab24']]
    ipm have hnew consuming [hq_dst, hw_dst, hB] by
      hfold (bufPtr + BitVec.ofNat 64 (vs.length * 24)) (elem_slot_bound hlt_cap hbbnd)
    ipm have hvec consuming [hcap, hptr, hlen', hsl, hnew, hrem, hblk] by
      maybeExactNestedByteVec_push (mode == .canon) block _ bufPtr cap vs newBs
        hhdr24 hlt_cap hcap63 hbnz hal8 hbbnd hex
    ipm frame!)

private theorem wp_pe_vec_arm (isPts : Bool)
    (hext : PeExtCalls deps bufPtrPtr slicePtr dataPtr dq bs ext)
    (rest0 : List (BitVec 8)) (len : BitVec 64)
    (hab0 : (ab 0).toNat + 80 ≤ 2 ^ 64) (hbs_max : bs.length ≤ deps.maxWireLen)
    (hgrow_min : mode = .linear → 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots)
    (hdv0 : decodeVarint bs = .ok (len, rest0)) (hr0_le : rest0.length ≤ bs.length)
    (hlen_le : len.toNat ≤ rest0.length) (curM : PolynomialEncoder)
    (cur rest : List (BitVec 8)) (keyVal : BitVec 64) (wt_f : WireType) (curPhys curSlots : Nat)
    (hcur_le : cur.length ≤ rest0.length)
    (hpts_cur : curM.pts.length + cur.length ≤ deps.maxVecCap)
    (hpolys_cur : curM.polys.length + cur.length ≤ deps.maxVecCap)
    (hgt : rest0.length - len.toNat < cur.length) (hlt_dv : rest.length < cur.length)
    (hwt_lt : (keyVal &&& 7#64).toNat < 6)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey cur = .ok (((if isPts then 2#32 else 3#32), wt_f), rest))
    (hloop_eq : mergeLoopBin PolynomialEncoder.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 97 =
      mergeLoopBin PolynomialEncoder.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 97)
    (hb : LoopBudgetU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail () msg bs 98 () curM cur (rest0.length - len.toNat) 97 curPhys curSlots)
    (hih : ∀ (m' : PolynomialEncoder) (c' : List (BitVec 8)) (p' s' : Nat),
      c'.length < cur.length → c'.length ≤ rest0.length →
      m'.pts.length + c'.length ≤ deps.maxVecCap → m'.polys.length + c'.length ≤ deps.maxVecCap →
      mergeLoopBin PolynomialEncoder.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 97 =
        mergeLoopBin PolynomialEncoder.mergeField (c'.length - (rest0.length - len.toNat)) m' c' (rest0.length - len.toNat) 97 →
      LoopBudgetU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail () msg bs 98 () m' c' (rest0.length - len.toNat) 97 p' s' →
      (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24 ∗ ptsToUninit (ab 0 + 32#64) 48 ∗
        PolyEncFlexOwn (mode == .canon) block msgPtr m' ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs c' ∗ ptsTo dataPtr dq bs ∗ heap p' s') ⊢
      PeWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ext cfg ab
        .lengthDelimited 9 [.int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr,
          .int .w64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .int .w64 1#64, .int .w64 24#64]) :
    (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24 ∗ ptsToUninit (ab 0 + 32#64) 48 ∗
      PolyEncFlexOwn (mode == .canon) block msgPtr curM ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
    PeWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ext cfg ab
      .lengthDelimited (if isPts then 22 else 17)
      [.int .w64 (keyVal &&& 7#64), .int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr,
        .int .w64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .int .w64 1#64, .int .w64 24#64] := by
  have hmax_lt := deps.h_maxWireLen_lt
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  have hab24 : (ab 0 + 8#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (8#64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hcheck_wt :
      (keyVal &&& 7#64 != 2#64) = true →
      (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24 ∗ ptsToUninit (ab 0 + 32#64) 48 ∗
        PolyEncFlexOwn (mode == .canon) block msgPtr curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
      PeWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ext cfg ab
        .lengthDelimited (if isPts then 42 else 43) [.int .w64 (keyVal &&& 7#64)] := by
    intro hwt_br
    have hwt_ne2 := pe_wt_ne2 hwt_lt hwt_tr8 (by simpa using hwt_br)
    have hmf_err : PolynomialEncoder.mergeField curM (if isPts then 2#32 else 3#32) wt_f rest 97 =
        .error (.unexpectedWireType .lengthDelimited wt_f) := by
      cases isPts <;> simp [PolynomialEncoder.mergeField, mergeRepeatedBytes_ne _ _ hwt_ne2, Bind.bind, Except.bind]
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field protoPrefixStep_polynomialEncoder_mergeField
      hdv0 hlen_le hgt hdk hmf_err hloop_eq hb
    subst hlin
    ipm enter as [h8, h24, h48, hmsg, hcur, hd, hh]
    ipm have hm_own consuming hmsg by polyEncFlexOwn_to_own false block msgPtr curM
    ipm exit
    refine Entails.trans (by sep_perm) (wp_pe_wt_err deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
      physAvail slotsAvail ext cfg ab hext rfl (if isPts then 42 else 43) (by cases isPts <;> decide)
      curM (keyVal &&& 7#64) rest curPhys curSlots e hab0 hmm (by omega) (by omega)
      (by dsimp only [pePhysNeed]; omega) (by dsimp only [peSlotsNeed]; omega))
  let fldAcc : List (List (BitVec 8)) := if isPts then curM.pts else curM.polys
  let othAcc : List (List (BitVec 8)) := if isPts then curM.polys else curM.pts
  let fldBase : BitVec 64 := if isPts then msgPtr else msgPtr + 0x18#64
  let othBase : BitVec 64 := if isPts then msgPtr + 0x18#64 else msgPtr
  have hbody_ok :
      (keyVal &&& 7#64 != 2#64) = false →
      (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24 ∗ ptsToUninit (ab 0 + 32#64) 48 ∗
        PolyEncFlexOwn (mode == .canon) block msgPtr curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
      PeWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ext cfg ab
        .lengthDelimited (if isPts then 23 else 18)
        [.int .w64 (keyVal &&& 7#64), .int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr,
          .int .w64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .int .w64 1#64, .int .w64 24#64] := by
    intro hwt_br
    have hwt2 := pe_wt_eq2 hwt_lt hwt_tr8 (by simpa using hwt_br); subst hwt2
    have ⟨hbg_p, hbg_s, hlen16_can, hbm_can⟩ :
        bytesCostP mode deps.bytesPhys .lengthDelimited rest + growVecCostP mode deps.growVecPhys fldAcc.length ≤ curPhys ∧
        bytesCostS mode deps.bytesSlots .lengthDelimited rest + growVecCostS mode deps.growVecSlots fldAcc.length ≤ curSlots ∧
        (mode = .canon → fldAcc.length < 16) ∧
        (mode = .canon → (mode == .canon) = true ∧ ∃ newBs cur', mergeBytes .lengthDelimited rest = .ok (newBs, cur')) := by
      cases mode with
      | linear =>
        have ⟨hc_p, hc_s⟩ := loopBudgetU_has_step_lin hgt rfl hb
        dsimp only [bytesCostP, bytesCostS, growVecCostP, growVecCostS]
        exact ⟨by omega, by omega, (fun h => nomatch h), (fun h => nomatch h)⟩
      | canon =>
        obtain ⟨_, cp, cs, _, _, hsc, _, hcp, hcs⟩ := loopU_step_canon_info hgt hdk hb
        unfold polyEncStepCanon at hsc
        cases isPts <;> (
          dsimp only [fldAcc] at ⊢
          simp only [Bool.false_eq_true, ↓reduceIte,
            show (2#32 == 1#32) = false by decide, show (2#32 == 2#32) = true by decide,
            show (3#32 == 1#32) = false by decide, show (3#32 == 2#32) = false by decide,
            show (3#32 == 3#32) = true by decide] at hsc ⊢
          split at hsc
          · rename_i h16
            have h16_lt : fldAcc.length < 16 := by
              have := (Bool.and_eq_true _ _).mp h16; simpa [fldAcc] using this.1
            rcases hmb : mergeBytes .lengthDelimited rest with _ | ⟨newBs, cur'⟩
            · simp [hmb, Except.toOption] at h16
            · simp only [Option.some.injEq, Prod.mk.injEq] at hsc
              rcases hsc with ⟨_, hcp_eq, hcs_eq⟩; subst hcp_eq; subst hcs_eq
              exact ⟨hcp, hcs, fun _ => h16_lt, fun _ => ⟨rfl, newBs, cur', rfl⟩⟩
          · simp at hsc)
    rw [uninit_24_split_8_8_8 (ab 0 + 8#64), pe_bv64_add8_8 (ab 0), pe_bv64_add8_16 (ab 0)]
    have hcall_bm :
        (ptsTo (ab 0 + 8#64) .full (leBytes64 0#64) ∗
          ptsTo (ab 0 + 16#64) .full (leBytes64 1#64) ∗
          ptsTo (ab 0 + 24#64) .full (leBytes64 0#64) ∗
          ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 32#64) 48 ∗
          PolyEncFlexOwn (mode == .canon) block msgPtr curM ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
        ProofLib.V4.wpOps (progArch arm64V4Arch .erased peProg ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o)
          [.call 2 3 [15, 8, 6], .pure (.const .w64 0#64) [], .pure (.cmp .ne .w64) [1, 0]]
          [.int .w64 0#64, .int .w64 (ab 0 + 24#64), .int .w64 (ab 0 + 16#64), .int .w64 8#64,
           .int .w64 0#64, .int .w64 (ab 0 + 8#64), .int .w64 bufPtrPtr, .int .w64 0#64, .int .w64 (ab 0 + 8#64),
           .int .w64 24#64, .int .w64 1#64, .int .w64 (BitVec.ofNat 64 (rest0.length - len.toNat)),
           .int .w64 slicePtr, .int .w64 msgPtr, .int .w64 bufPtrPtr, .int .w64 (keyVal &&& 7#64)]
          (fun env' => ProofLib.V4.wpTerm (progArch arm64V4Arch .erased peProg ext cfg (fun o _ => onExit o)) .erased ext
            (if isPts then 23 else 18)
            (PeWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ext cfg ab .lengthDelimited)
            (PePost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab .lengthDelimited)
            (PePost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab .lengthDelimited)
            (.condBr 0 (if isPts then 47 else 44) [2] (if isPts then 24 else 19) [17, 16, 15, 14, 13, 12]) env') := by
      refine wpProgOps_call_ext_gpr1
        (F := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 32#64) 48 ∗ PolyEncFlexOwn (mode == .canon) block msgPtr curM)
        (xs := [keyVal &&& 7#64, ab 0 + 8#64, bufPtrPtr]) rfl
        (hext.bytes (mode == .canon) .lengthDelimited (ab 0 + 8#64) [] rest curPhys curSlots (by omega) hbm_can)
        rfl rfl ?_ ?_
      · dsimp only [peBytesPre]
        rw [← pe_bv64_add8_8 (ab 0), ← pe_bv64_add8_16 (ab 0)]
        ipm enter as [hw0, hw1, hw2, h8, h48, hmsg, hcur, hd, hh]
        ipm have hsc_vec consuming [hw0, hw1, hw2] by
          maybeZeroCapByteVec_of_words (mode == .canon) block (ab 0 + 8#64) 1#64 hab24 (by decide)
        ipm frame!
        exact ⟨by simpa [BitVec.truncate] using hwt_tr8.symm, by omega, by omega, by omega⟩
      · intro retBm
        dsimp only [peBytesPost]
        rcases hmb : mergeBytes .lengthDelimited rest with emb | ⟨newBs, rest'⟩
        · ipm enter as [⟨pa', sa', [pure hpe, hsc', hb', hs', hd', herr, hh']⟩, [h8, h48, hmsg]]
          rcases hpe with ⟨hpa_b, hsa_b⟩
          ipm have [pure hne0, herr] consuming herr by pe_err_ptr_ne_zero
          have hmf_err : PolynomialEncoder.mergeField curM (if isPts then 2#32 else 3#32) .lengthDelimited rest 97 = .error emb := by
            cases isPts <;> simp [PolynomialEncoder.mergeField, mergeRepeatedBytes_err _ hmb, Bind.bind, Except.bind]
          obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field protoPrefixStep_polynomialEncoder_mergeField
            hdv0 hlen_le hgt hdk hmf_err hloop_eq hb
          subst hlin; dsimp only [bytesCostP, bytesCostS] at hpa_b hsa_b
          ipm have hm_own consuming hmsg by polyEncFlexOwn_to_own false block msgPtr curM
          ipm exit
          prog_pure_n 2; prog_term
          refine pe_condBr_true (by simpa using hne0) ?_
          simp only [ProofLib.V4.Tactics.envGetList_cons, ProofLib.V4.Tactics.envGetList_nil, ProofLib.V4.Tactics.envGet_zero, ProofLib.V4.Tactics.envGet_succ]
          refine Entails.trans (by sep_perm) (wp_pe_dealloc_err deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
            physAvail slotsAvail ext cfg ab hext rfl isPts curM retBm pa' sa' e hab0 hmm
            (by omega) (by omega) (by dsimp only [pePhysNeed]; omega) (by dsimp only [peSlotsNeed]; omega))
        · ipm enter as [⟨pa', sa', [pure hpe, hsc', hcur', hd', hh']⟩, [h8, h48, hmsg]]
          rcases hpe with ⟨hret_b, hpa_b, hsa_b⟩
          have ⟨hlt_mb, _⟩ := mergeBytes_suffix hmb
          have ⟨hfld_le_cap, hpts_next, hpolys_next⟩ :
              fldAcc.length ≤ deps.maxVecCap ∧
              (if isPts then { curM with pts := curM.pts ++ [newBs] } else { curM with polys := curM.polys ++ [newBs] }).pts.length + rest'.length ≤ deps.maxVecCap ∧
              (if isPts then { curM with pts := curM.pts ++ [newBs] } else { curM with polys := curM.polys ++ [newBs] }).polys.length + rest'.length ≤ deps.maxVecCap := by
            cases isPts
            · exact polyEnc_polys_bound_step newBs hpts_cur hpolys_cur hlt_dv hlt_mb
            · exact polyEnc_pts_bound_step newBs hpts_cur hpolys_cur hlt_dv hlt_mb
          let nextM : PolynomialEncoder :=
            if isPts then { curM with pts := curM.pts ++ [newBs] } else { curM with polys := curM.polys ++ [newBs] }
          have hmf : PolynomialEncoder.mergeField curM (if isPts then 2#32 else 3#32) .lengthDelimited rest 97 = .ok (nextM, rest') := by
            cases isPts <;> simp [PolynomialEncoder.mergeField, mergeRepeatedBytes_ok _ hmb, Bind.bind, Except.bind, nextM]
          have hcost_lin : mode = .linear →
              bytesCostP mode deps.bytesPhys .lengthDelimited rest + growVecCostP mode deps.growVecPhys fldAcc.length ≤ deps.stepPhys * (cur.length - rest'.length) ∧
              bytesCostS mode deps.bytesSlots .lengthDelimited rest + growVecCostS mode deps.growVecSlots fldAcc.length ≤ deps.stepSlots * (cur.length - rest'.length) := by
            intro hlin; subst hlin
            have := Nat.mul_le_mul_left deps.stepPhys (show 1 ≤ cur.length - rest'.length by omega)
            have := Nat.mul_le_mul_left deps.stepSlots (show 1 ≤ cur.length - rest'.length by omega)
            dsimp only [bytesCostP, bytesCostS, growVecCostP, growVecCostS]; omega
          have hcost_can : mode = .canon →
              polyEncStepCanon () curM (if isPts then 2#32 else 3#32) .lengthDelimited rest = some ((),
                bytesCostP mode deps.bytesPhys .lengthDelimited rest + growVecCostP mode deps.growVecPhys fldAcc.length,
                bytesCostS mode deps.bytesSlots .lengthDelimited rest + growVecCostS mode deps.growVecSlots fldAcc.length) := by
            intro hcan; subst hcan; have h16 := hlen16_can rfl
            dsimp only [fldAcc] at h16 ⊢
            cases isPts <;> simp only [Bool.false_eq_true, ↓reduceIte] at h16 ⊢
            · simp [polyEncStepCanon, h16, hmb, Except.toOption, bytesCostP, bytesCostS, growVecCostP, growVecCostS,
                show (3#32 == 1#32) = false by decide, show (3#32 == 2#32) = false by decide]
            · simp [polyEncStepCanon, h16, hmb, Except.toOption, bytesCostP, bytesCostS, growVecCostP, growVecCostS,
                show (2#32 == 1#32) = false by decide]
          ipm have ⟨pad, [pure hbp, hfld, hoth, hidx, hpad]⟩ consuming hmsg by
            polyEncFlexOwn_focus isPts (mode == .canon) block msgPtr curM
          ipm have ⟨cap, bufPtr, [pure hp_v, hcap, hptr, hlen, hbody]⟩ consuming hfld by
            maybeExactNestedByteVec_open (mode == .canon) block fldBase fldAcc
          rcases hp_v with ⟨hex_cap, hhdr24, hlen_cap, hcap63, hbnz, hal8, hbbnd⟩
          ipm exit
          prog_pure_n 2; prog_term
          refine pe_condBr_false (by simp [hret_b]) ?_
          simp only [ProofLib.V4.Tactics.envGetList_cons, ProofLib.V4.Tactics.envGetList_nil, ProofLib.V4.Tactics.envGet_zero, ProofLib.V4.Tactics.envGet_succ]
          have hbranch_len_cap :
              ((BitVec.ofNat 64 fldAcc.length != BitVec.ofNat 64 cap) = true →
                (SpqrByteVecOwn block (ab 0 + 8#64) .full newBs ∗
                  ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest' ∗ ptsTo dataPtr dq bs ∗ heap pa' sa' ∗
                  ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 32#64) 48 ∗
                  MaybeExactNestedByteVecOwn (mode == .canon) block othBase othAcc ∗
                  ptsToU32 (msgPtr + 0x30#64) .full curM.idx ∗ ptsTo (msgPtr + 0x34#64) .full pad ∗
                  ptsToU64 fldBase .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (fldBase + 8#64) .full bufPtr ∗
                  ptsToU64 (fldBase + 16#64) .full (BitVec.ofNat 64 fldAcc.length) ∗
                  (if cap = 0 then emp else SpqrByteVecSliceOwn block bufPtr .full fldAcc ∗
                    ptsToUninit (bufPtr + BitVec.ofNat 64 (fldAcc.length * 24)) ((cap - fldAcc.length) * 24) ∗
                    block bufPtr (cap * 24))) ⊢
                PeWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ext cfg ab
                  .lengthDelimited (if isPts then 26 else 21)
                  [.int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr,
                    .int .w64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .int .w64 1#64, .int .w64 24#64,
                    .int .w64 (BitVec.ofNat 64 fldAcc.length)]) ∧
              ((BitVec.ofNat 64 fldAcc.length != BitVec.ofNat 64 cap) = false →
                (SpqrByteVecOwn block (ab 0 + 8#64) .full newBs ∗
                  ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest' ∗ ptsTo dataPtr dq bs ∗ heap pa' sa' ∗
                  ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 32#64) 48 ∗
                  MaybeExactNestedByteVecOwn (mode == .canon) block othBase othAcc ∗
                  ptsToU32 (msgPtr + 0x30#64) .full curM.idx ∗ ptsTo (msgPtr + 0x34#64) .full pad ∗
                  ptsToU64 fldBase .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (fldBase + 8#64) .full bufPtr ∗
                  ptsToU64 (fldBase + 16#64) .full (BitVec.ofNat 64 fldAcc.length) ∗
                  (if cap = 0 then emp else SpqrByteVecSliceOwn block bufPtr .full fldAcc ∗
                    ptsToUninit (bufPtr + BitVec.ofNat 64 (fldAcc.length * 24)) ((cap - fldAcc.length) * 24) ∗
                    block bufPtr (cap * 24))) ⊢
                PeWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ext cfg ab
                  .lengthDelimited (if isPts then 25 else 20)
                  [.int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr,
                    .int .w64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .int .w64 1#64, .int .w64 24#64,
                    .int .w64 (BitVec.ofNat 64 fldAcc.length)]) := by
            constructor
            · intro hne_cap
              have hlt_cap := nestedVec_ne_iff_lt hlen_cap hne_cap
              simp only [show cap ≠ 0 by omega, ↓reduceIte]
              have ⟨hloop', hb'⟩ := loopU_ok_of_field protoPrefixStep_polynomialEncoder_mergeField hgt hdk hmf
                (costP := bytesCostP mode deps.bytesPhys .lengthDelimited rest + growVecCostP mode deps.growVecPhys fldAcc.length)
                (costS := bytesCostS mode deps.bytesSlots .lengthDelimited rest + growVecCostS mode deps.growVecSlots fldAcc.length)
                (nextF := ()) (nextPhys := pa') (nextSlots := sa') hcost_lin hcost_can (by omega) (by omega) hloop_eq hb
              let R1 : SepProp := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 32#64) 48 ∗
                MaybeExactNestedByteVecOwn (mode == .canon) block othBase othAcc ∗
                ptsToU32 (msgPtr + 0x30#64) .full curM.idx ∗ ptsTo (msgPtr + 0x34#64) .full pad ∗
                ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest' ∗ ptsTo dataPtr dq bs ∗ heap pa' sa'
              refine Entails.trans (by dsimp only [fldBase, R1]; sep_perm) (wp_pe_vec_push deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
                physAvail slotsAvail ext cfg ab isPts (BitVec.ofNat 64 (rest0.length - len.toNat)) hab0
                cap bufPtr fldAcc newBs hhdr24 hlt_cap hcap63 hbnz hal8 hbbnd (fun hm => by
                  have hm_eq : mode = .canon := by cases mode <;> simp at hm ⊢
                  obtain ⟨hcap_eq, _⟩ := hex_cap hm; subst hcap_eq
                  exact ⟨(polyCapAt_succ_of_lt (hlen16_can hm_eq) hlt_cap).symm, hlen16_can hm_eq⟩) R1 ?_)
              dsimp only [R1]
              ipm enter as [h24, hfld', [h8, h48, hoth, hidx, hpad, hcur', hd', hh']]
              ipm have hm' consuming [hfld', hoth, hidx, hpad] by
                polyEncFlexOwn_refold isPts (mode == .canon) block msgPtr curM newBs pad hbp
              ipm exit
              exact Entails.trans (by sep_perm) (hih nextM rest' pa' sa'
                (by omega) (by omega) hpts_next hpolys_next hloop' hb')
            · intro hne_cap
              have hcap_eq := nestedVec_eq_of_not_ne hcap63 hlen_cap hne_cap; subst hcap_eq
              have hcan_grow : mode = .canon → fldAcc.length = 0 ∨ fldAcc.length = 4 ∨ fldAcc.length = 8 := by
                intro hm; obtain ⟨hce, _⟩ := hex_cap (by simp [hm]); exact (polyCapAt_eq_self_iff (hlen16_can hm)).mp hce
              have hbody_drop : (if fldAcc.length = 0 then emp else SpqrByteVecSliceOwn block bufPtr .full fldAcc ∗
                  ptsToUninit (bufPtr + BitVec.ofNat 64 (fldAcc.length * 24)) ((fldAcc.length - fldAcc.length) * 24) ∗
                  block bufPtr (fldAcc.length * 24)) ⊢
                  (if fldAcc.length = 0 then emp else SpqrByteVecSliceOwn block bufPtr .full fldAcc ∗ block bufPtr (fldAcc.length * 24)) :=
                nestedVecBody_eq_ent block bufPtr fldAcc
              have hgrow_call :
                  ∀ (bFlag : Bool) (hbFlag : bFlag = isPts),
                  let hdr := if bFlag then msgPtr else msgPtr + 0x18#64
                  let vs := if bFlag then curM.pts else curM.polys
                  let othH := if bFlag then msgPtr + 0x18#64 else msgPtr
                  let othV := if bFlag then curM.polys else curM.pts
                  (SpqrByteVecOwn block (ab 0 + 8#64) .full newBs ∗
                    ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest' ∗ ptsTo dataPtr dq bs ∗ heap pa' sa' ∗
                    ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 32#64) 48 ∗
                    MaybeExactNestedByteVecOwn (mode == .canon) block othH othV ∗
                    ptsToU32 (msgPtr + 0x30#64) .full curM.idx ∗ ptsTo (msgPtr + 0x34#64) .full pad ∗
                    ptsToU64 hdr .full (BitVec.ofNat 64 vs.length) ∗ ptsToU64 (hdr + 8#64) .full bufPtr ∗
                    ptsToU64 (hdr + 16#64) .full (BitVec.ofNat 64 vs.length) ∗
                    (if vs.length = 0 then emp else SpqrByteVecSliceOwn block bufPtr .full vs ∗
                      ptsToUninit (bufPtr + BitVec.ofNat 64 (vs.length * 24)) ((vs.length - vs.length) * 24) ∗
                      block bufPtr (vs.length * 24))) ⊢
                  ProofLib.V4.wpOps (progArch arm64V4Arch .erased peProg ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o)
                    [.call 3 4 [0]]
                    [.int .w64 hdr, .int .w64 (if bFlag then 0#64 else 0x18#64),
                     .int .w64 (BitVec.ofNat 64 vs.length), .int .w64 24#64, .int .w64 1#64,
                     .int .w64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .int .w64 slicePtr, .int .w64 msgPtr, .int .w64 bufPtrPtr]
                    (fun env' => ProofLib.V4.wpTerm (progArch arm64V4Arch .erased peProg ext cfg (fun o _ => onExit o)) .erased ext
                      (if bFlag then 25 else 20)
                      (PeWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ext cfg ab .lengthDelimited)
                      (PePost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab .lengthDelimited)
                      (PePost deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ab .lengthDelimited)
                      (.br (if bFlag then 26 else 21) [8, 7, 6, 5, 4, 3, 2]) env') := by
                intro bFlag hbFlag; subst hbFlag
                intro hdr vs othH othV
                refine wpProgOps_call_ext_gpr0
                  (F := SpqrByteVecOwn block (ab 0 + 8#64) .full newBs ∗
                    ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest' ∗ ptsTo dataPtr dq bs ∗
                    ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 32#64) 48 ∗
                    MaybeExactNestedByteVecOwn (mode == .canon) block othH othV ∗
                    ptsToU32 (msgPtr + 0x30#64) .full curM.idx ∗ ptsTo (msgPtr + 0x34#64) .full pad ∗
                    ptsToU64 (hdr + 16#64) .full (BitVec.ofNat 64 vs.length))
                  (xs := [hdr]) rfl
                  (hext.grow hdr bufPtr vs pa' sa' hfld_le_cap hcan_grow) rfl rfl ?_ ?_
                · dsimp only [peGrowPre]
                  ipm enter as [hsc', hcur', hd', hh', h8, h48, hoth, hidx, hpad, hcap, hptr, hlen, hbody]
                  ipm have hbody' consuming hbody by hbody_drop
                  ipm frame!
                  dsimp only [hdr, vs, fldBase, fldAcc] at hhdr24 hbbnd hbg_p hbg_s hpa_b hsa_b ⊢
                  exact ⟨by omega, hbnz, by omega, by omega, by omega⟩
                · dsimp only [peGrowPost]
                  ipm enter as [⟨newPtr, pa2, sa2, [pure hpg, hcap, hptr, hsl, hun, hblk, hh2]⟩,
                    [hsc', hcur', hd', h8, h48, hoth, hidx, hpad, hlen]]
                  rcases hpg with ⟨hlt_cap, hnew63, hnnz, hnal8, hnbnd, hpa2, hsa2⟩
                  ipm exit
                  prog_term; prog_term
                  have ⟨hloop', hb'⟩ := loopU_ok_of_field protoPrefixStep_polynomialEncoder_mergeField hgt hdk hmf
                    (costP := bytesCostP mode deps.bytesPhys .lengthDelimited rest + growVecCostP mode deps.growVecPhys vs.length)
                    (costS := bytesCostS mode deps.bytesSlots .lengthDelimited rest + growVecCostS mode deps.growVecSlots vs.length)
                    (nextF := ()) (nextPhys := pa2) (nextSlots := sa2) hcost_lin hcost_can (by omega) (by omega) hloop_eq hb
                  let R2 : SepProp := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 32#64) 48 ∗
                    MaybeExactNestedByteVecOwn (mode == .canon) block othH othV ∗
                    ptsToU32 (msgPtr + 0x30#64) .full curM.idx ∗ ptsTo (msgPtr + 0x34#64) .full pad ∗
                    ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest' ∗ ptsTo dataPtr dq bs ∗ heap pa2 sa2
                  refine Entails.trans (by dsimp only [hdr, vs, othH, othV, R2]; sep_perm)
                    (wp_pe_vec_push deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
                      physAvail slotsAvail ext cfg ab bFlag (BitVec.ofNat 64 (rest0.length - len.toNat)) hab0
                      (rawVecGrowOneCap vs.length) newPtr vs newBs hhdr24 hlt_cap hnew63 hnnz hnal8 hnbnd (fun hm => by
                        have hm_eq : mode = .canon := by cases mode <;> simp at hm ⊢
                        exact ⟨polyCapAt_succ_of_eq (hcan_grow hm_eq), hlen16_can hm_eq⟩) R2 ?_)
                  dsimp only [R2]
                  ipm enter as [h24, hfld', [h8, h48, hoth, hidx, hpad, hcur', hd', hh2]]
                  ipm have hm' consuming [hfld', hoth, hidx, hpad] by
                    polyEncFlexOwn_refold bFlag (mode == .canon) block msgPtr curM newBs pad hbp
                  ipm exit
                  exact Entails.trans (by sep_perm) (hih nextM rest' pa2 sa2
                    (by omega) (by omega) hpts_next hpolys_next hloop' hb')
              cases isPts <;> (
                dsimp only [fldBase, fldAcc, othBase, othAcc] at hgrow_call ⊢
                simp only [Bool.false_eq_true, ↓reduceIte] at hgrow_call ⊢
                prog_enter; prog_pure_n 2
                exact hgrow_call _ rfl)
          cases isPts <;> simp only [Bool.false_eq_true, ↓reduceIte] at hbranch_len_cap ⊢
          · dsimp only [fldBase, fldAcc, othBase, othAcc] at hbranch_len_cap ⊢
            simp only [Bool.false_eq_true, ↓reduceIte] at hbranch_len_cap ⊢
            rw [pe_bv64_add24_16 msgPtr]
            prog_enter; prog_pure_n 2; prog_load
            prog_pure_n 2; prog_load
            prog_pure_n 1; prog_term
            rw [← pe_bv64_add24_16 msgPtr]
            refine pe_condBr_split ?_ ?_ <;> (
              intro hbr
              simp only [ProofLib.V4.Tactics.envGetList_cons, ProofLib.V4.Tactics.envGetList_nil, ProofLib.V4.Tactics.envGet_zero, ProofLib.V4.Tactics.envGet_succ, ProofLib.V4.Val.asBool] at hbr ⊢)
            · exact Entails.trans (by sep_perm) (hbranch_len_cap.1 (by simpa using hbr))
            · exact Entails.trans (by sep_perm) (hbranch_len_cap.2 (by simpa using hbr))
          · dsimp only [fldBase, fldAcc, othBase, othAcc] at hbranch_len_cap ⊢
            simp only [↓reduceIte] at hbranch_len_cap ⊢
            prog_enter; prog_pure_n 2; prog_load
            prog_load
            prog_pure_n 1; prog_term
            refine pe_condBr_split ?_ ?_ <;> (
              intro hbr
              simp only [ProofLib.V4.Tactics.envGetList_cons, ProofLib.V4.Tactics.envGetList_nil, ProofLib.V4.Tactics.envGet_zero, ProofLib.V4.Tactics.envGet_succ, ProofLib.V4.Val.asBool] at hbr ⊢)
            · exact Entails.trans (by sep_perm) (hbranch_len_cap.1 (by simpa using hbr))
            · exact Entails.trans (by sep_perm) (hbranch_len_cap.2 (by simpa using hbr))
    cases isPts <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcall_bm ⊢ <;> (
      prog_enter; prog_pure_n 5; prog_store; prog_pure_n 2; prog_store; prog_pure_n 2; prog_store
      simp only [ProofLib.V4.Tactics.val_encodeLE_w64]
      exact Entails.trans (by sep_perm) hcall_bm)
  cases isPts <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcheck_wt hbody_ok ⊢ <;> (
    prog_enter; prog_pure_n 2; prog_term
    refine pe_condBr_split ?_ ?_ <;> (
      intro hwt_br
      simp only [ProofLib.V4.Tactics.envGetList_cons, ProofLib.V4.Tactics.envGetList_nil, ProofLib.V4.Tactics.envGet_zero, ProofLib.V4.Tactics.envGet_succ, ProofLib.V4.Val.asBool] at hwt_br ⊢)
    · exact hcheck_wt (by simpa using hwt_br)
    · exact hbody_ok (by simpa using hwt_br))

private theorem pe_bv64_ule_of_true {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : (BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b) = true) : a ≤ b := by
  have h1 : (BitVec.ofNat 64 a).toNat ≤ (BitVec.ofNat 64 b).toNat := BitVec.ule_iff_le.mp h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
  exact h1

private theorem pe_bv64_gt_of_false {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : (BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b) = false) : b < a := by
  have h1 : ¬ ((BitVec.ofNat 64 a).toNat ≤ (BitVec.ofNat 64 b).toNat) := by
    intro hle; rw [BitVec.ule_iff_le.mpr hle] at h; exact Bool.noConfusion h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
  omega

private theorem pe_bv64_eq_of_true {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = true) : a = b := by
  have h1 := congrArg BitVec.toNat (beq_iff_eq.mp h)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
  exact h1

private theorem pe_bv64_ne_of_false {a b : Nat}
    (h : (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = false) : a ≠ b := by
  intro heq; subst heq; simp at h

private theorem pe_wt_byte_ne2 {wt : WireType} {wtVal : BitVec 64}
    (htr : wtVal.truncate 8 = wt.toU32.truncate 8)
    (h : ((wtVal.truncate 32 &&& 0xff#32) != 2#32) = true) : wt ≠ .lengthDelimited := by
  intro heq; subst heq
  have h1 : wtVal.truncate 8 = 2#8 := by simpa [WireType.toU32] using htr
  have h1n := congrArg BitVec.toNat h1
  simp only [BitVec.truncate, BitVec.toNat_setWidth, show (2#8).toNat = 2 from rfl] at h1n
  have h2 : wtVal.truncate 32 &&& 0xff#32 = 2#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.truncate, BitVec.toNat_setWidth,
      show (0xff#32).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_mod_of_dvd _ (by decide : 2 ^ 8 ∣ 2 ^ 32), h1n]
    rfl
  simp [h2] at h

private theorem pe_wt_byte_eq2 {wt : WireType} {wtVal : BitVec 64}
    (htr : wtVal.truncate 8 = wt.toU32.truncate 8)
    (h : ((wtVal.truncate 32 &&& 0xff#32) != 2#32) = false) : wt = .lengthDelimited := by
  have h1 : wtVal.truncate 32 &&& 0xff#32 = 2#32 := by simpa using h
  have h1n := congrArg BitVec.toNat h1
  rw [BitVec.toNat_and, BitVec.truncate, BitVec.toNat_setWidth,
    show (0xff#32).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 8 ∣ 2 ^ 32), show (2#32).toNat = 2 from rfl] at h1n
  have h2 : wt.toU32.truncate 8 = 2#8 := by
    rw [← htr]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate, BitVec.toNat_setWidth, show (2#8).toNat = 2 from rfl]
    exact h1n
  cases wt <;> simp [WireType.toU32] at h2 ⊢

private theorem wp_pe_loop (hext : PeExtCalls deps bufPtrPtr slicePtr dataPtr dq bs ext)
    (rest0 : List (BitVec 8)) (len : BitVec 64)
    (hab0 : (ab 0).toNat + 80 ≤ 2 ^ 64) (hbs_max : bs.length ≤ deps.maxWireLen)
    (hgrow_min : mode = .linear → 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots)
    (hdv0 : decodeVarint bs = .ok (len, rest0))
    (hr0_sub : rest0 = bs.drop (bs.length - rest0.length))
    (hr0_le : rest0.length ≤ bs.length) (hlen_le : len.toNat ≤ rest0.length) :
    ∀ (fuel : Nat) (curM : PolynomialEncoder) (cur : List (BitVec 8)) (curPhys curSlots : Nat),
      cur.length ≤ fuel → cur.length ≤ rest0.length →
      curM.pts.length + cur.length ≤ deps.maxVecCap → curM.polys.length + cur.length ≤ deps.maxVecCap →
      mergeLoopBin PolynomialEncoder.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 97 =
        mergeLoopBin PolynomialEncoder.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 97 →
      LoopBudgetU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail () msg bs 98 () curM cur (rest0.length - len.toNat) 97 curPhys curSlots →
      (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24 ∗ ptsToUninit (ab 0 + 32#64) 48 ∗
        PolyEncFlexOwn (mode == .canon) block msgPtr curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
      PeWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ext cfg ab
        .lengthDelimited 9 [.int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr,
          .int .w64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .int .w64 1#64, .int .w64 24#64] := by
  intro fuel
  refine Nat.strongRecOn fuel fun fuel ih curM cur curPhys curSlots hfuel hcur_le hpts_cur hpolys_cur hloop_eq hb => ?_
  have hmax_lt := deps.h_maxWireLen_lt
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  have hcur_lt64 : cur.length < 2 ^ 64 := by omega
  have hlim_lt64 : rest0.length - len.toNat < 2 ^ 64 := by omega
  ipm enter as [h8, h24, h48, hmsg, hcur, hd, hh]
  ipm have [pure hcur_p, hcur_buf] consuming hcur by
    (show ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ⊢ _ from Entails.rfl)
  ipm have [pure hbuf_p, hbp, hsp0, hsp8] consuming hcur_buf by
    (show ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) cur ⊢ _ from Entails.rfl)
  ipm exit
  prog_enter; prog_pure_n 2; prog_load; prog_pure_n 2; prog_term
  have hrefold_cur :
      (ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) ∗
        ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 cur.length)) ⊢
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur := by
    unfold ProstSubCursorOwn ProstBufCursorOwn
    ipm enter as [h1, h2, h3]
    ipm goal split
    · exact hcur_p
    · ipm goal split
      · exact hbuf_p
      · ipm frame!
  refine pe_condBr_split ?_ ?_ <;> (
    intro hle_br
    simp only [ProofLib.V4.Tactics.envGetList_cons, ProofLib.V4.Tactics.envGetList_nil,
      ProofLib.V4.Tactics.envGet_zero, ProofLib.V4.Tactics.envGet_succ, ProofLib.V4.Val.asBool] at hle_br ⊢)
  · have hle_lim : cur.length ≤ rest0.length - len.toNat :=
      pe_bv64_ule_of_true hcur_lt64 hlim_lt64 (by simpa using hle_br)
    prog_enter; prog_term
    refine pe_condBr_split ?_ ?_ <;> (
      intro heq_br
      simp only [ProofLib.V4.Tactics.envGetList_nil, ProofLib.V4.Tactics.envGet_zero,
        ProofLib.V4.Val.asBool] at heq_br ⊢)
    · have heq_lim : cur.length = rest0.length - len.toNat :=
        pe_bv64_eq_of_true hcur_lt64 hlim_lt64 (by simpa using heq_br)
      obtain ⟨hmm_ok, hbp_ok, hbs_ok⟩ := loopU_exit_ok protoPrefixStep_polynomialEncoder_mergeField
        hdv0 hlen_le heq_lim hloop_eq hb
      ipm enter as [_hemp, [[[[[[[[h8, h24], h48], hmsg], hd], hh], hbp], hsp0], hsp8]]
      ipm have hcur consuming [hbp, hsp0, hsp8] by hrefold_cur
      ipm have [pure _, hbuf_ok] consuming hcur by
        prostSubCursorOwn_finish_ok bufPtrPtr slicePtr dataPtr bs rest0 cur len.toNat hr0_sub hr0_le hlen_le heq_lim
      ipm have hm_own consuming hmsg by polyEncFlexOwn_to_own (mode == .canon) block msgPtr curM
      ipm exit
      exact Entails.trans (by sep_perm) (wp_pe_ok deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
        physAvail slotsAvail ext cfg ab .lengthDelimited curM (rest0.drop len.toNat) curPhys curSlots
        hab0 hmm_ok (by dsimp only [pePhysNeed]; omega) (by dsimp only [peSlotsNeed]; omega))
    · have hne_lim : cur.length ≠ rest0.length - len.toNat :=
        pe_bv64_ne_of_false (by simpa using heq_br)
      obtain ⟨hlin, e, hmm, hp_e, hs_e, hbp_e, hbs_e⟩ := loopU_err_of_eof protoPrefixStep_polynomialEncoder_mergeField
        hdv0 hlen_le hle_lim hne_lim hloop_eq hb
      subst hlin
      ipm enter as [_hemp, [[[[[[[[h8, h24], h48], hmsg], hd], hh], hbp], hsp0], hsp8]]
      ipm have hcur consuming [hbp, hsp0, hsp8] by hrefold_cur
      ipm have hm_own consuming hmsg by polyEncFlexOwn_to_own false block msgPtr curM
      ipm exit
      rw [pe_uninit_48_split_8 (ab 0 + 32#64), pe_bv64_add32_8 (ab 0)]
      prog_enter; prog_pure_n 5; prog_term; prog_term
      have htag8 : (0x8000000000000006#64 : BitVec 64) + 2#64 = 0x8000000000000000#64 + BitVec.ofNat 64 8 := by decide
      rw [htag8]
      refine Entails.trans ?_ (wp_pe_4 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
        physAvail slotsAvail ext cfg ab hext rfl .lengthDelimited curM 8 (by decide) [] (by decide)
        curPhys curSlots e hab0 hmm hp_e hbp_e (by dsimp only [pePhysNeed]; omega) (by dsimp only [peSlotsNeed]; omega)
        _ (prostSubCursorOwn_forget_slice bufPtrPtr slicePtr dataPtr bs cur))
      rw [show ptsTo (ab 0 + 40#64) .full ([] : List (BitVec 8)) = emp from AtomSep.ptsTo_nil _ _,
        show ab 0 + BitVec.ofNat 64 (32 + (8 + ([] : List (BitVec 8)).length)) = ab 0 + 40#64 from rfl]
      sep_perm
  · have hgt : rest0.length - len.toNat < cur.length :=
      pe_bv64_gt_of_false hcur_lt64 hlim_lt64 (by simpa using hle_br)
    have ⟨hdv_p, hdv_s⟩ := loopBudgetU_varint_le deps hgt hb
    have hdv_can := loopBudgetU_decode_varint_ok_or_lin hgt hb
    ipm enter as [_hemp, [[[[[[[[h8, h24], h48], hmsg], hd], hh], hbp], hsp0], hsp8]]
    ipm have hcur consuming [hbp, hsp0, hsp8] by hrefold_cur
    ipm exit
    prog_enter; prog_pure_n 2
    refine wpProgOps_call_ext_gpr2
      (F := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24 ∗ ptsToUninit (ab 0 + 32#64) 48 ∗
        PolyEncFlexOwn (mode == .canon) block msgPtr curM)
      (xs := [bufPtrPtr]) rfl (hext.dv cur curPhys curSlots (by omega) hdv_can) rfl rfl ?_ ?_
    · dsimp only [peDvPre]
      ipm enter as [_hemp, [[[[[h8, h24], h48], hmsg], hd], hh], hcur]
      ipm frame!
    · intro ret0 ret1
      dsimp only [peDvPost]
      rcases hdv_k : decodeVarint cur with edv | ⟨keyVal, rest⟩
      · ipm enter as [⟨pa', sa', [pure hpe, hb', hs', hd', herr, hh']⟩, [h8, h24, h48, hmsg]]
        rcases hpe with ⟨hret_dv, hpa_dv, hsa_dv⟩
        have hdk_none : (decodeKey cur).toOption = none := by
          simp [decodeKey, Bind.bind, Except.bind, hdv_k, Except.toOption]
        obtain ⟨hlin, e, hmm, hp_e, hs_e, hbp_e, hbs_e⟩ := loopU_err_of_dk protoPrefixStep_polynomialEncoder_mergeField
          hdv0 hlen_le hgt hdk_none hloop_eq hb
        subst hlin
        ipm have hm_own consuming hmsg by polyEncFlexOwn_to_own false block msgPtr curM
        ipm have herr1 consuming herr by prostDecodeErrOwn_mono block ret1 (by decide : 0 ≤ 1)
        ipm exit
        prog_pure_n 4; prog_term
        refine pe_condBr_true (by simp [hret_dv]) ?_
        simp only [ProofLib.V4.Tactics.envGetList_cons, ProofLib.V4.Tactics.envGetList_nil, ProofLib.V4.Tactics.envGet_zero, ProofLib.V4.Tactics.envGet_succ]
        exact Entails.trans (by sep_perm) (wp_pe_7 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
          physAvail slotsAvail ext cfg ab .lengthDelimited curM ret1 pa' sa' e hab0 hmm
          (by dsimp only [pePhysNeed]; omega) (by dsimp only [peSlotsNeed]; omega))
      · ipm enter as [[pure hpok, hcur', hd', hh'], [h8, h24, h48, hmsg]]
        have ⟨hlt_dv, _⟩ := decodeVarint_suffix hdv_k
        ipm exit
        prog_pure_n 4; prog_term
        refine pe_condBr_false (by simp [hpok.1]) ?_
        simp only [ProofLib.V4.Tactics.envGetList_cons, ProofLib.V4.Tactics.envGetList_nil, ProofLib.V4.Tactics.envGet_zero, ProofLib.V4.Tactics.envGet_succ]
        rw [hpok.2]
        prog_enter; prog_pure_n 4; prog_term
        refine pe_condBr_split ?_ ?_ <;> (
          intro hhi_br
          simp only [ProofLib.V4.Tactics.envGetList_cons, ProofLib.V4.Tactics.envGetList_nil, ProofLib.V4.Tactics.envGet_zero, ProofLib.V4.Tactics.envGet_succ, ProofLib.V4.Val.asBool] at hhi_br ⊢)
        · have hhi_ne : keyVal >>> 32 ≠ 0#64 := by simpa using hhi_br
          have hdk_none := decodeKey_err_of_hi32 hdv_k hhi_ne
          obtain ⟨hlin, e, hmm, hp_e, hs_e, hbp_e, hbs_e⟩ := loopU_err_of_dk protoPrefixStep_polynomialEncoder_mergeField
            hdv0 hlen_le hgt hdk_none hloop_eq hb
          subst hlin
          ipm enter as [_hemp, [[[[[hcur', hd'], hh'], h8], h24], h48], hmsg]
          ipm have hm_own consuming hmsg by polyEncFlexOwn_to_own false block msgPtr curM
          ipm exit
          rw [pe_uninit_48_split_16 (ab 0 + 32#64), pe_bv64_add32_8 (ab 0), pe_bv64_add32_16 (ab 0)]
          prog_enter; prog_pure_n 2; prog_store; prog_pure_n 4; prog_term; prog_term
          simp only [ProofLib.V4.Tactics.val_encodeLE_w64]
          have htag4 : (0x8000000000000006#64 : BitVec 64) - 2#64 = 0x8000000000000000#64 + BitVec.ofNat 64 4 := by decide
          rw [htag4]
          refine Entails.trans ?_ (wp_pe_4 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
            physAvail slotsAvail ext cfg ab hext rfl .lengthDelimited curM 4 (by decide)
            (leBytes64 keyVal) (by rw [length_leBytes64]; decide)
            curPhys curSlots e hab0 hmm hp_e hbp_e (by dsimp only [pePhysNeed]; omega) (by dsimp only [peSlotsNeed]; omega)
            _ (prostSubCursorOwn_forget_slice bufPtrPtr slicePtr dataPtr bs rest))
          rw [length_leBytes64, show ab 0 + BitVec.ofNat 64 (32 + (8 + 8)) = ab 0 + 48#64 from rfl]
          sep_perm
        · have hhi_eq : keyVal >>> 32 = 0#64 := by simpa using hhi_br
          prog_enter; prog_pure_n 4; prog_term
          refine pe_condBr_split ?_ ?_ <;> (
            intro hwt_br
            simp only [ProofLib.V4.Tactics.envGetList_cons, ProofLib.V4.Tactics.envGetList_nil, ProofLib.V4.Tactics.envGet_zero, ProofLib.V4.Tactics.envGet_succ, ProofLib.V4.Val.asBool] at hwt_br ⊢)
          · have hwt_ge6 : ¬ (keyVal &&& 7#64).toNat < 6 := by
              have h1 : (6#64 : BitVec 64).toNat ≤ (keyVal &&& 7#64).toNat :=
                BitVec.ule_iff_le.mp (by simpa using hwt_br)
              rw [show (6#64 : BitVec 64).toNat = 6 from rfl] at h1; omega
            have hdk_none := decodeKey_err_of_wt_ge6 hdv_k hhi_eq hwt_ge6
            obtain ⟨hlin, e, hmm, hp_e, hs_e, hbp_e, hbs_e⟩ := loopU_err_of_dk protoPrefixStep_polynomialEncoder_mergeField
              hdv0 hlen_le hgt hdk_none hloop_eq hb
            subst hlin
            ipm enter as [_hemp, [[[[[hcur', hd'], hh'], h8], h24], h48], hmsg]
            ipm have hm_own consuming hmsg by polyEncFlexOwn_to_own false block msgPtr curM
            ipm exit
            rw [pe_uninit_48_split_16 (ab 0 + 32#64), pe_bv64_add32_8 (ab 0), pe_bv64_add32_16 (ab 0)]
            prog_enter; prog_pure_n 2; prog_store; prog_term; prog_term
            simp only [ProofLib.V4.Tactics.val_encodeLE_w64]
            have htag3 : (0x8000000000000003#64 : BitVec 64) = 0x8000000000000000#64 + BitVec.ofNat 64 3 := by decide
            rw [htag3]
            refine Entails.trans ?_ (wp_pe_4 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
              physAvail slotsAvail ext cfg ab hext rfl .lengthDelimited curM 3 (by decide)
              (leBytes64 (keyVal &&& 7#64)) (by rw [length_leBytes64]; decide)
              curPhys curSlots e hab0 hmm hp_e hbp_e (by dsimp only [pePhysNeed]; omega) (by dsimp only [peSlotsNeed]; omega)
              _ (prostSubCursorOwn_forget_slice bufPtrPtr slicePtr dataPtr bs rest))
            rw [length_leBytes64, show ab 0 + BitVec.ofNat 64 (32 + (8 + 8)) = ab 0 + 48#64 from rfl]
            sep_perm
          · have hwt_lt : (keyVal &&& 7#64).toNat < 6 := by
              have h1 : ¬ ((6#64 : BitVec 64).toNat ≤ (keyVal &&& 7#64).toNat) := by
                intro hle; have h2 : (6#64 : BitVec 64).ule (keyVal &&& 7#64) = true := BitVec.ule_iff_le.mpr hle
                simp [h2] at hwt_br
              rw [show (6#64 : BitVec 64).toNat = 6 from rfl] at h1; omega
            prog_enter; prog_pure_n 6; prog_term
            refine pe_condBr_split ?_ ?_ <;> (
              intro htag0_br
              simp only [ProofLib.V4.Tactics.envGetList_cons, ProofLib.V4.Tactics.envGetList_nil, ProofLib.V4.Tactics.envGet_zero, ProofLib.V4.Tactics.envGet_succ, ProofLib.V4.Val.asBool] at htag0_br ⊢)
            · have htag0 : (keyVal.truncate 32) >>> 3 = 0#32 := by simpa using htag0_br
              have hdk_none := decodeKey_err_of_zero_tag hdv_k hhi_eq hwt_lt htag0
              obtain ⟨hlin, e, hmm, hp_e, hs_e, hbp_e, hbs_e⟩ := loopU_err_of_dk protoPrefixStep_polynomialEncoder_mergeField
                hdv0 hlen_le hgt hdk_none hloop_eq hb
              subst hlin
              ipm enter as [_hemp, [[[[[hcur', hd'], hh'], h8], h24], h48], hmsg]
              ipm have hm_own consuming hmsg by polyEncFlexOwn_to_own false block msgPtr curM
              ipm exit
              rw [pe_uninit_48_split_8 (ab 0 + 32#64), pe_bv64_add32_8 (ab 0)]
              prog_enter; prog_pure_n 5; prog_term; prog_term
              have htag5 : (0x8000000000000006#64 : BitVec 64) - 1#64 = 0x8000000000000000#64 + BitVec.ofNat 64 5 := by decide
              rw [htag5]
              refine Entails.trans ?_ (wp_pe_4 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
                physAvail slotsAvail ext cfg ab hext rfl .lengthDelimited curM 5 (by decide) [] (by decide)
                curPhys curSlots e hab0 hmm hp_e hbp_e (by dsimp only [pePhysNeed]; omega) (by dsimp only [peSlotsNeed]; omega)
                _ (prostSubCursorOwn_forget_slice bufPtrPtr slicePtr dataPtr bs rest))
              rw [show ptsTo (ab 0 + 40#64) .full ([] : List (BitVec 8)) = emp from AtomSep.ptsTo_nil _ _,
                show ab 0 + BitVec.ofNat 64 (32 + (8 + ([] : List (BitVec 8)).length)) = ab 0 + 40#64 from rfl]
              sep_perm
            · have htag_ne0 : (keyVal.truncate 32) >>> 3 ≠ 0#32 := by simpa using htag0_br
              obtain ⟨wt_f, hwt_tr8, _, _, hdk⟩ := decodeKey_ok_of_checks hdv_k hhi_eq hwt_lt htag_ne0
              let tag : BitVec 32 := (keyVal.truncate 32) >>> 3
              have hih_next := fun m' c' p' s' (hlt : c'.length < cur.length) hle hpt hpo =>
                ih c'.length (by omega) m' c' p' s' (Nat.le_refl _) hle hpt hpo
              prog_enter; prog_pure_n 3; prog_term
              refine pe_condBr_split ?_ ?_ <;> (
                intro ht1_br
                simp only [ProofLib.V4.Tactics.envGetList_cons, ProofLib.V4.Tactics.envGetList_nil, ProofLib.V4.Tactics.envGet_zero, ProofLib.V4.Tactics.envGet_succ, ProofLib.V4.Val.asBool] at ht1_br ⊢)
              · have ht1_eq : tag = 1#32 := by simpa [tag] using ht1_br
                exact Entails.trans (by sep_perm) (wp_pe_u32_arm deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
                  physAvail slotsAvail ext cfg ab hext rest0 len hab0 hbs_max hdv0 hr0_le hlen_le curM cur rest
                  keyVal wt_f curPhys curSlots hcur_le hpts_cur hpolys_cur hgt hlt_dv hwt_lt hwt_tr8
                  (by dsimp only [tag] at ht1_eq; rwa [← ht1_eq]) hloop_eq hb hih_next)
              · have ht1_ne : tag ≠ 1#32 := by simpa [tag] using ht1_br
                prog_enter; prog_pure_n 3; prog_term
                refine pe_condBr_split ?_ ?_ <;> (
                  intro ht2_br
                  simp only [ProofLib.V4.Tactics.envGetList_cons, ProofLib.V4.Tactics.envGetList_nil, ProofLib.V4.Tactics.envGet_zero, ProofLib.V4.Tactics.envGet_succ, ProofLib.V4.Val.asBool] at ht2_br ⊢)
                · have ht2_eq : tag = 2#32 := by simpa [tag] using ht2_br
                  exact Entails.trans (by sep_perm) (wp_pe_vec_arm deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
                    physAvail slotsAvail ext cfg ab true hext rest0 len hab0 hbs_max hgrow_min hdv0 hr0_le hlen_le
                    curM cur rest keyVal wt_f curPhys curSlots hcur_le hpts_cur hpolys_cur hgt hlt_dv hwt_lt hwt_tr8
                    (by dsimp only [tag] at ht2_eq; rwa [← ht2_eq]) hloop_eq hb hih_next)
                · have ht2_ne : tag ≠ 2#32 := by simpa [tag] using ht2_br
                  prog_enter; prog_pure_n 3; prog_term
                  refine pe_condBr_split ?_ ?_ <;> (
                    intro ht3_br
                    simp only [ProofLib.V4.Tactics.envGetList_cons, ProofLib.V4.Tactics.envGetList_nil, ProofLib.V4.Tactics.envGet_zero, ProofLib.V4.Tactics.envGet_succ, ProofLib.V4.Val.asBool] at ht3_br ⊢)
                  · have ht3_ne : tag ≠ 3#32 := by simpa [tag] using ht3_br
                    have hlin := loopU_step_not_canon hgt hdk
                      (by simp [polyEncStepCanon, tag, ht1_ne, ht2_ne, ht3_ne]) hb
                    subst hlin
                    have ⟨hc_p, hc_s⟩ := loopBudgetU_has_step_lin hgt rfl hb
                    prog_enter; prog_pure_n 4
                    refine wpProgOps_call_ext_gpr1
                      (F := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24 ∗ ptsToUninit (ab 0 + 32#64) 48 ∗
                        PolyEncFlexOwn false block msgPtr curM)
                      (xs := [keyVal &&& 7#64, tag.zeroExtend 64, bufPtrPtr, 97#64]) rfl
                      (hext.skip rfl wt_f tag 97 rest curPhys curSlots (by omega)) rfl rfl ?_ ?_
                    · dsimp only [peSkipPre]
                      ipm enter as [_hemp, [[[[[hcur', hd'], hh'], h8], h24], h48], hmsg]
                      ipm frame!
                      exact ⟨by simpa [BitVec.truncate] using hwt_tr8.symm, by omega, by omega⟩
                    · intro retSk
                      dsimp only [peSkipPost]
                      rcases hsk : skipField wt_f tag rest 97 with esk | rest'
                      · ipm enter as [⟨pa', sa', [pure hpe, hb', hs', hd', herr, hh']⟩, [h8, h24, h48, hmsg]]
                        rcases hpe with ⟨hpa_sk, hsa_sk⟩
                        ipm have [pure hne0, herr] consuming herr by pe_err_ptr_ne_zero
                        have hmf_sk_err : PolynomialEncoder.mergeField curM tag wt_f rest 97 = .error esk := by
                          simp [PolynomialEncoder.mergeField, beq_eq_false_iff_ne.mpr ht1_ne,
                            beq_eq_false_iff_ne.mpr ht2_ne, beq_eq_false_iff_ne.mpr ht3_ne, hsk]; rfl
                        obtain ⟨_, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field protoPrefixStep_polynomialEncoder_mergeField
                          hdv0 hlen_le hgt hdk hmf_sk_err hloop_eq hb
                        ipm have hm_own consuming hmsg by polyEncFlexOwn_to_own false block msgPtr curM
                        ipm have herr1 consuming herr by prostDecodeErrOwn_mono block retSk (by decide : 0 ≤ 1)
                        ipm exit
                        prog_pure_n 4; prog_term
                        refine pe_condBr_false (by simpa using hne0) ?_
                        simp only [ProofLib.V4.Tactics.envGetList_cons, ProofLib.V4.Tactics.envGetList_nil, ProofLib.V4.Tactics.envGet_zero, ProofLib.V4.Tactics.envGet_succ]
                        prog_enter; prog_term; prog_term
                        exact Entails.trans (by sep_perm) (wp_pe_7 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
                          physAvail slotsAvail ext cfg ab .lengthDelimited curM retSk pa' sa' e hab0 hmm
                          (by dsimp only [pePhysNeed]; omega) (by dsimp only [peSlotsNeed]; omega))
                      · ipm enter as [[pure hret_sk, hcur2, hd2, hh2], [h8, h24, h48, hmsg]]
                        have ⟨hle_sk, _⟩ := skipField_suffix hsk
                        have hmf_sk_ok : PolynomialEncoder.mergeField curM tag wt_f rest 97 = .ok (curM, rest') := by
                          simp [PolynomialEncoder.mergeField, beq_eq_false_iff_ne.mpr ht1_ne,
                            beq_eq_false_iff_ne.mpr ht2_ne, beq_eq_false_iff_ne.mpr ht3_ne, hsk]; rfl
                        have ⟨hloop', hb'⟩ := loopU_ok_of_field protoPrefixStep_polynomialEncoder_mergeField hgt hdk hmf_sk_ok
                          (costP := 0) (costS := 0) (nextF := ()) (nextPhys := curPhys) (nextSlots := curSlots)
                          (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩) (fun h => by cases h)
                          (Nat.le_refl _) (Nat.le_refl _) hloop_eq hb
                        ipm exit
                        prog_pure_n 4; prog_term
                        refine pe_condBr_true (by simp [hret_sk]) ?_
                        simp only [ProofLib.V4.Tactics.envGetList_cons, ProofLib.V4.Tactics.envGetList_nil, ProofLib.V4.Tactics.envGet_zero, ProofLib.V4.Tactics.envGet_succ]
                        exact Entails.trans (by sep_perm) (hih_next curM rest' curPhys curSlots
                          (by omega) (by omega) (by omega) (by omega) hloop' hb')
                  · have ht3_eq : tag = 3#32 := by simpa [tag] using ht3_br
                    exact Entails.trans (by sep_perm) (wp_pe_vec_arm deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
                      physAvail slotsAvail ext cfg ab false hext rest0 len hab0 hbs_max hgrow_min hdv0 hr0_le hlen_le
                      curM cur rest keyVal wt_f curPhys curSlots hcur_le hpts_cur hpolys_cur hgt hlt_dv hwt_lt hwt_tr8
                      (by dsimp only [tag] at ht3_eq; rwa [← ht3_eq]) hloop_eq hb hih_next)

private theorem wp_pe_entry (hext : PeExtCalls deps bufPtrPtr slicePtr dataPtr dq bs ext)
    (wt : WireType) (wtVal : BitVec 64)
    (hab0 : (ab 0).toNat + 80 ≤ 2 ^ 64) (hwt_tr : wtVal.truncate 8 = wt.toU32.truncate 8)
    (hbs_max : bs.length ≤ deps.maxWireLen)
    (hpts_max : msg.pts.length + bs.length ≤ deps.maxVecCap)
    (hpolys_max : msg.polys.length + bs.length ≤ deps.maxVecCap)
    (hgrow_min : mode = .linear → 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots)
    (hcan : mode = .canon → (mergeMsgCanon PolynomialEncoder.mergeField polyEncStepCanon wt () msg bs 98).isSome = true)
    (hphys : pePhysNeed deps msg bs wt ≤ physAvail)
    (hslots : peSlotsNeed deps msg bs wt ≤ slotsAvail) :
    (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24 ∗ ptsToUninit (ab 0 + 32#64) 48 ∗
      PolyEncFlexOwn (mode == .canon) block msgPtr msg ∗
      ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail) ⊢
    PeWp deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail ext cfg ab
      wt 0 [.int .w64 wtVal, .int .w64 msgPtr, .int .w64 bufPtrPtr] := by
  have hmax_lt := deps.h_maxWireLen_lt
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  prog_enter; prog_pure_n 5; prog_term
  refine pe_condBr_split ?_ ?_ <;> (
    intro hwt_br
    simp only [ProofLib.V4.Tactics.envGetList_cons, ProofLib.V4.Tactics.envGetList_nil,
      ProofLib.V4.Tactics.envGet_zero, ProofLib.V4.Tactics.envGet_succ, ProofLib.V4.Val.asBool] at hwt_br ⊢)
  · have hwt_ne := pe_wt_byte_ne2 hwt_tr (by simpa using hwt_br)
    have hlin := entry_err_wt_is_linear hwt_ne hcan; subst hlin
    have hmm : mergeMessage PolynomialEncoder.mergeField wt msg bs 98 =
        .error (.unexpectedWireType .lengthDelimited wt) := by
      simp [mergeMessage, checkWireType, Bind.bind, Except.bind, Ne.symm hwt_ne]
    have hp_need : deps.errPhys ≤ pePhysNeed deps msg bs wt := by
      dsimp only [pePhysNeed, msgPhysNeedU, mergePhysNeed]; rw [hmm]; dsimp only; omega
    have hs_need : deps.errSlots ≤ peSlotsNeed deps msg bs wt := by
      dsimp only [peSlotsNeed, msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed]; rw [hmm]; dsimp only; omega
    ipm enter as [h8, h24, h48, hmsg, hbuf, hd, hh]
    ipm have hm_own consuming hmsg by polyEncFlexOwn_to_own false block msgPtr msg
    ipm exit
    rw [pe_uninit_48_for_err16 (ab 0 + 32#64), pe_bv64_add32_8 (ab 0), pe_bv64_add32_10 (ab 0)]
    prog_enter; prog_pure_n 10; prog_store; prog_store; prog_term; prog_term
    simp only [ProofLib.V4.Tactics.val_encodeLE_w64, ProofLib.V4.Tactics.val_encodeLE_w16]
    have htag6 : (0x8000000000000006#64 : BitVec 64) = 0x8000000000000000#64 + BitVec.ofNat 64 6 := by decide
    rw [htag6]
    refine Entails.trans ?_ (wp_pe_6 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
      physAvail slotsAvail ext cfg ab hext rfl wt msg 6 (by decide)
      (leBytes16 (ProofLib.V4.bvInsertBits 8 8 (BitVec.zeroExtend 16 (BitVec.truncate 8 wtVal)) 2#16)) (by simp [leBytes16])
      physAvail slotsAvail _ hab0 hmm (by omega) (by omega) (by omega) (by omega)
      _ (Entails.trans (prostSubCursorOwn_init bufPtrPtr slicePtr dataPtr bs)
        (prostSubCursorOwn_forget_slice bufPtrPtr slicePtr dataPtr bs bs)))
    simp only [leBytes16, List.length_cons, List.length_nil]
    rw [show ab 0 + BitVec.ofNat 64 (32 + (8 + 2)) = ab 0 + 42#64 from rfl]
    sep_perm
  · have hwt_eq := pe_wt_byte_eq2 hwt_tr (by simpa using hwt_br); subst hwt_eq
    have ⟨hdv_p, hdv_s⟩ := need_ge_varint_u deps (by decide : 1 ≤ 1) hphys hslots
    have hdv_can := entry_dv_ok_or_lin hcan
    ipm enter as [h8, h24, h48, hmsg, hbuf, hd, hh]
    ipm have hcur consuming hbuf by prostSubCursorOwn_init bufPtrPtr slicePtr dataPtr bs
    ipm exit
    prog_enter; prog_pure_n 6
    refine wpProgOps_call_ext_gpr2
      (F := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24 ∗ ptsToUninit (ab 0 + 32#64) 48 ∗
        PolyEncFlexOwn (mode == .canon) block msgPtr msg)
      (xs := [bufPtrPtr]) rfl (hext.dv bs physAvail slotsAvail hbs_max hdv_can) rfl rfl ?_ ?_
    · dsimp only [peDvPre]
      ipm enter as [_hemp, [[[[[h8, h24], h48], hmsg], hd], hh], hcur]
      ipm frame!
    · intro ret0 ret1
      dsimp only [peDvPost]
      rcases hdv0 : decodeVarint bs with edv | ⟨len, rest0⟩
      · ipm enter as [⟨pa', sa', [pure hpe, hb', hs', hd', herr, hh']⟩, [h8, h24, h48, hmsg]]
        rcases hpe with ⟨hret_dv, hpa_dv, hsa_dv⟩
        have hlin := entry_err_dv_is_linear hdv0 hcan; subst hlin
        have hmm : mergeMessage PolynomialEncoder.mergeField .lengthDelimited msg bs 98 = .error edv := by
          simp [mergeMessage, checkWireType, Bind.bind, Except.bind, hdv0]
        have hp_need : deps.varintPhys ≤ pePhysNeed deps msg bs .lengthDelimited := by
          dsimp only [pePhysNeed, msgPhysNeedU, mergePhysNeed]; rw [hmm]; dsimp only; omega
        have hs_need : deps.varintSlots ≤ peSlotsNeed deps msg bs .lengthDelimited := by
          dsimp only [peSlotsNeed, msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed]; rw [hmm]; dsimp only; omega
        ipm have hm_own consuming hmsg by polyEncFlexOwn_to_own false block msgPtr msg
        ipm have herr1 consuming herr by prostDecodeErrOwn_mono block ret1 (by decide : 0 ≤ 1)
        ipm exit
        prog_pure_n 4; prog_term
        refine pe_condBr_true (by simp [hret_dv]) ?_
        simp only [ProofLib.V4.Tactics.envGetList_cons, ProofLib.V4.Tactics.envGetList_nil, ProofLib.V4.Tactics.envGet_zero, ProofLib.V4.Tactics.envGet_succ]
        exact Entails.trans (by sep_perm) (wp_pe_7 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
          physAvail slotsAvail ext cfg ab .lengthDelimited msg ret1 pa' sa' edv hab0 hmm (by omega) (by omega))
      · ipm enter as [[pure hpok, hcur', hd', hh'], [h8, h24, h48, hmsg]]
        have ⟨hlt0, hr0_sub⟩ := decodeVarint_suffix hdv0
        have hr0_le : rest0.length ≤ bs.length := Nat.le_of_lt hlt0
        have hr0_lt64 : rest0.length < 2 ^ 64 := by omega
        ipm have [pure hcur_p, hcur_buf] consuming hcur' by
          (show ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest0 ⊢ _ from Entails.rfl)
        ipm have [pure hbuf_p, hbp, hsp0, hsp8] consuming hcur_buf by
          (show ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - rest0.length)) rest0 ⊢ _ from Entails.rfl)
        ipm exit
        prog_pure_n 4; prog_term
        refine pe_condBr_false (by simp [hpok.1]) ?_
        simp only [ProofLib.V4.Tactics.envGetList_cons, ProofLib.V4.Tactics.envGetList_nil, ProofLib.V4.Tactics.envGet_zero, ProofLib.V4.Tactics.envGet_succ]
        rw [hpok.2]
        prog_enter; prog_load; prog_pure_n 2; prog_load; prog_pure_n 2; prog_term
        have hrefold_r0 :
            (ptsToU64 bufPtrPtr .full slicePtr ∗
              ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - rest0.length)) ∗
              ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 rest0.length)) ⊢
            ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest0 := by
          unfold ProstSubCursorOwn ProstBufCursorOwn
          ipm enter as [h1, h2, h3]
          ipm goal split
          · exact hcur_p
          · ipm goal split
            · exact hbuf_p
            · ipm frame!
        refine pe_condBr_split ?_ ?_ <;> (
          intro hlen_br
          simp only [ProofLib.V4.Tactics.envGetList_cons, ProofLib.V4.Tactics.envGetList_nil, ProofLib.V4.Tactics.envGet_zero, ProofLib.V4.Tactics.envGet_succ, ProofLib.V4.Val.asBool] at hlen_br ⊢)
        · have hlen_le : len.toNat ≤ rest0.length := by
            have h1 : len.toNat ≤ (BitVec.ofNat 64 rest0.length).toNat :=
              BitVec.ule_iff_le.mp (by simpa using hlen_br)
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr0_lt64] at h1; exact h1
          have hb0 := loopBudgetU_init protoPrefixStep_polynomialEncoder_mergeField hdv0 hlen_le hcan hphys hslots
          ipm enter as [_hemp, [[[[[[[[hd', hh'], h8], h24], h48], hmsg], hbp], hsp0], hsp8]]
          ipm have hcur0 consuming [hbp, hsp0, hsp8] by hrefold_r0
          ipm exit
          rw [sub_len_bv_u hr0_lt64 hlen_le]
          prog_enter; prog_pure_n 2; prog_term; prog_term
          exact Entails.trans (by sep_perm) (wp_pe_loop deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
            physAvail slotsAvail ext cfg ab hext rest0 len hab0 hbs_max hgrow_min hdv0 hr0_sub hr0_le hlen_le
            rest0.length msg rest0 physAvail slotsAvail (Nat.le_refl _) (Nat.le_refl _)
            (by omega) (by omega) rfl hb0)
        · have hlen_gt : rest0.length < len.toNat := by
            have h1 : ¬ (len.toNat ≤ (BitVec.ofNat 64 rest0.length).toNat) := by
              intro hle; have h2 : len.ule (BitVec.ofNat 64 rest0.length) = true := BitVec.ule_iff_le.mpr hle
              simp [h2] at hlen_br
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr0_lt64] at h1; omega
          have hlin := entry_err_len_is_linear hdv0 hlen_gt hcan; subst hlin
          have hnone : CryptoVerification.SpqrV1.Prost.MessageMerge.mergeMessageBin PolynomialEncoder.mergeField .lengthDelimited msg bs 97 = none := by
            simp [CryptoVerification.SpqrV1.Prost.MessageMerge.mergeMessageBin, hdv0, Except.toOption, hlen_gt]
          obtain ⟨e, hmm⟩ := LibsignalBinary.Proofs.Spqr.ProtoMergeStep.mergeMessage_of_bin_none
            protoPrefixStep_polynomialEncoder_mergeField hnone
          have hp_need : deps.errPhys ≤ pePhysNeed deps msg bs .lengthDelimited := by
            dsimp only [pePhysNeed, msgPhysNeedU, mergePhysNeed]; rw [hmm]; dsimp only; omega
          have hs_need : deps.errSlots ≤ peSlotsNeed deps msg bs .lengthDelimited := by
            dsimp only [peSlotsNeed, msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed]; rw [hmm]; dsimp only; omega
          ipm enter as [_hemp, [[[[[[[[hd', hh'], h8], h24], h48], hmsg], hbp], hsp0], hsp8]]
          ipm have hcur0 consuming [hbp, hsp0, hsp8] by hrefold_r0
          ipm have hm_own consuming hmsg by polyEncFlexOwn_to_own false block msgPtr msg
          ipm exit
          rw [pe_uninit_48_split_8 (ab 0 + 32#64), pe_bv64_add32_8 (ab 0)]
          prog_enter; prog_pure_n 1; prog_term; prog_term
          have htag7 : (0x8000000000000007#64 : BitVec 64) = 0x8000000000000000#64 + BitVec.ofNat 64 7 := by decide
          rw [htag7]
          refine Entails.trans ?_ (wp_pe_4 deps msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
            physAvail slotsAvail ext cfg ab hext rfl .lengthDelimited msg 7 (by decide) [] (by decide)
            physAvail slotsAvail e hab0 hmm (by omega) (by omega) (by omega) (by omega)
            _ (prostSubCursorOwn_forget_slice bufPtrPtr slicePtr dataPtr bs rest0))
          rw [show ptsTo (ab 0 + 40#64) .full ([] : List (BitVec 8)) = emp from AtomSep.ptsTo_nil _ _,
            show ab 0 + BitVec.ofNat 64 (32 + (8 + ([] : List (BitVec 8)).length)) = ab 0 + 40#64 from rfl]
          sep_perm

end PolynomialEncoderV5

/-! ## 5. Top-Level Public `AbiCallOk` Theorems -/

/-- Unified `0-sorry` `AbiCallOk` contract for `prost::encoding::message::merge<PolynomialEncoder>`
(`depth = 98`, `maxStack = 1`) over both `.linear` (`MallocngIface`) and `.canon` (`DeserHeap0`). -/
public theorem merge_polynomial_encoder_unified_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (msg : PolynomialEncoder) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (wt : WireType)
    (hbs_max : bs.length ≤ deps.maxWireLen)
    (hpts_max : msg.pts.length + bs.length ≤ deps.maxVecCap)
    (hpolys_max : msg.polys.length + bs.length ≤ deps.maxVecCap)
    (hgrow_min : mode = .linear → 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots)
    (hcan : mode = .canon →
      (mergeMsgCanon PolynomialEncoder.mergeField polyEncStepCanon wt () msg bs 98).isSome = true)
    (hcode : ctx ⊢ CodeAtomLoaded mergePolyEncoderAtom pl)
    (hven : AtomNoVeneers pl mergePolyEncoderAtom.id polyEncoderCallOffs) :
    AbiCallOk onExit (pl.atomAddr mergePolyEncoderAtom.id) ctx
      (prostMessageMergeUnifiedSpec (fun b p _ d => PolyEncFlexOwn (mode == .canon) b p d)
        PolynomialEncoderPBOwn PolynomialEncoder.mergeField
        heap block wt 98 1 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (msgPhysNeedU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepPhys deps.errPhys 1 wt () msg bs 98)
        (msgSlotsNeedU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepSlots deps.errSlots 1 wt () msg bs 98)
        (deps.stackNeedU 0 5424)) := by
  let ext := peExt deps bufPtrPtr slicePtr dataPtr dq bs
  have hlinked := pe_progLinked deps bufPtrPtr slicePtr dataPtr dq bs hgrow_min hcode hven
  have hext := peExtCalls_of_peExt deps bufPtrPtr slicePtr dataPtr dq bs
  refine abiCallOk_of_wpProgCall_gpr (P := peProg) (ext := ext) (tp := 0#64) (sym := 99) (ccId := 0)
    (nArgs := 3) (nRets := 1) hlinked rfl (Nat.le_refl _)
    (peMainPre mode heap block wt msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
      physAvail slotsAvail
      (msgPhysNeedU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepPhys deps.errPhys 1 wt () msg bs 98)
      (msgSlotsNeedU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepSlots deps.errSlots 1 wt () msg bs 98))
    (peMainPost heap block wt msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
      physAvail slotsAvail
      (msgPhysNeedU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepPhys deps.errPhys 1 wt () msg bs 98)
      (msgSlotsNeedU mode PolynomialEncoder.mergeField polyEncStepCanon deps.stepSlots deps.errSlots 1 wt () msg bs 98))
    (fun _ => by simp only [prostMessageMergeUnifiedSpec, ProofLib.Arm64.V5.aapcs64GprVals, peMainPre]; exact Entails.rfl)
    (fun _ _ => by
      simp only [prostMessageMergeUnifiedSpec, ProofLib.Arm64.V5.aapcs64GprVals, peMainPost]
      cases mergeMessage PolynomialEncoder.mergeField wt msg bs 98 <;> exact Entails.rfl) ?_
  intro xs hlen
  rcases xs with _ | ⟨wtVal, _ | ⟨msgA, _ | ⟨bufA, _ | _⟩⟩⟩ <;> simp at hlen
  dsimp only [peMainPre]
  ipm enter as [_hctx, [pure hp, hmsg, hbuf, hd, hh]]
  rcases hp with ⟨hwt_tr, rfl, rfl, _hrec, _hbs_lt62, hphys, hslots⟩
  ipm ctx clear [_hctx]
  ipm exit
  prog_inline
  intro ab _
  dsimp only [List.map, wpFnTerm]
  ipm enter as [[_hemp1, [[[hmsg, hbuf], hd], hh]], halloc]
  ipm have [pure hab0, h80, _hemp0] consuming halloc by Entails.of_eq (pe_midAllocaRes_eq ab)
  ipm have [h8, h24, h48] consuming h80 by Entails.of_eq (pe_uninit_split_80 (ab 0))
  ipm exit
  have hpost_eq :
      peMainPost heap block wt msgA bufA slicePtr dataPtr dq msg bs physAvail slotsAvail
        (pePhysNeed deps msg bs wt) (peSlotsNeed deps msg bs wt) [wtVal, msgA, bufA] =
      peMainPost heap block wt msgA bufA slicePtr dataPtr dq msg bs physAvail slotsAvail
        (pePhysNeed deps msg bs wt) (peSlotsNeed deps msg bs wt) [] :=
    funext fun r => by rcases r with _ | ⟨_, _ | _⟩ <;> rfl
  rw [hpost_eq]
  exact Entails.trans (by sep_perm) (wp_pe_entry deps msgA bufA slicePtr dataPtr dq msg bs
    physAvail slotsAvail ext { tlsBase := 0#64 } ab hext wt wtVal hab0 hwt_tr hbs_max hpts_max hpolys_max
    hgrow_min hcan hphys hslots)

/-- Verified `0-sorry` `AbiCallOk` contract for `prost::encoding::message::merge<PolynomialEncoder>`
(`depth = 98`, `maxStack = 1`). -/
public theorem merge_polynomial_encoder_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrProtoCodecDeps onExit pl ctx m)
    (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (msg : PolynomialEncoder) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (wt : WireType)
    (hbs_max : bs.length ≤ deps.maxWireLen)
    (hpts_max : msg.pts.length + bs.length ≤ deps.maxVecCap)
    (hpolys_max : msg.polys.length + bs.length ≤ deps.maxVecCap)
    (hgrow_min : 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots)
    (hcode : ctx ⊢ CodeAtomLoaded mergePolyEncoderAtom pl)
    (hven : AtomNoVeneers pl mergePolyEncoderAtom.id polyEncoderCallOffs) :
    AbiCallOk onExit (pl.atomAddr mergePolyEncoderAtom.id) ctx
      (prostMessageMergeSpec PolynomialEncoderPBOwn PolynomialEncoder.mergeField
        m.Heap m.Block wt 98 1 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (mergePhysNeed PolynomialEncoder.mergeField deps.stepPhys deps.errPhys 1 wt msg bs 98)
        (mergeSlotsNeed PolynomialEncoder.mergeField deps.stepSlots deps.errSlots 1 wt msg bs 98)
        (deps.levelStackNeed 0)) :=
  merge_polynomial_encoder_unified_atom_ok (spqrProtoCodecDepsToU deps) msgPtr bufPtrPtr slicePtr
    dataPtr dq msg bs physAvail slotsAvail wt hbs_max hpts_max hpolys_max
    (fun _ => hgrow_min) (fun h => nomatch h) hcode hven

end LibsignalBinary.Proofs.Spqr.ProtoMergePolyEnc
