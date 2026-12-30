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
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import LibsignalBinary.Proofs.SpqrV1.Prost.MessageMerge.Append
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.RawVec
import LibsignalBinary.Proofs.Spqr.ProtoMergeLoop
import LibsignalBinary.Proofs.Spqr.ProtoMergePolyVec
import GeneratedLean.VDec.SpqrV5MergePolyDecDecomp
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# SPQR v1.6.0 `PolynomialDecoder` `prost::encoding::message::merge` Proof (`ProtoMergePolyDec`)

Clean-room ProofLib V5 (`MidProg` + `Arm64ProgLinked`) verification of `mergePolyDecoderAtom`
(`depth = 98`, `maxStack = 1`, `alloca 0:80` = 8B pad + 24B local `Vec<u8>` + 48B `DecodeErrorKind`).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ProtoMergePolyDec

open Arm64
open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiCallOk Entails emp
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsTo_append ptsToUninit_split
  length_leBytes64 ptsToU64_to_uninit
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_relocs)
open ProofLib.V4 (AllocaId BlockId SymId Val V4CallSpec wpBlockTerm)
open ProofLib.Arm64.V4 (Arm64CallCfg Arm64EnvCtx FrameChunksAbLayout allocaRes arm64V4Arch)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec matchGprList)
open ProofLib.Core.V5 (MidFn MidProg progArch wpProgCall wpBlockTerm_loop_gen)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall_gpr fnSpecAt_of_abiCallOk_gpr
  wpProgOps_call_ext_gpr0 wpProgOps_call_ext_gpr0_bupd
  wpProgOps_call_ext_gpr1 wpProgOps_call_ext_gpr1_bupd
  wpProgOps_call_ext_gpr2 wpProgOps_call_ext_gpr2_bupd
)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (PolynomialDecoder pbToProtoPolyDecoder)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType DecodeErr decodeVarint decodeKey checkWireType skipField
  mergeUint32 mergeBool mergeBytes mergeRepeatedBytes mergeMessage
)
open CryptoVerification.SpqrV1.Prost.MessageMerge (
  mergeLoopBin protoPrefixStep_polynomialDecoder_mergeField
)
open LibsignalBinary.Proofs.Wire.Prost (ProstStackEntry)
open LibsignalBinary.Proofs.Spqr.Defs (
  extRustDeallocSym extProstDecodeErrorFromSym extProstDecodeErrorPushSym extGrowOneVecU8Sym
  SpqrByteVecOwn SpqrByteVecSliceOwn
)
open LibsignalBinary.Proofs.Spqr.RawVec (rawVecGrowOneCap)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (PolynomialDecoderPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn ProstDecodeErrOwn prostMessageMergeSpec)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (
  mergePolyDecoderAtom decodeVarintAtom skipFieldAtom bytesMergeAtom
  decodeVarint_suffix mergeBytes_suffix ProstSubCursorOwn prostErrStepPhys prostErrStepSlots
  prostDecodeErrOwn_mono mergePhysNeed mergeSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (AtomNoVeneers SpqrProtoCodecDeps)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLoop (
  mergeBool_ne mergeBool_err mergeBool_ok mergeRepeatedBytes_ne mergeRepeatedBytes_err mergeRepeatedBytes_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyVec (
  elem_slot_bound polyDec_pts_bound_step mergeMessage_count_le uninit_24_split_8_8_8
  sc24_empty_unpack sc24_hdr_to_uninit sc24_unpack_q_u64 sc24_q_u64_to_uninit
  madd_len24 add_len1 nestedVecBody_eq_ent uninit_push_slot_split_madd
)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (
  BudgetMode mergeMsgCanon msgPhysNeedU msgSlotsNeedU LoopBudgetU
  loopBudgetU_has_step_lin loopBudgetU_decode_varint_ok_or_lin
  loopU_err_of_field loopU_step_not_canon loopU_step_canon_info loopU_ok_of_field
  polyCapAt_succ_of_lt polyCapAt_succ_of_eq polyCapAt_eq_self_iff
  MaybeExactNestedByteVecOwn maybeZeroCapByteVec_of_words PolyDecFlexOwn polyDecFlexOwn_to_own
  prostMessageMergeUnifiedSpec bytesCostP bytesCostS growVecCostP growVecCostS
  SpqrProtoCodecDepsU err_from_uninit_u_ok err_push_wrap_u_ok
  sub_decode_varint_u_ok sub_skip_field_u_ok sub_bytes_merge_u_ok
)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (
  spqrProtoCodecDepsToU stackNeedU_varint_le stackNeedU_bytes_le stackNeedU_growVec_le
  loopBudgetU_varint_le entry_dv_ok_or_lin maybeExactNestedByteVec_open maybeExactNestedByteVec_push
  polyDecStepCanon
)
open GeneratedLean.VDec.SpqrV5MergePolyDecDecomp (
  spqrMergePolyDec_cc spqrMergePolyDec_ccTable spqrMergePolyDec_hints
  spqrMergePolyDec_l2 spqrMergePolyDec_lowerSoundWith
)

@[expose] public def polyDecoderCallOffs : List Nat :=
  [0x34, 0x74, 0xb4, 0xf8, 0x128, 0x148, 0x160, 0x190, 0x1ac, 0x268, 0x2ac, 0x2f0, 0x338, 0x358, 0x380]

/-! ## 1. Pure `mergeMessage` `pts` Length-Bound Preservation -/

private theorem polyDec_mergeField_pts_step (m : PolynomialDecoder) (tag : BitVec 32)
    (wt : WireType) (rest : List (BitVec 8)) (d : Nat) (m' : PolynomialDecoder) (rest' : List (BitVec 8))
    (hok : PolynomialDecoder.mergeField m tag wt rest d = .ok (m', rest')) :
    m'.pts.length + rest'.length ≤ m.pts.length + rest.length + 1 := by
  have hle := (protoPrefixStep_polynomialDecoder_mergeField m tag wt d).length_le hok
  unfold PolynomialDecoder.mergeField at hok
  by_cases h1 : tag == 1#32
  · simp only [h1, ↓reduceIte] at hok
    rcases hm : mergeUint32 wt rest with _ | ⟨_, _⟩ <;> simp [hm, Bind.bind, Except.bind] at hok
    rcases hok with ⟨rfl, rfl⟩; dsimp only; omega
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok
    by_cases h2 : tag == 2#32
    · simp only [h2, ↓reduceIte] at hok
      rcases hm : mergeUint32 wt rest with _ | ⟨_, _⟩ <;> simp [hm, Bind.bind, Except.bind] at hok
      rcases hok with ⟨rfl, rfl⟩; dsimp only; omega
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases h3 : tag == 3#32
      · simp only [h3, ↓reduceIte] at hok; unfold mergeRepeatedBytes at hok
        rcases hm : mergeBytes wt rest with _ | ⟨_, _⟩ <;> simp [hm, Bind.bind, Except.bind] at hok
        rcases hok with ⟨rfl, rfl⟩; have ⟨hlt, _⟩ := mergeBytes_suffix hm
        dsimp only; rw [List.length_append, List.length_singleton]; omega
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hok
        by_cases h4 : tag == 4#32
        · simp only [h4, ↓reduceIte] at hok
          rcases hm : mergeBool wt rest with _ | ⟨_, _⟩ <;> simp [hm, Bind.bind, Except.bind] at hok
          rcases hok with ⟨rfl, rfl⟩; dsimp only; omega
        · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hok
          rcases hm : skipField wt tag rest d with _ | _ <;> simp [hm, Bind.bind, Except.bind] at hok
          rcases hok with ⟨rfl, rfl⟩; omega

public theorem polyDec_mergeMessage_pts_le {wt : WireType} {m m' : PolynomialDecoder}
    {bs rest' : List (BitVec 8)} {d : Nat}
    (hok : mergeMessage PolynomialDecoder.mergeField wt m bs d = .ok (m', rest')) :
    m'.pts.length + rest'.length ≤ m.pts.length + bs.length :=
  mergeMessage_count_le protoPrefixStep_polynomialDecoder_mergeField polyDec_mergeField_pts_step hok

/-! ## 2. Clean-Room V5 `MidProg` & External Call Specs -/

private abbrev pdSelfSym : SymId := 99

private def pdMidFn : MidFn :=
  { fn := spqrMergePolyDec_l2, cc := 0,
    abPred := FrameChunksAbLayout spqrMergePolyDec_hints.frameSize spqrMergePolyDec_hints.chunks }

private def pdProg : MidProg := MidProg.add MidProg.empty pdSelfSym pdMidFn

private def pdSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr decodeVarintAtom.id + 0#64 + 0#64
  | 1 => pl.symAddr extProstDecodeErrorFromSym + 0#64
  | 2 => pl.atomAddr skipFieldAtom.id + 0#64 + 0#64
  | 3 => pl.atomAddr bytesMergeAtom.id + 0#64 + 0#64
  | 4 => pl.symAddr extGrowOneVecU8Sym + 0#64
  | 9 => pl.symAddr extRustDeallocSym + 0#64
  | 11 => pl.symAddr extProstDecodeErrorPushSym + 0#64
  | 99 => pl.atomAddr mergePolyDecoderAtom.id
  | s => match spqrMergePolyDec_hints.syms.find? (fun d => d.sym == s) with
    | some d => pl.resolveTarget d.target d.addend | none => 0#64

private def pdStackOf (mcs : Nat) (s : SymId) : Nat := if s == pdSelfSym then 160 + mcs else mcs

private theorem pdSymAddr_syms (pl : LinkPlacement) :
    ∀ d ∈ spqrMergePolyDec_hints.syms, pdSymAddr pl d.sym = pl.resolveTarget d.target d.addend := by
  intro d hd
  rcases hd with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, hnil⟩⟩⟩⟩⟩ <;> [rfl; rfl; rfl; rfl; rfl; nomatch hnil]

private theorem pd_atomVeneersLoaded {pl : LinkPlacement}
    (hven : AtomNoVeneers pl mergePolyDecoderAtom.id polyDecoderCallOffs) :
    emp ⊢ AtomVeneersLoaded mergePolyDecoderAtom pl := by
  refine atomVeneersLoaded_of_relocs fun r hr hkind => ?_
  have hall : mergePolyDecoderAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then polyDecoderCallOffs.contains r.offset else true) = true := by decide
  have hmem := (List.all_eq_true.mp hall) r hr
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by rcases hkind with h | h <;> simp [h]
  simp only [hk, ↓reduceIte, List.contains_eq_mem, decide_eq_true_eq] at hmem
  exact LibsignalBinary.Proofs.Spqr.ProtoMergeStep.veneerAt_of_all hven hmem

private def gprAt : List (BitVec 64) → Nat → BitVec 64
  | x :: _, 0 => x | _ :: xs, n + 1 => gprAt xs n | [], _ => 0#64

private def dvV5Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bufPtrPtr slicePtr basePtr : BitVec 64) (dq : Dfrac) (baseBs cur : List (BitVec 8))
    (pa sa physNeed slotsNeed : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 1 1 2
    (fun xs => ⌜gprAt xs 0 = bufPtrPtr ∧ physNeed ≤ pa ∧ slotsNeed ≤ sa⌝ ∗
      ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur ∗ ptsTo basePtr dq baseBs ∗ heap pa sa)
    (fun _ rs => match decodeVarint cur with
      | .ok (val, cur') => ⌜gprAt rs 0 = 0#64 ∧ gprAt rs 1 = val⌝ ∗
          ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur' ∗ ptsTo basePtr dq baseBs ∗ heap pa sa
      | .error _ => ∃ₛ pa' sa', ⌜gprAt rs 0 = 1#64 ∧ pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa'⌝ ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
          ptsTo basePtr dq baseBs ∗ ProstDecodeErrOwn block (gprAt rs 1) 0 ∗ heap pa' sa')

private def errFromV5Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (kindPtr : BitVec 64) (initBytes : List (BitVec 8)) (maxStack pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 2 1 1
    (fun xs => ⌜gprAt xs 0 = kindPtr ∧ kindPtr.toNat + 48 ≤ 2 ^ 64 ∧ initBytes.length ≤ 48 ∧ 8 ≤ initBytes.length ∧
      (∃ k < 11, initBytes.take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k)) ∧
      prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa⌝ ∗ ptsTo kindPtr .full initBytes ∗
      ptsToUninit (kindPtr + BitVec.ofNat 64 initBytes.length) (48 - initBytes.length) ∗ heap pa sa)
    (fun _ rs => ptsToUninit kindPtr 48 ∗ ProstDecodeErrOwn block (gprAt rs 0) maxStack ∗
      heap (pa - prostErrStepPhys) (sa - prostErrStepSlots))

private def skipV5Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (tag : BitVec 32) (depth : Nat) (bufPtrPtr slicePtr basePtr : BitVec 64)
    (dq : Dfrac) (baseBs cur : List (BitVec 8)) (pa sa physNeed slotsNeed : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 3 4 1
    (fun xs => ⌜(gprAt xs 0).truncate 8 = wt.toU32.truncate 8 ∧ (gprAt xs 1).truncate 32 = tag ∧
      gprAt xs 2 = bufPtrPtr ∧ (gprAt xs 3).truncate 32 = BitVec.ofNat 32 depth ∧
      depth < 2 ^ 32 ∧ physNeed ≤ pa ∧ slotsNeed ≤ sa⌝ ∗
      ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur ∗ ptsTo basePtr dq baseBs ∗ heap pa sa)
    (fun _ rs => match skipField wt tag cur depth with
      | .ok cur' => ⌜gprAt rs 0 = 0#64⌝ ∗
          ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur' ∗ ptsTo basePtr dq baseBs ∗ heap pa sa
      | .error _ => ∃ₛ pa' sa', ⌜pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa'⌝ ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
          ptsTo basePtr dq baseBs ∗ ProstDecodeErrOwn block (gprAt rs 0) 0 ∗ heap pa' sa')

private def bytesV5Spec (fresh : Bool) (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (vecPtr bufPtrPtr slicePtr basePtr : BitVec 64) (dq : Dfrac)
    (oldBs baseBs cur : List (BitVec 8)) (pa sa physNeed slotsNeed : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 4 3 1
    (fun xs => ⌜(gprAt xs 0).truncate 8 = wt.toU32.truncate 8 ∧ gprAt xs 1 = vecPtr ∧ gprAt xs 2 = bufPtrPtr ∧
      cur.length < 2 ^ 62 ∧ physNeed ≤ pa ∧ slotsNeed ≤ sa⌝ ∗
      LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base.MaybeZeroCapByteVecOwn fresh block vecPtr oldBs ∗
      ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur ∗ ptsTo basePtr dq baseBs ∗ heap pa sa)
    (fun _ rs => match mergeBytes wt cur with
      | .ok (newBs, cur') => ∃ₛ pa' sa', ⌜gprAt rs 0 = 0#64 ∧ pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa'⌝ ∗
          SpqrByteVecOwn block vecPtr .full newBs ∗
          ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur' ∗ ptsTo basePtr dq baseBs ∗ heap pa' sa'
      | .error _ => ∃ₛ pa' sa', ⌜pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa'⌝ ∗
          SpqrByteVecOwn block vecPtr .full oldBs ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
          ptsToUninit slicePtr 16 ∗ ptsTo basePtr dq baseBs ∗ ProstDecodeErrOwn block (gprAt rs 0) 0 ∗ heap pa' sa')

private def growV5Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (vecs : List (List (BitVec 8))) (pa sa growPhys growSlots : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 5 1 0
    (fun xs => ⌜gprAt xs 0 = hdrPtr ∧ hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bufPtr ≠ 0#64 ∧
      bufPtr.toNat + vecs.length * 24 ≤ 2 ^ 64 ∧ growPhys ≤ pa ∧ growSlots ≤ sa⌝ ∗
      ptsToU64 hdrPtr .full (BitVec.ofNat 64 vecs.length) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      (if vecs.length = 0 then emp else SpqrByteVecSliceOwn block bufPtr .full vecs ∗ block bufPtr (vecs.length * 24)) ∗
      heap pa sa)
    (fun _ _ => let newCap := rawVecGrowOneCap vecs.length; ∃ₛ newPtr pa' sa',
      ⌜vecs.length < newCap ∧ newCap * 24 < 2 ^ 63 ∧ newPtr ≠ 0#64 ∧ newPtr.toNat % 8 = 0 ∧
        newPtr.toNat + newCap * 24 ≤ 2 ^ 64 ∧ pa - growPhys ≤ pa' ∧ sa - growSlots ≤ sa'⌝ ∗
      ptsToU64 hdrPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (hdrPtr + 8#64) .full newPtr ∗
      SpqrByteVecSliceOwn block newPtr .full vecs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 (vecs.length * 24)) ((newCap - vecs.length) * 24) ∗
      block newPtr (newCap * 24) ∗ heap pa' sa')

private def deallocV5Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 6 3 0
    (fun xs => ⌜gprAt xs 0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap pa sa)
    (fun _ _ => heap pa sa)

private def errPushV5Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr boxPtr : BitVec 64) (entry : ProstStackEntry) (k pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 7 5 0
    (fun xs => ⌜gprAt xs 0 = selfPtr ∧ gprAt xs 1 = entry.msgPtr ∧ gprAt xs 2 = entry.msgLen ∧
      gprAt xs 3 = entry.fieldPtr ∧ gprAt xs 4 = entry.fieldLen ∧ k ≤ 5 ∧
      prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa⌝ ∗
      ptsToU64 selfPtr .full boxPtr ∗ ProstDecodeErrOwn block boxPtr k ∗ heap pa sa)
    (fun _ _ => ∃ₛ pa' sa', ⌜pa - prostErrStepPhys ≤ pa' ∧ sa - prostErrStepSlots ≤ sa'⌝ ∗
      ptsToU64 selfPtr .full boxPtr ∗ ProstDecodeErrOwn block boxPtr (k + 1) ∗ heap pa' sa')

private def pdExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : Arm64EnvCtx :=
  { symAddr := pdSymAddr pl, callConvs := spqrMergePolyDec_ccTable, callsInd := fun _ _ _ => False,
    calls := fun s cc sp =>
      (s = 0 ∧ cc = 1 ∧ ∃ cur pa sa, cur.length ≤ deps.maxWireLen ∧
        (mode = .linear ∨ ∃ v r, decodeVarint cur = .ok (v, r)) ∧
        sp = dvV5Spec heap block bufPtrPtr slicePtr dataPtr dq bs cur pa sa deps.varintPhys deps.varintSlots) ∨
      (s = 1 ∧ cc = 2 ∧ mode = .linear ∧ ∃ kindPtr init pa sa, sp = errFromV5Spec heap block kindPtr init 0 pa sa) ∨
      (s = 2 ∧ cc = 3 ∧ mode = .linear ∧ ∃ wt tag cur pa sa, cur.length ≤ deps.maxWireLen ∧
        sp = skipV5Spec heap block wt tag 97 bufPtrPtr slicePtr dataPtr dq bs cur pa sa deps.skipPhys deps.skipSlots) ∨
      (s = 3 ∧ cc = 4 ∧ ∃ wt vecPtr cur pa sa, cur.length ≤ deps.maxWireLen ∧
        (mode = .canon → (mode == .canon) = true ∧ ∃ nb c', mergeBytes wt cur = .ok (nb, c')) ∧
        sp = bytesV5Spec (mode == .canon) heap block wt vecPtr bufPtrPtr slicePtr dataPtr dq [] bs cur pa sa
          (bytesCostP mode deps.bytesPhys wt cur) (bytesCostS mode deps.bytesSlots wt cur)) ∨
      (s = 4 ∧ cc = 5 ∧ ∃ bufPtr vecs pa sa, vecs.length ≤ deps.maxVecCap ∧
        (mode = .canon → vecs.length = 0 ∨ vecs.length = 4 ∨ vecs.length = 8) ∧
        sp = growV5Spec heap block msgPtr bufPtr vecs pa sa
          (growVecCostP mode deps.growVecPhys vecs.length) (growVecCostS mode deps.growVecSlots vecs.length)) ∨
      (s = 9 ∧ cc = 6 ∧ mode = .linear ∧ ∃ ptr cap pa sa, sp = deallocV5Spec heap block ptr cap pa sa) ∨
      (s = 11 ∧ cc = 7 ∧ mode = .linear ∧ ∃ selfPtr boxPtr entry pa sa,
        sp = errPushV5Spec heap block selfPtr boxPtr entry 0 pa sa) }

private theorem pdExt_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hgrow_min : mode = .linear → 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots) :
    Arm64ExtSound onExit ctx (pdExt deps msgPtr bufPtrPtr slicePtr dataPtr dq bs)
      (pdStackOf (deps.stackNeedU 0 5424 - 160)) .sysv := by
  intro s cId c sig sp hcall hcc hsig
  have hstk := deps.baseCalleeStack_bounds
  rcases hcall with
    ⟨rfl, rfl, cur, pa, sa, hlen, hok, rfl⟩ | ⟨rfl, rfl, hlin, kindPtr, init, pa, sa, rfl⟩ |
    ⟨rfl, rfl, hlin, wt, tag, cur, pa, sa, hlen, rfl⟩ | ⟨rfl, rfl, wt, vecPtr, cur, pa, sa, hlen, hcan, rfl⟩ |
    ⟨rfl, rfl, bufPtr, vecs, pa, sa, hmax, hcan, rfl⟩ | ⟨rfl, rfl, hlin, ptr, cap, pa, sa, rfl⟩ |
    ⟨rfl, rfl, hlin, selfPtr, boxPtr, entry, pa, sa, rfl⟩
  · rcases Option.some.inj hcc.symm with rfl; rcases Option.some.inj hsig.symm with rfl
    rw [show (pdExt deps msgPtr bufPtrPtr slicePtr dataPtr dq bs).symAddr 0 = pl.atomAddr decodeVarintAtom.id by
      change _ + 0#64 + 0#64 = _; simp]
    exact fnSpecAt_of_abiCallOk_gpr (stackNeedU_varint_le deps 0 5424 160 (by decide) (by decide))
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs cur pa sa hlen hok)
  · subst hlin; rcases Option.some.inj hcc.symm with rfl; rcases Option.some.inj hsig.symm with rfl
    rw [show (pdExt deps msgPtr bufPtrPtr slicePtr dataPtr dq bs).symAddr 1 = pl.symAddr extProstDecodeErrorFromSym by
      change _ + 0#64 = _; exact BitVec.add_zero _]
    exact fnSpecAt_of_abiCallOk_gpr
      (by change 32 + deps.allocStack ≤ deps.stackNeedU 0 5424 - 160
          dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (err_from_uninit_u_ok deps rfl kindPtr init 0 pa sa)
  · subst hlin; rcases Option.some.inj hcc.symm with rfl; rcases Option.some.inj hsig.symm with rfl
    rw [show (pdExt deps msgPtr bufPtrPtr slicePtr dataPtr dq bs).symAddr 2 = pl.atomAddr skipFieldAtom.id by
      change _ + 0#64 + 0#64 = _; simp]
    exact fnSpecAt_of_abiCallOk_gpr
      (by change deps.skipStack ≤ deps.stackNeedU 0 5424 - 160
          dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (sub_skip_field_u_ok deps rfl wt tag 97 bufPtrPtr slicePtr dataPtr dq bs cur pa sa hlen)
  · rcases Option.some.inj hcc.symm with rfl; rcases Option.some.inj hsig.symm with rfl
    rw [show (pdExt deps msgPtr bufPtrPtr slicePtr dataPtr dq bs).symAddr 3 = pl.atomAddr bytesMergeAtom.id by
      change _ + 0#64 + 0#64 = _; simp]
    exact fnSpecAt_of_abiCallOk_gpr (stackNeedU_bytes_le deps 0 5424 160 (by decide) (by decide))
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (sub_bytes_merge_u_ok deps (mode == .canon) wt vecPtr bufPtrPtr slicePtr dataPtr dq [] bs cur pa sa hlen hcan)
  · rcases Option.some.inj hcc.symm with rfl; rcases Option.some.inj hsig.symm with rfl
    rw [show (pdExt deps msgPtr bufPtrPtr slicePtr dataPtr dq bs).symAddr 4 = pl.symAddr extGrowOneVecU8Sym by
      change _ + 0#64 = _; exact BitVec.add_zero _]
    exact fnSpecAt_of_abiCallOk_gpr (stackNeedU_growVec_le deps 0 5424 160 (by decide) (by decide))
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (deps.grow_vec_ok msgPtr bufPtr vecs pa sa hmax hgrow_min hcan)
  · subst hlin; rcases Option.some.inj hcc.symm with rfl; rcases Option.some.inj hsig.symm with rfl
    rw [show (pdExt deps msgPtr bufPtrPtr slicePtr dataPtr dq bs).symAddr 9 = pl.symAddr extRustDeallocSym by
      change _ + 0#64 = _; exact BitVec.add_zero _]
    exact fnSpecAt_of_abiCallOk_gpr
      (by change deps.freeStack ≤ deps.stackNeedU 0 5424 - 160
          dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (deps.dealloc_ok rfl ptr cap pa sa)
  · subst hlin; rcases Option.some.inj hcc.symm with rfl; rcases Option.some.inj hsig.symm with rfl
    rw [show (pdExt deps msgPtr bufPtrPtr slicePtr dataPtr dq bs).symAddr 11 = pl.symAddr extProstDecodeErrorPushSym by
      change _ + 0#64 = _; exact BitVec.add_zero _]
    exact fnSpecAt_of_abiCallOk_gpr
      (by change 176 + Nat.max deps.allocStack deps.reallocStack ≤ deps.stackNeedU 0 5424 - 160
          dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]; omega)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (err_push_wrap_u_ok deps rfl selfPtr boxPtr entry 0 pa sa)

private theorem pdLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hgrow_min : mode = .linear → 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots)
    (hcode : ctx ⊢ CodeAtomLoaded mergePolyDecoderAtom pl)
    (hven : AtomNoVeneers pl mergePolyDecoderAtom.id polyDecoderCallOffs) :
    Arm64ProgLinked onExit ctx pdProg (pdExt deps msgPtr bufPtrPtr slicePtr dataPtr dq bs)
      (pdStackOf (deps.stackNeedU 0 5424 - 160)) .sysv := by
  let mcs := deps.stackNeedU 0 5424 - 160
  refine arm64ProgLinked_add (arm64ProgLinked_empty (pdExt_sound deps msgPtr bufPtrPtr slicePtr dataPtr dq bs hgrow_min))
    (cc := spqrMergePolyDec_cc) rfl fun envCtx hSym _ _ hCalls => ?_
  refine spqrMergePolyDec_lowerSoundWith onExit pl ctx envCtx mcs (fun _ => mcs) hcode
    (by ipm enter; ipm goal apply by (pd_atomVeneersLoaded hven); ipm frame!) (fun _ _ => Nat.le_refl _) ?_
    (fun d hd => by rw [hSym]; exact pdSymAddr_syms pl d hd)
  intro desc calleeCc sig spec hmem hcc hsig hcall
  rcases hmem with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, hnil⟩⟩⟩⟩⟩⟩⟩
  · exact ⟨rfl, hCalls 0 1 calleeCc sig spec hcc hsig hcall⟩
  · exact ⟨rfl, hCalls 1 2 calleeCc sig spec hcc hsig hcall⟩
  · exact ⟨rfl, hCalls 2 3 calleeCc sig spec hcc hsig hcall⟩
  · exact ⟨rfl, hCalls 3 4 calleeCc sig spec hcc hsig hcall⟩
  · exact ⟨rfl, hCalls 4 5 calleeCc sig spec hcc hsig hcall⟩
  · exact ⟨rfl, hCalls 9 6 calleeCc sig spec hcc hsig hcall⟩
  · exact ⟨rfl, hCalls 11 7 calleeCc sig spec hcc hsig hcall⟩
  · cases hnil

/-! ## 3. Pure & Separation-Logic Helpers -/

private theorem bv64_add32_8 (p : BitVec 64) : (p + 32#64) + 8#64 = p + 40#64 := by rw [BitVec.add_assoc]; rfl
private theorem bv64_add32_9 (p : BitVec 64) : (p + 32#64) + 9#64 = p + 41#64 := by rw [BitVec.add_assoc]; rfl
private theorem bv64_add32_10 (p : BitVec 64) : (p + 32#64) + 10#64 = p + 42#64 := by rw [BitVec.add_assoc]; rfl
private theorem bv64_add32_16 (p : BitVec 64) : (p + 32#64) + 16#64 = p + 48#64 := by rw [BitVec.add_assoc]; rfl
private theorem bv64_add8_8 (p : BitVec 64) : (p + 8#64) + 8#64 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
private theorem bv64_add8_16 (p : BitVec 64) : (p + 8#64) + 16#64 = p + 24#64 := by rw [BitVec.add_assoc]; rfl

private theorem uninit_split_80 (p : BitVec 64) :
    ptsToUninit p 80 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 24 ∗ ptsToUninit (p + 32#64) 48) := by
  have ha : (p + 8#64) + 24#64 = p + 32#64 := by rw [BitVec.add_assoc]; rfl
  rw [show (80 : Nat) = 8 + 72 from rfl, ptsToUninit_split p 8 72 (by decide),
    show (72 : Nat) = 24 + 48 from rfl, ptsToUninit_split (p + 8#64) 24 48 (by decide)]; simp [ha]

private theorem uninit_48_split_8_40 (p : BitVec 64) :
    ptsToUninit p 48 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 40) := ptsToUninit_split p 8 40 (by decide)

private theorem uninit48_split_8_40_ent (p : BitVec 64) :
    ptsToUninit (p + 32#64) 48 ⊢ ptsToUninit (p + 32#64) 8 ∗ ptsToUninit (p + 40#64) 40 := by
  rw [uninit_48_split_8_40 (p + 32#64), bv64_add32_8 p]; exact Entails.rfl

private theorem uninit_48_split_8_2_38 (p : BitVec 64) :
    ptsToUninit p 48 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 2 ∗ ptsToUninit (p + 10#64) 38) := by
  have ha : (p + 8#64) + 2#64 = p + 10#64 := by rw [BitVec.add_assoc]; rfl
  rw [show (48 : Nat) = 8 + 40 from rfl, ptsToUninit_split p 8 40 (by decide),
    show (40 : Nat) = 2 + 38 from rfl, ptsToUninit_split (p + 8#64) 2 38 (by decide)]; simp [ha]

private theorem uninit_48_split_8_1_1_38 (p : BitVec 64) :
    ptsToUninit p 48 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 1 ∗ ptsToUninit (p + 9#64) 1 ∗ ptsToUninit (p + 10#64) 38) := by
  have ha : (p + 8#64) + 1#64 = p + 9#64 := by rw [BitVec.add_assoc]; rfl
  rw [uninit_48_split_8_2_38 p, show (2 : Nat) = 1 + 1 from rfl, ptsToUninit_split (p + 8#64) 1 1 (by decide)]
  simp [ha, AtomSep.sepConj_assoc]

private theorem uninit_48_split_8_8_32 (p : BitVec 64) :
    ptsToUninit p 48 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 32) := by
  have ha : (p + 8#64) + 8#64 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  rw [show (48 : Nat) = 8 + 40 from rfl, ptsToUninit_split p 8 40 (by decide),
    show (40 : Nat) = 8 + 32 from rfl, ptsToUninit_split (p + 8#64) 8 32 (by decide)]; simp [ha]

private theorem forget_subCursor (bufPtrPtr slicePtr dataPtr : BitVec 64) (bs cur : List (BitVec 8)) :
    ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ⊢
      |==> (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16) := by
  unfold ProstSubCursorOwn ProstBufCursorOwn
  ipm enter as [_, _, hbp, hs0, hs1]
  ipm update hu0 consuming hs0 by ptsToU64_to_uninit _ _
  ipm update hu1 consuming hs1 by ptsToU64_to_uninit _ _
  ipm update intro
  rw [show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_split slicePtr 8 8 (by decide)]; ipm frame!

private theorem err_ptr_ne_zero (block : BitVec 64 → Nat → SepProp) (errPtr : BitVec 64) (k : Nat) :
    ProstDecodeErrOwn block errPtr k ⊢ ⌜errPtr ≠ 0#64⌝ ∗ ProstDecodeErrOwn block errPtr k := by
  unfold ProstDecodeErrOwn; ipm enter as [⟨kb, sc, es, pure hp, hinner⟩]
  ipm goal split; · exact hp.1
  · ipm goal exists kb, sc, es; ipm goal split; · exact hp
    · ipm frame!

private theorem polyDecFlexOwn_unpack (exact : Bool) (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (m : PolynomialDecoder) :
    PolyDecFlexOwn exact block p m ⊢
      ∃ₛ pad : List (BitVec 8), ⌜p.toNat + 40 ≤ 2 ^ 64 ∧ pad.length = 7⌝ ∗
        MaybeExactNestedByteVecOwn exact block p m.pts ∗ ptsToU32 (p + 0x18#64) .full m.ptsNeeded ∗
        ptsToU32 (p + 0x1c#64) .full m.polys ∗ ptsToU8 (p + 0x20#64) .full (if m.isComplete then 1#8 else 0#8) ∗
        ptsTo (p + 0x21#64) .full pad := Entails.rfl

private theorem errKind_tail_ok (k : Nat) (hk : k < 11) (tailBs : List (BitVec 8)) (ht : tailBs.length ≤ 40) :
    let init := leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) ++ tailBs
    init.length ≤ 48 ∧ 8 ≤ init.length ∧
      ∃ k' < 11, init.take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k') := by
  dsimp only; have hl := length_leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k)
  refine ⟨by rw [List.length_append, hl]; omega, by rw [List.length_append, hl]; omega, k, hk, ?_⟩
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

private theorem join2_b8 (p : BitVec 64) (a b : BitVec 8) :
    (ptsTo (p + 8#64) .full [a] ∗ ptsTo (p + 9#64) .full [b]) ⊢ ptsTo (p + 8#64) .full [a, b] := by
  have ha : (p + 8#64) + BitVec.ofNat 64 [a].length = p + 9#64 := by rw [BitVec.add_assoc]; rfl
  rw [show ([a, b] : List (BitVec 8)) = [a] ++ [b] from rfl, ptsTo_append (by simp), ha]; exact Entails.rfl

private theorem join_w64_tail32 (p : BitVec 64) (w : BitVec 64) (tailBs : List (BitVec 8)) (ht : tailBs.length ≤ 40) :
    (ptsTo (p + 32#64) .full (leBytes64 w) ∗ ptsTo (p + 40#64) .full tailBs) ⊢
      ptsTo (p + 32#64) .full (leBytes64 w ++ tailBs) := by
  rw [ptsTo_append (by rw [length_leBytes64]; omega), length_leBytes64, bv64_add32_8]; exact Entails.rfl

private theorem allocaRes_pd80_intro (ab : AllocaId → BitVec 64) (hab0 : (ab 0).toNat + 80 ≤ 2 ^ 64) :
    (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24 ∗ ptsToUninit (ab 0 + 32#64) 48) ⊢
      allocaRes spqrMergePolyDec_l2.allocas ab := by
  change _ ⊢ allocaRes [{ size := 80, align := 16 }] ab
  dsimp only [allocaRes, ProofLib.Arm64.V4.allocaResAux]
  rw [← uninit_split_80 (ab 0), AtomSep.sepConj_emp]
  ipm enter as [h80]; ipm goal split; · exact hab0
  · ipm frame!

private theorem allocaRes_pd80_elim (ab : AllocaId → BitVec 64) :
    allocaRes spqrMergePolyDec_l2.allocas ab ⊢
      ⌜(ab 0).toNat + 80 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24 ∗ ptsToUninit (ab 0 + 32#64) 48 := by
  change allocaRes [{ size := 80, align := 16 }] ab ⊢ _
  dsimp only [allocaRes, ProofLib.Arm64.V4.allocaResAux]
  rw [uninit_split_80 (ab 0), AtomSep.sepConj_emp]
  ipm enter as [[pure h, h8, h24, h48]]; ipm goal split; · exact h
  · ipm frame!

private theorem select32_bool_trunc8 (v : BitVec 64) :
    (if (v == 0#64) = true then 0#32 else 1#32).truncate 8 = if (v != 0#64) = true then 1#8 else 0#8 := by
  cases h : (v == 0#64) <;> simp [bne, h]

private theorem wt_and7_eq {keyVal : BitVec 64} {wt_f : WireType} (hwt_lt : (keyVal &&& 7#64).toNat < 6)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8) :
    keyVal &&& 7#64 = BitVec.zeroExtend 64 wt_f.toU32 := by
  apply BitVec.eq_of_toNat_eq; have h1 := congrArg BitVec.toNat hwt_tr8
  have hwt_u32 : wt_f.toU32.toNat < 6 := by cases wt_f <;> decide
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth] at h1 ⊢
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
  rw [Nat.mod_eq_of_lt (by omega)]; exact h1.symm

private theorem wt_ne0 {keyVal : BitVec 64} {wt_f : WireType} (hwt_lt : (keyVal &&& 7#64).toNat < 6)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8) (hne : keyVal &&& 7#64 ≠ 0#64) :
    wt_f ≠ .varint := fun h => hne (by subst h; simpa [WireType.toU32] using wt_and7_eq hwt_lt hwt_tr8)

private theorem wt_eq0 {keyVal : BitVec 64} {wt_f : WireType} (hwt_lt : (keyVal &&& 7#64).toNat < 6)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8) (heq : keyVal &&& 7#64 = 0#64) :
    wt_f = .varint := by
  have h := wt_and7_eq hwt_lt hwt_tr8; rw [heq] at h; cases wt_f <;> simp [WireType.toU32] at h ⊢

private theorem wt_ne2 {keyVal : BitVec 64} {wt_f : WireType} (hwt_lt : (keyVal &&& 7#64).toNat < 6)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8) (hne : keyVal &&& 7#64 ≠ 2#64) :
    wt_f ≠ .lengthDelimited := fun h => hne (by subst h; simpa [WireType.toU32] using wt_and7_eq hwt_lt hwt_tr8)

private theorem tag_trunc32_zext64 (t : BitVec 32) : (BitVec.zeroExtend 64 t).truncate 32 = t := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate_eq_setWidth]

private theorem tag_lt29 (v : BitVec 64) : (v.truncate 32 >>> 3).toNat < 2 ^ 29 := by
  rw [BitVec.toNat_ushiftRight]; have := (v.truncate 32).isLt; omega

private theorem tag_sgt2_true {t : BitVec 32} (hlt : t.toNat < 2 ^ 29) (h : BitVec.slt 2#32 t = true) :
    2 < t.toNat := by
  simp only [BitVec.slt, BitVec.toInt_eq_toNat_cond, show (2#32).toNat = 2 from rfl, decide_eq_true_eq,
    show 2 * 2 < 2 ^ 32 by decide, show 2 * t.toNat < 2 ^ 32 by omega, ↓reduceIte] at h; omega

private theorem tag_sgt2_false {t : BitVec 32} (hlt : t.toNat < 2 ^ 29) (h : ¬BitVec.slt 2#32 t = true) :
    t.toNat ≤ 2 := by
  simp only [BitVec.slt, BitVec.toInt_eq_toNat_cond, show (2#32).toNat = 2 from rfl, decide_eq_true_eq,
    show 2 * 2 < 2 ^ 32 by decide, show 2 * t.toNat < 2 ^ 32 by omega, ↓reduceIte] at h; omega

private theorem encodeLE_w16_pair (a b : BitVec 8) :
    ProofLib.V4.Val.encodeLE .w16
      (.int .w16 (ProofLib.V4.bvInsertBits 8 8 (BitVec.zeroExtend 16 a) (BitVec.zeroExtend 16 b))) = [a, b] := by
  dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.asInt, ProofLib.V4.W.bits,
    AsmCore.leBytes16, ProofLib.V4.bvInsertBits]
  simp only [↓reduceDIte, BitVec.zeroExtend_eq_setWidth]
  refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl) <;>
    (ext i hi; rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)

private theorem raw_to_ptsToU64_add1 (p : BitVec 64) (len : Nat) :
    ptsTo p .full (leBytes64 (BitVec.ofNat 64 len + 1#64)) ⊢ ptsToU64 p .full (BitVec.ofNat 64 (len + 1)) := by
  rw [add_len1]; exact Entails.rfl

private theorem ptsTo_nil_emp (p : BitVec 64) : emp ⊢ ptsTo p .full [] := by rw [AtomSep.ptsTo_nil]; exact Entails.rfl
private theorem encode_w32_to_u32 (p : BitVec 64) (v : BitVec 32) :
    ptsTo p .full (Val.encodeLE .w32 (.int .w32 v)) ⊢ ptsToU32 p .full v := Entails.rfl
private theorem encode_w8_to_u8 (p : BitVec 64) (v : BitVec 8) :
    ptsTo p .full (Val.encodeLE .w8 (.int .w8 v)) ⊢ ptsToU8 p .full v := Entails.rfl

private theorem takeExact_of_gt : ∀ (n : Nat) (bs : List (BitVec 8)),
    bs.length < n → CryptoVerification.LibsignalSpqrV1.Proto.takeExact n bs = .error .bufferUnderflow
  | 0, _, h => by omega
  | _ + 1, [], _ => rfl
  | n + 1, _ :: tl, h => by
    simp only [CryptoVerification.LibsignalSpqrV1.Proto.takeExact, Bind.bind, Except.bind]
    rw [takeExact_of_gt n tl (by simp at h; omega)]

/-! ## 4. Clean-Room V5 Core Block Proofs (Abstract `ext`) -/

private structure PdExtHyps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (ext : Arm64EnvCtx) : Prop where
  dv : ∀ cur pa sa, cur.length ≤ deps.maxWireLen → (mode = .linear ∨ ∃ v r, decodeVarint cur = .ok (v, r)) →
    ext.calls 0 1 (dvV5Spec heap block bufPtrPtr slicePtr dataPtr dq bs cur pa sa deps.varintPhys deps.varintSlots)
  errFrom : mode = .linear → ∀ kindPtr init pa sa, ext.calls 1 2 (errFromV5Spec heap block kindPtr init 0 pa sa)
  skip : mode = .linear → ∀ wt tag cur pa sa, cur.length ≤ deps.maxWireLen →
    ext.calls 2 3 (skipV5Spec heap block wt tag 97 bufPtrPtr slicePtr dataPtr dq bs cur pa sa deps.skipPhys deps.skipSlots)
  bytes : ∀ wt vecPtr cur pa sa, cur.length ≤ deps.maxWireLen →
    (mode = .canon → (mode == .canon) = true ∧ ∃ nb c', mergeBytes wt cur = .ok (nb, c')) →
    ext.calls 3 4 (bytesV5Spec (mode == .canon) heap block wt vecPtr bufPtrPtr slicePtr dataPtr dq [] bs cur pa sa
      (bytesCostP mode deps.bytesPhys wt cur) (bytesCostS mode deps.bytesSlots wt cur))
  grow : ∀ bufPtr vecs pa sa, vecs.length ≤ deps.maxVecCap →
    (mode = .canon → vecs.length = 0 ∨ vecs.length = 4 ∨ vecs.length = 8) →
    ext.calls 4 5 (growV5Spec heap block msgPtr bufPtr vecs pa sa
      (growVecCostP mode deps.growVecPhys vecs.length) (growVecCostS mode deps.growVecSlots vecs.length))
  dealloc : mode = .linear → ∀ ptr cap pa sa, ext.calls 9 6 (deallocV5Spec heap block ptr cap pa sa)
  errPush : mode = .linear → ∀ selfPtr boxPtr entry pa sa, ext.calls 11 7 (errPushV5Spec heap block selfPtr boxPtr entry 0 pa sa)

private def pdMergePost (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (msg : PolynomialDecoder) (bs : List (BitVec 8)) (physAvail slotsAvail physNeed slotsNeed : Nat)
    (ret0 : BitVec 64) : SepProp :=
  match mergeMessage PolynomialDecoder.mergeField wt msg bs 98 with
  | .ok (msg', bs') => ∃ₛ pa sa, ⌜ret0 = 0#64 ∧ physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      PolynomialDecoderPBOwn block msgPtr .full msg' ∗
      ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
      ptsTo dataPtr dq bs ∗ heap pa sa
  | .error _ => ∃ₛ mErr pa sa, ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      PolynomialDecoderPBOwn block msgPtr .full mErr ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
      ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block ret0 1 ∗ heap pa sa

section CoreV5

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
  {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  {deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block}
  {msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64} {dq : Dfrac}
  {msg : PolynomialDecoder} {bs : List (BitVec 8)} {physAvail slotsAvail : Nat}
  {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
  (hext : PdExtHyps deps msgPtr bufPtrPtr slicePtr dataPtr dq bs ext)
  {ab : AllocaId → BitVec 64} {tailPost : List Val → SepProp}

local macro "pdPN" wt:term:max : term =>
  `(msgPhysNeedU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepPhys deps.errPhys 1 $wt () msg bs 98)

local macro "pdSN" wt:term:max : term =>
  `(msgSlotsNeedU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepSlots deps.errSlots 1 $wt () msg bs 98)

private abbrev PdPost (wt : WireType) (rets : List Val) : SepProp :=
  |==> (allocaRes spqrMergePolyDec_l2.allocas ab ∗ matchGprList 1 rets (fun rs =>
    pdMergePost heap block wt msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
      (pdPN wt) (pdSN wt) (gprAt rs 0)))

private abbrev PdWp (wt : WireType) (bid : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (progArch arm64V4Arch .erased pdProg ext cfg (fun o _ => onExit o)) .erased ext cfg spqrMergePolyDec_l2 ab
    (PdPost (deps := deps) (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr) (dataPtr := dataPtr)
      (dq := dq) (msg := msg) (bs := bs) (physAvail := physAvail) (slotsAvail := slotsAvail) (ab := ab) wt)
    tailPost (fun o _ => onExit o) bid args

private abbrev PdLoopArgs (rest0 : List (BitVec 8)) (len : BitVec 64) : List Val :=
  [.int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr,
    .int .w64 (BitVec.ofNat 64 (rest0.length - len.toNat)), .int .w64 1#64, .int .w64 24#64]

private abbrev PdLoopEq (rest0 : List (BitVec 8)) (len : BitVec 64) (curM : PolynomialDecoder) (cur : List (BitVec 8)) : Prop :=
  mergeLoopBin PolynomialDecoder.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 97 =
    mergeLoopBin PolynomialDecoder.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 97

private abbrev PdLoopBud (rest0 : List (BitVec 8)) (len : BitVec 64) (curM : PolynomialDecoder)
    (cur : List (BitVec 8)) (p s : Nat) : Prop :=
  LoopBudgetU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots
    1 physAvail slotsAvail () msg bs 98 () curM cur (rest0.length - len.toNat) 97 p s

private abbrev PdLoopIH (rest0 : List (BitVec 8)) (len : BitVec 64) (cur : List (BitVec 8)) : Prop :=
  ∀ (m' : PolynomialDecoder) (c' : List (BitVec 8)) (p' s' : Nat),
    c'.length < cur.length → c'.length ≤ rest0.length → m'.pts.length + c'.length ≤ deps.maxVecCap →
    PdLoopEq (msg := msg) rest0 len m' c' →
    PdLoopBud (deps := deps) (msg := msg) (bs := bs) (physAvail := physAvail) (slotsAvail := slotsAvail) rest0 len m' c' p' s' →
    (ptsToUninit (ab 0) 8 ∗ (|==> ptsToUninit (ab 0 + 8#64) 24) ∗ ptsToUninit (ab 0 + 32#64) 48 ∗
      PolyDecFlexOwn (mode == .canon) block msgPtr m' ∗ ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs c' ∗
      ptsTo dataPtr dq bs ∗ heap p' s') ⊢
    PdWp (deps := deps) (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr) (dataPtr := dataPtr)
      (dq := dq) (msg := msg) (bs := bs) (physAvail := physAvail) (slotsAvail := slotsAvail) (ext := ext) (cfg := cfg)
      (ab := ab) (tailPost := tailPost) .lengthDelimited 9 (PdLoopArgs (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr) rest0 len)

private theorem pdPost_ok {wt : WireType} {mOk : PolynomialDecoder} {rem : List (BitVec 8)} (pa sa : Nat)
    (hab0 : (ab 0).toNat + 80 ≤ 2 ^ 64) (hmm : mergeMessage PolynomialDecoder.mergeField wt msg bs 98 = .ok (mOk, rem))
    (hpa : physAvail - pdPN wt ≤ pa) (hsa : slotsAvail - pdSN wt ≤ sa) :
    (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24 ∗ ptsToUninit (ab 0 + 32#64) 48 ∗
      PolynomialDecoderPBOwn block msgPtr .full mOk ∗
      ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - rem.length)) rem ∗
      ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    PdPost (deps := deps) (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr) (dataPtr := dataPtr)
      (dq := dq) (msg := msg) (bs := bs) (physAvail := physAvail) (slotsAvail := slotsAvail) (ab := ab) wt [.int .w64 0#64] := by
  dsimp only [PdPost, matchGprList, pdMergePost]; rw [hmm]; dsimp only
  ipm enter as [ha8, ha24, ha48, hm, hbuf, hd, hh]; ipm update intro
  ipm have halloc consuming [ha8, ha24, ha48] by allocaRes_pd80_intro ab hab0
  ipm frame [halloc]; ipm goal exists pa, sa; ipm goal split; · exact ⟨rfl, hpa, hsa⟩
  · ipm frame!

private theorem pdPost_err {wt : WireType} (mErr : PolynomialDecoder) (boxPtr : BitVec 64) (pa sa : Nat) {e : DecodeErr}
    (hab0 : (ab 0).toNat + 80 ≤ 2 ^ 64) (hmm : mergeMessage PolynomialDecoder.mergeField wt msg bs 98 = .error e)
    (hpa : physAvail - pdPN wt ≤ pa) (hsa : slotsAvail - pdSN wt ≤ sa) :
    (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24 ∗ ptsToUninit (ab 0 + 32#64) 48 ∗
      PolynomialDecoderPBOwn block msgPtr .full mErr ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
      ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block boxPtr 1 ∗ heap pa sa) ⊢
    PdPost (deps := deps) (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr) (dataPtr := dataPtr)
      (dq := dq) (msg := msg) (bs := bs) (physAvail := physAvail) (slotsAvail := slotsAvail) (ab := ab) wt [.int .w64 boxPtr] := by
  dsimp only [PdPost, matchGprList, pdMergePost]; rw [hmm]; dsimp only
  ipm enter as [ha8, ha24, ha48, hm, hb, hs, hd, herr, hh]; ipm update intro
  ipm have halloc consuming [ha8, ha24, ha48] by allocaRes_pd80_intro ab hab0
  ipm frame [halloc]; ipm goal exists mErr, pa, sa; ipm goal split; · exact ⟨hpa, hsa⟩
  · ipm frame!

private theorem wp_blk7_err {wt : WireType} (mErr : PolynomialDecoder) (boxPtr : BitVec 64) (pa sa : Nat) {e : DecodeErr}
    (hab0 : (ab 0).toNat + 80 ≤ 2 ^ 64) (hmm : mergeMessage PolynomialDecoder.mergeField wt msg bs 98 = .error e)
    (hpa : physAvail - pdPN wt ≤ pa) (hsa : slotsAvail - pdSN wt ≤ sa) :
    (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24 ∗ ptsToUninit (ab 0 + 32#64) 48 ∗
      PolynomialDecoderPBOwn block msgPtr .full mErr ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
      ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block boxPtr 1 ∗ heap pa sa) ⊢
    PdWp (deps := deps) (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr) (dataPtr := dataPtr)
      (dq := dq) (msg := msg) (bs := bs) (physAvail := physAvail) (slotsAvail := slotsAvail) (ext := ext) (cfg := cfg)
      (ab := ab) (tailPost := tailPost) wt 7 [.int .w64 boxPtr] := by
  prog_steps_block; exact pdPost_err mErr boxPtr pa sa hab0 hmm hpa hsa

include hext in
private theorem wp_blk6 (hlin : mode = .linear) {wt : WireType} (mErr : PolynomialDecoder)
    (k : Nat) (hk : k < 11) (tailBs : List (BitVec 8)) (ht : tailBs.length ≤ 40) (pa sa : Nat) {e : DecodeErr}
    (hab0 : (ab 0).toNat + 80 ≤ 2 ^ 64) (hmm : mergeMessage PolynomialDecoder.mergeField wt msg bs 98 = .error e)
    (hp_e : prostErrStepPhys ≤ pa) (hs_e : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - pdPN wt ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - pdSN wt ≤ sa - prostErrStepSlots)
    {R_sc R_buf : SepProp} (hsc : R_sc ⊢ |==> ptsToUninit (ab 0 + 8#64) 24)
    (hbuf : R_buf ⊢ |==> (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16)) :
    (ptsToUninit (ab 0) 8 ∗ R_sc ∗ ptsTo (ab 0 + 32#64) .full (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k)) ∗
      ptsTo (ab 0 + 40#64) .full tailBs ∗ ptsToUninit ((ab 0 + 32#64) + BitVec.ofNat 64 (8 + tailBs.length)) (40 - tailBs.length) ∗
      PolynomialDecoderPBOwn block msgPtr .full mErr ∗ R_buf ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    PdWp (deps := deps) (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr) (dataPtr := dataPtr)
      (dq := dq) (msg := msg) (bs := bs) (physAvail := physAvail) (slotsAvail := slotsAvail) (ext := ext) (cfg := cfg)
      (ab := ab) (tailPost := tailPost) wt 6 [] := by
  have hab32 : (ab 0 + 32#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (32#64).toNat = 32 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  let init := leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) ++ tailBs
  have hkt := errKind_tail_ok k hk tailBs ht; have hlen_init : init.length = 8 + tailBs.length := by simp [init]
  prog_steps_block
  refine wpProgOps_call_ext_gpr1_bupd
    (F := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24 ∗ PolynomialDecoderPBOwn block msgPtr .full mErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs)
    (xs := [ab 0 + 32#64]) rfl (hext.errFrom hlin (ab 0 + 32#64) init pa sa) rfl rfl ?_ fun retFrom => ?_
  · ipm enter as [ha8, hsc_r, h0, htail, hrem, hm, hbuf_r, hd, hh]
    ipm update ha24 consuming hsc_r by hsc; ipm update [hb, hs] consuming hbuf_r by hbuf; ipm update intro
    ipm have hinit consuming [h0, htail] by join_w64_tail32 (ab 0) _ tailBs ht
    ipm frame [ha8, ha24, hm, hb, hs, hd]; ipm goal split
    · exact ⟨rfl, hab32, hkt.1, hkt.2.1, hkt.2.2, hp_e, hs_e⟩
    · rw [hlen_init, show 48 - (8 + tailBs.length) = 40 - tailBs.length by omega]; ipm frame!
  · prog_steps_block
    ipm enter as [[ha48, herr, hh'], [ha8, ha24, hm, hb, hs, hd]]
    ipm have herr1 consuming herr by prostDecodeErrOwn_mono block retFrom (by decide : 0 ≤ 1)
    ipm goal apply by (wp_blk7_err mErr retFrom (pa - prostErrStepPhys) (sa - prostErrStepSlots) hab0 hmm hpa' hsa'); ipm frame!

include hext in
private theorem wp_blk4 (hlin : mode = .linear) {wt : WireType} (mErr : PolynomialDecoder)
    (k : Nat) (hk : k < 11) (tailBs : List (BitVec 8)) (ht : tailBs.length ≤ 40) (pa sa : Nat) {e : DecodeErr}
    (hab0 : (ab 0).toNat + 80 ≤ 2 ^ 64) (hmm : mergeMessage PolynomialDecoder.mergeField wt msg bs 98 = .error e)
    (hp_e : prostErrStepPhys ≤ pa) (hs_e : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - pdPN wt ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - pdSN wt ≤ sa - prostErrStepSlots)
    {R_sc R_buf : SepProp} (hsc : R_sc ⊢ |==> ptsToUninit (ab 0 + 8#64) 24)
    (hbuf : R_buf ⊢ |==> (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16)) :
    (ptsToUninit (ab 0) 8 ∗ R_sc ∗ ptsToUninit (ab 0 + 32#64) 8 ∗ ptsTo (ab 0 + 40#64) .full tailBs ∗
      ptsToUninit ((ab 0 + 32#64) + BitVec.ofNat 64 (8 + tailBs.length)) (40 - tailBs.length) ∗
      PolynomialDecoderPBOwn block msgPtr .full mErr ∗ R_buf ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    PdWp (deps := deps) (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr) (dataPtr := dataPtr)
      (dq := dq) (msg := msg) (bs := bs) (physAvail := physAvail) (slotsAvail := slotsAvail) (ext := ext) (cfg := cfg)
      (ab := ab) (tailPost := tailPost) wt 4 [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 k)] := by
  prog_steps_block; ipm enter as [ha8, hsc_r, h0, htail, hrem, hm, hbuf_r, hd, hh]
  ipm goal apply by (wp_blk6 hext hlin mErr k hk tailBs ht pa sa hab0 hmm hp_e hs_e hpa' hsa' hsc hbuf); ipm frame!

include hext in
private theorem wp_blk57 (hlin : mode = .linear) {wt : WireType} (mErr : PolynomialDecoder)
    (boxPtr msgStr msgLen fldStr fldLen : BitVec 64) (pa sa : Nat) {e : DecodeErr}
    (hab0 : (ab 0).toNat + 80 ≤ 2 ^ 64) (hmm : mergeMessage PolynomialDecoder.mergeField wt msg bs 98 = .error e)
    (hp_s : prostErrStepPhys ≤ pa) (hs_s : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - pdPN wt ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - pdSN wt ≤ sa - prostErrStepSlots)
    {R_sc : SepProp} (hsc : R_sc ⊢ |==> ptsToUninit (ab 0 + 8#64) 24) :
    (ptsToUninit (ab 0) 8 ∗ R_sc ∗ ptsTo (ab 0 + 32#64) .full (leBytes64 boxPtr) ∗
      ptsToUninit (ab 0 + 40#64) 40 ∗ PolynomialDecoderPBOwn block msgPtr .full mErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
      ProstDecodeErrOwn block boxPtr 0 ∗ heap pa sa) ⊢
    PdWp (deps := deps) (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr) (dataPtr := dataPtr)
      (dq := dq) (msg := msg) (bs := bs) (physAvail := physAvail) (slotsAvail := slotsAvail) (ext := ext) (cfg := cfg)
      (ab := ab) (tailPost := tailPost) wt 57
      [.int .w64 (ab 0 + 32#64), .int .w64 msgStr, .int .w64 msgLen, .int .w64 fldStr, .int .w64 fldLen] := by
  let entry : ProstStackEntry := ⟨msgStr, msgLen, fldStr, fldLen⟩
  prog_enter
  refine wpProgOps_call_ext_gpr0_bupd
    (F := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24 ∗ ptsToUninit (ab 0 + 40#64) 40 ∗
      PolynomialDecoderPBOwn block msgPtr .full mErr ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
      ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs)
    (xs := [ab 0 + 32#64, msgStr, msgLen, fldStr, fldLen])
    rfl (hext.errPush hlin (ab 0 + 32#64) boxPtr entry pa sa) rfl rfl ?_ ?_
  · ipm enter as [ha8, hsc_r, hbox, ha40, hm, hb, hs, hd, herr, hh]
    ipm update ha24 consuming hsc_r by hsc; ipm update intro
    ipm frame [ha8, ha24, ha40, hm, hb, hs, hd]; ipm goal split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, by decide, hp_s, hs_s⟩
    · ipm frame!
  · ipm enter as [⟨pa', sa', pure hpa_sa, hbox, herr', hh'⟩, [ha8, ha24, ha40, hm, hb, hs, hd]]
    rcases hpa_sa with ⟨hpa2, hsa2⟩
    v5_ipm_do prog_steps_block
    ipm update ha8_box consuming hbox by ptsToU64_to_uninit _ _
    ipm goal apply by (wp_blk7_err mErr boxPtr pa' sa' hab0 hmm (by omega) (by omega))
    rw [uninit_48_split_8_40 (ab 0 + 32#64), bv64_add32_8 (ab 0)]; ipm frame!

include hext in
private theorem wp_blk_push_err (hlin : mode = .linear) {wt : WireType} (mErr : PolynomialDecoder)
    (bid : BlockId) (hbid : bid = 48 ∨ bid = 50 ∨ bid = 52 ∨ bid = 56) (boxPtr : BitVec 64) (pa sa : Nat) {e : DecodeErr}
    (hab0 : (ab 0).toNat + 80 ≤ 2 ^ 64) (hmm : mergeMessage PolynomialDecoder.mergeField wt msg bs 98 = .error e)
    (hp_s : prostErrStepPhys ≤ pa) (hs_s : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - pdPN wt ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - pdSN wt ≤ sa - prostErrStepSlots)
    {R_sc : SepProp} (hsc : R_sc ⊢ |==> ptsToUninit (ab 0 + 8#64) 24) :
    (ptsToUninit (ab 0) 8 ∗ R_sc ∗ ptsToUninit (ab 0 + 32#64) 48 ∗ PolynomialDecoderPBOwn block msgPtr .full mErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
      ProstDecodeErrOwn block boxPtr 0 ∗ heap pa sa) ⊢
    PdWp (deps := deps) (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr) (dataPtr := dataPtr)
      (dq := dq) (msg := msg) (bs := bs) (physAvail := physAvail) (slotsAvail := slotsAvail) (ext := ext) (cfg := cfg)
      (ab := ab) (tailPost := tailPost) wt bid [.int .w64 boxPtr] := by
  rw [uninit_48_split_8_40 (ab 0 + 32#64), bv64_add32_8 (ab 0)]
  rcases hbid with rfl | rfl | rfl | rfl <;> (
    prog_steps_block; ipm enter as [ha8, hsc_r, hbox, ha40, hm, hb, hs, hd, herr, hh]
    ipm goal apply by (wp_blk57 hext hlin mErr boxPtr _ _ _ _ pa sa hab0 hmm hp_s hs_s hpa' hsa' hsc); ipm frame!)

include hext in
private theorem wp_blk_wt_err (hlin : mode = .linear) {wt : WireType} (mErr : PolynomialDecoder)
    (bid : BlockId) (expB : BitVec 8)
    (hbid : (bid = 47 ∧ expB = 0#8) ∨ (bid = 49 ∧ expB = 0#8) ∨ (bid = 51 ∧ expB = 0#8) ∨ (bid = 53 ∧ expB = 2#8))
    (wtVal : BitVec 64) (pa sa : Nat) {e : DecodeErr} (hab0 : (ab 0).toNat + 80 ≤ 2 ^ 64)
    (hmm : mergeMessage PolynomialDecoder.mergeField wt msg bs 98 = .error e)
    (hp_e : prostErrStepPhys + prostErrStepPhys ≤ pa) (hs_e : prostErrStepSlots + prostErrStepSlots ≤ sa)
    (hpa' : physAvail - pdPN wt ≤ pa - prostErrStepPhys - prostErrStepPhys)
    (hsa' : slotsAvail - pdSN wt ≤ sa - prostErrStepSlots - prostErrStepSlots)
    {R_buf : SepProp} (hbuf : R_buf ⊢ |==> (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16)) :
    (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24 ∗ ptsToUninit (ab 0 + 32#64) 48 ∗
      PolynomialDecoderPBOwn block msgPtr .full mErr ∗ R_buf ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    PdWp (deps := deps) (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr) (dataPtr := dataPtr)
      (dq := dq) (msg := msg) (bs := bs) (physAvail := physAvail) (slotsAvail := slotsAvail) (ext := ext) (cfg := cfg)
      (ab := ab) (tailPost := tailPost) wt bid [.int .w64 wtVal] := by
  have hab32 : (ab 0 + 32#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (32#64).toNat = 32 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  let tail2 : List (BitVec 8) := [wtVal.truncate 8, expB]
  let init := leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 6) ++ tail2
  have hkt := errKind_tail_ok 6 (by decide) tail2 (by simp [tail2])
  have hlen2 : tail2.length ≤ 40 := by simp [tail2]
  have hlen_init : init.length = 10 := by simp [init, tail2]
  rw [uninit_48_split_8_1_1_38 (ab 0 + 32#64), bv64_add32_8 (ab 0), bv64_add32_9 (ab 0), bv64_add32_10 (ab 0)]
  rcases hbid with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (
    prog_steps_block
    refine wpProgOps_call_ext_gpr1_bupd
      (F := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24 ∗ PolynomialDecoderPBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs)
      (xs := [ab 0 + 32#64]) rfl (hext.errFrom hlin (ab 0 + 32#64) init pa sa) rfl rfl ?_ fun retF => ?_
    · ipm enter as [h0, hb1, hb0, ha8, ha24, ha38, hm, hbuf_r, hd, hh]
      ipm update [hb, hs] consuming hbuf_r by hbuf; ipm update intro
      ipm have htail2 consuming [hb0, hb1] by
        (show (ptsTo (ab 0 + 40#64) .full [wtVal.truncate 8] ∗ ptsTo (ab 0 + 41#64) .full [_]) ⊢
          ptsTo (ab 0 + 40#64) .full tail2 by
          rw [← bv64_add32_8 (ab 0), ← bv64_add32_9 (ab 0)]; exact join2_b8 (ab 0 + 32#64) _ _)
      ipm have hinit consuming [h0, htail2] by join_w64_tail32 (ab 0) _ tail2 hlen2
      ipm frame [ha8, ha24, hm, hb, hs, hd]; ipm goal split
      · exact ⟨rfl, hab32, hkt.1, hkt.2.1, hkt.2.2, by omega, by omega⟩
      · rw [show (ab 0 + 32#64) + BitVec.ofNat 64 init.length = ab 0 + 42#64 by rw [hlen_init]; exact bv64_add32_10 (ab 0), hlen_init]
        ipm frame!
    · first
      | (prog_steps_block; ipm enter
         ipm goal apply by (wp_blk_push_err hext hlin mErr _ (by decide) retF
           (pa - prostErrStepPhys) (sa - prostErrStepSlots) hab0 hmm (by omega) (by omega) hpa' hsa' (AtomSep.bupd_intro _))
         ipm frame!)
      | (rw [uninit_48_split_8_40 (ab 0 + 32#64), bv64_add32_8 (ab 0)]
         prog_steps_block; ipm enter
         ipm goal apply by (wp_blk57 hext hlin mErr retF _ _ _ _ (pa - prostErrStepPhys) (sa - prostErrStepSlots)
           hab0 hmm (by omega) (by omega) hpa' hsa' (AtomSep.bupd_intro _))
         ipm frame!))

include hext in
private theorem wp_pd_varint_arm (k : Fin 3) {rest0 : List (BitVec 8)} {len : BitVec 64}
    (hab0 : (ab 0).toNat + 80 ≤ 2 ^ 64) (hbs_max : bs.length ≤ deps.maxWireLen)
    (hdv0 : decodeVarint bs = .ok (len, rest0)) (hr0_le : rest0.length ≤ bs.length) (hlen_le : len.toNat ≤ rest0.length)
    {curM : PolynomialDecoder} {cur rest : List (BitVec 8)} {keyVal : BitVec 64} {wt_f : WireType} {curPhys curSlots : Nat}
    (hcur_le : cur.length ≤ rest0.length) (hpts_cur : curM.pts.length + cur.length ≤ deps.maxVecCap)
    (hgt : rest0.length - len.toNat < cur.length) (hlt_dv : rest.length < cur.length)
    (hwt_lt : (keyVal &&& 7#64).toNat < 6) (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey cur = .ok ((match k.1 with | 0 => 1#32 | 1 => 2#32 | _ => 4#32, wt_f), rest))
    (hloop_eq : PdLoopEq (msg := msg) rest0 len curM cur)
    (hb : PdLoopBud (deps := deps) (msg := msg) (bs := bs) (physAvail := physAvail) (slotsAvail := slotsAvail) rest0 len curM cur curPhys curSlots)
    (hih : PdLoopIH (deps := deps) (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr) (dataPtr := dataPtr)
      (dq := dq) (msg := msg) (bs := bs) (physAvail := physAvail) (slotsAvail := slotsAvail) (ext := ext) (cfg := cfg)
      (ab := ab) (tailPost := tailPost) rest0 len cur) :
    (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24 ∗ ptsToUninit (ab 0 + 32#64) 48 ∗
      PolyDecFlexOwn (mode == .canon) block msgPtr curM ∗ ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗
      ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
    PdWp (deps := deps) (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr) (dataPtr := dataPtr)
      (dq := dq) (msg := msg) (bs := bs) (physAvail := physAvail) (slotsAvail := slotsAvail) (ext := ext) (cfg := cfg)
      (ab := ab) (tailPost := tailPost) .lengthDelimited (match k.1 with | 0 => 29 | 1 => 17 | _ => 23)
      (.int .w64 (keyVal &&& 7#64) :: PdLoopArgs (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr) rest0 len) := by
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  let tag : BitVec 32 := match k.1 with | 0 => 1#32 | 1 => 2#32 | _ => 4#32
  let upd : PolynomialDecoder → BitVec 64 → PolynomialDecoder := match k.1 with
    | 0 => fun m v => { m with ptsNeeded := v.truncate 32 }
    | 1 => fun m v => { m with polys := v.truncate 32 }
    | _ => fun m v => { m with isComplete := v != 0#64 }
  have hmf_ne : wt_f ≠ .varint → PolynomialDecoder.mergeField curM tag wt_f rest 97 = .error (.unexpectedWireType .varint wt_f) := by
    intro hne; rcases k with ⟨_ | _ | _ | _, hk⟩
    · simp [tag, PolynomialDecoder.mergeField, mergeUint32, checkWireType, Bind.bind, Except.bind, Ne.symm hne]
    · simp [tag, PolynomialDecoder.mergeField, mergeUint32, checkWireType, Bind.bind, Except.bind, Ne.symm hne]
    · simp [tag, PolynomialDecoder.mergeField, mergeBool_ne _ hne, Bind.bind, Except.bind]
    · omega
  have hmf_err : ∀ edv, decodeVarint rest = .error edv → PolynomialDecoder.mergeField curM tag .varint rest 97 = .error edv := by
    intro edv hdv; rcases k with ⟨_ | _ | _ | _, hk⟩
    · simp [tag, PolynomialDecoder.mergeField, mergeUint32, checkWireType, Bind.bind, Except.bind, hdv]
    · simp [tag, PolynomialDecoder.mergeField, mergeUint32, checkWireType, Bind.bind, Except.bind, hdv]
    · simp [tag, PolynomialDecoder.mergeField, mergeBool_err hdv, Bind.bind, Except.bind]
    · omega
  have hmf_ok : ∀ v rest', decodeVarint rest = .ok (v, rest') →
      PolynomialDecoder.mergeField curM tag .varint rest 97 = .ok (upd curM v, rest') := by
    intro v rest' hdv; rcases k with ⟨_ | _ | _ | _, hk⟩
    · simp [tag, upd, PolynomialDecoder.mergeField, mergeUint32, checkWireType, Bind.bind, Except.bind, hdv]
    · simp [tag, upd, PolynomialDecoder.mergeField, mergeUint32, checkWireType, Bind.bind, Except.bind, hdv]
    · simp [tag, upd, PolynomialDecoder.mergeField, mergeBool_ok hdv, Bind.bind, Except.bind]
    · omega
  have hpts_upd : ∀ v, (upd curM v).pts = curM.pts := by intro v; rcases k with ⟨_ | _ | _ | _, hk⟩ <;> [rfl; rfl; rfl; omega]
  have hcan_step : polyDecStepCanon () curM tag .varint rest = some ((), 0, 0) := by
    rcases k with ⟨_ | _ | _ | _, hk⟩ <;> [simp [tag, polyDecStepCanon]; simp [tag, polyDecStepCanon]; simp [tag, polyDecStepCanon]; omega]
  rcases k with ⟨k, hk⟩; have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hcases with rfl | rfl | rfl <;> (
    prog_steps_block; prog_branch
    · rename_i hwt_nz
      obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field protoPrefixStep_polynomialDecoder_mergeField
        hdv0 hlen_le hgt hdk (hmf_ne (wt_ne0 hwt_lt hwt_tr8 (by simpa using hwt_nz))) hloop_eq hb
      subst hlin; ipm enter as [ha8, ha24, ha48, hmsg, hcur, hd, hh]
      ipm have hm_own consuming hmsg by polyDecFlexOwn_to_own false block msgPtr curM
      ipm goal apply by
        (wp_blk_wt_err hext rfl curM _ 0#8 (by decide) (keyVal &&& 7#64) curPhys curSlots hab0 hmm
          (by omega) (by omega) (by omega) (by omega) (forget_subCursor bufPtrPtr slicePtr dataPtr bs rest))
      ipm frame!
    · rename_i hwt_nz; have hwt0 := wt_eq0 hwt_lt hwt_tr8 (by simpa using hwt_nz); subst hwt0
      have ⟨hdv_p, hdv_s⟩ := loopBudgetU_varint_le deps hgt hb
      have hdv_can : mode = .linear ∨ ∃ v r, decodeVarint rest = .ok (v, r) := by
        cases mode with
        | linear => exact Or.inl rfl
        | canon =>
          obtain ⟨_, _, _, _, _, _, hmf_ok', _, _⟩ := loopU_step_canon_info hgt hdk hb
          rcases hdv : decodeVarint rest with _ | ⟨v, r⟩
          · rw [hmf_err _ hdv] at hmf_ok'; cases hmf_ok'
          · exact Or.inr ⟨v, r, rfl⟩
      prog_steps_block
      refine wpProgOps_call_ext_gpr2
        (F := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24 ∗ ptsToUninit (ab 0 + 32#64) 48 ∗
          PolyDecFlexOwn (mode == .canon) block msgPtr curM)
        (xs := [bufPtrPtr]) rfl (hext.dv rest curPhys curSlots (by omega) hdv_can) rfl rfl ?_ fun ret0 ret1 => ?_
      · ipm enter as [ha8, ha24, ha48, hmsg, hcur, hd, hh]; ipm frame [ha8, ha24, ha48, hmsg]
        ipm goal split; · exact ⟨rfl, hdv_p, hdv_s⟩
        · ipm frame!
      · rcases hdv_v : decodeVarint rest with edv | ⟨v, rest'⟩
        · dsimp only [dvV5Spec, hdv_v, gprAt]
          ipm enter as [⟨pa', sa', pure hpe, hb', hs', hd', herr, hh'⟩, [ha8, ha24, ha48, hmsg]]
          rcases hpe with ⟨hret_dv, hpa_dv, hsa_dv⟩
          ipm have [pure hne0, herr] consuming herr by err_ptr_ne_zero block ret1 0
          obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field protoPrefixStep_polynomialDecoder_mergeField
            hdv0 hlen_le hgt hdk (hmf_err edv hdv_v) hloop_eq hb
          subst hlin; v5_ipm_do prog_steps_block; v5_ipm_do prog_branch
          v5_ipm_do prog_steps_block; v5_ipm_do prog_branch
          ipm have hm_own consuming hmsg by polyDecFlexOwn_to_own false block msgPtr curM
          ipm goal apply by
            (wp_blk_push_err hext rfl curM _ (by decide) ret1 pa' sa' hab0 hmm (by omega) (by omega) (by omega) (by omega) (AtomSep.bupd_intro _))
          ipm frame!
        · dsimp only [dvV5Spec, hdv_v, gprAt]
          ipm enter as [[pure hpok, hcur', hd', hh'], [ha8, ha24, ha48, hmsg]]
          rcases hpok with ⟨hret0, hret1⟩; subst hret1
          have ⟨hlt_v, _⟩ := decodeVarint_suffix hdv_v
          v5_ipm_do prog_steps_block; v5_ipm_do prog_branch
          have ⟨hloop', hb'⟩ := loopU_ok_of_field protoPrefixStep_polynomialDecoder_mergeField hgt hdk
            (nextM := upd curM ret1) (hmf_ok ret1 rest' hdv_v) (costP := 0) (costS := 0) (nextF := ())
            (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩) (fun _ => hcan_step) (Nat.le_refl _) (Nat.le_refl _) hloop_eq hb
          ipm have ⟨pad, pure hbp, hpts, hpn, hpo, hic, hpad⟩ consuming hmsg by
            polyDecFlexOwn_unpack (mode == .canon) block msgPtr curM
          v5_ipm_do prog_steps_block; try rw [select32_bool_trunc8]
          ipm have ha24_b consuming ha24 by AtomSep.bupd_intro _
          ipm goal apply by (hih (upd curM ret1) rest' curPhys curSlots (by omega) (by omega) (by rw [hpts_upd]; omega) hloop' hb')
          ipm frame [ha8, ha24_b, ha48, hcur', hd', hh']; unfold PolyDecFlexOwn
          ipm goal exists pad; ipm goal split; · exact hbp
          · try (ipm have h' consuming H by encode_w32_to_u32 _ _)
            try (ipm have h' consuming H by encode_w8_to_u8 _ _)
            simp only [upd, pbToProtoPolyDecoder]; ipm frame!)

include hext in
private theorem wp_blk54 (hlin : mode = .linear) (curM : PolynomialDecoder) (errPtr : BitVec 64) (pa' sa' : Nat) {e : DecodeErr}
    (hab0 : (ab 0).toNat + 80 ≤ 2 ^ 64)
    (hmm : mergeMessage PolynomialDecoder.mergeField .lengthDelimited msg bs 98 = .error e)
    (hp_s : prostErrStepPhys ≤ pa') (hs_s : prostErrStepSlots ≤ sa')
    (hpa_ge : physAvail - pdPN .lengthDelimited ≤ pa' - prostErrStepPhys)
    (hsa_ge : slotsAvail - pdSN .lengthDelimited ≤ sa' - prostErrStepSlots) :
    (ptsToUninit (ab 0) 8 ∗ SpqrByteVecOwn block (ab 0 + 8#64) .full [] ∗ ptsToUninit (ab 0 + 32#64) 48 ∗
      PolynomialDecoderPBOwn block msgPtr .full curM ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
      ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block errPtr 0 ∗ heap pa' sa') ⊢
    PdWp (deps := deps) (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr) (dataPtr := dataPtr)
      (dq := dq) (msg := msg) (bs := bs) (physAvail := physAvail) (slotsAvail := slotsAvail) (ext := ext) (cfg := cfg)
      (ab := ab) (tailPost := tailPost) .lengthDelimited 54 [.int .w64 errPtr] := by
  subst hlin; ipm enter as [ha8, hsc', ha48, hm_own, hb', hs', hd', herr, hh']
  ipm have ⟨cap, scPtr, pure hsc_p, hcap, hptr, hlen, hbody⟩ consuming hsc' by sc24_empty_unpack block (ab 0 + 8#64)
  rcases hsc_p with ⟨hab24', hcap63, hsc_nz⟩
  by_cases hcap0 : cap = 0
  · ipm have _ consuming hbody by (show (if cap = 0 then emp else _) ⊢ emp by simp [hcap0]; exact Entails.rfl)
    subst hcap0; v5_ipm_do prog_steps_block
    ipm goal apply by (wp_blk_push_err hext rfl curM 56 (by decide) errPtr pa' sa' hab0 hmm hp_s hs_s hpa_ge hsa_ge
      (sc24_hdr_to_uninit (ab 0 + 8#64) 0#64 scPtr 0#64 hab24'))
    ipm frame!
  · ipm have [hbu, hblk] consuming hbody by
      (show (if cap = 0 then emp else ptsToUninit scPtr cap ∗ block scPtr cap) ⊢
        ptsToUninit scPtr cap ∗ block scPtr cap by simp [hcap0]; exact Entails.rfl)
    have hbv_ne : BitVec.ofNat 64 cap ≠ 0#64 := by
      intro h; have hto := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0#64).toNat = 0 from rfl] at hto; exact hcap0 hto
    v5_ipm_do prog_steps_block
    v5_ipm_do prog_branch
    rw [bv64_add8_8 (ab 0)]
    v5_ipm_do prog_steps_block
    ipm exit
    refine wpProgOps_call_ext_gpr0
      (F := ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ab 0 + 16#64) .full scPtr ∗ ptsToU64 ((ab 0 + 8#64) + 16#64) .full 0#64 ∗
        ptsToUninit (ab 0 + 32#64) 48 ∗ PolynomialDecoderPBOwn block msgPtr .full curM ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrOwn block errPtr 0)
      (xs := [scPtr, BitVec.ofNat 64 cap, 1#64]) rfl (hext.dealloc rfl scPtr cap pa' sa') rfl rfl ?_ ?_
    · ipm enter; ipm frame [hbu, hblk, hh']; ipm goal split; · exact ⟨rfl, hsc_nz⟩
      · ipm frame!
    · prog_steps_block; ipm enter; rw [← bv64_add8_8 (ab 0)]
      ipm goal apply by (wp_blk_push_err hext rfl curM 56 (by decide) errPtr pa' sa' hab0 hmm hp_s hs_s hpa_ge hsa_ge
        (sc24_hdr_to_uninit (ab 0 + 8#64) (BitVec.ofNat 64 cap) scPtr 0#64 hab24'))
      ipm frame!

private theorem wp_blk37 {lim : BitVec 64} (hab0 : (ab 0).toNat + 80 ≤ 2 ^ 64)
    {cap : Nat} {bufPtr : BitVec 64} {vs : List (List (BitVec 8))} {newBs : List (BitVec 8)}
    (hhdr24 : msgPtr.toNat + 24 ≤ 2 ^ 64) (hlt_cap : vs.length < cap)
    (hcap63 : cap * 24 < 2 ^ 63) (hbnz : bufPtr ≠ 0#64) (hal8 : bufPtr.toNat % 8 = 0)
    (hbbnd : bufPtr.toNat + cap * 24 ≤ 2 ^ 64)
    (hex_next : (mode == .canon) = true → cap = LibsignalBinary.Proofs.Spqr.PoolAlloc4b1.polyCapAt (vs.length + 1) ∧ vs.length < 16)
    (R : SepProp)
    (hcont : ((|==> ptsToUninit (ab 0 + 8#64) 24) ∗ MaybeExactNestedByteVecOwn (mode == .canon) block msgPtr (vs ++ [newBs]) ∗ R) ⊢
      PdWp (deps := deps) (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr) (dataPtr := dataPtr)
        (dq := dq) (msg := msg) (bs := bs) (physAvail := physAvail) (slotsAvail := slotsAvail) (ext := ext) (cfg := cfg)
        (ab := ab) (tailPost := tailPost) .lengthDelimited 9
        [.int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr, .int .w64 lim, .int .w64 1#64, .int .w64 24#64]) :
    (SpqrByteVecOwn block (ab 0 + 8#64) .full newBs ∗ ptsToU64 msgPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (msgPtr + 8#64) .full bufPtr ∗ ptsToU64 (msgPtr + 16#64) .full (BitVec.ofNat 64 vs.length) ∗
      SpqrByteVecSliceOwn block bufPtr .full vs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (vs.length * 24)) ((cap - vs.length) * 24) ∗ block bufPtr (cap * 24) ∗ R) ⊢
    PdWp (deps := deps) (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr) (dataPtr := dataPtr)
      (dq := dq) (msg := msg) (bs := bs) (physAvail := physAvail) (slotsAvail := slotsAvail) (ext := ext) (cfg := cfg)
      (ab := ab) (tailPost := tailPost) .lengthDelimited 37
      [.int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr, .int .w64 lim,
        .int .w64 1#64, .int .w64 24#64, .int .w64 (BitVec.ofNat 64 vs.length)] := by
  have hab8 : (ab 0 + 8#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (8#64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  ipm enter as [hsc, hcap, hptr, hlen, hsl, hun, hblk, hR]
  ipm have ⟨q0, wLen, B, pure hrepack, hq0, hwl, hB⟩ consuming hsc by sc24_unpack_q_u64 block (ab 0 + 8#64) newBs
  ipm have [hu16, hu8, hrem] consuming hun by uninit_push_slot_split_madd bufPtr hlt_cap hbbnd
  rw [bv64_add8_16 (ab 0)]; v5_ipm_do prog_steps_block
  have hrep : (ptsTo (bufPtr + BitVec.ofNat 64 vs.length * 24#64) .full (Val.encodeLE .w128 (.v128 q0)) ∗
      ptsTo (bufPtr + BitVec.ofNat 64 vs.length * 24#64 + 16#64) .full (Val.encodeLE .w64 (.int .w64 wLen)) ∗ B) ⊢
      SpqrByteVecOwn block (bufPtr + BitVec.ofNat 64 (vs.length * 24)) .full newBs := by
    rw [madd_len24]; exact hrepack (bufPtr + BitVec.ofNat 64 (vs.length * 24)) (elem_slot_bound hlt_cap hbbnd)
  ipm have helem consuming [H11, H1, hB] by hrep
  ipm have hlen' consuming H by raw_to_ptsToU64_add1 (msgPtr + 16#64) vs.length
  ipm have hpts' consuming [hcap, hptr, hlen', hsl, helem, hrem, hblk] by
    maybeExactNestedByteVec_push (mode == .canon) block msgPtr bufPtr cap vs newBs
      hhdr24 hlt_cap hcap63 hbnz hal8 hbbnd hex_next
  rw [← bv64_add8_16 (ab 0)]
  ipm have ha24_b consuming [hq0, hwl] by sc24_q_u64_to_uninit (ab 0 + 8#64) q0 wLen hab8
  ipm goal apply by hcont; ipm frame!

include hext in
private theorem wp_blk33 {rest0 : List (BitVec 8)} {len : BitVec 64}
    (hab0 : (ab 0).toNat + 80 ≤ 2 ^ 64) (hbs_max : bs.length ≤ deps.maxWireLen)
    (hdv0 : decodeVarint bs = .ok (len, rest0)) (hr0_le : rest0.length ≤ bs.length) (hlen_le : len.toNat ≤ rest0.length)
    {curM : PolynomialDecoder} {cur rest : List (BitVec 8)} {keyVal : BitVec 64} {wt_f : WireType} {curPhys curSlots : Nat}
    (hcur_le : cur.length ≤ rest0.length) (hpts_cur : curM.pts.length + cur.length ≤ deps.maxVecCap)
    (hgt : rest0.length - len.toNat < cur.length) (hlt_dv : rest.length < cur.length)
    (hwt_lt : (keyVal &&& 7#64).toNat < 6) (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey cur = .ok ((3#32, wt_f), rest))
    (hloop_eq : PdLoopEq (msg := msg) rest0 len curM cur)
    (hb : PdLoopBud (deps := deps) (msg := msg) (bs := bs) (physAvail := physAvail) (slotsAvail := slotsAvail) rest0 len curM cur curPhys curSlots)
    (hih : PdLoopIH (deps := deps) (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr) (dataPtr := dataPtr)
      (dq := dq) (msg := msg) (bs := bs) (physAvail := physAvail) (slotsAvail := slotsAvail) (ext := ext) (cfg := cfg)
      (ab := ab) (tailPost := tailPost) rest0 len cur) :
    (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24 ∗ ptsToUninit (ab 0 + 32#64) 48 ∗
      PolyDecFlexOwn (mode == .canon) block msgPtr curM ∗ ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗
      ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
    PdWp (deps := deps) (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr) (dataPtr := dataPtr)
      (dq := dq) (msg := msg) (bs := bs) (physAvail := physAvail) (slotsAvail := slotsAvail) (ext := ext) (cfg := cfg)
      (ab := ab) (tailPost := tailPost) .lengthDelimited 33
      (.int .w64 (keyVal &&& 7#64) :: PdLoopArgs (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr) rest0 len) := by
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds; have hmax_lt := deps.h_maxWireLen_lt
  have hab8 : (ab 0 + 8#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (8#64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  prog_steps_block; prog_branch
  · rename_i hwt_ne
    obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field protoPrefixStep_polynomialDecoder_mergeField
      hdv0 hlen_le hgt hdk (by
        simp only [PolynomialDecoder.mergeField, show (3#32 == 1#32) = false from rfl,
          show (3#32 == 2#32) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
          mergeRepeatedBytes_ne _ rest (wt_ne2 hwt_lt hwt_tr8 (by simpa using hwt_ne)), Bind.bind, Except.bind]; rfl)
      hloop_eq hb
    subst hlin; ipm enter as [ha8, ha24, ha48, hmsg, hcur, hd, hh]
    ipm have hm_own consuming hmsg by polyDecFlexOwn_to_own false block msgPtr curM
    ipm goal apply by (wp_blk_wt_err hext rfl curM 53 2#8 (by decide) (keyVal &&& 7#64) curPhys curSlots hab0 hmm (by omega) (by omega) (by omega) (by omega)
      (forget_subCursor bufPtrPtr slicePtr dataPtr bs rest))
    ipm frame!
  · have ⟨hbg_p, hbg_s, hlen16_can, hbm_can⟩ :
        bytesCostP mode deps.bytesPhys wt_f rest + growVecCostP mode deps.growVecPhys curM.pts.length ≤ curPhys ∧
        bytesCostS mode deps.bytesSlots wt_f rest + growVecCostS mode deps.growVecSlots curM.pts.length ≤ curSlots ∧
        (mode = .canon → curM.pts.length < 16) ∧
        (mode = .canon → (mode == .canon) = true ∧ ∃ newBs cur', mergeBytes wt_f rest = .ok (newBs, cur')) := by
      cases mode with
      | linear =>
        have ⟨hc_p, hc_s⟩ := loopBudgetU_has_step_lin hgt rfl hb
        dsimp only [bytesCostP, bytesCostS, growVecCostP, growVecCostS]
        exact ⟨by omega, by omega, (fun h => nomatch h), (fun h => nomatch h)⟩
      | canon =>
        obtain ⟨_, cp, cs, _, _, hsc, _, hcp, hcs⟩ := loopU_step_canon_info hgt hdk hb
        unfold polyDecStepCanon at hsc
        simp only [show (3#32 == 1#32) = false from rfl, show (3#32 == 2#32) = false from rfl,
          show (3#32 == 4#32) = false from rfl, Bool.or_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hsc
        split at hsc
        · rename_i h16
          have h16_lt : curM.pts.length < 16 := by have := (Bool.and_eq_true _ _).mp h16; simpa using this.1
          rcases hmb : mergeBytes wt_f rest with _ | ⟨newBs, cur'⟩
          · simp [hmb, Except.toOption] at h16
          · simp only [Option.some.injEq, Prod.mk.injEq] at hsc; rcases hsc with ⟨_, rfl, rfl⟩
            exact ⟨hcp, hcs, fun _ => h16_lt, fun _ => ⟨rfl, newBs, cur', rfl⟩⟩
        · simp at hsc
    rw [uninit_24_split_8_8_8 (ab 0 + 8#64), bv64_add8_16 (ab 0)]
    prog_steps_block
    refine wpProgOps_call_ext_gpr1
      (F := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 32#64) 48 ∗ PolyDecFlexOwn (mode == .canon) block msgPtr curM)
      (xs := [keyVal &&& 7#64, ab 0 + 8#64, bufPtrPtr])
      rfl (hext.bytes wt_f (ab 0 + 8#64) rest curPhys curSlots (by omega) hbm_can) rfl rfl ?_ fun retBm => ?_
    · ipm enter as [hw2, hw1, hw0, ha8, ha48, hmsg, hcur, hd, hh]; rw [← bv64_add8_16 (ab 0)]
      ipm have hsc_vec consuming [hw0, hw1, hw2] by
        maybeZeroCapByteVec_of_words (mode == .canon) block (ab 0 + 8#64) 1#64 hab8 (by decide)
      ipm frame [ha8, ha48, hmsg]; ipm goal split; · exact ⟨hwt_tr8.symm, rfl, rfl, by omega, by omega, by omega⟩
      · ipm frame!
    · rcases hmb : mergeBytes wt_f rest with emb | ⟨newBs, rest'⟩
      · dsimp only [bytesV5Spec, hmb]
        ipm enter as [⟨pa', sa', pure hpe, hsc', hb', hs', hd', herr, hh'⟩, [ha8, ha48, hmsg]]
        rcases hpe with ⟨hpa_b, hsa_b⟩
        ipm have [pure hne0, herr] consuming herr by err_ptr_ne_zero block retBm 0
        obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field protoPrefixStep_polynomialDecoder_mergeField
          hdv0 hlen_le hgt hdk (by
            simp only [PolynomialDecoder.mergeField, show (3#32 == 1#32) = false from rfl,
              show (3#32 == 2#32) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
              mergeRepeatedBytes_err _ hmb, Bind.bind, Except.bind]; rfl) hloop_eq hb
        subst hlin; dsimp only [bytesCostP, bytesCostS] at hpa_b hsa_b
        v5_ipm_do prog_steps_block; v5_ipm_do prog_branch
        ipm have hm_own consuming hmsg by polyDecFlexOwn_to_own false block msgPtr curM
        ipm goal apply by (wp_blk54 hext rfl curM retBm pa' sa' hab0 hmm (by omega) (by omega) (by omega) (by omega)); ipm frame!
      · dsimp only [bytesV5Spec, hmb, gprAt]
        ipm enter as [⟨pa', sa', pure hpe, hsc', hcur', hd', hh'⟩, [ha8, ha48, hmsg]]
        rcases hpe with ⟨hret_b, hpa_b, hsa_b⟩
        have ⟨hlt_mb, _⟩ := mergeBytes_suffix hmb
        have ⟨hpts_le_cap, hpts_next⟩ := polyDec_pts_bound_step newBs hpts_cur hlt_dv hlt_mb
        have hmf : PolynomialDecoder.mergeField curM 3#32 wt_f rest 97 =
            .ok ({ curM with pts := curM.pts ++ [newBs] }, rest') := by
          simp only [PolynomialDecoder.mergeField, show (3#32 == 1#32) = false from rfl,
            show (3#32 == 2#32) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
            mergeRepeatedBytes_ok _ hmb, Bind.bind, Except.bind]
        have hcost_lin : mode = .linear →
            bytesCostP mode deps.bytesPhys wt_f rest + growVecCostP mode deps.growVecPhys curM.pts.length ≤ deps.stepPhys * (cur.length - rest'.length) ∧
            bytesCostS mode deps.bytesSlots wt_f rest + growVecCostS mode deps.growVecSlots curM.pts.length ≤ deps.stepSlots * (cur.length - rest'.length) := by
          intro hlin; subst hlin
          have := Nat.mul_le_mul_left deps.stepPhys (show 1 ≤ cur.length - rest'.length by omega)
          have := Nat.mul_le_mul_left deps.stepSlots (show 1 ≤ cur.length - rest'.length by omega)
          dsimp only [bytesCostP, bytesCostS, growVecCostP, growVecCostS]; omega
        have hcost_can : mode = .canon → polyDecStepCanon () curM 3#32 wt_f rest = some ((),
            bytesCostP mode deps.bytesPhys wt_f rest + growVecCostP mode deps.growVecPhys curM.pts.length,
            bytesCostS mode deps.bytesSlots wt_f rest + growVecCostS mode deps.growVecSlots curM.pts.length) := by
          intro hcan; have h16 := hlen16_can hcan
          simp [polyDecStepCanon, h16, hmb, Except.toOption, bytesCostP, bytesCostS, growVecCostP, growVecCostS, hcan]
        v5_ipm_do prog_steps_block; v5_ipm_do prog_branch
        ipm have ⟨pad, pure hbp, hpts, hpn, hpo, hic, hpad⟩ consuming hmsg by
          polyDecFlexOwn_unpack (mode == .canon) block msgPtr curM
        ipm have ⟨cap, bufPtr, pure hp_v, hcap, hptr, hlen, hbody⟩ consuming hpts by
          maybeExactNestedByteVec_open (mode == .canon) block msgPtr curM.pts
        rcases hp_v with ⟨hex_cap, hhdr24, hlen_cap, hcap63, hbnz, hal8, hbbnd⟩
        have hpush : ∀ (c' : Nat) (p' : BitVec 64) (paF saF : Nat),
            curM.pts.length < c' → c' * 24 < 2 ^ 63 → p' ≠ 0#64 → p'.toNat % 8 = 0 → p'.toNat + c' * 24 ≤ 2 ^ 64 →
            ((mode == .canon) = true → c' = LibsignalBinary.Proofs.Spqr.PoolAlloc4b1.polyCapAt (curM.pts.length + 1) ∧ curM.pts.length < 16) →
            curPhys - (bytesCostP mode deps.bytesPhys wt_f rest + growVecCostP mode deps.growVecPhys curM.pts.length) ≤ paF →
            curSlots - (bytesCostS mode deps.bytesSlots wt_f rest + growVecCostS mode deps.growVecSlots curM.pts.length) ≤ saF →
            (SpqrByteVecOwn block (ab 0 + 8#64) .full newBs ∗ ptsToU64 msgPtr .full (BitVec.ofNat 64 c') ∗
              ptsToU64 (msgPtr + 8#64) .full p' ∗ ptsToU64 (msgPtr + 16#64) .full (BitVec.ofNat 64 curM.pts.length) ∗
              SpqrByteVecSliceOwn block p' .full curM.pts ∗
              ptsToUninit (p' + BitVec.ofNat 64 (curM.pts.length * 24)) ((c' - curM.pts.length) * 24) ∗ block p' (c' * 24) ∗
              ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 32#64) 48 ∗ ptsToU32 (msgPtr + 0x18#64) .full curM.ptsNeeded ∗
              ptsToU32 (msgPtr + 0x1c#64) .full curM.polys ∗
              ptsToU8 (msgPtr + 0x20#64) .full (if curM.isComplete then 1#8 else 0#8) ∗ ptsTo (msgPtr + 0x21#64) .full pad ∗
              ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest' ∗ ptsTo dataPtr dq bs ∗ heap paF saF) ⊢
            PdWp (deps := deps) (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr) (dataPtr := dataPtr)
              (dq := dq) (msg := msg) (bs := bs) (physAvail := physAvail) (slotsAvail := slotsAvail) (ext := ext) (cfg := cfg)
              (ab := ab) (tailPost := tailPost) .lengthDelimited 37
              (PdLoopArgs (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr) rest0 len ++
                [.int .w64 (BitVec.ofNat 64 curM.pts.length)]) := by
          intro c' p' paF saF hlt' h63' hnz' hal' hbnd' hex' hpaF hsaF
          have ⟨hloop', hb'⟩ := loopU_ok_of_field protoPrefixStep_polynomialDecoder_mergeField hgt hdk hmf
            (costP := bytesCostP mode deps.bytesPhys wt_f rest + growVecCostP mode deps.growVecPhys curM.pts.length)
            (costS := bytesCostS mode deps.bytesSlots wt_f rest + growVecCostS mode deps.growVecSlots curM.pts.length)
            (nextF := ()) (nextPhys := paF) (nextSlots := saF) hcost_lin hcost_can hpaF hsaF hloop_eq hb
          refine wp_blk37 hab0 hhdr24 hlt' h63' hnz' hal' hbnd' hex' _ ?_
          ipm enter as [ha24_b, hpts', ha8, ha48, hpn, hpo, hic, hpad, hcur', hd', hhF]
          ipm goal apply by (hih { curM with pts := curM.pts ++ [newBs] } rest' paF saF (by omega) (by omega) hpts_next hloop' hb')
          ipm frame [ha8, ha24_b, ha48, hcur', hd', hhF]; unfold PolyDecFlexOwn
          ipm goal exists pad; ipm goal split; · exact hbp
          · dsimp only [pbToProtoPolyDecoder]; ipm frame!
        by_cases hlt_cap : curM.pts.length < cap
        · ipm have [hsl, hun, hblk] consuming hbody by
            (show (if cap = 0 then emp else SpqrByteVecSliceOwn block bufPtr .full curM.pts ∗
                if Dfrac.full = Dfrac.full then
                  ptsToUninit (bufPtr + BitVec.ofNat 64 (curM.pts.length * 24)) ((cap - curM.pts.length) * 24) ∗
                  block bufPtr (cap * 24) else emp) ⊢
              SpqrByteVecSliceOwn block bufPtr .full curM.pts ∗
                ptsToUninit (bufPtr + BitVec.ofNat 64 (curM.pts.length * 24)) ((cap - curM.pts.length) * 24) ∗
                block bufPtr (cap * 24) by simp [show cap ≠ 0 by omega]; exact Entails.rfl)
          have hne_bv : (BitVec.ofNat 64 curM.pts.length != BitVec.ofNat 64 cap) = true := by
            refine bne_iff_ne.mpr fun h => ?_
            have hto := congrArg BitVec.toNat h
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hto; omega
          v5_ipm_do prog_steps_block; v5_ipm_do (simp only [hne_bv, ↓reduceIte])
          ipm goal apply by (hpush cap bufPtr pa' sa' hlt_cap hcap63 hbnz hal8 hbbnd (fun hm => by
            have hm_eq : mode = .canon := by cases mode <;> simp at hm ⊢
            obtain ⟨rfl, _⟩ := hex_cap hm
            exact ⟨(polyCapAt_succ_of_lt (hlen16_can hm_eq) hlt_cap).symm, hlen16_can hm_eq⟩) (by omega) (by omega))
          ipm frame!
        · have hcap_eq : cap = curM.pts.length := by omega
          subst hcap_eq
          ipm have hbody' consuming hbody by
            (show (if curM.pts.length = 0 then emp else SpqrByteVecSliceOwn block bufPtr .full curM.pts ∗
                if Dfrac.full = Dfrac.full then
                  ptsToUninit (bufPtr + BitVec.ofNat 64 (curM.pts.length * 24)) ((curM.pts.length - curM.pts.length) * 24) ∗
                  block bufPtr (curM.pts.length * 24) else emp) ⊢
              (if curM.pts.length = 0 then emp else SpqrByteVecSliceOwn block bufPtr .full curM.pts ∗
                block bufPtr (curM.pts.length * 24)) by
              simpa only [eq_self_iff_true] using nestedVecBody_eq_ent block bufPtr curM.pts)
          have hcan_grow : mode = .canon → curM.pts.length = 0 ∨ curM.pts.length = 4 ∨ curM.pts.length = 8 := by
            intro hm; obtain ⟨hce, _⟩ := hex_cap (by simp [hm]); exact (polyCapAt_eq_self_iff (hlen16_can hm)).mp hce
          v5_ipm_do prog_steps_block
          v5_ipm_do (simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte])
          v5_ipm_do prog_steps_block
          ipm exit
          refine wpProgOps_call_ext_gpr0
            (F := ptsToUninit (ab 0) 8 ∗ SpqrByteVecOwn block (ab 0 + 8#64) .full newBs ∗
              ptsToUninit (ab 0 + 32#64) 48 ∗ ptsToU64 (msgPtr + 16#64) .full (BitVec.ofNat 64 curM.pts.length) ∗
              ptsToU32 (msgPtr + 0x18#64) .full curM.ptsNeeded ∗ ptsToU32 (msgPtr + 0x1c#64) .full curM.polys ∗
              ptsToU8 (msgPtr + 0x20#64) .full (if curM.isComplete then 1#8 else 0#8) ∗ ptsTo (msgPtr + 0x21#64) .full pad ∗
              ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest' ∗ ptsTo dataPtr dq bs)
            (xs := [msgPtr]) rfl (hext.grow bufPtr curM.pts pa' sa' hpts_le_cap hcan_grow) rfl rfl ?_ ?_
          · ipm enter
            ipm frame [hcap, hptr, hbody', hh']
            ipm goal split
            · exact ⟨rfl, hhdr24, hbnz, hbbnd, by omega, by omega⟩
            · ipm frame!
          · dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, List.map]
            ipm enter as [⟨newPtr, pa2, sa2, pure hpg, hcap, hptr, hsl, hun, hblk, hh2⟩,
              [ha8, hsc', ha48, hlen, hpn, hpo, hic, hpad, hcur', hd']]
            rcases hpg with ⟨hlt_cap, hnew63, hnnz, hnal8, hnbnd, hpa2, hsa2⟩
            ipm goal apply by (hpush (rawVecGrowOneCap curM.pts.length) newPtr pa2 sa2 hlt_cap hnew63 hnnz hnal8 hnbnd
              (fun hm => by have hm_eq : mode = .canon := by cases mode <;> simp at hm ⊢
                            exact ⟨polyCapAt_succ_of_eq (hcan_grow hm_eq), hlen16_can hm_eq⟩) (by omega) (by omega))
            ipm frame!

include hext in
private theorem wp_blk27 {rest0 : List (BitVec 8)} {len : BitVec 64}
    (hab0 : (ab 0).toNat + 80 ≤ 2 ^ 64) (hbs_max : bs.length ≤ deps.maxWireLen)
    (hdv0 : decodeVarint bs = .ok (len, rest0)) (hr0_le : rest0.length ≤ bs.length) (hlen_le : len.toNat ≤ rest0.length)
    {curM : PolynomialDecoder} {cur rest : List (BitVec 8)} {keyVal : BitVec 64} {wt_f : WireType} {curPhys curSlots : Nat}
    (hcur_le : cur.length ≤ rest0.length) (hpts_cur : curM.pts.length + cur.length ≤ deps.maxVecCap)
    (hgt : rest0.length - len.toNat < cur.length) (hlt_dv : rest.length < cur.length)
    (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey cur = .ok ((keyVal.truncate 32 >>> 3, wt_f), rest))
    (ht1 : keyVal.truncate 32 >>> 3 ≠ 1#32) (ht2 : keyVal.truncate 32 >>> 3 ≠ 2#32)
    (ht3 : keyVal.truncate 32 >>> 3 ≠ 3#32) (ht4 : keyVal.truncate 32 >>> 3 ≠ 4#32)
    (hloop_eq : PdLoopEq (msg := msg) rest0 len curM cur)
    (hb : PdLoopBud (deps := deps) (msg := msg) (bs := bs) (physAvail := physAvail) (slotsAvail := slotsAvail) rest0 len curM cur curPhys curSlots)
    (hih : PdLoopIH (deps := deps) (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr) (dataPtr := dataPtr)
      (dq := dq) (msg := msg) (bs := bs) (physAvail := physAvail) (slotsAvail := slotsAvail) (ext := ext) (cfg := cfg)
      (ab := ab) (tailPost := tailPost) rest0 len cur) :
    (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24 ∗ ptsToUninit (ab 0 + 32#64) 48 ∗
      PolyDecFlexOwn (mode == .canon) block msgPtr curM ∗ ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗
      ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
    PdWp (deps := deps) (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr) (dataPtr := dataPtr)
      (dq := dq) (msg := msg) (bs := bs) (physAvail := physAvail) (slotsAvail := slotsAvail) (ext := ext) (cfg := cfg)
      (ab := ab) (tailPost := tailPost) .lengthDelimited 27
      (.int .w64 (keyVal &&& 7#64) :: .int .w64 (BitVec.zeroExtend 64 (keyVal.truncate 32 >>> 3)) ::
        PdLoopArgs (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr) rest0 len) := by
  have hlin := loopU_step_not_canon hgt hdk (by simp [polyDecStepCanon, ht1, ht2, ht3, ht4]) hb
  subst hlin; have ⟨hc_p, hc_s⟩ := loopBudgetU_has_step_lin hgt rfl hb
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  prog_steps_block
  refine wpProgOps_call_ext_gpr1
    (F := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24 ∗ ptsToUninit (ab 0 + 32#64) 48 ∗ PolyDecFlexOwn false block msgPtr curM)
    (xs := [keyVal &&& 7#64, BitVec.zeroExtend 64 (keyVal.truncate 32 >>> 3), bufPtrPtr, 0x61#64])
    rfl (hext.skip rfl wt_f (keyVal.truncate 32 >>> 3) rest curPhys curSlots (by omega)) rfl rfl ?_ fun retSk => ?_
  · ipm enter as [ha8, ha24, ha48, hmsg, hcur, hd, hh]; ipm frame [ha8, ha24, ha48, hmsg]
    ipm goal split; · exact ⟨hwt_tr8.symm, tag_trunc32_zext64 _, rfl, rfl, by decide, by omega, by omega⟩
    · ipm frame!
  · rcases hsk : skipField wt_f (keyVal.truncate 32 >>> 3) rest 97 with esk | rest'
    · dsimp only [skipV5Spec, hsk, gprAt]
      ipm enter as [⟨pa', sa', pure hpe, hb', hs', hd', herr, hh'⟩, [ha8, ha24, ha48, hmsg]]
      rcases hpe with ⟨hpa_sk, hsa_sk⟩
      ipm have [pure hne0, herr] consuming herr by err_ptr_ne_zero block retSk 0
      obtain ⟨_, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field protoPrefixStep_polynomialDecoder_mergeField
        hdv0 hlen_le hgt hdk (by
          simp only [PolynomialDecoder.mergeField, beq_eq_false_iff_ne.mpr ht1, beq_eq_false_iff_ne.mpr ht2,
            beq_eq_false_iff_ne.mpr ht3, beq_eq_false_iff_ne.mpr ht4, Bool.false_eq_true, ↓reduceIte,
            Bind.bind, Except.bind, hsk]; rfl) hloop_eq hb
      v5_ipm_do prog_steps_block; v5_ipm_do prog_branch
      ipm have hm_own consuming hmsg by polyDecFlexOwn_to_own false block msgPtr curM
      ipm have herr1 consuming herr by prostDecodeErrOwn_mono block retSk (by decide : 0 ≤ 1)
      v5_ipm_do prog_steps_block
      ipm goal apply by (wp_blk7_err curM retSk pa' sa' hab0 hmm (by omega) (by omega)); ipm frame!
    · dsimp only [skipV5Spec, hsk, gprAt]
      ipm enter as [[pure hret0, hcur', hd', hh'], [ha8, ha24, ha48, hmsg]]
      have ⟨hlt_sk, _⟩ := LibsignalBinary.Proofs.Spqr.ProtoMergeBase.skipField_suffix hsk
      have hmf_sk : PolynomialDecoder.mergeField curM (keyVal.truncate 32 >>> 3) wt_f rest 97 = .ok (curM, rest') := by
        simp only [PolynomialDecoder.mergeField, beq_eq_false_iff_ne.mpr ht1, beq_eq_false_iff_ne.mpr ht2,
          beq_eq_false_iff_ne.mpr ht3, beq_eq_false_iff_ne.mpr ht4, Bool.false_eq_true, ↓reduceIte,
          Bind.bind, Except.bind, hsk]
      have ⟨hloop', hb'⟩ := loopU_ok_of_field protoPrefixStep_polynomialDecoder_mergeField hgt hdk hmf_sk
        (costP := 0) (costS := 0) (nextF := ()) (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩) (fun h => by cases h)
        (Nat.le_refl _) (Nat.le_refl _) hloop_eq hb
      v5_ipm_do prog_steps_block; v5_ipm_do prog_branch
      ipm have ha24_b consuming ha24 by AtomSep.bupd_intro _
      ipm goal apply by (hih curM rest' curPhys curSlots (by omega) (by omega) (by omega) hloop' hb'); ipm frame!

include hext in
private theorem wp_blk14_switch {rest0 : List (BitVec 8)} {len : BitVec 64}
    (hab0 : (ab 0).toNat + 80 ≤ 2 ^ 64) (hbs_max : bs.length ≤ deps.maxWireLen)
    (hdv0 : decodeVarint bs = .ok (len, rest0)) (hr0_le : rest0.length ≤ bs.length) (hlen_le : len.toNat ≤ rest0.length)
    {curM : PolynomialDecoder} {cur rest : List (BitVec 8)} {ret1 : BitVec 64} {wt_f : WireType} {curPhys curSlots : Nat}
    (hcur_le : cur.length ≤ rest0.length) (hpts_cur : curM.pts.length + cur.length ≤ deps.maxVecCap)
    (hgt : rest0.length - len.toNat < cur.length) (hlt_dv : rest.length < cur.length)
    (hwt_lt : (ret1 &&& 7#64).toNat < 6) (hwt_tr8 : wt_f.toU32.truncate 8 = (ret1 &&& 7#64).truncate 8)
    (hdk : decodeKey cur = .ok ((ret1.truncate 32 >>> 3, wt_f), rest))
    (hloop_eq : PdLoopEq (msg := msg) rest0 len curM cur)
    (hb : PdLoopBud (deps := deps) (msg := msg) (bs := bs) (physAvail := physAvail) (slotsAvail := slotsAvail) rest0 len curM cur curPhys curSlots)
    (hih : PdLoopIH (deps := deps) (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr) (dataPtr := dataPtr)
      (dq := dq) (msg := msg) (bs := bs) (physAvail := physAvail) (slotsAvail := slotsAvail) (ext := ext) (cfg := cfg)
      (ab := ab) (tailPost := tailPost) rest0 len cur) :
    (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24 ∗ ptsToUninit (ab 0 + 32#64) 48 ∗
      PolyDecFlexOwn (mode == .canon) block msgPtr curM ∗ ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗
      ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
    PdWp (deps := deps) (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr) (dataPtr := dataPtr)
      (dq := dq) (msg := msg) (bs := bs) (physAvail := physAvail) (slotsAvail := slotsAvail) (ext := ext) (cfg := cfg)
      (ab := ab) (tailPost := tailPost) .lengthDelimited 14
      (.int .w64 (ret1 &&& 7#64) :: .int .w64 (BitVec.zeroExtend 64 (ret1.truncate 32 >>> 3)) ::
        PdLoopArgs (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr) rest0 len) := by
  have htag_lt29 := tag_lt29 ret1
  ipm enter as [ha8, ha24, ha48, hmsg, hcur', hd', hh']
  v5_ipm_do prog_steps_block; v5_ipm_do prog_branch
  · rename_i hgt2
    have htag_gt2 := tag_sgt2_true htag_lt29 hgt2
    have ht1_ne : ret1.truncate 32 >>> 3 ≠ 1#32 := by intro h; simp [h] at htag_gt2
    have ht2_ne : ret1.truncate 32 >>> 3 ≠ 2#32 := by intro h; simp [h] at htag_gt2
    v5_ipm_do prog_steps_block; v5_ipm_do prog_branch
    · rename_i ht3; have ht3_eq : ret1.truncate 32 >>> 3 = 3#32 := by simpa using ht3
      ipm goal apply by (wp_blk33 hext hab0 hbs_max hdv0 hr0_le hlen_le hcur_le hpts_cur hgt hlt_dv hwt_lt hwt_tr8
        (by rwa [← ht3_eq]) hloop_eq hb hih); ipm frame!
    · rename_i ht3; have ht3_ne : ret1.truncate 32 >>> 3 ≠ 3#32 := by simpa using ht3
      v5_ipm_do prog_steps_block; v5_ipm_do prog_branch
      · rename_i ht4; have ht4_ne : ret1.truncate 32 >>> 3 ≠ 4#32 := by simpa using ht4
        ipm goal apply by (wp_blk27 hext hab0 hbs_max hdv0 hr0_le hlen_le hcur_le hpts_cur hgt hlt_dv hwt_tr8 hdk
          ht1_ne ht2_ne ht3_ne ht4_ne hloop_eq hb hih); ipm frame!
      · rename_i ht4; have ht4_eq : ret1.truncate 32 >>> 3 = 4#32 := by simpa using ht4
        ipm goal apply by (wp_pd_varint_arm hext ⟨2, by decide⟩ hab0 hbs_max hdv0 hr0_le hlen_le hcur_le hpts_cur hgt hlt_dv
          hwt_lt hwt_tr8 (by dsimp only; rwa [← ht4_eq]) hloop_eq hb hih); ipm frame!
  · rename_i hgt2
    have htag_le2 := tag_sgt2_false htag_lt29 hgt2
    have ht3_ne : ret1.truncate 32 >>> 3 ≠ 3#32 := by intro h; simp [h] at htag_le2
    have ht4_ne : ret1.truncate 32 >>> 3 ≠ 4#32 := by intro h; simp [h] at htag_le2
    v5_ipm_do prog_steps_block; v5_ipm_do prog_branch
    · rename_i ht1; have ht1_eq : ret1.truncate 32 >>> 3 = 1#32 := by simpa using ht1
      ipm goal apply by (wp_pd_varint_arm hext ⟨0, by decide⟩ hab0 hbs_max hdv0 hr0_le hlen_le hcur_le hpts_cur hgt hlt_dv
        hwt_lt hwt_tr8 (by dsimp only; rwa [← ht1_eq]) hloop_eq hb hih); ipm frame!
    · rename_i ht1; have ht1_ne : ret1.truncate 32 >>> 3 ≠ 1#32 := by simpa using ht1
      v5_ipm_do prog_steps_block; v5_ipm_do prog_branch
      · rename_i ht2; have ht2_ne : ret1.truncate 32 >>> 3 ≠ 2#32 := by simpa using ht2
        ipm goal apply by (wp_blk27 hext hab0 hbs_max hdv0 hr0_le hlen_le hcur_le hpts_cur hgt hlt_dv hwt_tr8 hdk
          ht1_ne ht2_ne ht3_ne ht4_ne hloop_eq hb hih); ipm frame!
      · rename_i ht2; have ht2_eq : ret1.truncate 32 >>> 3 = 2#32 := by simpa using ht2
        ipm goal apply by (wp_pd_varint_arm hext ⟨1, by decide⟩ hab0 hbs_max hdv0 hr0_le hlen_le hcur_le hpts_cur hgt hlt_dv
          hwt_lt hwt_tr8 (by dsimp only; rwa [← ht2_eq]) hloop_eq hb hih); ipm frame!

include hext in
private theorem wp_blk9_loop {rest0 : List (BitVec 8)} {len : BitVec 64}
    (hab0 : (ab 0).toNat + 80 ≤ 2 ^ 64) (hbs_max : bs.length ≤ deps.maxWireLen)
    (hdv0 : decodeVarint bs = .ok (len, rest0)) (hr0_sub : rest0 = bs.drop (bs.length - rest0.length))
    (hr0_le : rest0.length ≤ bs.length) (hlen_le : len.toNat ≤ rest0.length) :
    ∀ (fuel : Nat) (curM : PolynomialDecoder) (cur : List (BitVec 8)) (curPhys curSlots : Nat),
      cur.length ≤ fuel → cur.length ≤ rest0.length → curM.pts.length + cur.length ≤ deps.maxVecCap →
      PdLoopEq (msg := msg) rest0 len curM cur →
      PdLoopBud (deps := deps) (msg := msg) (bs := bs) (physAvail := physAvail) (slotsAvail := slotsAvail) rest0 len curM cur curPhys curSlots →
      (ptsToUninit (ab 0) 8 ∗ (|==> ptsToUninit (ab 0 + 8#64) 24) ∗ ptsToUninit (ab 0 + 32#64) 48 ∗
        PolyDecFlexOwn (mode == .canon) block msgPtr curM ∗ ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗
        ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
      PdWp (deps := deps) (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr) (dataPtr := dataPtr)
        (dq := dq) (msg := msg) (bs := bs) (physAvail := physAvail) (slotsAvail := slotsAvail) (ext := ext) (cfg := cfg)
        (ab := ab) (tailPost := tailPost) .lengthDelimited 9
        (PdLoopArgs (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr) rest0 len) := by
  let Inv : Nat → List Val → SepProp := fun fuel args =>
    ∃ₛ (curM : PolynomialDecoder) (cur : List (BitVec 8)) (curPhys curSlots : Nat),
      ⌜args = PdLoopArgs (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr) rest0 len ∧
        cur.length ≤ fuel ∧ cur.length ≤ rest0.length ∧ curM.pts.length + cur.length ≤ deps.maxVecCap ∧
        PdLoopEq (msg := msg) rest0 len curM cur ∧
        PdLoopBud (deps := deps) (msg := msg) (bs := bs) (physAvail := physAvail) (slotsAvail := slotsAvail) rest0 len curM cur curPhys curSlots⌝ ∗
      ptsToUninit (ab 0) 8 ∗ (|==> ptsToUninit (ab 0 + 8#64) 24) ∗ ptsToUninit (ab 0 + 32#64) 48 ∗
      PolyDecFlexOwn (mode == .canon) block msgPtr curM ∗ ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗
      ptsTo dataPtr dq bs ∗ heap curPhys curSlots
  have hmain := wpBlockTerm_loop_gen
    (A := progArch arm64V4Arch .erased pdProg ext cfg (fun o _ => onExit o)) (lm := .erased)
    (envCtx := ext) (cfg := cfg) (fn := spqrMergePolyDec_l2) (ab := ab)
    (post := PdPost (deps := deps) (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr) (dataPtr := dataPtr)
      (dq := dq) (msg := msg) (bs := bs) (physAvail := physAvail) (slotsAvail := slotsAvail) (ab := ab) .lengthDelimited)
    (tailPost := tailPost) (onExit := fun o _ => onExit o) 9 Inv fun fuel args ih => by
    dsimp only [Inv]
    ipm enter as [⟨curM, cur, curPhys, curSlots, pure hinv, ha8, ha24_b, ha48, hmsg, hcur, hd, hh⟩]
    rcases hinv with ⟨rfl, hfuel, hcur_le, hpts_cur, hloop_eq, hb⟩
    have hmax_lt := deps.h_maxWireLen_lt; have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
    have hcur_lt64 : cur.length < 2 ^ 64 := by omega
    have hlim_lt64 : rest0.length - len.toNat < 2 ^ 64 := by omega
    ipm have [pure hsc_p, pure hbc_p, hbp, hs0, hs1] consuming hcur by
      (show ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ⊢ _ from Entails.rfl)
    v5_ipm_do prog_steps_block
    ipm have hcur consuming [hbp, hs0, hs1] by
      (show (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) ∗
          ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 cur.length)) ⊢ ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur by
        unfold ProstSubCursorOwn ProstBufCursorOwn; ipm enter as [h1, h2, h3]
        ipm goal split; · exact hsc_p
        ipm goal split; · exact hbc_p
        ipm frame!)
    v5_ipm_do prog_branch
    · rename_i hule
      have hle_lim : cur.length ≤ rest0.length - len.toNat := by
        simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur_lt64, Nat.mod_eq_of_lt hlim_lt64, decide_eq_true_eq] at hule; exact hule
      v5_ipm_do prog_steps_block; v5_ipm_do prog_branch
      · rename_i heq
        have heq_lim : cur.length = rest0.length - len.toNat := by
          have hto := congrArg BitVec.toNat (show BitVec.ofNat 64 cur.length = BitVec.ofNat 64 (rest0.length - len.toNat) by simpa using heq)
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur_lt64, Nat.mod_eq_of_lt hlim_lt64] at hto; exact hto
        have ⟨hmm, hbp_ok, hbs_ok⟩ := LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base.loopU_exit_ok
          protoPrefixStep_polynomialDecoder_mergeField hdv0 hlen_le heq_lim hloop_eq hb rfl
        have hdrop : cur = rest0.drop len.toNat := by rw [hsc_p.2.2, hr0_sub, List.drop_drop]; congr 1; omega
        v5_ipm_do prog_steps_block; v5_ipm_do prog_steps_block
        ipm update ha24 from hyp ha24_b
        ipm have hm_own consuming hmsg by polyDecFlexOwn_to_own (mode == .canon) block msgPtr curM
        ipm have hbuf consuming hcur by
          (show ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ⊢
              ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - (rest0.drop len.toNat).length)) (rest0.drop len.toNat) by
            rw [← hdrop]; unfold ProstSubCursorOwn; ipm enter as [pure _, h]; ipm frame!)
        ipm goal apply by (pdPost_ok curPhys curSlots hab0 (by simpa [hdrop] using hmm) hbp_ok hbs_ok); ipm frame!
      · rename_i heq
        obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base.loopU_err_of_eof
          protoPrefixStep_polynomialDecoder_mergeField hdv0 hlen_le hle_lim (fun h => heq (by simp [h])) hloop_eq hb rfl
        subst hlin; v5_ipm_do prog_steps_block
        ipm have hm_own consuming hmsg by polyDecFlexOwn_to_own false block msgPtr curM
        ipm have hnil by ptsTo_nil_emp (ab 0 + 40#64)
        ipm have [ha8', ha40] consuming ha48 by uninit48_split_8_40_ent (ab 0)
        ipm goal apply by (wp_blk4 hext rfl curM 8 (by decide) [] (by decide) curPhys curSlots hab0 hmm (by omega) (by omega) (by omega) (by omega)
          Entails.rfl (forget_subCursor bufPtrPtr slicePtr dataPtr bs cur))
        rw [show BitVec.ofNat 64 (8 + ([] : List (BitVec 8)).length) = 8#64 from rfl, bv64_add32_8 (ab 0)]; ipm frame!
    · rename_i hule
      have hgt : rest0.length - len.toNat < cur.length := by
        simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur_lt64, Nat.mod_eq_of_lt hlim_lt64, decide_eq_true_eq] at hule; omega
      have ⟨hdv_p, hdv_s⟩ := loopBudgetU_varint_le deps hgt hb
      v5_ipm_do prog_steps_block
      ipm exit
      refine wpProgOps_call_ext_gpr2_bupd
        (F := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24 ∗ ptsToUninit (ab 0 + 32#64) 48 ∗
          PolyDecFlexOwn (mode == .canon) block msgPtr curM)
        (xs := [bufPtrPtr]) rfl (hext.dv cur curPhys curSlots (by omega) (loopBudgetU_decode_varint_ok_or_lin hgt hb))
        rfl rfl ?_ fun ret0 ret1 => ?_
      · ipm enter as [pers hemp, [[[[[[ha8, ha24_b], ha48], hmsg], hd], hh], hcur]]; ipm ctx clear [hemp]
        ipm update ha24 from hyp ha24_b; ipm update intro
        ipm frame [ha8, ha24, ha48, hmsg]; ipm goal split; · exact ⟨rfl, hdv_p, hdv_s⟩
        · ipm frame!
      · rcases hdv_k : decodeVarint cur with edv | ⟨keyVal, rest⟩
        · dsimp only [dvV5Spec, hdv_k, gprAt]
          ipm enter as [⟨pa', sa', pure hpe, hb', hs', hd', herr, hh'⟩, [ha8, ha24, ha48, hmsg]]
          rcases hpe with ⟨hret_dv, hpa_dv, hsa_dv⟩
          obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base.loopU_err_of_dk
            protoPrefixStep_polynomialDecoder_mergeField hdv0 hlen_le hgt
            (by simp [decodeKey, hdv_k, Bind.bind, Except.bind, Except.toOption]) hloop_eq hb rfl
          subst hlin; v5_ipm_do prog_steps_block; v5_ipm_do prog_branch
          ipm have hm_own consuming hmsg by polyDecFlexOwn_to_own false block msgPtr curM
          ipm have herr1 consuming herr by prostDecodeErrOwn_mono block ret1 (by decide : 0 ≤ 1)
          ipm goal apply by (wp_blk7_err curM ret1 pa' sa' hab0 hmm (by omega) (by omega)); ipm frame!
        · dsimp only [dvV5Spec, hdv_k, gprAt]
          ipm enter as [[pure hpok, hcur', hd', hh'], [ha8, ha24, ha48, hmsg]]
          rcases hpok with ⟨hret0, hret1⟩; subst hret1
          have ⟨hlt_dv, _⟩ := decodeVarint_suffix hdv_k
          v5_ipm_do prog_steps_block; v5_ipm_do prog_branch
          v5_ipm_do prog_steps_block; v5_ipm_do prog_branch
          · rename_i hhi
            obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base.loopU_err_of_dk
              protoPrefixStep_polynomialDecoder_mergeField hdv0 hlen_le hgt
              (LibsignalBinary.Proofs.Spqr.ProtoMergeBase.decodeKey_err_of_hi32 hdv_k (by simpa using hhi)) hloop_eq hb rfl
            subst hlin; rw [uninit_48_split_8_8_32 (ab 0 + 32#64), bv64_add32_8 (ab 0), bv64_add32_16 (ab 0)]
            v5_ipm_do prog_steps_block
            ipm have hm_own consuming hmsg by polyDecFlexOwn_to_own false block msgPtr curM
            ipm goal apply by (wp_blk4 hext rfl curM 4 (by decide) (leBytes64 ret1) (by simp) curPhys curSlots hab0 hmm
              (by omega) (by omega) (by omega) (by omega) (AtomSep.bupd_intro _) (forget_subCursor bufPtrPtr slicePtr dataPtr bs rest))
            rw [length_leBytes64, show (8 + 8 : Nat) = 16 from rfl, bv64_add32_16 (ab 0)]; ipm frame!
          · rename_i hhi; have hhi0 : ret1 >>> 32 = 0#64 := by simpa using hhi
            v5_ipm_do prog_steps_block; v5_ipm_do prog_branch
            · rename_i hwt6
              have hwt_ge6 : ¬ (ret1 &&& 7#64).toNat < 6 := by
                simp only [BitVec.ule, show (6#64).toNat = 6 from rfl, decide_eq_true_eq] at hwt6; omega
              obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base.loopU_err_of_dk
                protoPrefixStep_polynomialDecoder_mergeField hdv0 hlen_le hgt
                (LibsignalBinary.Proofs.Spqr.ProtoMergeBase.decodeKey_err_of_wt_ge6 hdv_k hhi0 hwt_ge6) hloop_eq hb rfl
              subst hlin; rw [uninit_48_split_8_8_32 (ab 0 + 32#64), bv64_add32_8 (ab 0), bv64_add32_16 (ab 0)]
              v5_ipm_do prog_steps_block
              ipm have hm_own consuming hmsg by polyDecFlexOwn_to_own false block msgPtr curM
              ipm goal apply by (wp_blk4 hext rfl curM 3 (by decide) (leBytes64 (ret1 &&& 7#64)) (by simp) curPhys curSlots hab0 hmm
                (by omega) (by omega) (by omega) (by omega) (AtomSep.bupd_intro _) (forget_subCursor bufPtrPtr slicePtr dataPtr bs rest))
              rw [length_leBytes64, show (8 + 8 : Nat) = 16 from rfl, bv64_add32_16 (ab 0)]; ipm frame!
            · rename_i hwt6
              have hwt_lt : (ret1 &&& 7#64).toNat < 6 := by
                simp only [BitVec.ule, show (6#64).toNat = 6 from rfl, decide_eq_true_eq] at hwt6; omega
              v5_ipm_do prog_steps_block; v5_ipm_do prog_branch
              · rename_i htz
                obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base.loopU_err_of_dk
                  protoPrefixStep_polynomialDecoder_mergeField hdv0 hlen_le hgt
                  (LibsignalBinary.Proofs.Spqr.ProtoMergeBase.decodeKey_err_of_zero_tag hdv_k hhi0 hwt_lt (by simpa using htz)) hloop_eq hb rfl
                subst hlin; v5_ipm_do prog_steps_block
                ipm have hm_own consuming hmsg by polyDecFlexOwn_to_own false block msgPtr curM
                ipm have hnil by ptsTo_nil_emp (ab 0 + 40#64)
                ipm have [ha8', ha40] consuming ha48 by uninit48_split_8_40_ent (ab 0)
                ipm goal apply by (wp_blk4 hext rfl curM 5 (by decide) [] (by decide) curPhys curSlots hab0 hmm
                  (by omega) (by omega) (by omega) (by omega) (AtomSep.bupd_intro _) (forget_subCursor bufPtrPtr slicePtr dataPtr bs rest))
                rw [show BitVec.ofNat 64 (8 + ([] : List (BitVec 8)).length) = 8#64 from rfl, bv64_add32_8 (ab 0)]; ipm frame!
              · rename_i htz
                obtain ⟨wt_f, hwt_tr8, _, _, hdk⟩ :=
                  LibsignalBinary.Proofs.Spqr.ProtoMergeBase.decodeKey_ok_of_checks hdv_k hhi0 hwt_lt (by simpa using htz)
                have hih_next : PdLoopIH (deps := deps) (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr) (slicePtr := slicePtr)
                    (dataPtr := dataPtr) (dq := dq) (msg := msg) (bs := bs) (physAvail := physAvail) (slotsAvail := slotsAvail)
                    (ext := ext) (cfg := cfg) (ab := ab) (tailPost := tailPost) rest0 len cur := by
                  intro m' c' p' s' hlt hle hpt hleq hb'
                  refine Entails.trans ?_ (ih c'.length _ (by omega)); dsimp only [Inv]
                  ipm enter as [h1, h2, h3, h4, h5, h6, h7]; ipm goal exists m', c', p', s'
                  ipm goal split; · exact ⟨rfl, Nat.le_refl _, hle, hpt, hleq, hb'⟩
                  · ipm frame!
                ipm goal apply by (wp_blk14_switch hext hab0 hbs_max hdv0 hr0_le hlen_le hcur_le hpts_cur hgt hlt_dv
                  hwt_lt hwt_tr8 hdk hloop_eq hb hih_next); ipm frame!
  intro fuel curM cur curPhys curSlots hfuel hcur_le hpts_cur hloop_eq hb
  refine Entails.trans ?_ (hmain fuel _); dsimp only [Inv]
  ipm enter as [h1, h2, h3, h4, h5, h6, h7]; ipm goal exists curM, cur, curPhys, curSlots
  ipm goal split; · exact ⟨rfl, hfuel, hcur_le, hpts_cur, hloop_eq, hb⟩
  · ipm frame!

include hext in
private theorem wp_entry (wt : WireType) (wtVal : BitVec 64)
    (hbs_max : bs.length ≤ deps.maxWireLen) (hpts_max : msg.pts.length + bs.length ≤ deps.maxVecCap)
    (hcan : mode = .canon → (mergeMsgCanon PolynomialDecoder.mergeField polyDecStepCanon wt () msg bs 98).isSome = true)
    (hwt_tr : wtVal.truncate 8 = wt.toU32.truncate 8)
    (hphys : pdPN wt ≤ physAvail) (hslots : pdSN wt ≤ slotsAvail) :
    (PolyDecFlexOwn (mode == .canon) block msgPtr msg ∗ ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
      ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail) ⊢
    wpProgCall arm64V4Arch .erased pdProg ext cfg (fun o _ => onExit o) pdSelfSym 0
      ([wtVal, msgPtr, bufPtrPtr].map (Val.int .w64))
      (fun rets => matchGprList 1 rets (fun rs =>
        pdMergePost heap block wt msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
          (pdPN wt) (pdSN wt) (gprAt rs 0))) := by
  have hmax_lt := deps.h_maxWireLen_lt; have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  prog_inline; intro ab _; dsimp only [List.map]
  ipm enter as [[hmsg, hbuf, hd, hh], halloc]
  ipm have [pure hab0, ha8, ha24, ha48] consuming halloc by allocaRes_pd80_elim ab
  ipm have hcur consuming hbuf by LibsignalBinary.Proofs.Spqr.ProtoMergeBase.prostSubCursorOwn_init bufPtrPtr slicePtr dataPtr bs
  v5_ipm_do prog_steps_block; v5_ipm_do prog_branch
  · rename_i hwt_ne
    have hwt_ne2 : wt ≠ .lengthDelimited := by
      intro h; subst h; have h8 : wtVal.truncate 8 = 2#8 := by simpa [WireType.toU32] using hwt_tr
      have : (wtVal.truncate 32 &&& 0xff#32) = 2#32 := by
        apply BitVec.eq_of_toNat_eq; have h1 := congrArg BitVec.toNat h8
        simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and,
          show (0xff#32).toNat = 255 from rfl, show (2#8).toNat = 2 from rfl, show (2#32).toNat = 2 from rfl] at h1 ⊢
        rw [Nat.and_two_pow_sub_one_eq_mod _ 8]; omega
      simp [this] at hwt_ne
    have hlin := LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs.entry_err_wt_is_linear hwt_ne2 hcan; subst hlin
    have hmm : mergeMessage PolynomialDecoder.mergeField wt msg bs 98 = .error (.unexpectedWireType .lengthDelimited wt) := by
      simp [mergeMessage, checkWireType, Bind.bind, Except.bind, Ne.symm hwt_ne2]
    have hp_e : deps.errPhys ≤ physAvail := by simp only [msgPhysNeedU, mergePhysNeed, hmm] at hphys; omega
    have hs_e : deps.errSlots ≤ slotsAvail := by simp only [msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed, hmm] at hslots; omega
    have hpa' : physAvail - msgPhysNeedU .linear PolynomialDecoder.mergeField polyDecStepCanon deps.stepPhys deps.errPhys 1 wt () msg bs 98 ≤ physAvail - prostErrStepPhys := by
      simp only [msgPhysNeedU, mergePhysNeed, hmm] at hphys ⊢; omega
    have hsa' : slotsAvail - msgSlotsNeedU .linear PolynomialDecoder.mergeField polyDecStepCanon deps.stepSlots deps.errSlots 1 wt () msg bs 98 ≤ slotsAvail - prostErrStepSlots := by
      simp only [msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed, hmm] at hslots ⊢; omega
    rw [uninit_48_split_8_2_38 (ab 0 + 32#64), bv64_add32_8 (ab 0), bv64_add32_10 (ab 0)]
    v5_ipm_do prog_steps_block; rw [show (2#16 : BitVec 16) = BitVec.zeroExtend 16 2#8 from rfl, encodeLE_w16_pair]
    ipm have hm_own consuming hmsg by polyDecFlexOwn_to_own false block msgPtr msg
    ipm goal apply by (wp_blk6 hext rfl msg 6 (by decide) [wtVal.truncate 8, 2#8] (by simp) physAvail slotsAvail hab0 hmm
      (by omega) (by omega) hpa' hsa' (AtomSep.bupd_intro _) (forget_subCursor bufPtrPtr slicePtr dataPtr bs bs))
    rw [show (8 + [wtVal.truncate 8, 2#8].length : Nat) = 10 from rfl, bv64_add32_10 (ab 0)]
    ipm have h0' consuming H by (show _ ⊢ ptsTo (ab 0 + 32#64) .full (leBytes64 (0x8000000000000000#64 + 6#64)) from Entails.rfl)
    ipm have h1' consuming H1 by (show _ ⊢ ptsTo (ab 0 + 40#64) .full [wtVal.truncate 8, 2#8] from Entails.rfl)
    ipm frame!
  · rename_i hwt_ne
    have hwt2 : wt = .lengthDelimited := by
      have h32 : wtVal.truncate 32 &&& 0xff#32 = 2#32 := by
        simpa [ProofLib.V4.evalCmpPred, ProofLib.V4.L2.cmpPredInvert, ProofLib.V4.W.bits] using hwt_ne
      have h8 : wt.toU32.truncate 8 = 2#8 := by
        rw [← hwt_tr]; apply BitVec.eq_of_toNat_eq; have h1 := congrArg BitVec.toNat h32
        simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and,
          show (0xff#32).toNat = 255 from rfl, show (2#8).toNat = 2 from rfl, show (2#32).toNat = 2 from rfl] at h1 ⊢
        rw [Nat.and_two_pow_sub_one_eq_mod _ 8] at h1; omega
      cases wt <;> simp [WireType.toU32] at h8 ⊢
    subst hwt2
    have ⟨hdv_p, hdv_s⟩ := LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs.need_ge_varint_u deps (by decide) hphys hslots
    v5_ipm_do prog_steps_block
    ipm exit
    refine wpProgOps_call_ext_gpr2
      (F := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24 ∗ ptsToUninit (ab 0 + 32#64) 48 ∗
        PolyDecFlexOwn (mode == .canon) block msgPtr msg)
      (xs := [bufPtrPtr]) rfl (hext.dv bs physAvail slotsAvail hbs_max (entry_dv_ok_or_lin hcan)) rfl rfl ?_ fun ret0 ret1 => ?_
    · ipm enter; ipm frame [ha8, ha24, ha48, hmsg]; ipm goal split; · exact ⟨rfl, hdv_p, hdv_s⟩
      · ipm frame!
    · rcases hdv0 : decodeVarint bs with edv | ⟨len, rest0⟩
      · dsimp only [dvV5Spec, hdv0, gprAt]
        ipm enter as [⟨pa', sa', pure hpe, hb', hs', hd', herr, hh'⟩, [ha8, ha24, ha48, hmsg]]
        rcases hpe with ⟨hret_dv, hpa_dv, hsa_dv⟩
        have hlin := LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs.entry_err_dv_is_linear hdv0 hcan; subst hlin
        have hmm : mergeMessage PolynomialDecoder.mergeField .lengthDelimited msg bs 98 = .error edv := by
          simp [mergeMessage, checkWireType, Bind.bind, Except.bind, hdv0]
        have hpa' : physAvail - msgPhysNeedU .linear PolynomialDecoder.mergeField polyDecStepCanon deps.stepPhys deps.errPhys 1 .lengthDelimited () msg bs 98 ≤ pa' := by
          simp only [msgPhysNeedU, mergePhysNeed, hmm] at hphys ⊢; omega
        have hsa' : slotsAvail - msgSlotsNeedU .linear PolynomialDecoder.mergeField polyDecStepCanon deps.stepSlots deps.errSlots 1 .lengthDelimited () msg bs 98 ≤ sa' := by
          simp only [msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed, hmm] at hslots ⊢; omega
        v5_ipm_do prog_steps_block; v5_ipm_do prog_branch
        ipm have hm_own consuming hmsg by polyDecFlexOwn_to_own false block msgPtr msg
        ipm have herr1 consuming herr by prostDecodeErrOwn_mono block ret1 (by decide : 0 ≤ 1)
        ipm goal apply by (wp_blk7_err msg ret1 pa' sa' hab0 hmm hpa' hsa'); ipm frame!
      · dsimp only [dvV5Spec, hdv0, gprAt]
        ipm enter as [[pure hpok, hcur', hd', hh'], [ha8, ha24, ha48, hmsg]]
        rcases hpok with ⟨hret0, hret1⟩; subst hret1
        have ⟨hlt0, hr0_sub⟩ := decodeVarint_suffix hdv0; have hr0_lt64 : rest0.length < 2 ^ 64 := by omega
        v5_ipm_do prog_steps_block; v5_ipm_do prog_branch
        ipm have [pure hsc_p, pure hbc_p, hbp, hs0, hs1] consuming hcur' by
          (show ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest0 ⊢ _ from Entails.rfl)
        v5_ipm_do prog_steps_block
        ipm have hcur' consuming [hbp, hs0, hs1] by
          (show (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - rest0.length)) ∗
              ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 rest0.length)) ⊢ ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest0 by
            unfold ProstSubCursorOwn ProstBufCursorOwn; ipm enter as [h1, h2, h3]
            ipm goal split; · exact hsc_p
            ipm goal split; · exact hbc_p
            ipm frame!)
        v5_ipm_do prog_branch
        · rename_i huge
          have hlen_le : ret1.toNat ≤ rest0.length := by
            simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr0_lt64, decide_eq_true_eq] at huge; exact huge
          have hb0 := LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base.loopBudgetU_init
            protoPrefixStep_polynomialDecoder_mergeField hdv0 hlen_le hcan hphys hslots
          v5_ipm_do prog_steps_block; rw [LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs.sub_len_bv_u hr0_lt64 hlen_le]
          ipm have ha24_b consuming ha24 by AtomSep.bupd_intro _
          ipm goal apply by (wp_blk9_loop hext hab0 hbs_max hdv0 hr0_sub (Nat.le_of_lt hlt0) hlen_le
            rest0.length msg rest0 physAvail slotsAvail (Nat.le_refl _) (Nat.le_refl _) (by omega) rfl hb0)
          ipm frame!
        · rename_i huge
          have hlen_gt : rest0.length < ret1.toNat := by
            simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr0_lt64, decide_eq_true_eq] at huge; omega
          have hlin := LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs.entry_err_len_is_linear hdv0 hlen_gt hcan; subst hlin
          have hmm : mergeMessage PolynomialDecoder.mergeField .lengthDelimited msg bs 98 = .error .bufferUnderflow := by
            simp [mergeMessage, checkWireType, Bind.bind, Except.bind, hdv0, takeExact_of_gt _ _ hlen_gt]
          have hp_e : deps.errPhys ≤ physAvail := by simp only [msgPhysNeedU, mergePhysNeed, hmm] at hphys; omega
          have hs_e : deps.errSlots ≤ slotsAvail := by simp only [msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed, hmm] at hslots; omega
          have hpa' : physAvail - msgPhysNeedU .linear PolynomialDecoder.mergeField polyDecStepCanon deps.stepPhys deps.errPhys 1 .lengthDelimited () msg bs 98 ≤ physAvail - prostErrStepPhys := by
            simp only [msgPhysNeedU, mergePhysNeed, hmm] at hphys ⊢; omega
          have hsa' : slotsAvail - msgSlotsNeedU .linear PolynomialDecoder.mergeField polyDecStepCanon deps.stepSlots deps.errSlots 1 .lengthDelimited () msg bs 98 ≤ slotsAvail - prostErrStepSlots := by
            simp only [msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed, hmm] at hslots ⊢; omega
          v5_ipm_do prog_steps_block
          ipm have hm_own consuming hmsg by polyDecFlexOwn_to_own false block msgPtr msg
          ipm have hnil by ptsTo_nil_emp (ab 0 + 40#64)
          ipm have [ha8', ha40] consuming ha48 by uninit48_split_8_40_ent (ab 0)
          ipm goal apply by (wp_blk4 hext rfl msg 7 (by decide) [] (by decide) physAvail slotsAvail hab0 hmm
            (by omega) (by omega) hpa' hsa' (AtomSep.bupd_intro _) (forget_subCursor bufPtrPtr slicePtr dataPtr bs rest0))
          rw [show BitVec.ofNat 64 (8 + ([] : List (BitVec 8)).length) = 8#64 from rfl, bv64_add32_8 (ab 0)]; ipm frame!

end CoreV5

/-! ## 5. Machine Linking & Public `AbiCallOk` Exports -/

private theorem pdExt_hyps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    PdExtHyps deps msgPtr bufPtrPtr slicePtr dataPtr dq bs (pdExt deps msgPtr bufPtrPtr slicePtr dataPtr dq bs) :=
  { dv := fun cur pa sa hlen hok => Or.inl ⟨rfl, rfl, cur, pa, sa, hlen, hok, rfl⟩
    errFrom := fun hlin kp init pa sa => Or.inr (Or.inl ⟨rfl, rfl, hlin, kp, init, pa, sa, rfl⟩)
    skip := fun hlin wt tag cur pa sa hlen => Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hlin, wt, tag, cur, pa, sa, hlen, rfl⟩))
    bytes := fun wt vp cur pa sa hlen hcan => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, wt, vp, cur, pa, sa, hlen, hcan, rfl⟩)))
    grow := fun bp vecs pa sa hmax hcan => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, bp, vecs, pa, sa, hmax, hcan, rfl⟩))))
    dealloc := fun hlin ptr cap pa sa => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hlin, ptr, cap, pa, sa, rfl⟩)))))
    errPush := fun hlin sp bp entry pa sa => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hlin, sp, bp, entry, pa, sa, rfl⟩))))) }

/-- Unified `0-sorry` `AbiCallOk` contract for `prost::encoding::message::merge<PolynomialDecoder>`
(`depth = 98`, `maxStack = 1`) over both `.linear` (`MallocngIface`) and `.canon` (`DeserHeap0`). -/
public theorem merge_polynomial_decoder_unified_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (msg : PolynomialDecoder) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (wt : WireType)
    (hbs_max : bs.length ≤ deps.maxWireLen)
    (hpts_max : msg.pts.length + bs.length ≤ deps.maxVecCap)
    (hgrow_min : mode = .linear → 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots)
    (hcan : mode = .canon → (mergeMsgCanon PolynomialDecoder.mergeField polyDecStepCanon wt () msg bs 98).isSome = true)
    (hcode : ctx ⊢ CodeAtomLoaded mergePolyDecoderAtom pl)
    (hven : AtomNoVeneers pl mergePolyDecoderAtom.id polyDecoderCallOffs) :
    AbiCallOk onExit (pl.atomAddr mergePolyDecoderAtom.id) ctx
      (prostMessageMergeUnifiedSpec (fun b p _ d => PolyDecFlexOwn (mode == .canon) b p d)
        PolynomialDecoderPBOwn PolynomialDecoder.mergeField
        heap block wt 98 1 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (msgPhysNeedU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepPhys deps.errPhys 1 wt () msg bs 98)
        (msgSlotsNeedU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepSlots deps.errSlots 1 wt () msg bs 98)
        (deps.stackNeedU 0 5424)) := by
  have hstk_le : pdStackOf (deps.stackNeedU 0 5424 - 160) pdSelfSym ≤ deps.stackNeedU 0 5424 := by
    have h160 := LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs.stackNeedU_frame_le deps 0 5424 160 (by decide) (by decide)
    simp only [pdStackOf, pdSelfSym, beq_self_eq_true, ↓reduceIte]; omega
  rw [← (show (pdExt deps msgPtr bufPtrPtr slicePtr dataPtr dq bs).symAddr pdSelfSym = pl.atomAddr mergePolyDecoderAtom.id from rfl)]
  refine abiCallOk_of_wpProgCall_gpr
    (hLinked := pdLinked deps msgPtr bufPtrPtr slicePtr dataPtr dq bs hgrow_min hcode hven)
    (ccId := 0) (nArgs := 3) (nRets := 1) (tp := 0#64) (hLookup := rfl) (hStack := hstk_le)
    (preFn := fun xs =>
      ⌜(gprAt xs 0).truncate 8 = wt.toU32.truncate 8 ∧ gprAt xs 1 = msgPtr ∧ gprAt xs 2 = bufPtrPtr ∧
        98 ≤ CryptoVerification.LibsignalSpqrV1.Proto.RECURSION_LIMIT ∧ bs.length < 2 ^ 62 ∧
        msgPhysNeedU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepPhys deps.errPhys 1 wt () msg bs 98 ≤ physAvail ∧
        msgSlotsNeedU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepSlots deps.errSlots 1 wt () msg bs 98 ≤ slotsAvail⌝ ∗
        PolyDecFlexOwn (mode == .canon) block msgPtr msg ∗ ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
        ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail)
    (postFn := fun _ rs =>
      pdMergePost heap block wt msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (msgPhysNeedU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepPhys deps.errPhys 1 wt () msg bs 98)
        (msgSlotsNeedU mode PolynomialDecoder.mergeField polyDecStepCanon deps.stepSlots deps.errSlots 1 wt () msg bs 98)
        (gprAt rs 0))
    (hPre := fun _ => Entails.rfl)
    (hPost := fun _ _ => by
      dsimp only [pdMergePost, prostMessageMergeUnifiedSpec]
      cases mergeMessage PolynomialDecoder.mergeField wt msg bs 98 <;> exact Entails.rfl)
    (hWp := fun xs hlen => by
      rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hlen
      ipm enter as [hctx, [pure hp, hmsg, hbuf, hd, hh]]
      rcases hp with ⟨hwt_tr, hx1, hx2, _, _, hphys, hslots⟩
      dsimp only [gprAt] at hwt_tr hx1 hx2; subst x1; subst x2
      ipm ctx clear [hctx]; ipm exit
      refine Entails.trans ?_ (wp_entry (pdExt_hyps deps msgPtr bufPtrPtr slicePtr dataPtr dq bs)
        wt x0 hbs_max hpts_max hcan hwt_tr hphys hslots)
      ipm enter; ipm frame!)

/-- Verified `0-sorry` `AbiCallOk` contract for `prost::encoding::message::merge<PolynomialDecoder>`
(`depth = 98`, `maxStack = 1`). -/
public theorem merge_polynomial_decoder_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrProtoCodecDeps onExit pl ctx m)
    (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (msg : PolynomialDecoder) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (wt : WireType) (hbs_max : bs.length ≤ deps.maxWireLen)
    (hpts_max : msg.pts.length + bs.length ≤ deps.maxVecCap)
    (hgrow_min : 1081344 ≤ deps.growVecPhys ∧ 36 ≤ deps.growVecSlots)
    (hcode : ctx ⊢ CodeAtomLoaded mergePolyDecoderAtom pl)
    (hven : AtomNoVeneers pl mergePolyDecoderAtom.id polyDecoderCallOffs) :
    AbiCallOk onExit (pl.atomAddr mergePolyDecoderAtom.id) ctx
      (prostMessageMergeSpec PolynomialDecoderPBOwn PolynomialDecoder.mergeField
        m.Heap m.Block wt 98 1 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (mergePhysNeed PolynomialDecoder.mergeField deps.stepPhys deps.errPhys 1 wt msg bs 98)
        (mergeSlotsNeed PolynomialDecoder.mergeField deps.stepSlots deps.errSlots 1 wt msg bs 98)
        (deps.levelStackNeed 0)) :=
  merge_polynomial_decoder_unified_atom_ok (spqrProtoCodecDepsToU deps) msgPtr bufPtrPtr slicePtr
    dataPtr dq msg bs physAvail slotsAvail wt hbs_max hpts_max (fun _ => hgrow_min)
    (fun h => nomatch h) hcode hven

end LibsignalBinary.Proofs.Spqr.ProtoMergePolyDec
