/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic.ABI
public import ProofLib.Arm64.Core.ObjUnit
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs

import ProofLib.Arm64.V5
import LibsignalBinary.Proofs.Spqr.ProtoMergeStep
import LibsignalBinary.Proofs.SpqrV1.Prost.MessageMerge.Append
import LibsignalBinary.Proofs.Wire.Prost
import LibsignalBinary.Proofs.Spqr.Defs
import GeneratedLean.VDec.SpqrV5MergeChainParamsDecomp
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# SPQR v1.6.0 `ChainParams` `prost::encoding::message::merge` ProofLib V5 Proof (`ProtoMergeLeaf`)

Clean-room ProofLib V5 (`MidProg` + `Arm64ProgLinked` + `MidBlockCtx`) proof for
`prost::encoding::message::merge<ChainParams>` (`depth = 99`, `maxStack = 1`).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeLeaf

open Arm64
open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Dfrac Entails emp sepConj sepExists
  bupd ptsTo ptsToU32 ptsToU64 ptsToUninit)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open ProofLib.V4 (AllocaId Val W V4CallSpec)
open ProofLib.Arm64.V4 (Arm64EnvCtx Arm64CallCfg arm64V4Arch FrameChunksAbLayout)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidFn MidProg MidBlockCtx midAllocaRes wpProgCall wpBlockTerm_loop_gen)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall_gpr abiCallOk_seam_fnSpecAt arm64NoTpidrWith_mono_stackNeed)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (ChainParamsPB)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType DecodeErr decodeVarint decodeKey checkWireType skipField mergeUint32 mergeMessage
)
open CryptoVerification.SpqrV1.Prost.MessageMerge (
  mergeLoopBin mergeLoopBin_fuel mergeMessageBin protoPrefixStep_chainParamsPB_mergeField
  decodeVarint_length_lt
)
open LibsignalBinary.Proofs.Wire.Prost (ProstStackEntry)
open LibsignalBinary.Proofs.Spqr.Defs (extProstDecodeErrorFromSym extProstDecodeErrorPushSym)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (
  ProstBufCursorOwn ProstKindNonOwning ProstDecodeErrOwn prostMessageMergeSpec
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (
  decodeVarintAtom skipFieldAtom mergeChainParamsAtom ChainParamsPBOwn ProstSubCursorOwn
  prostSubCursorOwn_init prostErrStepPhys prostErrStepSlots prostDecodeErrOwn_mono
  decodeKey_err_of_hi32 decodeKey_err_of_wt_ge6 decodeKey_err_of_zero_tag decodeKey_ok_of_checks
  decodeVarint_suffix mergePhysNeed mergeSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (
  AtomNoVeneers veneerAt_of_all SpqrProtoCodecDeps
  prostSubCursorOwn_forget_slice prostSubCursorOwn_finish_ok
  mergeMessage_of_bin_none mergeMessage_of_bin_some
  subDecodeVarintSpec prostErrFromUninitSpec subSkipFieldSpec prostErrPushWrapSpec
)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (
  BudgetMode SpqrProtoCodecDepsU prostMessageMergeUnifiedSpec mergeMsgCanon
  msgPhysNeedU msgSlotsNeedU LoopBudgetU loopBudgetU_init loopBudgetU_has_step_lin
  loopBudgetU_decode_varint_ok_or_lin loopU_exit_ok loopU_err_of_eof loopU_err_of_dk
  loopU_err_of_field loopU_step_not_canon loopU_ok_of_field
  sub_decode_varint_u_ok err_from_uninit_u_ok sub_skip_field_u_ok err_push_wrap_u_ok
)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (
  chainParamsStepCanon spqrProtoCodecDepsToU spqrProtoCodecDepsToU_stepPhys
  spqrProtoCodecDepsToU_stepSlots spqrProtoCodecDepsToU_errPhys spqrProtoCodecDepsToU_errSlots
  spqrProtoCodecDepsToU_stackNeedU stackNeedU_frame_le stackNeedU_varint_le
  need_ge_varint_u loopBudgetU_varint_le
  entry_err_wt_is_linear entry_dv_ok_or_lin entry_err_dv_is_linear entry_err_len_is_linear
  sub_len_bv_u
)
open GeneratedLean.VDec.SpqrV5MergeChainParamsDecomp (
  spqrMergeChainParams_cc spqrMergeChainParams_ccEntries spqrMergeChainParams_ccTable
  spqrMergeChainParams_hints spqrMergeChainParams_l2 spqrMergeChainParams_lowerSoundWith
)

@[expose] public def chainParamsCallOffs : List Nat :=
  [0x2c, 0x6c, 0x94, 0xb0, 0xec, 0x10c, 0x1b4, 0x1f8, 0x220]

/-! ### Pure BitVec, Proto, and Separation-Logic Helpers -/

private theorem cp_wt_eq_ld {wt : WireType} {wtVal : BitVec 64}
    (hwt : wtVal.truncate 8 = wt.toU32.truncate 8) :
    (wtVal.truncate 32 &&& 0xff#32) = 2#32 ↔ wt = .lengthDelimited := by
  have hlo : (wtVal.truncate 32 &&& 0xff#32).toNat = (wtVal.truncate 8).toNat := by
    simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [show (255 % 2 ^ 32 : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hwt_nat : (wtVal.truncate 8).toNat = (wt.toU32.truncate 8).toNat := congrArg BitVec.toNat hwt
  cases wt <;> simp only [WireType.toU32] at hwt_nat ⊢ <;> constructor <;> intro h
  · exfalso; have h2 := congrArg BitVec.toNat h; rw [hlo, hwt_nat] at h2; simp at h2
  · cases h
  · exfalso; have h2 := congrArg BitVec.toNat h; rw [hlo, hwt_nat] at h2; simp at h2
  · cases h
  · trivial
  · apply BitVec.eq_of_toNat_eq; rw [hlo, hwt_nat]; rfl
  · exfalso; have h2 := congrArg BitVec.toNat h; rw [hlo, hwt_nat] at h2; simp at h2
  · cases h
  · exfalso; have h2 := congrArg BitVec.toNat h; rw [hlo, hwt_nat] at h2; simp at h2
  · cases h
  · exfalso; have h2 := congrArg BitVec.toNat h; rw [hlo, hwt_nat] at h2; simp at h2
  · cases h

private theorem cp_kind_non_owning (k : Nat) (hk : k < 11) (tailBs : List (BitVec 8))
    (ht : tailBs.length ≤ 40) :
    (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) ++ tailBs).length ≤ 48 ∧
    8 ≤ (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) ++ tailBs).length ∧
    ProstKindNonOwning (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) ++ tailBs) := by
  refine ⟨by simp; omega, by simp, k, hk, ?_⟩
  rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]

private theorem cp_err_ptr_ne_zero (block : BitVec 64 → Nat → SepProp) (errPtr : BitVec 64) (k : Nat) :
    ProstDecodeErrOwn block errPtr k ⊢ (⌜errPtr ≠ 0#64 ∧ True⌝ ∗ ProstDecodeErrOwn block errPtr k) := by
  unfold ProstDecodeErrOwn
  ipm enter; v5_ipm_unpack
  ipm goal split
  · exact ⟨‹_›, trivial⟩
  · ipm goal exists ‹List (BitVec 8)›, ‹Nat›, ‹List ProstStackEntry›
    ipm goal split
    · exact ⟨‹_›, ‹_›, ‹_›, ‹_›⟩
    · ipm frame!

private theorem cp_ptsTo_append (a : BitVec 64) (b1 b2 : List (BitVec 8))
    (h : b1.length + b2.length ≤ 2 ^ 64) :
    (ptsTo a .full b1 ∗ ptsTo (a + BitVec.ofNat 64 b1.length) .full b2) ⊢
      ptsTo a .full (b1 ++ b2) :=
  AtomSep.Entails.of_eq (AtomSep.ptsTo_append h).symm

private theorem cp_ptsTo_u64_append (a : BitVec 64) (w : BitVec 64) (tail : List (BitVec 8))
    (ht : tail.length ≤ 40) :
    (ptsToU64 a .full w ∗ ptsTo (a + 8#64) .full tail) ⊢
      ptsTo a .full (leBytes64 w ++ tail) := by
  have h := cp_ptsTo_append a (leBytes64 w) tail (by simp; omega)
  simpa [ptsToU64] using h

private theorem cp_join_b8_2 (a : BitVec 64) (b0 b1 : BitVec 8) :
    (ptsTo (a + 8#64) .full [b0] ∗ ptsTo (a + 9#64) .full [b1]) ⊢
      ptsTo (a + 8#64) .full [b0, b1] := by
  have h := cp_ptsTo_append (a + 8#64) [b0] [b1] (by simp)
  have ha : (a + 8#64) + BitVec.ofNat 64 ([b0] : List (BitVec 8)).length = a + 9#64 := by
    change (a + 8#64) + 1#64 = a + 9#64
    rw [BitVec.add_assoc]; rfl
  rw [ha] at h; exact h

/-! ### V5 `MidProg`, External Callee Environment, and Static Linking -/

private def cpProg : MidProg :=
  MidProg.add MidProg.empty 7
    { fn := spqrMergeChainParams_l2
      cc := 0
      abPred := FrameChunksAbLayout spqrMergeChainParams_hints.frameSize spqrMergeChainParams_hints.chunks }

private def cpSymAddr (pl : LinkPlacement) : ProofLib.V4.SymId → BitVec 64
  | 0 => pl.atomAddr decodeVarintAtom.id
  | 1 => pl.symAddr extProstDecodeErrorFromSym
  | 2 => pl.atomAddr skipFieldAtom.id
  | 3 => pl.atomAddr { unit := "spqr", idx := 331 }
  | 4 => pl.atomAddr { unit := "spqr", idx := 702 }
  | 5 => pl.atomAddr { unit := "spqr", idx := 332 }
  | 6 => pl.symAddr extProstDecodeErrorPushSym
  | 7 => pl.atomAddr mergeChainParamsAtom.id
  | _ => 0#64

private def cpStackOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block) : ProofLib.V4.SymId → Nat
  | 0 => deps.varintStack
  | 1 => if mode = .linear then 32 + deps.allocStack else 0
  | 2 => if mode = .linear then deps.skipStack else 0
  | 6 => if mode = .linear then 176 + Nat.max deps.allocStack deps.reallocStack else 0
  | 7 => deps.stackNeedU 0 5136
  | _ => 0

private def cpDvV5Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs cur : List (BitVec 8))
    (pa sa dvPhys dvSlots : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 1 1 2
    (fun xs =>
      ⌜xs = [bufPtrPtr] ∧ dvPhys ≤ pa ∧ dvSlots ≤ sa⌝ ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap pa sa)
    (fun _ rs =>
      match rs with
      | [r0, r1] =>
        match decodeVarint cur with
        | .ok (v, rest) =>
          ⌜r0 = 0#64 ∧ r1 = v⌝ ∗
            ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap pa sa
        | .error _ =>
          ∃ₛ (pa' sa' : Nat),
            ⌜r0 = 1#64 ∧ pa - dvPhys ≤ pa' ∧ sa - dvSlots ≤ sa'⌝ ∗
              ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
              ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block r1 0 ∗ heap pa' sa'
      | _ => ⌜False⌝)

private def cpErrFromV5Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (kindPtr : BitVec 64) (initBytes : List (BitVec 8)) (pa sa errStepPhys errStepSlots : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 2 1 1
    (fun xs =>
      ⌜xs = [kindPtr] ∧ kindPtr.toNat + 48 ≤ 2 ^ 64 ∧ initBytes.length ≤ 48 ∧
        8 ≤ initBytes.length ∧ ProstKindNonOwning initBytes ∧
        errStepPhys ≤ pa ∧ errStepSlots ≤ sa⌝ ∗
        ptsTo kindPtr .full initBytes ∗
        ptsToUninit (kindPtr + BitVec.ofNat 64 initBytes.length) (48 - initBytes.length) ∗
        heap pa sa)
    (fun _ rs =>
      match rs with
      | [errPtr] =>
        ptsToUninit kindPtr 48 ∗
          ProstDecodeErrOwn block errPtr 0 ∗ heap (pa - errStepPhys) (sa - errStepSlots)
      | _ => ⌜False⌝)

private def cpSkipV5Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (wt_f : WireType) (tag : BitVec 32) (depth : Nat)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs cur : List (BitVec 8))
    (pa sa skipPhys skipSlots : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 3 4 1
    (fun xs =>
      match xs with
      | [wtRaw, tagRaw, buf, depthRaw] =>
        ⌜buf = bufPtrPtr ∧
          wtRaw.truncate 8 = wt_f.toU32.truncate 8 ∧
          tagRaw.truncate 32 = tag ∧
          depthRaw.truncate 32 = BitVec.ofNat 32 depth ∧
          depth < 2 ^ 32 ∧ skipPhys ≤ pa ∧ skipSlots ≤ sa⌝ ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap pa sa
      | _ => ⌜False⌝)
    (fun _ rs =>
      match rs with
      | [r0] =>
        match skipField wt_f tag cur depth with
        | .ok rest =>
          ⌜r0 = 0#64 ∧ True⌝ ∗
            ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap pa sa
        | .error _ =>
          ∃ₛ (pa' sa' : Nat),
            ⌜pa - skipPhys ≤ pa' ∧ sa - skipSlots ≤ sa'⌝ ∗
              ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
              ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block r0 0 ∗ heap pa' sa'
      | _ => ⌜False⌝)

private def cpErrPushV5Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr boxPtr : BitVec 64) (entry : ProstStackEntry) (pa sa errStepPhys errStepSlots : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 4 5 0
    (fun xs =>
      ⌜xs = [selfPtr, entry.msgPtr, entry.msgLen, entry.fieldPtr, entry.fieldLen] ∧
        errStepPhys ≤ pa ∧ errStepSlots ≤ sa⌝ ∗
        ptsToU64 selfPtr .full boxPtr ∗ ProstDecodeErrOwn block boxPtr 0 ∗ heap pa sa)
    (fun _ rs =>
      ∃ₛ (pa' sa' : Nat),
        ⌜rs = [] ∧ pa - errStepPhys ≤ pa' ∧ sa - errStepSlots ≤ sa'⌝ ∗
          ptsToU64 selfPtr .full boxPtr ∗ ProstDecodeErrOwn block boxPtr 1 ∗ heap pa' sa')

private def cpExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block) : Arm64EnvCtx where
  symAddr := cpSymAddr pl
  callConvs := spqrMergeChainParams_ccTable
  callsInd := fun _ _ _ => False
  calls := fun sym ccId spec =>
    (sym = 0 ∧ ccId = 1 ∧ ∃ bufPtrPtr slicePtr dataPtr dq bs cur pa sa,
      cur.length ≤ deps.maxWireLen ∧ (mode = .linear ∨ ∃ v r, decodeVarint cur = .ok (v, r)) ∧
      spec = cpDvV5Spec heap block bufPtrPtr slicePtr dataPtr dq bs cur pa sa deps.varintPhys deps.varintSlots) ∨
    (sym = 1 ∧ ccId = 2 ∧ mode = .linear ∧ ∃ kindPtr initBytes pa sa,
      spec = cpErrFromV5Spec heap block kindPtr initBytes pa sa prostErrStepPhys prostErrStepSlots) ∨
    (sym = 2 ∧ ccId = 3 ∧ mode = .linear ∧ ∃ wt_f tag depth bufPtrPtr slicePtr dataPtr dq bs cur pa sa,
      cur.length ≤ deps.maxWireLen ∧
      spec = cpSkipV5Spec heap block wt_f tag depth bufPtrPtr slicePtr dataPtr dq bs cur pa sa deps.skipPhys deps.skipSlots) ∨
    (sym = 6 ∧ ccId = 4 ∧ mode = .linear ∧ ∃ selfPtr boxPtr entry pa sa,
      spec = cpErrPushV5Spec heap block selfPtr boxPtr entry pa sa prostErrStepPhys prostErrStepSlots)

private theorem cpExt_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block) :
    Arm64ExtSound onExit ctx (cpExt deps) (cpStackOf deps) .sysv := by
  intro sym ccId cc sig spec hCall hCc hSig
  rcases hCall with ⟨rfl, rfl, bufPtrPtr, slicePtr, dataPtr, dq, bs, cur, pa, sa, hcur_max, hok, rfl⟩
    | ⟨rfl, rfl, hlin, kindPtr, initBytes, pa, sa, rfl⟩
    | ⟨rfl, rfl, hlin, wt_f, tag, depth, bufPtrPtr, slicePtr, dataPtr, dq, bs, cur, pa, sa, hcur_max, rfl⟩
    | ⟨rfl, rfl, hlin, selfPtr, boxPtr, entry, pa, sa, rfl⟩
  · -- sym 0: decodeVarint
    have hcc : cc = ProofLib.Arm64.V4.aapcs64CallConv 1 2 0 0 false := by
      change some (ProofLib.Arm64.V4.aapcs64CallConv 1 2 0 0 false) = some cc at hCc
      exact (Option.some.inj hCc).symm
    subst hcc
    refine abiCallOk_seam_fnSpecAt hSig (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_)
      (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs cur pa sa hcur_max hok)
    · change (⌜[rb.x0] = [bufPtrPtr] ∧ deps.varintPhys ≤ pa ∧ deps.varintSlots ≤ sa⌝ ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
        (⌜rb.x0 = bufPtrPtr ∧ deps.varintPhys ≤ pa ∧ deps.varintSlots ≤ sa⌝ ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap pa sa)
      ipm enter as [hp, hcur, hd, hh]
      ipm have [hxs, hp1, hs1] from hyp hp
      ipm goal split; · exact ⟨by simpa using hxs, hp1, hs1⟩
      · ipm frame!
    · exact Entails.rfl
  · -- sym 1: DecodeError::from
    have hcc : cc = ProofLib.Arm64.V4.aapcs64CallConv 1 1 0 0 false := by
      change some (ProofLib.Arm64.V4.aapcs64CallConv 1 1 0 0 false) = some cc at hCc
      exact (Option.some.inj hCc).symm
    subst hcc
    have hstk : 32 + deps.allocStack ≤ cpStackOf deps 1 := by simp [cpStackOf, hlin]
    refine abiCallOk_seam_fnSpecAt hSig hstk (fun rb => ?_) (fun rb rb' => ?_)
      (err_from_uninit_u_ok deps hlin kindPtr initBytes 0 pa sa)
    · change (⌜[rb.x0] = [kindPtr] ∧ kindPtr.toNat + 48 ≤ 2 ^ 64 ∧ initBytes.length ≤ 48 ∧
          8 ≤ initBytes.length ∧ ProstKindNonOwning initBytes ∧
          prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa⌝ ∗
          ptsTo kindPtr .full initBytes ∗
          ptsToUninit (kindPtr + BitVec.ofNat 64 initBytes.length) (48 - initBytes.length) ∗ heap pa sa) ⊢
        (⌜rb.x0 = kindPtr ∧ kindPtr.toNat + 48 ≤ 2 ^ 64 ∧ initBytes.length ≤ 48 ∧
          8 ≤ initBytes.length ∧ ProstKindNonOwning initBytes ∧
          prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa⌝ ∗
          ptsTo kindPtr .full initBytes ∗
          ptsToUninit (kindPtr + BitVec.ofNat 64 initBytes.length) (48 - initBytes.length) ∗ heap pa sa)
      ipm enter as [hp, hinit, hrem, hh]
      ipm have [hxs, hkb, hle48, hge8, hkno, hp1, hs1] from hyp hp
      ipm goal split; · exact ⟨by simpa using hxs, hkb, hle48, hge8, hkno, hp1, hs1⟩
      · ipm frame!
    · exact Entails.rfl
  · -- sym 2: skipField
    have hcc : cc = ProofLib.Arm64.V4.aapcs64CallConv 4 1 0 0 false := by
      change some (ProofLib.Arm64.V4.aapcs64CallConv 4 1 0 0 false) = some cc at hCc
      exact (Option.some.inj hCc).symm
    subst hcc
    have hstk : deps.skipStack ≤ cpStackOf deps 2 := by simp [cpStackOf, hlin]
    refine abiCallOk_seam_fnSpecAt hSig hstk (fun rb => ?_) (fun rb rb' => ?_)
      (sub_skip_field_u_ok deps hlin wt_f tag depth bufPtrPtr slicePtr dataPtr dq bs cur pa sa hcur_max)
    · change (⌜rb.x2 = bufPtrPtr ∧ rb.x0.truncate 8 = wt_f.toU32.truncate 8 ∧
          rb.x1.truncate 32 = tag ∧ rb.x3.truncate 32 = BitVec.ofNat 32 depth ∧
          depth < 2 ^ 32 ∧ deps.skipPhys ≤ pa ∧ deps.skipSlots ≤ sa⌝ ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
        (⌜rb.x0.truncate 8 = wt_f.toU32.truncate 8 ∧ rb.x1.truncate 32 = tag ∧
          rb.x2 = bufPtrPtr ∧ rb.x3.truncate 32 = BitVec.ofNat 32 depth ∧
          depth < 2 ^ 32 ∧ deps.skipPhys ≤ pa ∧ deps.skipSlots ≤ sa⌝ ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap pa sa)
      ipm enter as [hp, hcur, hd, hh]
      ipm have [hbuf, hwt, htag, hdep, hdep32, hp1, hs1] from hyp hp
      ipm goal split; · exact ⟨hwt, htag, hbuf, hdep, hdep32, hp1, hs1⟩
      · ipm frame!
    · change (match skipField wt_f tag cur depth with
        | .ok rest =>
          ⌜rb'.x0 = 0#64⌝ ∗ ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap pa sa
        | .error _ =>
          ∃ₛ (pa' sa' : Nat), ⌜pa - deps.skipPhys ≤ pa' ∧ sa - deps.skipSlots ≤ sa'⌝ ∗
            ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
            ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block rb'.x0 0 ∗ heap pa' sa') ⊢
        (match skipField wt_f tag cur depth with
        | .ok rest =>
          ⌜rb'.x0 = 0#64 ∧ True⌝ ∗ ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap pa sa
        | .error _ =>
          ∃ₛ (pa' sa' : Nat), ⌜pa - deps.skipPhys ≤ pa' ∧ sa - deps.skipSlots ≤ sa'⌝ ∗
            ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
            ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block rb'.x0 0 ∗ heap pa' sa')
      cases skipField wt_f tag cur depth
      · exact Entails.rfl
      · refine AtomSep.pure_sepConj_elim_left fun h0 => AtomSep.pure_sepConj_intro_left ⟨h0, trivial⟩ Entails.rfl
  · -- sym 6: DecodeError::push
    have hcc : cc = ProofLib.Arm64.V4.aapcs64CallConv 5 0 0 0 false := by
      change some (ProofLib.Arm64.V4.aapcs64CallConv 5 0 0 0 false) = some cc at hCc
      exact (Option.some.inj hCc).symm
    subst hcc
    have hstk : 176 + Nat.max deps.allocStack deps.reallocStack ≤ cpStackOf deps 6 := by
      simp [cpStackOf, hlin]
    refine abiCallOk_seam_fnSpecAt hSig hstk (fun rb => ?_) (fun rb rb' => ?_)
      (err_push_wrap_u_ok deps hlin selfPtr boxPtr entry 0 pa sa)
    · change (⌜[rb.x0, rb.x1, rb.x2, rb.x3, rb.x4] = [selfPtr, entry.msgPtr, entry.msgLen, entry.fieldPtr, entry.fieldLen] ∧
          prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa⌝ ∗
          ptsToU64 selfPtr .full boxPtr ∗ ProstDecodeErrOwn block boxPtr 0 ∗ heap pa sa) ⊢
        (⌜rb.x0 = selfPtr ∧ rb.x1 = entry.msgPtr ∧ rb.x2 = entry.msgLen ∧
          rb.x3 = entry.fieldPtr ∧ rb.x4 = entry.fieldLen ∧ 0 ≤ 5 ∧
          prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa⌝ ∗
          ptsToU64 selfPtr .full boxPtr ∗ ProstDecodeErrOwn block boxPtr 0 ∗ heap pa sa)
      ipm enter as [hp, hs, he, hh]
      ipm have [hxs, hp1, hs1] from hyp hp
      rcases List.cons.inj hxs with ⟨hx0, hxs⟩
      rcases List.cons.inj hxs with ⟨hx1, hxs⟩
      rcases List.cons.inj hxs with ⟨hx2, hxs⟩
      rcases List.cons.inj hxs with ⟨hx3, hxs⟩
      rcases List.cons.inj hxs with ⟨hx4, _⟩
      ipm goal split; · exact ⟨hx0, hx1, hx2, hx3, hx4, by decide, hp1, hs1⟩
      · ipm frame!
    · change (∃ₛ (pa' sa' : Nat),
          ⌜pa - prostErrStepPhys ≤ pa' ∧ sa - prostErrStepSlots ≤ sa'⌝ ∗
            ptsToU64 selfPtr .full boxPtr ∗ ProstDecodeErrOwn block boxPtr 1 ∗ heap pa' sa') ⊢
        (∃ₛ (pa' sa' : Nat),
          ⌜([] : List (BitVec 64)) = [] ∧ pa - prostErrStepPhys ≤ pa' ∧ sa - prostErrStepSlots ≤ sa'⌝ ∗
            ptsToU64 selfPtr .full boxPtr ∗ ProstDecodeErrOwn block boxPtr 1 ∗ heap pa' sa')
      ipm enter as [hpost]
      ipm have ⟨pa', sa', [hp', h0, he, hh]⟩ from hyp hpost
      ipm have [hpa', hsa'] from hyp hp'
      ipm goal exists pa', sa'
      ipm goal split; · exact ⟨rfl, hpa', hsa'⟩
      · ipm frame!

private theorem cp_veneers_loaded {pl : LinkPlacement}
    (hven : AtomNoVeneers pl mergeChainParamsAtom.id chainParamsCallOffs) :
    emp ⊢ AtomSep.ABI.V2.AtomVeneersLoaded mergeChainParamsAtom pl := by
  refine AtomSep.ABI.V2.atomVeneersLoaded_of_relocs fun r hr hkind => ?_
  have hoff : r.offset ∈ chainParamsCallOffs := by
    have hall : mergeChainParamsAtom.relocs.all (fun s =>
        !(s.kind == .call26 || s.kind == .jump26) || decide (s.offset ∈ chainParamsCallOffs)) = true := rfl
    have hmem := List.all_eq_true.mp hall r hr
    rcases hkind with hk | hk <;> simpa [hk] using hmem
  exact veneerAt_of_all hven hoff

private theorem cpProg_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (hcode : ctx ⊢ CodeAtomLoaded mergeChainParamsAtom pl)
    (hven : AtomNoVeneers pl mergeChainParamsAtom.id chainParamsCallOffs) :
    Arm64ProgLinked onExit ctx cpProg (cpExt deps) (cpStackOf deps) .sysv := by
  refine arm64ProgLinked_add (arm64ProgLinked_empty (cpExt_sound deps))
    (cc := spqrMergeChainParams_cc) rfl fun envCtx hSym hInd hCc hFn => ?_
  have hVenCtx : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded mergeChainParamsAtom pl := by
    have hv := cp_veneers_loaded hven
    ipm enter
    v5_ipm_apply hv
  have hFrameLe : 96 ≤ deps.stackNeedU 0 5136 := stackNeedU_frame_le deps 0 5136 96 (by decide) (by decide)
  have hVarintLe : deps.varintStack ≤ deps.stackNeedU 0 5136 - 96 :=
    stackNeedU_varint_le deps 0 5136 96 (by decide) (by decide)
  have hStackEq : spqrMergeChainParams_hints.frameSize + (deps.stackNeedU 0 5136 - 96) = cpStackOf deps 7 := by
    change 96 + (deps.stackNeedU 0 5136 - 96) = deps.stackNeedU 0 5136
    omega
  refine arm64NoTpidrWith_mono_stackNeed (Nat.le_of_eq hStackEq) ?_
  refine spqrMergeChainParams_lowerSoundWith onExit pl ctx envCtx
    (deps.stackNeedU 0 5136 - 96) (fun d => cpStackOf deps d.sym)
    hcode hVenCtx ?_ ?_ ?_
  · intro d hd
    have hbase := deps.baseCalleeStack_bounds
    have hlin_sub : mode = .linear → deps.baseCalleeStack ≤ deps.stackNeedU 0 5136 - 96 := by
      intro hlin
      subst hlin
      dsimp only [SpqrProtoCodecDepsU.stackNeedU, SpqrProtoCodecDepsU.levelStackNeed]
      omega
    simp only [spqrMergeChainParams_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact hVarintLe
    · simp only [cpStackOf]; split
      · next hlin => have := hlin_sub hlin; omega
      · omega
    · simp only [cpStackOf]; split
      · next hlin => have := hlin_sub hlin; omega
      · omega
    · simp only [cpStackOf]; split
      · next hlin => have := hlin_sub hlin; omega
      · omega
  · intro desc calleeCc sig spec hdesc hcc hsig hcall
    simp only [spqrMergeChainParams_hints, List.mem_cons, List.not_mem_nil, or_false] at hdesc
    rcases hdesc with rfl | rfl | rfl | rfl
    · refine ⟨rfl, ?_⟩
      rw [show pl.resolveTarget _ _ = (cpExt deps).symAddr 0 by
        simp [cpExt, cpSymAddr, LinkPlacement.resolveTarget, BitVec.add_zero]; rfl]
      exact hFn 0 1 calleeCc sig spec hcc hsig hcall
    · refine ⟨rfl, ?_⟩
      rw [show pl.resolveTarget _ _ = (cpExt deps).symAddr 1 by
        simp [cpExt, cpSymAddr, LinkPlacement.resolveTarget, BitVec.add_zero]; rfl]
      exact hFn 1 2 calleeCc sig spec hcc hsig hcall
    · refine ⟨rfl, ?_⟩
      rw [show pl.resolveTarget _ _ = (cpExt deps).symAddr 2 by
        simp [cpExt, cpSymAddr, LinkPlacement.resolveTarget, BitVec.add_zero]; rfl]
      exact hFn 2 3 calleeCc sig spec hcc hsig hcall
    · refine ⟨rfl, ?_⟩
      rw [show pl.resolveTarget _ _ = (cpExt deps).symAddr 6 by
        simp [cpExt, cpSymAddr, LinkPlacement.resolveTarget, BitVec.add_zero]; rfl]
      exact hFn 6 4 calleeCc sig spec hcc hsig hcall
  · intro desc hdesc
    rw [hSym]
    simp only [spqrMergeChainParams_hints, List.mem_cons, List.not_mem_nil, or_false] at hdesc
    rcases hdesc with rfl | rfl | rfl <;>
      (simp [cpExt, cpSymAddr, LinkPlacement.resolveTarget, BitVec.add_zero]; rfl)

/-! ### Core V5 `MidProg` Proof of `spqrMergeChainParams_l2` -/

private def cpPost (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (msg : ChainParamsPB) (bs : List (BitVec 8)) (paMin saMin : Nat)
    (rets : List Val) : SepProp :=
  match mergeMessage ChainParamsPB.mergeField wt msg bs 99 with
  | .ok (m', bs') =>
    ∃ₛ (pa sa : Nat),
      ⌜rets = [.int .w64 0#64] ∧ paMin ≤ pa ∧ saMin ≤ sa⌝ ∗
        ChainParamsPBOwn block msgPtr .full m' ∗
        ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
        ptsTo dataPtr dq bs ∗ heap pa sa
  | .error _ =>
    ∃ₛ (mErr : ChainParamsPB) (errPtr : BitVec 64) (pa sa : Nat),
      ⌜rets = [.int .w64 errPtr] ∧ paMin ≤ pa ∧ saMin ≤ sa⌝ ∗
        ChainParamsPBOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block errPtr 1 ∗ heap pa sa

private structure CpExtCalls (ext : Arm64EnvCtx) (mode : BudgetMode)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (dvP dvS skP skS errP errS maxLen : Nat) : Prop where
  dv : ∀ cur pa sa, cur.length ≤ maxLen → (mode = .linear ∨ ∃ v r, decodeVarint cur = .ok (v, r)) →
    ext.calls 0 1 (cpDvV5Spec heap block bufPtrPtr slicePtr dataPtr dq bs cur pa sa dvP dvS)
  errFrom : mode = .linear → ∀ kindPtr initBytes pa sa,
    ext.calls 1 2 (cpErrFromV5Spec heap block kindPtr initBytes pa sa errP errS)
  skip : mode = .linear → ∀ wt_f tag cur pa sa, cur.length ≤ maxLen →
    ext.calls 2 3 (cpSkipV5Spec heap block wt_f tag 98 bufPtrPtr slicePtr dataPtr dq bs cur pa sa skP skS)
  errPush : mode = .linear → ∀ selfPtr boxPtr entry pa sa,
    ext.calls 6 4 (cpErrPushV5Spec heap block selfPtr boxPtr entry pa sa errP errS)

private theorem cpExt_calls {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    CpExtCalls (cpExt deps) mode heap block bufPtrPtr slicePtr dataPtr dq bs
      deps.varintPhys deps.varintSlots deps.skipPhys deps.skipSlots
      prostErrStepPhys prostErrStepSlots deps.maxWireLen where
  dv cur pa sa hmax hok := Or.inl ⟨rfl, rfl, bufPtrPtr, slicePtr, dataPtr, dq, bs, cur, pa, sa, hmax, hok, rfl⟩
  errFrom hlin kindPtr initBytes pa sa := Or.inr (Or.inl ⟨rfl, rfl, hlin, kindPtr, initBytes, pa, sa, rfl⟩)
  skip hlin wt_f tag cur pa sa hmax :=
    Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hlin, wt_f, tag, 98, bufPtrPtr, slicePtr, dataPtr, dq, bs, cur, pa, sa, hmax, rfl⟩))
  errPush hlin selfPtr boxPtr entry pa sa := Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hlin, selfPtr, boxPtr, entry, pa, sa, rfl⟩))

section CoreV5

variable {onExit : ProcessOutcome → Prop} {ext : Arm64EnvCtx}
  {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  {cfg : Arm64CallCfg} {wt : WireType} {msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64}
  {dq : Dfrac} {msg : ChainParamsPB} {bs : List (BitVec 8)} {paMin saMin : Nat}
  (ab : AllocaId → BitVec 64)

private abbrev cpMidCtx : MidBlockCtx arm64V4Arch .erased where
  prog := cpProg
  ext := ext
  cfg := cfg
  onExit := fun o _ => onExit o
  fn := spqrMergeChainParams_l2
  ab := ab
  post := fun rets => |==> (midAllocaRes arm64V4Arch.logic spqrMergeChainParams_l2.allocas ab ∗
    cpPost heap block wt msgPtr bufPtrPtr slicePtr dataPtr dq msg bs paMin saMin rets)

private theorem wp_cp_b27 (mOk : ChainParamsPB) (rem : List (BitVec 8)) (pa sa : Nat)
    (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hmm : mergeMessage ChainParamsPB.mergeField wt msg bs 99 = .ok (mOk, rem))
    (hpa : paMin ≤ pa) (hsa : saMin ≤ sa) :
    (ptsToUninit (ab 0) 48 ∗ ChainParamsPBOwn block msgPtr .full mOk ∗
      ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - rem.length)) rem ∗
      ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    (cpMidCtx (onExit := onExit) (ext := ext) (heap := heap) (block := block) (cfg := cfg) (wt := wt) (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr)
      (slicePtr := slicePtr) (dataPtr := dataPtr) (dq := dq) (msg := msg) (bs := bs)
      (paMin := paMin) (saMin := saMin) ab).wpBlk 27 [] := by
  prog_steps_block
  dsimp only [cpMidCtx]
  prog_reclaim
  unfold cpPost; rw [hmm]; dsimp only
  ipm enter
  ipm goal exists pa, sa
  ipm goal split
  · exact ⟨rfl, hpa, hsa⟩
  · ipm frame!

private theorem wp_cp_b6 (mErr : ChainParamsPB) (cur : List (BitVec 8))
    (k : Nat) (hk : k < 11) (tailLen : Nat) (tailBs : List (BitVec 8))
    (htlen : tailBs.length = tailLen) (ht : tailLen ≤ 40)
    (pa sa errP errS : Nat) (e : DecodeErr)
    (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hmm : mergeMessage ChainParamsPB.mergeField wt msg bs 99 = .error e)
    (hp : errP ≤ pa) (hs : errS ≤ sa)
    (hpa : paMin ≤ pa - errP) (hsa : saMin ≤ sa - errS)
    (hExt : ext.calls 1 2 (cpErrFromV5Spec heap block (ab 0)
      (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) ++ tailBs) pa sa errP errS)) :
    (ptsTo (ab 0) .full (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) ++ tailBs) ∗
      ptsToUninit (ab 0 + BitVec.ofNat 64 (8 + tailLen)) (40 - tailLen) ∗
      ChainParamsPBOwn block msgPtr .full mErr ∗ ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗
      ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    (cpMidCtx (onExit := onExit) (ext := ext) (heap := heap) (block := block) (cfg := cfg) (wt := wt) (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr)
      (slicePtr := slicePtr) (dataPtr := dataPtr) (dq := dq) (msg := msg) (bs := bs)
      (paMin := paMin) (saMin := saMin) ab).wpBlk 6 [] := by
  have hkt := cp_kind_non_owning k hk tailBs (by omega)
  have hlen : (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) ++ tailBs).length = 8 + tailLen := by
    simp [htlen]
  have hrem : 48 - (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) ++ tailBs).length = 40 - tailLen := by
    omega
  rw [← hlen, ← hrem]
  prog_steps_block
  dsimp only [cpMidCtx]
  ipm enter as [hinit, hrem_u, hm, hsub, hd, hh]
  ipm update [hbp, hsp] consuming hsub by (prostSubCursorOwn_forget_slice bufPtrPtr slicePtr dataPtr bs cur)
  ipm exit
  prog_ext_call! hExt => errPtr
  · exact ⟨rfl, hab0, hkt.1, hkt.2.1, hkt.2.2, hp, hs⟩
  · prog_steps_block; prog_steps_block
    prog_reclaim
    unfold cpPost; rw [hmm]; dsimp only
    ipm enter
    ipm have herr1 consuming H by (prostDecodeErrOwn_mono block errPtr (by decide : 0 ≤ 1))
    ipm goal exists mErr, errPtr, (pa - errP), (sa - errS)
    ipm goal split
    · exact ⟨rfl, hpa, hsa⟩
    · ipm frame!

private theorem wp_cp_b4 (mErr : ChainParamsPB) (cur : List (BitVec 8))
    (k : Nat) (hk : k < 11) (tailLen : Nat) (tailBs : List (BitVec 8))
    (htlen : tailBs.length = tailLen) (ht : tailLen ≤ 40)
    (pa sa errP errS : Nat) (e : DecodeErr)
    (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hmm : mergeMessage ChainParamsPB.mergeField wt msg bs 99 = .error e)
    (hp : errP ≤ pa) (hs : errS ≤ sa)
    (hpa : paMin ≤ pa - errP) (hsa : saMin ≤ sa - errS)
    (hExt : ext.calls 1 2 (cpErrFromV5Spec heap block (ab 0)
      (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) ++ tailBs) pa sa errP errS)) :
    (ptsToUninit (ab 0) 8 ∗ ptsTo (ab 0 + 8#64) .full tailBs ∗
      ptsToUninit (ab 0 + BitVec.ofNat 64 (8 + tailLen)) (40 - tailLen) ∗
      ChainParamsPBOwn block msgPtr .full mErr ∗ ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗
      ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    (cpMidCtx (onExit := onExit) (ext := ext) (heap := heap) (block := block) (cfg := cfg) (wt := wt) (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr)
      (slicePtr := slicePtr) (dataPtr := dataPtr) (dq := dq) (msg := msg) (bs := bs)
      (paMin := paMin) (saMin := saMin) ab).wpBlk 4
      [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 k)] := by
  prog_steps_block
  ipm enter as [h0, htail, hrem, hm, hsub, hd, hh]
  ipm have hinit consuming [h0, htail] by (cp_ptsTo_u64_append (ab 0) (0x8000000000000000#64 + BitVec.ofNat 64 k) tailBs (by omega))
  v5_ipm_apply (wp_cp_b6 ab mErr cur k hk tailLen tailBs htlen ht pa sa errP errS e hab0 hmm hp hs hpa hsa hExt)

private theorem wp_cp_b4_empty (mErr : ChainParamsPB) (cur : List (BitVec 8))
    (k : Nat) (hk : k < 11) (pa sa errP errS : Nat) (e : DecodeErr)
    (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hmm : mergeMessage ChainParamsPB.mergeField wt msg bs 99 = .error e)
    (hp : errP ≤ pa) (hs : errS ≤ sa)
    (hpa : paMin ≤ pa - errP) (hsa : saMin ≤ sa - errS)
    (hExt : ext.calls 1 2 (cpErrFromV5Spec heap block (ab 0)
      (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) ++ []) pa sa errP errS)) :
    (ptsToUninit (ab 0) 48 ∗
      ChainParamsPBOwn block msgPtr .full mErr ∗ ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗
      ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    (cpMidCtx (onExit := onExit) (ext := ext) (heap := heap) (block := block) (cfg := cfg) (wt := wt) (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr)
      (slicePtr := slicePtr) (dataPtr := dataPtr) (dq := dq) (msg := msg) (bs := bs)
      (paMin := paMin) (saMin := saMin) ab).wpBlk 4
      [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 k)] := by
  prog_alloca_split (ab 0) into [8, 40]
  prog_steps_block
  have hinit : ptsToU64 (ab 0) .full (0x8000000000000000#64 + BitVec.ofNat 64 k) ⊢
      ptsTo (ab 0) .full (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) ++ []) := by
    simp [ptsToU64]; exact Entails.rfl
  ipm enter as [h0, ha40, hm, hsub, hd, hh]
  ipm have h0' consuming h0 by hinit
  v5_ipm_apply (wp_cp_b6 ab mErr cur k hk 0 [] rfl (by decide) pa sa errP errS e hab0 hmm hp hs hpa hsa hExt)

private theorem wp_cp_b36 (mErr : ChainParamsPB) (boxPtr msgStr msgLen fldStr fldLen : BitVec 64)
    (pa sa errP errS : Nat) (e : DecodeErr)
    (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hmm : mergeMessage ChainParamsPB.mergeField wt msg bs 99 = .error e)
    (hp : errP ≤ pa) (hs : errS ≤ sa)
    (hpa : paMin ≤ pa - errP) (hsa : saMin ≤ sa - errS)
    (hExt : ext.calls 6 4 (cpErrPushV5Spec heap block (ab 0) boxPtr ⟨msgStr, msgLen, fldStr, fldLen⟩ pa sa errP errS)) :
    (ptsToU64 (ab 0) .full boxPtr ∗ ptsToUninit (ab 0 + 8#64) 40 ∗
      ChainParamsPBOwn block msgPtr .full mErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
      ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block boxPtr 0 ∗ heap pa sa) ⊢
    (cpMidCtx (onExit := onExit) (ext := ext) (heap := heap) (block := block) (cfg := cfg) (wt := wt) (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr)
      (slicePtr := slicePtr) (dataPtr := dataPtr) (dq := dq) (msg := msg) (bs := bs)
      (paMin := paMin) (saMin := saMin) ab).wpBlk 36
      [.int .w64 (ab 0), .int .w64 msgStr, .int .w64 msgLen, .int .w64 fldStr, .int .w64 fldLen] := by
  prog_steps_block
  dsimp only [cpMidCtx]
  prog_ext_call! hExt
  intro rets
  cases rets with
  | cons _ _ => exact AtomSep.pure_sepConj_elim_left False.elim
  | nil =>
    dsimp only [cpErrPushV5Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
    ipm enter as [hpost, ha40, hm, hbp, hsp, hd]
    ipm have ⟨pa', sa', [hp', h0, herr, hh]⟩ from hyp hpost
    ipm have [_, hpa', hsa'] from hyp hp'
    v5_ipm_do prog_steps_block
    v5_ipm_do prog_reclaim
    unfold cpPost; rw [hmm]; dsimp only
    ipm goal exists mErr, boxPtr, pa', sa'
    ipm goal split
    · exact ⟨rfl, by omega, by omega⟩
    · ipm frame!

private theorem wp_cp_u32_arm
    {pl : LinkPlacement} {ctx : SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    {errP errS : Nat}
    (herrP : errP = prostErrStepPhys) (herrS : errS = prostErrStepSlots)
    (hext : CpExtCalls ext mode heap block bufPtrPtr slicePtr dataPtr dq bs
      deps.varintPhys deps.varintSlots deps.skipPhys deps.skipSlots errP errS deps.maxWireLen)
    {physAvail slotsAvail curPhys curSlots : Nat}
    {rest0 cur rest : List (BitVec 8)} {len wtVal : BitVec 64}
    {curM : ChainParamsPB} {tag : BitVec 32} {wt_f : WireType} {blkId : ProofLib.V4.BlockId}
    (hbs_max : bs.length ≤ deps.maxWireLen)
    (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hpaMin : paMin = physAvail - msgPhysNeedU mode ChainParamsPB.mergeField chainParamsStepCanon
      deps.stepPhys deps.errPhys 1 .lengthDelimited () msg bs 99)
    (hsaMin : saMin = slotsAvail - msgSlotsNeedU mode ChainParamsPB.mergeField chainParamsStepCanon
      deps.stepSlots deps.errSlots 1 .lengthDelimited () msg bs 99)
    (hdv0 : decodeVarint bs = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length)
    (hcur_le : cur.length ≤ bs.length) (hgt : rest0.length - len.toNat < cur.length)
    (hdk : decodeKey cur = .ok ((tag, wt_f), rest))
    (hwt_eq0 : (wtVal == 0#64) = true ↔ wt_f = .varint)
    (hloop_eq : mergeLoopBin ChainParamsPB.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 98 =
      mergeLoopBin ChainParamsPB.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 98)
    (hinv : LoopBudgetU mode ChainParamsPB.mergeField chainParamsStepCanon
      deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail
      () msg bs 99 () curM cur (rest0.length - len.toNat) 98 curPhys curSlots)
    (hblk : (blkId = 20 ∧ tag = 1#32) ∨ (blkId = 16 ∧ tag = 2#32))
    (hih : ∀ (nextM : ChainParamsPB) (rest' : List (BitVec 8)),
      rest'.length < cur.length →
      mergeLoopBin ChainParamsPB.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 98 =
        mergeLoopBin ChainParamsPB.mergeField (rest'.length - (rest0.length - len.toNat)) nextM rest' (rest0.length - len.toNat) 98 →
      LoopBudgetU mode ChainParamsPB.mergeField chainParamsStepCanon
        deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail
        () msg bs 99 () nextM rest' (rest0.length - len.toNat) 98 curPhys curSlots →
      (ptsToUninit (ab 0) 48 ∗ ChainParamsPBOwn block msgPtr .full nextM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest' ∗
        ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
      (cpMidCtx (onExit := onExit) (ext := ext) (heap := heap) (block := block) (cfg := cfg) (wt := .lengthDelimited) (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr)
        (slicePtr := slicePtr) (dataPtr := dataPtr) (dq := dq) (msg := msg) (bs := bs)
        (paMin := paMin) (saMin := saMin) ab).wpBlk 9
        [.int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 (rest0.length - len.toNat))]) :
    (ptsToUninit (ab 0) 48 ∗ ChainParamsPBOwn block msgPtr .full curM ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗
      ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
    (cpMidCtx (onExit := onExit) (ext := ext) (heap := heap) (block := block) (cfg := cfg) (wt := .lengthDelimited) (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr)
      (slicePtr := slicePtr) (dataPtr := dataPtr) (dq := dq) (msg := msg) (bs := bs)
      (paMin := paMin) (saMin := saMin) ab).wpBlk blkId
      [.int .w64 wtVal, .int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr,
       .int .w64 (BitVec.ofNat 64 (rest0.length - len.toNat))] := by
  have hlt_dk := (ProtoMergeBase.decodeKey_suffix hdk).1
  have hrest_max : rest.length ≤ deps.maxWireLen := by omega
  have herrB := deps.errPhys_bounds
  have herrSB := deps.errSlots_bounds
  have handle_wt_err : wt_f ≠ .varint →
      mode = .linear ∧ (∃ e, mergeMessage ChainParamsPB.mergeField .lengthDelimited msg bs 99 = .error e) ∧
      2 * prostErrStepPhys ≤ curPhys ∧ 2 * prostErrStepSlots ≤ curSlots ∧
      paMin ≤ curPhys - 2 * prostErrStepPhys ∧ saMin ≤ curSlots - 2 * prostErrStepSlots := by
    intro hne_v
    have hmf_err : ∃ ef, ChainParamsPB.mergeField curM tag wt_f rest 98 = .error ef := by
      rcases hblk with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · cases hres : ChainParamsPB.mergeField curM 1#32 wt_f rest 98 with
        | error ef => exact ⟨ef, rfl⟩
        | ok _ => cases wt_f <;> simp [ChainParamsPB.mergeField, mergeUint32, checkWireType, Bind.bind, Except.bind] at hres hne_v
      · cases hres : ChainParamsPB.mergeField curM 2#32 wt_f rest 98 with
        | error ef => exact ⟨ef, rfl⟩
        | ok _ => cases wt_f <;> simp [ChainParamsPB.mergeField, mergeUint32, checkWireType, Bind.bind, Except.bind] at hres hne_v
    obtain ⟨ef, hef⟩ := hmf_err
    obtain ⟨hlin, e, hmm, hp_f, hs_f⟩ := loopU_err_of_field protoPrefixStep_chainParamsPB_mergeField
      hdv0 hlen_le hgt hdk hef hloop_eq hinv
    exact ⟨hlin, ⟨e, hmm⟩, by omega, by omega, by omega, by omega⟩
  have handle_dv_ok_or_lin : wt_f = .varint →
      mode = .linear ∨ ∃ v r, decodeVarint rest = .ok (v, r) := by
    intro hwt_v
    by_cases hlin : mode = .linear
    · exact Or.inl hlin
    · have hcan_m : mode = .canon := by cases mode <;> simp_all
      subst hcan_m
      obtain ⟨_, _, _, nextM, rest', _, hmf_ok, _, _⟩ :=
        AutoArm64W1S3Base.loopU_step_canon_info hgt hdk hinv
      rcases hblk with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · cases hdv : decodeVarint rest with
        | error e => simp [ChainParamsPB.mergeField, hwt_v, mergeUint32, checkWireType, Bind.bind, Except.bind, hdv] at hmf_ok
        | ok vr => exact Or.inr ⟨vr.1, vr.2, rfl⟩
      · cases hdv : decodeVarint rest with
        | error e => simp [ChainParamsPB.mergeField, hwt_v, mergeUint32, checkWireType, Bind.bind, Except.bind, hdv] at hmf_ok
        | ok vr => exact Or.inr ⟨vr.1, vr.2, rfl⟩
  have handle_dv_err : wt_f = .varint → ∀ edv, decodeVarint rest = .error edv →
      mode = .linear ∧ (∃ e, mergeMessage ChainParamsPB.mergeField .lengthDelimited msg bs 99 = .error e) ∧
      deps.varintPhys + prostErrStepPhys ≤ curPhys ∧ deps.varintSlots + prostErrStepSlots ≤ curSlots ∧
      paMin ≤ curPhys - deps.varintPhys - prostErrStepPhys ∧ saMin ≤ curSlots - deps.varintSlots - prostErrStepSlots := by
    intro hwt_v edv hdv
    have hef : ChainParamsPB.mergeField curM tag wt_f rest 98 = .error edv := by
      rcases hblk with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        simp [ChainParamsPB.mergeField, hwt_v, mergeUint32, checkWireType, Bind.bind, Except.bind, hdv]
    obtain ⟨hlin, e, hmm, hp_f, hs_f⟩ := loopU_err_of_field protoPrefixStep_chainParamsPB_mergeField
      hdv0 hlen_le hgt hdk hef hloop_eq hinv
    exact ⟨hlin, ⟨e, hmm⟩, by omega, by omega, by omega, by omega⟩
  rcases hblk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- tag = 1 (maxJump at msgPtr + 0), B20
    prog_steps_block
    prog_branch
    · -- wt_f ≠ .varint -> B32 -> B33 -> B36
      have hne_v : wt_f ≠ .varint := by
        intro hv; exact (by simpa using ‹(wtVal != 0#64) = true› : wtVal ≠ 0#64) (by simpa using hwt_eq0.mpr hv)
      obtain ⟨hlin, ⟨e, hmm⟩, hp2, hs2, hpa2, hsa2⟩ := handle_wt_err hne_v
      have hkt := cp_kind_non_owning 6 (by decide) [wtVal.truncate 8, 0#8] (by simp)
      have hExtF := hext.errFrom hlin (ab 0)
        (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 6) ++ [wtVal.truncate 8, 0#8]) curPhys curSlots
      have h10 : (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 6) ++ [wtVal.truncate 8, 0#8]).length = 10 := by simp
      prog_alloca_split (ab 0) into [8, 1, 1, 38]
      prog_steps_block
      ipm enter as [ha8, hb9, hb8, ha38, hm, hsub, hd, hh]
      ipm have htail consuming [hb8, hb9] by (cp_join_b8_2 (ab 0) (wtVal.truncate 8) 0#8)
      ipm have hinit consuming [ha8, htail] by (cp_ptsTo_u64_append (ab 0) (0x8000000000000000#64 + BitVec.ofNat 64 6) [wtVal.truncate 8, 0#8] (by simp))
      ipm have ha38' consuming ha38 by (show ptsToUninit (ab 0 + 10#64) 38 ⊢
        ptsToUninit (ab 0 + BitVec.ofNat 64 (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 6) ++ [wtVal.truncate 8, 0#8]).length)
          (48 - (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 6) ++ [wtVal.truncate 8, 0#8]).length) by
        rw [h10]; exact Entails.rfl)
      ipm update [hbp, hsp] consuming hsub by (prostSubCursorOwn_forget_slice bufPtrPtr slicePtr dataPtr bs rest)
      ipm exit
      dsimp only [cpMidCtx]
      dsimp only [cpErrFromV5Spec] at hExtF
      refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 (xs := [ab 0])
        (F := ChainParamsPBOwn block msgPtr .full curM ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
          ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs)
        (by rfl) hExtF rfl rfl ?_ fun errPtr => ?_
      · ipm enter
        ipm frame!
        exact ⟨by omega, hkt.2.2, by omega, by omega⟩
      · dsimp only
        prog_alloca_split (ab 0) into [8, 40]
        prog_steps_block; prog_steps_block
        ipm enter
        v5_ipm_apply (wp_cp_b36 (paMin := paMin) (saMin := saMin) ab curM errPtr _ _ _ _ (curPhys - errP) (curSlots - errS) errP errS e
          hab0 hmm (by omega) (by omega) (by omega) (by omega) (hext.errPush hlin (ab 0) errPtr _ _ _))
    · -- wt_f = .varint -> B21 -> decodeVarint -> B25 (ok) / B22 (err)
      have hwt_v : wt_f = .varint := hwt_eq0.mp (by simpa using ‹¬(wtVal != 0#64) = true›)
      have ⟨hdv_p, hdv_s⟩ := loopBudgetU_varint_le deps hgt hinv
      have hExtDv := hext.dv rest curPhys curSlots hrest_max (handle_dv_ok_or_lin hwt_v)
      prog_steps_block
      prog_ext_call! hExtDv => (r0, r1)
      rcases hdv : decodeVarint rest with edv | ⟨v, rest'⟩
      · dsimp only
        obtain ⟨hlin, ⟨e, hmm⟩, hpe, hse, hpae, hsae⟩ := handle_dv_err hwt_v edv hdv
        ipm enter as [hpost, ha48, hm]
        ipm have ⟨pa', sa', [hp', hbp, hsp, hd, herr, hh]⟩ from hyp hpost
        ipm have [hr0, hpa', hsa'] from hyp hp'
        ipm have [hne_p, herr] consuming herr by (cp_err_ptr_ne_zero block r1 0)
        ipm have [hne0, _] from hyp hne_p
        subst hr0
        ipm exit
        prog_alloca_split (ab 0) into [8, 40]
        prog_steps_block; prog_steps_block
        prog_branch
        prog_steps_block
        ipm enter
        v5_ipm_apply (wp_cp_b36 (paMin := paMin) (saMin := saMin) ab curM r1 _ _ _ _ pa' sa' errP errS e
          hab0 hmm (by omega) (by omega) (by omega) (by omega) (hext.errPush hlin (ab 0) r1 _ _ _))
      · dsimp only
        have hlt' : rest'.length < rest.length := decodeVarint_length_lt hdv
        have hmf_ok : ChainParamsPB.mergeField curM 1#32 wt_f rest 98 =
            .ok ({ curM with maxJump := v.truncate 32 }, rest') := by
          simp [ChainParamsPB.mergeField, hwt_v, mergeUint32, checkWireType, Bind.bind, Except.bind, hdv]
        obtain ⟨hloop', hinv'⟩ := loopU_ok_of_field (nextF := ()) protoPrefixStep_chainParamsPB_mergeField
          hgt hdk hmf_ok (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
          (fun _ => by simp [chainParamsStepCanon, hwt_v])
          (Nat.le_refl _) (Nat.le_refl _) hloop_eq hinv
        ipm enter as [hpost, ha48, hm]
        ipm have [hp', hcur', hd, hh] from hyp hpost
        ipm have [hr0, hr1] from hyp hp'
        subst hr0; subst hr1
        unfold ChainParamsPBOwn
        ipm have [hm_p, hm0, hm4] from hyp hm
        ipm exit
        prog_steps_block; prog_steps_block
        ipm enter
        v5_ipm_apply (hih { curM with maxJump := r1.truncate 32 } rest' (by omega) hloop' hinv')
        unfold ChainParamsPBOwn
        ipm frame!
        v5_ipm_apply (Entails.rfl : ptsTo msgPtr .full (ProofLib.V4.Val.encodeLE .w32 (.int .w32 (r1.truncate 32))) ⊢
          ptsToU32 msgPtr .full (r1.truncate 32))
  · -- tag = 2 (maxOooKeys at msgPtr + 4), B16
    prog_steps_block
    prog_branch
    · -- wt_f ≠ .varint -> B34 -> B35 -> B36
      have hne_v : wt_f ≠ .varint := by
        intro hv; exact (by simpa using ‹(wtVal != 0#64) = true› : wtVal ≠ 0#64) (by simpa using hwt_eq0.mpr hv)
      obtain ⟨hlin, ⟨e, hmm⟩, hp2, hs2, hpa2, hsa2⟩ := handle_wt_err hne_v
      have hkt := cp_kind_non_owning 6 (by decide) [wtVal.truncate 8, 0#8] (by simp)
      have hExtF := hext.errFrom hlin (ab 0)
        (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 6) ++ [wtVal.truncate 8, 0#8]) curPhys curSlots
      have h10 : (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 6) ++ [wtVal.truncate 8, 0#8]).length = 10 := by simp
      prog_alloca_split (ab 0) into [8, 1, 1, 38]
      prog_steps_block
      ipm enter as [ha8, hb9, hb8, ha38, hm, hsub, hd, hh]
      ipm have htail consuming [hb8, hb9] by (cp_join_b8_2 (ab 0) (wtVal.truncate 8) 0#8)
      ipm have hinit consuming [ha8, htail] by (cp_ptsTo_u64_append (ab 0) (0x8000000000000000#64 + BitVec.ofNat 64 6) [wtVal.truncate 8, 0#8] (by simp))
      ipm have ha38' consuming ha38 by (show ptsToUninit (ab 0 + 10#64) 38 ⊢
        ptsToUninit (ab 0 + BitVec.ofNat 64 (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 6) ++ [wtVal.truncate 8, 0#8]).length)
          (48 - (leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 6) ++ [wtVal.truncate 8, 0#8]).length) by
        rw [h10]; exact Entails.rfl)
      ipm update [hbp, hsp] consuming hsub by (prostSubCursorOwn_forget_slice bufPtrPtr slicePtr dataPtr bs rest)
      ipm exit
      dsimp only [cpMidCtx]
      dsimp only [cpErrFromV5Spec] at hExtF
      refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 (xs := [ab 0])
        (F := ChainParamsPBOwn block msgPtr .full curM ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
          ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs)
        (by rfl) hExtF rfl rfl ?_ fun errPtr => ?_
      · ipm enter
        ipm frame!
        exact ⟨by omega, hkt.2.2, by omega, by omega⟩
      · dsimp only
        prog_alloca_split (ab 0) into [8, 40]
        prog_steps_block; prog_steps_block
        ipm enter
        v5_ipm_apply (wp_cp_b36 (paMin := paMin) (saMin := saMin) ab curM errPtr _ _ _ _ (curPhys - errP) (curSlots - errS) errP errS e
          hab0 hmm (by omega) (by omega) (by omega) (by omega) (hext.errPush hlin (ab 0) errPtr _ _ _))
    · -- wt_f = .varint -> B17 -> decodeVarint -> B24 (ok) / B18 (err)
      have hwt_v : wt_f = .varint := hwt_eq0.mp (by simpa using ‹¬(wtVal != 0#64) = true›)
      have ⟨hdv_p, hdv_s⟩ := loopBudgetU_varint_le deps hgt hinv
      have hExtDv := hext.dv rest curPhys curSlots hrest_max (handle_dv_ok_or_lin hwt_v)
      prog_steps_block
      prog_ext_call! hExtDv => (r0, r1)
      rcases hdv : decodeVarint rest with edv | ⟨v, rest'⟩
      · dsimp only
        obtain ⟨hlin, ⟨e, hmm⟩, hpe, hse, hpae, hsae⟩ := handle_dv_err hwt_v edv hdv
        ipm enter as [hpost, ha48, hm]
        ipm have ⟨pa', sa', [hp', hbp, hsp, hd, herr, hh]⟩ from hyp hpost
        ipm have [hr0, hpa', hsa'] from hyp hp'
        ipm have [hne_p, herr] consuming herr by (cp_err_ptr_ne_zero block r1 0)
        ipm have [hne0, _] from hyp hne_p
        subst hr0
        ipm exit
        prog_alloca_split (ab 0) into [8, 40]
        prog_steps_block; prog_steps_block
        prog_branch
        prog_steps_block
        ipm enter
        v5_ipm_apply (wp_cp_b36 (paMin := paMin) (saMin := saMin) ab curM r1 _ _ _ _ pa' sa' errP errS e
          hab0 hmm (by omega) (by omega) (by omega) (by omega) (hext.errPush hlin (ab 0) r1 _ _ _))
      · dsimp only
        have hlt' : rest'.length < rest.length := decodeVarint_length_lt hdv
        have hmf_ok : ChainParamsPB.mergeField curM 2#32 wt_f rest 98 =
            .ok ({ curM with maxOooKeys := v.truncate 32 }, rest') := by
          simp [ChainParamsPB.mergeField, hwt_v, mergeUint32, checkWireType, Bind.bind, Except.bind, hdv]
        obtain ⟨hloop', hinv'⟩ := loopU_ok_of_field (nextF := ()) protoPrefixStep_chainParamsPB_mergeField
          hgt hdk hmf_ok (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
          (fun _ => by simp [chainParamsStepCanon, hwt_v])
          (Nat.le_refl _) (Nat.le_refl _) hloop_eq hinv
        ipm enter as [hpost, ha48, hm]
        ipm have [hp', hcur', hd, hh] from hyp hpost
        ipm have [hr0, hr1] from hyp hp'
        subst hr0; subst hr1
        unfold ChainParamsPBOwn
        ipm have [hm_p, hm0, hm4] from hyp hm
        ipm exit
        prog_steps_block; prog_steps_block
        ipm enter
        v5_ipm_apply (hih { curM with maxOooKeys := r1.truncate 32 } rest' (by omega) hloop' hinv')
        unfold ChainParamsPBOwn
        ipm frame!
        v5_ipm_apply (Entails.rfl : ptsTo (msgPtr + 4#64) .full (ProofLib.V4.Val.encodeLE .w32 (.int .w32 (r1.truncate 32))) ⊢
          ptsToU32 (msgPtr + 4#64) .full (r1.truncate 32))

private theorem wp_cp_loop
    {pl : LinkPlacement} {ctx : SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    {errP errS : Nat}
    (herrP : errP = prostErrStepPhys) (herrS : errS = prostErrStepSlots)
    (hext : CpExtCalls ext mode heap block bufPtrPtr slicePtr dataPtr dq bs
      deps.varintPhys deps.varintSlots deps.skipPhys deps.skipSlots errP errS deps.maxWireLen)
    {physAvail slotsAvail : Nat}
    (rest0 : List (BitVec 8)) (len : BitVec 64)
    (hbs_max : bs.length ≤ deps.maxWireLen)
    (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64) (hbs_lt64 : bs.length < 2 ^ 64)
    (hpaMin : paMin = physAvail - msgPhysNeedU mode ChainParamsPB.mergeField chainParamsStepCanon
      deps.stepPhys deps.errPhys 1 .lengthDelimited () msg bs 99)
    (hsaMin : saMin = slotsAvail - msgSlotsNeedU mode ChainParamsPB.mergeField chainParamsStepCanon
      deps.stepSlots deps.errSlots 1 .lengthDelimited () msg bs 99)
    (hdv0 : decodeVarint bs = .ok (len, rest0))
    (hr0_sub : rest0 = bs.drop (bs.length - rest0.length))
    (hr0_le : rest0.length ≤ bs.length) (hlen_le : len.toNat ≤ rest0.length) :
    ∀ (fuel : Nat) (curM : ChainParamsPB) (cur : List (BitVec 8)) (curPhys curSlots : Nat),
      cur.length ≤ fuel → cur.length ≤ bs.length →
      mergeLoopBin ChainParamsPB.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 98 =
        mergeLoopBin ChainParamsPB.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 98 →
      LoopBudgetU mode ChainParamsPB.mergeField chainParamsStepCanon
        deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail
        () msg bs 99 () curM cur (rest0.length - len.toNat) 98 curPhys curSlots →
      (ptsToUninit (ab 0) 48 ∗ ChainParamsPBOwn block msgPtr .full curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗
        ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
      (cpMidCtx (onExit := onExit) (ext := ext) (heap := heap) (block := block) (cfg := cfg) (wt := .lengthDelimited) (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr)
        (slicePtr := slicePtr) (dataPtr := dataPtr) (dq := dq) (msg := msg) (bs := bs)
        (paMin := paMin) (saMin := saMin) ab).wpBlk 9
        [.int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 (rest0.length - len.toNat))] := by
  have herrB := deps.errPhys_bounds
  have herrSB := deps.errSlots_bounds
  have hstepB := deps.stepPhys_bounds
  have hstepSB := deps.stepSlots_bounds
  let limit := rest0.length - len.toNat
  have hlim_lt64 : limit < 2 ^ 64 := by omega
  let Inv : Nat → List Val → SepProp := fun n vs =>
    ∃ₛ (curM : ChainParamsPB) (cur : List (BitVec 8)) (curPhys curSlots : Nat),
      ⌜vs = [.int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 limit)] ∧
        cur.length ≤ n ∧ cur.length ≤ bs.length ∧
        mergeLoopBin ChainParamsPB.mergeField (rest0.length - limit) msg rest0 limit 98 =
          mergeLoopBin ChainParamsPB.mergeField (cur.length - limit) curM cur limit 98 ∧
        LoopBudgetU mode ChainParamsPB.mergeField chainParamsStepCanon
          deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail
          () msg bs 99 () curM cur limit 98 curPhys curSlots⌝ ∗
      ptsToUninit (ab 0) 48 ∗ ChainParamsPBOwn block msgPtr .full curM ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗
      ptsTo dataPtr dq bs ∗ heap curPhys curSlots
  have hLoop : ∀ n vs, Inv n vs ⊢
      (cpMidCtx (onExit := onExit) (ext := ext) (heap := heap) (block := block) (cfg := cfg) (wt := .lengthDelimited) (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr)
        (slicePtr := slicePtr) (dataPtr := dataPtr) (dq := dq) (msg := msg) (bs := bs)
        (paMin := paMin) (saMin := saMin) ab).wpBlk 9 vs := by
    dsimp only [cpMidCtx, MidBlockCtx.wpBlk]
    change ∀ n vs, (ProofLib.Core.V5.progArch arm64V4Arch .erased cpProg ext cfg (fun o _ => onExit o)).logic.Entails (Inv n vs) _
    refine wpBlockTerm_loop_gen 9 Inv fun n vs ih => ?_
    dsimp only [Inv]
    ipm enter as [hinv_s]
    ipm have ⟨curM, cur, curPhys, curSlots, [hp_inv, ha48, hm, hsub, hd, hh]⟩ from hyp hinv_s
    ipm have [hvs, hcur_fuel, hcur_le, hloop_eq, hinv] from hyp hp_inv
    subst hvs
    have hcur_lt64 : cur.length < 2 ^ 64 := by omega
    have hcur_max : cur.length ≤ deps.maxWireLen := by omega
    unfold ProstSubCursorOwn ProstBufCursorOwn
    ipm have [hp_sub, hp_buf, hbp, hs0, hs8] from hyp hsub
    ipm have [hcur_le', hcur_drop] from hyp hp_sub
    ipm have [hbp_b, hsp_b, hdp_b] from hyp hp_buf
    ipm exit
    prog_steps_block
    prog_branch
    · -- B9 true: cur.length ≤ limit -> B26
      have hle_lim : cur.length ≤ limit := by
        have h := ‹(BitVec.ofNat 64 cur.length).ule (BitVec.ofNat 64 limit) = true›
        simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hcur_lt64, Nat.mod_eq_of_lt hlim_lt64] at h
        exact h
      prog_steps_block
      prog_branch
      · -- B26 true: cur.length = limit -> B27 (ok exit)
        have heq_lim : cur.length = limit := by
          have h := ‹(BitVec.ofNat 64 cur.length == BitVec.ofNat 64 limit) = true›
          simp only [beq_iff_eq] at h
          have h' := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur_lt64, Nat.mod_eq_of_lt hlim_lt64] at h'
          exact h'
        obtain ⟨hmm, hpa, hsa⟩ := loopU_exit_ok protoPrefixStep_chainParamsPB_mergeField
          hdv0 hlen_le heq_lim hloop_eq hinv
        ipm enter
        have hpack : (ptsToU64 bufPtrPtr .full slicePtr ∗
            ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) ∗
            ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 cur.length)) ⊢
            ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur := by
          unfold ProstSubCursorOwn ProstBufCursorOwn
          ipm enter as [hbp, hs0, hs8]
          ipm goal split; · exact ⟨hcur_le', hcur_drop⟩
          · ipm goal split; · exact ⟨hbp_b, hsp_b, hdp_b⟩
            · ipm frame!
        ipm have hcur_sub consuming [H13, H12, H11] by hpack
        ipm have [_, hbuf_fin] consuming hcur_sub by
          (prostSubCursorOwn_finish_ok bufPtrPtr slicePtr dataPtr bs rest0 cur len.toNat hr0_sub hr0_le hlen_le heq_lim)
        v5_ipm_apply (wp_cp_b27 ab curM (rest0.drop len.toNat) curPhys curSlots hab0 hmm (by omega) (by omega))
      · -- B26 false: cur.length < limit -> B31 -> B4 (k = 8, empty tail)
        have hne_lim : cur.length ≠ limit := by
          have h := ‹¬(BitVec.ofNat 64 cur.length == BitVec.ofNat 64 limit) = true›
          intro heq; exact h (by simp [heq])
        obtain ⟨hlin, e, hmm, hp_e, hs_e, hpa_e, hsa_e⟩ := loopU_err_of_eof protoPrefixStep_chainParamsPB_mergeField
          hdv0 hlen_le hle_lim hne_lim hloop_eq hinv
        prog_steps_block
        ipm enter
        v5_ipm_apply (wp_cp_b4_empty ab curM cur 8 (by decide) curPhys curSlots errP errS e
          hab0 hmm (by omega) (by omega) (by omega) (by omega) (hext.errFrom hlin (ab 0) _ curPhys curSlots))
        unfold ProstSubCursorOwn ProstBufCursorOwn
        ipm goal split; · exact ⟨hcur_le', hcur_drop⟩
        · ipm goal split; · exact ⟨hbp_b, hsp_b, hdp_b⟩
          · ipm frame!
    · -- B9 false: limit < cur.length -> B10 (decodeVarint for key)
      have hgt : limit < cur.length := by
        have h := ‹¬(BitVec.ofNat 64 cur.length).ule (BitVec.ofNat 64 limit) = true›
        simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hcur_lt64, Nat.mod_eq_of_lt hlim_lt64] at h
        omega
      have ⟨hdv_p, hdv_s⟩ := loopBudgetU_varint_le deps hgt hinv
      have hExtDv := hext.dv cur curPhys curSlots
        hcur_max (loopBudgetU_decode_varint_ok_or_lin hgt hinv)
      have hpack : (ptsToU64 bufPtrPtr .full slicePtr ∗
          ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) ∗
          ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 cur.length)) ⊢
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur := by
        unfold ProstSubCursorOwn ProstBufCursorOwn
        ipm enter as [hbp, hs0, hs8]
        ipm goal split; · exact ⟨hcur_le', hcur_drop⟩
        · ipm goal split; · exact ⟨hbp_b, hsp_b, hdp_b⟩
          · ipm frame!
      ipm enter
      ipm have hcur_sub consuming [H13, H12, H11] by hpack
      ipm exit
      prog_steps_block
      prog_ext_call! hExtDv => (r0, r1)
      rcases hdv_k : decodeVarint cur with edv | ⟨keyVal, rest⟩
      · -- decodeVarint error -> B7
        dsimp only
        have hdk_err : (decodeKey cur).toOption = none := by
          simp [decodeKey, hdv_k, Bind.bind, Except.bind, Except.toOption]
        obtain ⟨_, e, hmm, _, _, hpa_e, hsa_e⟩ := loopU_err_of_dk protoPrefixStep_chainParamsPB_mergeField
          hdv0 hlen_le hgt hdk_err hloop_eq hinv
        ipm enter as [hpost, ha48, hm]
        ipm have ⟨pa', sa', [hp', hbp, hsp, hd, herr, hh]⟩ from hyp hpost
        ipm have [hr0, hpa', hsa'] from hyp hp'
        ipm have herr1 consuming herr by (prostDecodeErrOwn_mono block r1 (by decide : 0 ≤ 1))
        subst hr0
        v5_ipm_do (prog_steps_block; prog_steps_block)
        v5_ipm_do prog_reclaim
        unfold cpPost; rw [hmm]; dsimp only
        ipm goal exists curM, r1, pa', sa'
        ipm goal split
        · exact ⟨rfl, by omega, by omega⟩
        · ipm frame!
      · -- decodeVarint ok (keyVal, rest) -> B11
        dsimp only
        have hlt_dv : rest.length < cur.length := decodeVarint_length_lt hdv_k
        ipm enter as [hpost, ha48, hm]
        ipm have [hp', hcur', hd, hh] from hyp hpost
        ipm have [hr0, hr1] from hyp hp'
        subst hr0; subst hr1
        ipm exit
        prog_steps_block; prog_steps_block
        prog_branch
        · -- B11 true: keyVal >>> 32 ≠ 0 -> B28 -> B4 (k = 4, tail = leBytes64 r1)
          have hhi : r1 >>> 32 ≠ 0#64 := by simpa using ‹(r1 >>> 32#64 != 0#64) = true›
          have hdk_err := decodeKey_err_of_hi32 hdv_k hhi
          obtain ⟨hlin, e, hmm, hp_e, hs_e, hpa_e, hsa_e⟩ := loopU_err_of_dk protoPrefixStep_chainParamsPB_mergeField
            hdv0 hlen_le hgt hdk_err hloop_eq hinv
          prog_alloca_split (ab 0) into [8, 8, 32]
          prog_steps_block
          ipm enter
          v5_ipm_apply (wp_cp_b4 ab curM rest 4 (by decide) 8 (leBytes64 r1) (by simp) (by decide)
            curPhys curSlots errP errS e hab0 hmm (by omega) (by omega) (by omega) (by omega)
            (hext.errFrom hlin (ab 0) _ curPhys curSlots))
        · -- B11 false: keyVal >>> 32 = 0 -> B12
          have hhi : r1 >>> 32 = 0#64 := by simpa using ‹¬(r1 >>> 32#64 != 0#64) = true›
          prog_steps_block
          prog_branch
          · -- B12 true: (r1 &&& 7) ≥ 6 -> B29 -> B4 (k = 3, tail = leBytes64 (r1 &&& 7))
            have hnot_lt : ¬ (r1 &&& 7#64).toNat < 6 := by
              have h := ‹(6#64 : BitVec 64).ule (r1 &&& 7#64) = true›
              simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat] at h
              omega
            have hdk_err := decodeKey_err_of_wt_ge6 hdv_k hhi hnot_lt
            obtain ⟨hlin, e, hmm, hp_e, hs_e, hpa_e, hsa_e⟩ := loopU_err_of_dk protoPrefixStep_chainParamsPB_mergeField
              hdv0 hlen_le hgt hdk_err hloop_eq hinv
            prog_alloca_split (ab 0) into [8, 8, 32]
            prog_steps_block
            ipm enter
            v5_ipm_apply (wp_cp_b4 ab curM rest 3 (by decide) 8 (leBytes64 (r1 &&& 7#64)) (by simp) (by decide)
              curPhys curSlots errP errS e hab0 hmm (by omega) (by omega) (by omega) (by omega)
              (hext.errFrom hlin (ab 0) _ curPhys curSlots))
          · -- B12 false: (r1 &&& 7) < 6 -> B13
            have hwt_lt : (r1 &&& 7#64).toNat < 6 := by
              have h := ‹¬(6#64 : BitVec 64).ule (r1 &&& 7#64) = true›
              simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat] at h
              omega
            prog_steps_block
            prog_branch
            · -- B13 true: tag == 0 -> B30 -> B4 (k = 5, empty tail)
              have ht0 : r1.truncate 32 >>> 3 = 0#32 := by
                simpa using ‹(BitVec.truncate 32 r1 >>> 3#32 == 0#32) = true›
              have hdk_err := decodeKey_err_of_zero_tag hdv_k hhi hwt_lt ht0
              obtain ⟨hlin, e, hmm, hp_e, hs_e, hpa_e, hsa_e⟩ := loopU_err_of_dk protoPrefixStep_chainParamsPB_mergeField
                hdv0 hlen_le hgt hdk_err hloop_eq hinv
              prog_steps_block
              ipm enter
              v5_ipm_apply (wp_cp_b4_empty ab curM rest 5 (by decide) curPhys curSlots errP errS e
                hab0 hmm (by omega) (by omega) (by omega) (by omega)
                (hext.errFrom hlin (ab 0) _ curPhys curSlots))
            · -- B13 false: tag ≠ 0 -> B14 (tag == 1 ? B20 : B15)
              have htnz : r1.truncate 32 >>> 3 ≠ 0#32 := by
                simpa using ‹¬(BitVec.truncate 32 r1 >>> 3#32 == 0#32) = true›
              obtain ⟨wt_f, hwt_tr, hwt_eq0, _, hdk⟩ := decodeKey_ok_of_checks hdv_k hhi hwt_lt htnz
              set tag := r1.truncate 32 >>> 3
              have hih_wrap : ∀ (nextM : ChainParamsPB) (rest' : List (BitVec 8)),
                  rest'.length < cur.length →
                  mergeLoopBin ChainParamsPB.mergeField (rest0.length - limit) msg rest0 limit 98 =
                    mergeLoopBin ChainParamsPB.mergeField (rest'.length - limit) nextM rest' limit 98 →
                  LoopBudgetU mode ChainParamsPB.mergeField chainParamsStepCanon
                    deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail
                    () msg bs 99 () nextM rest' limit 98 curPhys curSlots →
                  (ptsToUninit (ab 0) 48 ∗ ChainParamsPBOwn block msgPtr .full nextM ∗
                    ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest' ∗
                    ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
                  (cpMidCtx (onExit := onExit) (ext := ext) (heap := heap) (block := block) (cfg := cfg) (wt := .lengthDelimited) (msgPtr := msgPtr) (bufPtrPtr := bufPtrPtr)
                    (slicePtr := slicePtr) (dataPtr := dataPtr) (dq := dq) (msg := msg) (bs := bs)
                    (paMin := paMin) (saMin := saMin) ab).wpBlk 9
                    [.int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 limit)] := by
                intro nextM rest' hlt' hloop' hinv'
                refine Entails.trans ?_ (ih (cur.length - 1) _ (by omega))
                dsimp only [Inv]
                ipm enter
                ipm goal exists nextM, rest', curPhys, curSlots
                ipm goal split
                · exact ⟨rfl, by omega, by omega, hloop', hinv'⟩
                · ipm frame!
              prog_steps_block
              prog_branch
              · -- tag = 1 -> B20
                have ht1 : tag = 1#32 := by simpa using ‹(BitVec.truncate 32 r1 >>> 3#32 == 1#32) = true›
                ipm enter
                v5_ipm_apply (wp_cp_u32_arm ab deps herrP herrS hext hbs_max hab0 hpaMin hsaMin hdv0 hlen_le hcur_le hgt
                  hdk hwt_eq0 hloop_eq hinv (Or.inl ⟨rfl, ht1⟩) hih_wrap)
              · -- tag ≠ 1 -> B15 (tag != 2 ? B8 : B16)
                have ht1_ne : tag ≠ 1#32 := by simpa using ‹¬(BitVec.truncate 32 r1 >>> 3#32 == 1#32) = true›
                prog_steps_block
                prog_branch
                · -- tag ≠ 2 -> B8 (skipField)
                  have ht2_ne : tag ≠ 2#32 := by simpa using ‹(BitVec.truncate 32 r1 >>> 3#32 != 2#32) = true›
                  have hsc_none : chainParamsStepCanon () curM tag wt_f rest = none := by
                    simp [chainParamsStepCanon, beq_eq_false_iff_ne.mpr ht1_ne, beq_eq_false_iff_ne.mpr ht2_ne]
                  have hlin : mode = .linear := loopU_step_not_canon hgt hdk hsc_none hinv
                  obtain ⟨hstep_p, hstep_s⟩ := loopBudgetU_has_step_lin hgt hlin hinv
                  have hExtSk := hext.skip hlin wt_f tag rest curPhys curSlots (by omega)
                  prog_steps_block
                  prog_ext_call! hExtSk => rSk
                  · refine ⟨rfl, hwt_tr.symm, ?_, by decide, by decide, by omega, by omega⟩
                    apply BitVec.eq_of_toNat_eq
                    simp only [tag, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
                    have hlt32 : r1.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
                    have hsh : (r1.toNat % 2 ^ 32) >>> 3 < 2 ^ 32 :=
                      Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hlt32
                    rw [Nat.mod_eq_of_lt (by omega : (r1.toNat % 2 ^ 32) >>> 3 < 2 ^ 64),
                      Nat.mod_eq_of_lt hsh]
                  · rcases hsk_res : skipField wt_f tag rest 98 with esk | rest'
                    · dsimp only
                      have hef : ChainParamsPB.mergeField curM tag wt_f rest 98 = .error esk := by
                        simp [ChainParamsPB.mergeField, beq_eq_false_iff_ne.mpr ht1_ne, beq_eq_false_iff_ne.mpr ht2_ne,
                          Bind.bind, Except.bind, hsk_res]
                      obtain ⟨_, e, hmm, hp_f, hs_f⟩ := loopU_err_of_field protoPrefixStep_chainParamsPB_mergeField
                        hdv0 hlen_le hgt hdk hef hloop_eq hinv
                      ipm enter as [hpost, ha48, hm]
                      ipm have ⟨pa', sa', [hp', hbp, hsp, hd, herr, hh]⟩ from hyp hpost
                      ipm have [hpa', hsa'] from hyp hp'
                      ipm have [hne_p, herr] consuming herr by (cp_err_ptr_ne_zero block rSk 0)
                      ipm have [hne0, _] from hyp hne_p
                      ipm have herr1 consuming herr by (prostDecodeErrOwn_mono block rSk (by decide : 0 ≤ 1))
                      ipm exit
                      prog_steps_block
                      prog_branch
                      prog_steps_block
                      prog_reclaim
                      unfold cpPost; rw [hmm]; dsimp only
                      ipm enter
                      ipm goal exists curM, rSk, pa', sa'
                      ipm goal split
                      · exact ⟨rfl, by omega, by omega⟩
                      · ipm frame!
                    · dsimp only
                      have hmf_ok : ChainParamsPB.mergeField curM tag wt_f rest 98 = .ok (curM, rest') := by
                        simp [ChainParamsPB.mergeField, beq_eq_false_iff_ne.mpr ht1_ne, beq_eq_false_iff_ne.mpr ht2_ne,
                          Bind.bind, Except.bind, hsk_res]
                      have hle_sk : rest'.length ≤ rest.length :=
                        (protoPrefixStep_chainParamsPB_mergeField curM tag wt_f 98).length_le hmf_ok
                      obtain ⟨hloop', hinv'⟩ := loopU_ok_of_field protoPrefixStep_chainParamsPB_mergeField
                        hgt hdk hmf_ok (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
                        (fun h => by cases hlin.symm.trans h)
                        (Nat.le_refl _) (Nat.le_refl _) hloop_eq hinv
                      ipm enter as [hpost, ha48, hm]
                      ipm have [hp', hcur', hd, hh] from hyp hpost
                      ipm have [hr0, _] from hyp hp'
                      subst hr0
                      ipm exit
                      prog_pure_n 4
                      prog_steps 2
                      ipm enter
                      v5_ipm_apply (hih_wrap curM rest' (by omega) hloop' hinv')
                · -- tag = 2 -> B16
                  have ht2 : tag = 2#32 := by simpa using ‹¬(BitVec.truncate 32 r1 >>> 3#32 != 2#32) = true›
                  ipm enter
                  v5_ipm_apply (wp_cp_u32_arm ab deps herrP herrS hext hbs_max hab0 hpaMin hsaMin hdv0 hlen_le hcur_le hgt
                    hdk hwt_eq0 hloop_eq hinv (Or.inr ⟨rfl, ht2⟩) hih_wrap)
  intro fuel curM cur curPhys curSlots hfuel hcur_le hloop_eq hinv
  refine Entails.trans ?_ (hLoop fuel _)
  dsimp only [Inv]
  ipm enter
  ipm goal exists curM, cur, curPhys, curSlots
  ipm goal split
  · exact ⟨rfl, hfuel, hcur_le, hloop_eq, hinv⟩
  · ipm frame!

private theorem wp_cp_core
    {pl : LinkPlacement} {ctx : SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    {errP errS : Nat}
    (herrP : errP = prostErrStepPhys) (herrS : errS = prostErrStepSlots)
    (hext : CpExtCalls ext mode heap block bufPtrPtr slicePtr dataPtr dq bs
      deps.varintPhys deps.varintSlots deps.skipPhys deps.skipSlots errP errS deps.maxWireLen)
    {physAvail slotsAvail : Nat}
    (wtVal : BitVec 64) (hwt : wtVal.truncate 8 = wt.toU32.truncate 8)
    (hbs_max : bs.length ≤ deps.maxWireLen) (hbs_lt64 : bs.length < 2 ^ 64)
    (hcan : mode = .canon → (mergeMsgCanon ChainParamsPB.mergeField chainParamsStepCanon wt () msg bs 99).isSome = true)
    (hneedP : msgPhysNeedU mode ChainParamsPB.mergeField chainParamsStepCanon deps.stepPhys deps.errPhys 1 wt () msg bs 99 ≤ physAvail)
    (hneedS : msgSlotsNeedU mode ChainParamsPB.mergeField chainParamsStepCanon deps.stepSlots deps.errSlots 1 wt () msg bs 99 ≤ slotsAvail)
    (hpaMin : paMin = physAvail - msgPhysNeedU mode ChainParamsPB.mergeField chainParamsStepCanon
      deps.stepPhys deps.errPhys 1 wt () msg bs 99)
    (hsaMin : saMin = slotsAvail - msgSlotsNeedU mode ChainParamsPB.mergeField chainParamsStepCanon
      deps.stepSlots deps.errSlots 1 wt () msg bs 99) :
    (ChainParamsPBOwn block msgPtr .full msg ∗ ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
      ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail) ⊢
    wpProgCall arm64V4Arch .erased cpProg ext cfg (fun o _ => onExit o) 7 0
      [.int .w64 wtVal, .int .w64 msgPtr, .int .w64 bufPtrPtr]
      (cpPost heap block wt msgPtr bufPtrPtr slicePtr dataPtr dq msg bs paMin saMin) := by
  have herrB := deps.errPhys_bounds
  have herrSB := deps.errSlots_bounds
  prog_inline
  intro ab _
  have halloc_eq : midAllocaRes AtomSep.IPM.instIpmLogicAtomSep spqrMergeChainParams_l2.allocas ab =
      (⌜(ab 0).toNat + 48 ≤ 2 ^ 64 ∧ True⌝ ∗ ptsToUninit (ab 0) 48) := by
    change (⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 48 ∗ emp) = _
    simp [AtomSep.sepConj_emp]
  conv_lhs => rw [halloc_eq]
  ipm enter as [[hm, hbuf, hd, hh], hab_p, ha48]
  ipm have [hab0, _] from hyp hab_p
  ipm exit
  prog_steps_block
  prog_branch
  · -- wt ≠ .lengthDelimited -> B5 -> B6 (k = 6, tail len = 2)
    have hne_ld : wt ≠ .lengthDelimited := by
      have h := ‹(BitVec.truncate 32 wtVal &&& 255#32 != 2#32) = true›
      intro heq; exact (by simpa using h : (wtVal.truncate 32 &&& 0xff#32) ≠ 2#32) ((cp_wt_eq_ld hwt).mpr heq)
    have hlin : mode = .linear := entry_err_wt_is_linear (depth' := 98) hne_ld hcan
    have hnone : mergeMessageBin ChainParamsPB.mergeField wt msg bs 98 = none := by
      simp [mergeMessageBin, hne_ld]
    obtain ⟨e, hmm⟩ := mergeMessage_of_bin_none protoPrefixStep_chainParamsPB_mergeField hnone
    have hneedP_lin : 2 * deps.errPhys ≤ physAvail := by
      simp only [msgPhysNeedU, hlin, mergePhysNeed, hmm] at hneedP; omega
    have hneedS_lin : 2 * deps.errSlots ≤ slotsAvail := by
      simp only [msgSlotsNeedU, hlin, mergeSlotsNeed, mergePhysNeed, hmm] at hneedS; omega
    have hpa_e : paMin ≤ physAvail - prostErrStepPhys := by
      rw [hpaMin]; simp only [msgPhysNeedU, hlin, mergePhysNeed, hmm]; omega
    have hsa_e : saMin ≤ slotsAvail - prostErrStepSlots := by
      rw [hsaMin]; simp only [msgSlotsNeedU, hlin, mergeSlotsNeed, mergePhysNeed, hmm]; omega
    prog_alloca_split (ab 0) into [8, 2, 38]
    prog_steps_block
    ipm enter as [ha8, ha2, _, [[[hm, hbuf], hd], hh], ha38]
    ipm have hsub consuming hbuf by (prostSubCursorOwn_init bufPtrPtr slicePtr dataPtr bs)
    let tailBs := ProofLib.V4.Val.encodeLE .w16
      (.int .w16 (ProofLib.V4.bvInsertBits 8 8 (BitVec.zeroExtend 16 (BitVec.truncate 8 wtVal)) 2#16))
    have htail_len : tailBs.length = 2 := rfl
    ipm have hinit consuming [ha8, ha2] by (cp_ptsTo_u64_append (ab 0) (0x8000000000000000#64 + BitVec.ofNat 64 6) tailBs (by omega))
    v5_ipm_apply (wp_cp_b6 ab msg bs 6 (by decide) 2 tailBs htail_len (by decide) physAvail slotsAvail errP errS e
      hab0 hmm (by omega) (by omega) (by omega) (by omega) (hext.errFrom hlin (ab 0) _ physAvail slotsAvail))
  · -- wt = .lengthDelimited -> B1 -> decodeVarint -> B2 -> B9/B3
    have hwt_ld : wt = .lengthDelimited :=
      (cp_wt_eq_ld hwt).mp (by simpa using ‹¬(BitVec.truncate 32 wtVal &&& 255#32 != 2#32) = true›)
    subst hwt_ld
    have ⟨hdv_p, hdv_s⟩ := need_ge_varint_u deps (by decide : 1 ≤ 1) hneedP hneedS
    have hExtDv := hext.dv bs physAvail slotsAvail
      hbs_max (entry_dv_ok_or_lin (depth' := 98) hcan)
    ipm enter as [_, [[[hm, hbuf], hd], hh], ha48]
    ipm have hsub consuming hbuf by (prostSubCursorOwn_init bufPtrPtr slicePtr dataPtr bs)
    ipm exit
    prog_steps_block
    prog_ext_call! hExtDv => (r0, r1)
    rcases hdv0 : decodeVarint bs with edv | ⟨len, rest0⟩
    · -- decodeVarint error -> B7
      dsimp only
      have hlin : mode = .linear := entry_err_dv_is_linear (depth' := 98) hdv0 hcan
      have hnone : mergeMessageBin ChainParamsPB.mergeField .lengthDelimited msg bs 98 = none := by
        simp [mergeMessageBin, hdv0, Except.toOption]
      obtain ⟨e, hmm⟩ := mergeMessage_of_bin_none protoPrefixStep_chainParamsPB_mergeField hnone
      have hpa_d : paMin ≤ physAvail - deps.varintPhys := by
        rw [hpaMin]; simp only [msgPhysNeedU, hlin, mergePhysNeed, hmm]; omega
      have hsa_d : saMin ≤ slotsAvail - deps.varintSlots := by
        rw [hsaMin]; simp only [msgSlotsNeedU, hlin, mergeSlotsNeed, mergePhysNeed, hmm]; omega
      ipm enter as [hpost, hm, ha48]
      ipm have ⟨pa', sa', [hp', hbp, hsp, hd, herr, hh]⟩ from hyp hpost
      ipm have [hr0, hpa', hsa'] from hyp hp'
      ipm have herr1 consuming herr by (prostDecodeErrOwn_mono block r1 (by decide : 0 ≤ 1))
      subst hr0
      v5_ipm_do (prog_steps_block; prog_steps_block)
      v5_ipm_do prog_reclaim
      unfold cpPost; rw [hmm]; dsimp only
      ipm goal exists msg, r1, pa', sa'
      ipm goal split
      · exact ⟨rfl, by omega, by omega⟩
      · ipm frame!
    · -- decodeVarint ok (len, rest0) -> B2
      dsimp only
      have ⟨hlt0, hr0_sub⟩ := decodeVarint_suffix hdv0
      have hr0_lt64 : rest0.length < 2 ^ 64 := by omega
      ipm enter as [hpost, hm, ha48]
      ipm have [hp', hcur0, hd, hh] from hyp hpost
      ipm have [hr0, hr1] from hyp hp'
      subst hr0; subst hr1
      unfold ProstSubCursorOwn ProstBufCursorOwn
      ipm have [hp_sub, hp_buf, hbp, hs0, hs8] from hyp hcur0
      ipm have [hr0_le, hr0_sub'] from hyp hp_sub
      ipm have [hbp_b, hsp_b, hdp_b] from hyp hp_buf
      ipm exit
      prog_steps_block; prog_steps_block
      prog_branch
      · -- len ≤ rest0.length -> B9 (main loop!)
        have hlen_le : r1.toNat ≤ rest0.length := by
          have h := ‹(r1).ule (BitVec.ofNat 64 rest0.length) = true›
          simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr0_lt64] at h
          exact h
        rw [sub_len_bv_u hr0_lt64 hlen_le]
        have hinv0 := loopBudgetU_init protoPrefixStep_chainParamsPB_mergeField hdv0 hlen_le hcan hneedP hneedS
        ipm enter
        v5_ipm_apply (wp_cp_loop ab deps herrP herrS hext rest0 r1 hbs_max hab0 hbs_lt64 hpaMin hsaMin
          hdv0 hr0_sub (Nat.le_of_lt hlt0) hlen_le
          rest0.length msg rest0 physAvail slotsAvail (Nat.le_refl _) (Nat.le_of_lt hlt0) rfl hinv0)
        unfold ProstSubCursorOwn ProstBufCursorOwn
        ipm goal split; · exact ⟨hr0_le, hr0_sub'⟩
        · ipm goal split; · exact ⟨hbp_b, hsp_b, hdp_b⟩
          · ipm frame!
      · -- rest0.length < len.toNat -> B3 -> B4 (k = 7, BufferUnderflow)
        have hlt_len : rest0.length < r1.toNat := by
          have h := ‹¬(r1).ule (BitVec.ofNat 64 rest0.length) = true›
          simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr0_lt64] at h
          omega
        have hlin : mode = .linear := entry_err_len_is_linear (depth' := 98) hdv0 hlt_len hcan
        have hnone : mergeMessageBin ChainParamsPB.mergeField .lengthDelimited msg bs 98 = none := by
          simp [mergeMessageBin, hdv0, Except.toOption, hlt_len]
        obtain ⟨e, hmm⟩ := mergeMessage_of_bin_none protoPrefixStep_chainParamsPB_mergeField hnone
        have hneedP_lin : 2 * deps.errPhys ≤ physAvail := by
          simp only [msgPhysNeedU, hlin, mergePhysNeed, hmm] at hneedP; omega
        have hneedS_lin : 2 * deps.errSlots ≤ slotsAvail := by
          simp only [msgSlotsNeedU, hlin, mergeSlotsNeed, mergePhysNeed, hmm] at hneedS; omega
        have hpa_e : paMin ≤ physAvail - prostErrStepPhys := by
          rw [hpaMin]; simp only [msgPhysNeedU, hlin, mergePhysNeed, hmm]; omega
        have hsa_e : saMin ≤ slotsAvail - prostErrStepSlots := by
          rw [hsaMin]; simp only [msgSlotsNeedU, hlin, mergeSlotsNeed, mergePhysNeed, hmm]; omega
        prog_steps_block
        ipm enter
        v5_ipm_apply (wp_cp_b4_empty ab msg rest0 7 (by decide) physAvail slotsAvail errP errS e
          hab0 hmm (by omega) (by omega) (by omega) (by omega) (hext.errFrom hlin (ab 0) _ physAvail slotsAvail))
        unfold ProstSubCursorOwn ProstBufCursorOwn
        ipm goal split; · exact ⟨hr0_le, hr0_sub'⟩
        · ipm goal split; · exact ⟨hbp_b, hsp_b, hdp_b⟩
          · ipm frame!

end CoreV5

/-! ### Public Atom Contracts -/

/-- Unified `ChainParams::merge` atom contract (`depth = 99`, `maxStack = 1`),
parametric over `mode : BudgetMode` (`.linear` on `MallocngIface` and `.canon` on `DeserHeap0`). -/
public theorem merge_chain_params_unified_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (msg : ChainParamsPB) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (wt : WireType)
    (hbs_max : bs.length ≤ deps.maxWireLen)
    (hcan : mode = .canon → (mergeMsgCanon ChainParamsPB.mergeField chainParamsStepCanon wt () msg bs 99).isSome = true)
    (hcode : ctx ⊢ CodeAtomLoaded mergeChainParamsAtom pl)
    (hven : AtomNoVeneers pl mergeChainParamsAtom.id chainParamsCallOffs) :
    AbiCallOk onExit (pl.atomAddr mergeChainParamsAtom.id) ctx
      (prostMessageMergeUnifiedSpec ChainParamsPBOwn ChainParamsPBOwn ChainParamsPB.mergeField
        heap block wt 99 1 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (msgPhysNeedU mode ChainParamsPB.mergeField chainParamsStepCanon deps.stepPhys deps.errPhys 1 wt () msg bs 99)
        (msgSlotsNeedU mode ChainParamsPB.mergeField chainParamsStepCanon deps.stepSlots deps.errSlots 1 wt () msg bs 99)
        (deps.stackNeedU 0 5136)) := by
  let paNeed := msgPhysNeedU mode ChainParamsPB.mergeField chainParamsStepCanon deps.stepPhys deps.errPhys 1 wt () msg bs 99
  let saNeed := msgSlotsNeedU mode ChainParamsPB.mergeField chainParamsStepCanon deps.stepSlots deps.errSlots 1 wt () msg bs 99
  have hLinked := cpProg_linked deps hcode hven
  refine abiCallOk_of_wpProgCall_gpr (sym := 7) (ccId := 0) (nArgs := 3) (nRets := 1) (tp := 0#64)
    hLinked rfl (Nat.le_refl _)
    (fun xs =>
      match xs with
      | [wtVal, x1, x2] =>
        ⌜wtVal.truncate 8 = wt.toU32.truncate 8 ∧ x1 = msgPtr ∧ x2 = bufPtrPtr ∧
          bs.length < 2 ^ 64 ∧ paNeed ≤ physAvail ∧ saNeed ≤ slotsAvail⌝ ∗
          ChainParamsPBOwn block msgPtr .full msg ∗
          ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
          ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (fun _ rs =>
      match rs with
      | [r0] => cpPost heap block wt msgPtr bufPtrPtr slicePtr dataPtr dq msg bs (physAvail - paNeed) (slotsAvail - saNeed) [.int .w64 r0]
      | _ => ⌜False⌝)
    (fun rb => by
      simp only [prostMessageMergeUnifiedSpec, ProofLib.Arm64.V5.aapcs64GprVals]
      ipm enter as [hp, hm, hbuf, hd, hh]
      ipm have [hwt, hx1, hx2, _, hbs62, hnp, hns] from hyp hp
      ipm goal split
      · exact ⟨hwt, hx1, hx2, by omega, hnp, hns⟩
      · ipm frame!)
    (fun rb rb' => by
      simp only [prostMessageMergeUnifiedSpec, cpPost, ProofLib.Arm64.V5.aapcs64GprVals]
      cases mergeMessage ChainParamsPB.mergeField wt msg bs 99
      · dsimp only
        ipm enter as [hpost]
        ipm have ⟨mErr, errPtr, pa, sa, [hp', hm, hbp, hsp, hd, herr, hh]⟩ from hyp hpost
        ipm have [hret, hpa, hsa] from hyp hp'
        have hr0 : rb'.x0 = errPtr := by simpa using hret
        subst hr0
        ipm goal exists mErr, pa, sa
        ipm goal split; · exact ⟨hpa, hsa⟩
        · ipm frame!
      · dsimp only
        ipm enter as [hpost]
        ipm have ⟨pa, sa, [hp', hm, hbuf, hd, hh]⟩ from hyp hpost
        ipm have [hret, hpa, hsa] from hyp hp'
        have hr0 : rb'.x0 = 0#64 := by simpa using hret
        ipm goal exists pa, sa
        ipm goal split; · exact ⟨hr0, hpa, hsa⟩
        · ipm frame!)
    (fun xs hlen => by
      rcases xs with _ | ⟨wtVal, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hlen
      ipm enter as [_, hp, hm, hbuf, hd, hh]
      ipm have [hwt, hx1, hx2, hbs64, hnp, hns] from hyp hp
      subst x1; subst x2
      have hpost_mono : ∀ rets,
          cpPost heap block wt msgPtr bufPtrPtr slicePtr dataPtr dq msg bs (physAvail - paNeed) (slotsAvail - saNeed) rets ⊢
          ProofLib.Arm64.V4.Bridges.matchGprList 1 rets (fun rs =>
            match rs with
            | [r0] => cpPost heap block wt msgPtr bufPtrPtr slicePtr dataPtr dq msg bs (physAvail - paNeed) (slotsAvail - saNeed) [.int .w64 r0]
            | _ => ⌜False⌝) := by
        intro rets
        unfold cpPost
        cases mergeMessage ChainParamsPB.mergeField wt msg bs 99
        · dsimp only
          ipm enter as [hpost]
          ipm have ⟨mErr, errPtr, pa, sa, [hp', hm, hbp, hsp, hd, herr, hh]⟩ from hyp hpost
          ipm have [hret, hpa, hsa] from hyp hp'
          subst hret
          dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
          ipm goal exists mErr, errPtr, pa, sa
          ipm goal split; · exact ⟨rfl, hpa, hsa⟩
          · ipm frame!
        · dsimp only
          ipm enter as [hpost]
          ipm have ⟨pa, sa, [hp', hm, hbuf, hd, hh]⟩ from hyp hpost
          ipm have [hret, hpa, hsa] from hyp hp'
          subst hret
          dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
          ipm goal exists pa, sa
          ipm goal split; · exact ⟨rfl, hpa, hsa⟩
          · ipm frame!
      have hcore := wp_cp_core (ext := cpExt deps) (cfg := { tlsBase := 0#64 }) (msgPtr := msgPtr)
        deps rfl rfl (cpExt_calls deps bufPtrPtr slicePtr dataPtr dq bs) wtVal hwt hbs_max hbs64 hcan hnp hns rfl rfl
      have hmono : wpProgCall arm64V4Arch .erased cpProg (cpExt deps) { tlsBase := 0#64 } (fun o _ => onExit o) 7 0
          [.int .w64 wtVal, .int .w64 msgPtr, .int .w64 bufPtrPtr]
          (cpPost heap block wt msgPtr bufPtrPtr slicePtr dataPtr dq msg bs (physAvail - paNeed) (slotsAvail - saNeed)) ⊢
          wpProgCall arm64V4Arch .erased cpProg (cpExt deps) { tlsBase := 0#64 } (fun o _ => onExit o) 7 0
          (List.map (Val.int .w64) [wtVal, msgPtr, bufPtrPtr])
          (fun rets => ProofLib.Arm64.V4.Bridges.matchGprList 1 rets fun rs =>
            match rs with
            | [r0] => cpPost heap block wt msgPtr bufPtrPtr slicePtr dataPtr dq msg bs (physAvail - paNeed) (slotsAvail - saNeed) [.int .w64 r0]
            | _ => ⌜False⌝) :=
        ProofLib.Core.V5.wpProgCall_mono arm64V4Arch .erased cpProg (cpExt deps) { tlsBase := 0#64 } (fun o _ => onExit o) hpost_mono
      v5_ipm_apply (Entails.trans hcore hmono))

/-- Linear `ChainParams::merge` atom contract on `MallocngIface` (`depth = 99`, `maxStack = 1`). -/
public theorem merge_chain_params_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl}
    (deps : SpqrProtoCodecDeps onExit pl ctx m)
    (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (msg : ChainParamsPB) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (wt : WireType)
    (hbs_max : bs.length ≤ deps.maxWireLen)
    (hcode : ctx ⊢ CodeAtomLoaded mergeChainParamsAtom pl)
    (hven : AtomNoVeneers pl mergeChainParamsAtom.id chainParamsCallOffs) :
    AbiCallOk onExit (pl.atomAddr mergeChainParamsAtom.id) ctx
      (prostMessageMergeSpec ChainParamsPBOwn ChainParamsPB.mergeField
        m.Heap m.Block wt 99 1 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (mergePhysNeed ChainParamsPB.mergeField deps.stepPhys deps.errPhys 1 wt msg bs 99)
        (mergeSlotsNeed ChainParamsPB.mergeField deps.stepSlots deps.errSlots 1 wt msg bs 99)
        (deps.levelStackNeed 0)) := by
  have h := merge_chain_params_unified_atom_ok (spqrProtoCodecDepsToU deps)
    msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail wt hbs_max
    (fun h => nomatch h) hcode hven
  simpa [spqrProtoCodecDepsToU_stepPhys, spqrProtoCodecDepsToU_stepSlots,
    spqrProtoCodecDepsToU_errPhys, spqrProtoCodecDepsToU_errSlots,
    spqrProtoCodecDepsToU_stackNeedU, msgPhysNeedU, msgSlotsNeedU,
    mergeSlotsNeed, AutoArm64W1S3Base.prostMessageMergeUnifiedSpec_same] using h

end LibsignalBinary.Proofs.Spqr.ProtoMergeLeaf
