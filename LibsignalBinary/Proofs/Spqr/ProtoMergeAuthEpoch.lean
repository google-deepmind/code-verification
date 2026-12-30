/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import LibsignalBinary.Proofs.SpqrV1.Prost.MessageMerge.Append
import LibsignalBinary.Proofs.Wire.Prost
import GeneratedLean.VDec.SpqrV5MergeAuthDecomp

/-!
# SPQR v1.6.0 `Authenticator` `prost::encoding::message::merge` V5 Proof (`ProtoMergeAuthEpoch`)

Clean-room ProofLib V5 (`Arm64ProgLinked` + `wpProgCall` + `MidProg` + `ipm`) proof of unified
`merge_authenticator_unified_atom_ok` and legacy `merge_authenticator_atom_ok` for `Authenticator`
(`depth = 97`, `maxStack = 1`).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk AbiSpec SepProp SepPersistent Dfrac Entails emp ptsTo ptsToU64 ptsToUninit
  ptsToUninit_split length_leBytes64 sepConj_assoc sepConj_comm sepConj_emp emp_sepConj)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open ProofLib.V4 (AllocaId BlockId SymId Val wpBlockTerm)
open ProofLib.Arm64.V4 (Arm64EnvCtx FrameChunksAbLayout arm64V4Arch)
open ProofLib.Arm64.V4.Bridges (matchGprList mkV4GprSpec)
open ProofLib.Core.V5 (MidProg midAllocaRes progArch wpBlockTerm_loop_gen wpProgCall)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked aapcs64GprVals abiCallOk_of_wpProgCall_gpr
  arm64ProgLinked_add arm64ProgLinked_empty fnSpecAt_of_abiCallOk_gpr midAllocaRes_arm64_eq
  wpProgOps_call_ext_gpr0 wpProgOps_call_ext_gpr1 wpProgOps_call_ext_gpr1_bupd
  wpProgOps_call_ext_gpr2)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType DecodeErr decodeVarint decodeKey skipField mergeBytes mergeMessage
)
open CryptoVerification.SpqrV1.Prost.MessageMerge (
  mergeLoopBin protoPrefixStep_protoAuthenticator_mergeField
)
open LibsignalBinary.Proofs.Wire.Prost (ProstStackEntry)
open LibsignalBinary.Proofs.Spqr.Defs (
  ProtoAuthenticatorOwn SpqrByteVecOwn extProstDecodeErrorFromSym extProstDecodeErrorPushSym
)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (
  ProstBufCursorOwn ProstDecodeErrOwn ProstKindNonOwning prostMessageMergeSpec
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (
  mergeAuthenticatorAtom decodeVarintAtom skipFieldAtom bytesMergeAtom
  decodeVarint_suffix mergeBytes_suffix skipField_suffix
  ProstSubCursorOwn prostSubCursorOwn_init prostErrStepPhys prostErrStepSlots
  prostDecodeErrOwn_mono mergePhysNeed mergeSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (
  AtomNoVeneers veneerAt_of_all SpqrProtoCodecDeps
  prostSubCursorOwn_forget_slice prostSubCursorOwn_finish_ok
  prostErrFromUninitSpec prostErrPushWrapSpec subDecodeVarintSpec subSkipFieldSpec
)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (
  BudgetMode mergeMsgCanon msgPhysNeedU msgSlotsNeedU LoopBudgetU
  loopBudgetU_init loopBudgetU_has_step_lin loopBudgetU_decode_varint_ok_or_lin
  loopU_exit_ok loopU_err_of_eof loopU_err_of_dk loopU_err_of_field
  loopU_step_not_canon loopU_step_canon_info loopU_ok_of_field
  MaybeZeroCapByteVecOwn maybeZeroCapByteVec_to_spqrByteVecOwn AuthFlexOwn authFlexOwn_to_own
  prostMessageMergeUnifiedSpec subBytesMergeUnifiedSpec bytesCostP bytesCostS SpqrProtoCodecDepsU
  err_from_uninit_u_ok err_push_wrap_u_ok sub_decode_varint_u_ok sub_skip_field_u_ok
  sub_bytes_merge_u_ok
)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (
  spqrProtoCodecDepsToU stackNeedU_varint_le stackNeedU_bytes_le
  need_ge_varint_u loopBudgetU_varint_le entry_dv_ok_or_lin authStepCanon
)
open LibsignalBinary.Generated.Spqr (cst8_off48Atom)
open GeneratedLean.VDec.SpqrV5MergeAuthDecomp (
  spqrMergeAuth_ccTable spqrMergeAuth_hints spqrMergeAuth_l2 spqrMergeAuth_lowerSoundWith
)

@[expose] public def authenticatorCallOffs : List Nat := [0x2c, 0x6c, 0x94, 0xb0, 0xec, 0x104, 0x1b4]

/-! ### V5 Program, Symbol Table, & Callee Specs -/

private def authSymId : SymId := 8

private def authProg : MidProg :=
  MidProg.add MidProg.empty authSymId
    { fn := spqrMergeAuth_l2
      cc := 0
      abPred := FrameChunksAbLayout spqrMergeAuth_hints.frameSize spqrMergeAuth_hints.chunks }

private def authSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr decodeVarintAtom.id
  | 1 => pl.symAddr extProstDecodeErrorFromSym
  | 2 => pl.atomAddr skipFieldAtom.id
  | 3 => pl.atomAddr bytesMergeAtom.id
  | 4 => pl.atomAddr { unit := "spqr", idx := 351 }
  | 5 => pl.atomAddr { unit := "spqr", idx := 352 }
  | 6 => pl.atomAddr cst8_off48Atom.id
  | 7 => pl.symAddr extProstDecodeErrorPushSym
  | _ => pl.atomAddr mergeAuthenticatorAtom.id

private theorem auth_atomVeneersLoaded {pl : LinkPlacement}
    (hven : AtomNoVeneers pl mergeAuthenticatorAtom.id authenticatorCallOffs) :
    emp ⊢ AtomSep.ABI.V2.AtomVeneersLoaded mergeAuthenticatorAtom pl := by
  refine AtomSep.ABI.V2.atomVeneersLoaded_of_relocs fun r hr hk => ?_
  have hmem : r.offset ∈ authenticatorCallOffs := by
    rcases hk with hk | hk <;> (revert r hr hk; decide)
  exact veneerAt_of_all hven hmem

private theorem authProg_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {ext : Arm64EnvCtx} {mcs : Nat}
    (hSym : ext.symAddr = authSymAddr pl)
    (hConvs : ext.callConvs = spqrMergeAuth_ccTable)
    (hExt : Arm64ExtSound onExit ctx ext (fun s => if s == authSymId then 96 + mcs else mcs) .sysv)
    (hcode : ctx ⊢ CodeAtomLoaded mergeAuthenticatorAtom pl)
    (hven : AtomNoVeneers pl mergeAuthenticatorAtom.id authenticatorCallOffs) :
    Arm64ProgLinked onExit ctx authProg ext
      (fun s => if s == authSymId then 96 + mcs else mcs) .sysv := by
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt)
    (by rw [hConvs]; rfl) fun envCtx hES _hEI hEC hCalls => ?_
  have hVenCtx : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded mergeAuthenticatorAtom pl := by
    ipm enter; v5_ipm_apply (auth_atomVeneersLoaded hven)
  have hlo := spqrMergeAuth_lowerSoundWith onExit pl ctx envCtx mcs (fun _ => mcs)
    hcode hVenCtx (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      have hsym_eq : envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend ∧
          pl.isUndefWeakTarget desc.target = false ∧ (desc.sym == authSymId) = false ∧
          desc.flavor = .sysv := by
        rw [hES, hSym]
        simp only [spqrMergeAuth_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨by simp [authSymAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rfl,
            rfl, rfl, rfl⟩
      refine ⟨hsym_eq.2.1, ?_⟩
      rw [← hsym_eq.1, hES]
      have hstack : (if desc.sym == authSymId then 96 + mcs else mcs) = mcs := by
        simp [hsym_eq.2.2.1]
      exact hCalls desc.sym desc.ccId calleeCc sig spec (by rw [hConvs]; exact hcc)
        (by rw [hstack, ← hsym_eq.2.2.2]; exact hsig) hcall)
    (fun desc hmem => by
      rw [hES, hSym]
      simp only [spqrMergeAuth_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl <;>
        · simp [authSymAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rfl)
  simpa [authSymAddr, authSymId, spqrMergeAuth_hints, hSym] using hlo

private def authPostVal (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (msg : ProtoAuthenticator) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed : Nat) : List (BitVec 64) → SepProp
  | [r0] =>
    match mergeMessage ProtoAuthenticator.mergeField wt msg bs 97 with
    | .ok (m', bs') =>
      ∃ₛ pa sa, ⌜r0 = 0#64 ∧ physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
        ProtoAuthenticatorOwn block msgPtr .full m' ∗
        ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
        ptsTo dataPtr dq bs ∗ heap pa sa
    | .error _ =>
      ∃ₛ mErr pa sa, ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
        ProtoAuthenticatorOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block r0 1 ∗ heap pa sa
  | _ => ⌜False⌝

private def dvV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs cur : List (BitVec 8))
    (pa sa vp vs : Nat) : ProofLib.V4.V4CallSpec SepProp :=
  mkV4GprSpec 1 1 2
    (fun xs => match xs with
      | [x0] => ⌜x0 = bufPtrPtr ∧ vp ≤ pa ∧ vs ≤ sa⌝ ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap pa sa
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0, r1] =>
        match decodeVarint cur with
        | .ok (val, rest) =>
          ⌜r0 = 0#64 ∧ r1 = val⌝ ∗
            ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap pa sa
        | .error _ =>
          ∃ₛ pa' sa', ⌜r0 = 1#64 ∧ pa - vp ≤ pa' ∧ sa - vs ≤ sa'⌝ ∗
            ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
            ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block r1 0 ∗ heap pa' sa'
      | _ => ⌜False⌝)

private def errFromV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (kindPtr : BitVec 64) (init : List (BitVec 8)) (pa sa : Nat) :
    ProofLib.V4.V4CallSpec SepProp :=
  mkV4GprSpec 2 1 1
    (fun xs => match xs with
      | [x0] => ⌜x0 = kindPtr ∧ kindPtr.toNat + 48 ≤ 2 ^ 64 ∧ init.length ≤ 48 ∧
          ProstKindNonOwning init ∧ prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa⌝ ∗
          ptsTo kindPtr .full init ∗ ptsToUninit (kindPtr + BitVec.ofNat 64 init.length) (48 - init.length) ∗
          heap pa sa
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [ret] => ptsToUninit kindPtr 48 ∗ ProstDecodeErrOwn block ret 0 ∗
          heap (pa - prostErrStepPhys) (sa - prostErrStepSlots)
      | _ => ⌜False⌝)

private def skipV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (wt_f : WireType) (tag : BitVec 32) (bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (bs rest : List (BitVec 8)) (pa sa sp ss : Nat) :
    ProofLib.V4.V4CallSpec SepProp :=
  mkV4GprSpec 3 4 1
    (fun xs => match xs with
      | [x0, x1, x2, x3] =>
        ⌜x0.truncate 8 = wt_f.toU32.truncate 8 ∧ x1.truncate 32 = tag ∧
          x2 = bufPtrPtr ∧ x3.truncate 32 = 96#32 ∧ sp ≤ pa ∧ ss ≤ sa⌝ ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap pa sa
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [ret] =>
        match skipField wt_f tag rest 96 with
        | .ok rest' => ⌜ret = 0#64⌝ ∗ ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest' ∗
            ptsTo dataPtr dq bs ∗ heap pa sa
        | .error _ =>
          ∃ₛ pa' sa', ⌜pa - sp ≤ pa' ∧ sa - ss ≤ sa'⌝ ∗
            ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
            ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block ret 0 ∗ heap pa' sa'
      | _ => ⌜False⌝)

private def bytesV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (fresh : Bool) (wt_f : WireType) (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs rest : List (BitVec 8)) (pa sa cp cs : Nat) :
    ProofLib.V4.V4CallSpec SepProp :=
  mkV4GprSpec 4 3 1
    (fun xs => match xs with
      | [x0, x1, x2] =>
        ⌜x0.truncate 8 = wt_f.toU32.truncate 8 ∧ x1 = vecPtr ∧ x2 = bufPtrPtr ∧
          rest.length < 2 ^ 62 ∧ cp ≤ pa ∧ cs ≤ sa⌝ ∗
          MaybeZeroCapByteVecOwn fresh block vecPtr oldBs ∗
          ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap pa sa
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [ret] =>
        match mergeBytes wt_f rest with
        | .ok (newBs, rest') =>
          ∃ₛ pa' sa', ⌜ret = 0#64 ∧ pa - cp ≤ pa' ∧ sa - cs ≤ sa'⌝ ∗
            SpqrByteVecOwn block vecPtr .full newBs ∗
            ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest' ∗ ptsTo dataPtr dq bs ∗ heap pa' sa'
        | .error _ =>
          ∃ₛ pa' sa', ⌜pa - cp ≤ pa' ∧ sa - cs ≤ sa'⌝ ∗
            SpqrByteVecOwn block vecPtr .full oldBs ∗
            ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
            ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block ret 0 ∗ heap pa' sa'
      | _ => ⌜False⌝)

private def errPushV4Spec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr boxPtr : BitVec 64) (entry : ProstStackEntry) (pa sa : Nat) :
    ProofLib.V4.V4CallSpec SepProp :=
  mkV4GprSpec 5 5 0
    (fun xs => match xs with
      | [x0, x1, x2, x3, x4] =>
        ⌜x0 = selfPtr ∧ x1 = entry.msgPtr ∧ x2 = entry.msgLen ∧
          x3 = entry.fieldPtr ∧ x4 = entry.fieldLen ∧
          prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa⌝ ∗
          ptsToU64 selfPtr .full boxPtr ∗ ProstDecodeErrOwn block boxPtr 0 ∗ heap pa sa
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [] =>
        ∃ₛ pa' sa', ⌜pa - prostErrStepPhys ≤ pa' ∧ sa - prostErrStepSlots ≤ sa'⌝ ∗
          ptsTo selfPtr .full (leBytes64 boxPtr) ∗ ProstDecodeErrOwn block boxPtr 1 ∗ heap pa' sa'
      | _ => ⌜False⌝)

private def authExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block) : Arm64EnvCtx where
  symAddr := authSymAddr pl
  callConvs := spqrMergeAuth_ccTable
  calls := fun s ccId spec =>
    (s = 0 ∧ ccId = 1 ∧ ∃ bufPtrPtr slicePtr dataPtr dq bs cur pa sa,
      cur.length ≤ deps.maxWireLen ∧ (mode = .linear ∨ ∃ v r, decodeVarint cur = .ok (v, r)) ∧
      spec = dvV4Spec heap block bufPtrPtr slicePtr dataPtr dq bs cur pa sa
        deps.varintPhys deps.varintSlots) ∨
    (s = 1 ∧ ccId = 2 ∧ mode = .linear ∧ ∃ kindPtr init pa sa,
      spec = errFromV4Spec heap block kindPtr init pa sa) ∨
    (s = 2 ∧ ccId = 3 ∧ mode = .linear ∧ ∃ wt_f tag bufPtrPtr slicePtr dataPtr dq bs rest pa sa,
      rest.length ≤ deps.maxWireLen ∧
      spec = skipV4Spec heap block wt_f tag bufPtrPtr slicePtr dataPtr dq bs rest pa sa
        deps.skipPhys deps.skipSlots) ∨
    (s = 3 ∧ ccId = 4 ∧ ∃ fresh wt_f vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs rest pa sa,
      rest.length ≤ deps.maxWireLen ∧
      (mode = .canon → fresh = true ∧ ∃ newBs cur', mergeBytes wt_f rest = .ok (newBs, cur')) ∧
      spec = bytesV4Spec heap block fresh wt_f vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs rest
        pa sa (bytesCostP mode deps.bytesPhys wt_f rest) (bytesCostS mode deps.bytesSlots wt_f rest)) ∨
    (s = 7 ∧ ccId = 5 ∧ mode = .linear ∧ ∃ selfPtr boxPtr entry pa sa,
      spec = errPushV4Spec heap block selfPtr boxPtr entry pa sa)
  callsInd := fun _ _ _ => False

private abbrev authMcs {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block) : Nat :=
  deps.stackNeedU 0 5360 - 96

private theorem authExtSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block) :
    Arm64ExtSound onExit ctx (authExt deps)
      (fun s => if s == authSymId then 96 + authMcs deps else authMcs deps) .sysv := by
  intro s ccId cc sig spec hcall hcc hsig
  have hstk := deps.baseCalleeStack_bounds
  rcases hcall with
    ⟨rfl, rfl, bufPtrPtr, slicePtr, dataPtr, dq, bs, cur, pa, sa, hmax, hok, rfl⟩ |
    ⟨rfl, rfl, hlin, kindPtr, init, pa, sa, rfl⟩ |
    ⟨rfl, rfl, hlin, wt_f, tag, bufPtrPtr, slicePtr, dataPtr, dq, bs, rest, pa, sa, hmax, rfl⟩ |
    ⟨rfl, rfl, fresh, wt_f, vecPtr, bufPtrPtr, slicePtr, dataPtr, dq, oldBs, bs, rest, pa, sa, hmax, hcan, rfl⟩ |
    ⟨rfl, rfl, hlin, selfPtr, boxPtr, entry, pa, sa, rfl⟩
  · -- sym 0: decodeVarint
    have hcc' : cc = ProofLib.Arm64.V4.aapcs64CallConv 1 2 0 0 false := Option.some.inj (hcc.symm.trans rfl)
    subst hcc'
    have hsig' : sig = AtomSep.ABI.V2.CallSig.c 1 2 (authMcs deps) .sysv := Option.some.inj (hsig.symm.trans rfl)
    subst hsig'
    exact fnSpecAt_of_abiCallOk_gpr
      (hStack := stackNeedU_varint_le deps 0 5360 96 (by decide) (by decide))
      (hPre := fun rb => by
        simp only [aapcs64GprVals, subDecodeVarintSpec]
        ipm enter; ipm frame!)
      (hPost := fun rb rb' => by
        simp only [aapcs64GprVals, subDecodeVarintSpec]
        rcases decodeVarint cur with _ | ⟨val, rest⟩
        · ipm enter; v5_ipm_unpack; ipm frame!
        · ipm enter; ipm frame!)
      (sub_decode_varint_u_ok deps bufPtrPtr slicePtr dataPtr dq bs cur pa sa hmax hok)
  · -- sym 1: DecodeError::from
    subst hlin
    have hcc' : cc = ProofLib.Arm64.V4.aapcs64CallConv 1 1 0 0 false := Option.some.inj (hcc.symm.trans rfl)
    subst hcc'
    have hsig' : sig = AtomSep.ABI.V2.CallSig.c 1 1 (authMcs deps) .sysv := Option.some.inj (hsig.symm.trans rfl)
    subst hsig'
    exact fnSpecAt_of_abiCallOk_gpr
      (hStack := by
        dsimp only [prostErrFromUninitSpec, authMcs, SpqrProtoCodecDepsU.stackNeedU,
          SpqrProtoCodecDepsU.levelStackNeed]; omega)
      (hPre := fun rb => by
        simp only [aapcs64GprVals, prostErrFromUninitSpec]
        refine AtomSep.pure_sepConj_elim_left fun ⟨hx0, hb, hl, hk, hp, hs⟩ => ?_
        have h8 : 8 ≤ init.length := by
          rcases hk with ⟨k, _, htk⟩
          have := congrArg List.length htk; simp at this; omega
        ipm enter
        ipm goal split; · exact ⟨hx0, hb, hl, h8, hk, hp, hs⟩
        · ipm frame!)
      (hPost := fun rb rb' => by
        simp only [aapcs64GprVals, prostErrFromUninitSpec]
        ipm enter; ipm frame!)
      (err_from_uninit_u_ok deps rfl kindPtr init 0 pa sa)
  · -- sym 2: skipField
    subst hlin
    have hcc' : cc = ProofLib.Arm64.V4.aapcs64CallConv 4 1 0 0 false := Option.some.inj (hcc.symm.trans rfl)
    subst hcc'
    have hsig' : sig = AtomSep.ABI.V2.CallSig.c 4 1 (authMcs deps) .sysv := Option.some.inj (hsig.symm.trans rfl)
    subst hsig'
    exact fnSpecAt_of_abiCallOk_gpr
      (hStack := by
        dsimp only [subSkipFieldSpec, authMcs, SpqrProtoCodecDepsU.stackNeedU,
          SpqrProtoCodecDepsU.levelStackNeed]; omega)
      (hPre := fun rb => by
        simp only [aapcs64GprVals, subSkipFieldSpec]
        refine AtomSep.pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, hp, hs⟩ => ?_
        ipm enter; ipm frame!)
      (hPost := fun rb rb' => by
        simp only [aapcs64GprVals, subSkipFieldSpec]
        rcases skipField wt_f tag rest 96 with _ | rest'
        · ipm enter; v5_ipm_unpack; ipm frame!
        · ipm enter; ipm frame!)
      (sub_skip_field_u_ok deps rfl wt_f tag 96 bufPtrPtr slicePtr dataPtr dq bs rest pa sa hmax)
  · -- sym 3: bytesMerge
    have hcc' : cc = ProofLib.Arm64.V4.aapcs64CallConv 3 1 0 0 false := Option.some.inj (hcc.symm.trans rfl)
    subst hcc'
    have hsig' : sig = AtomSep.ABI.V2.CallSig.c 3 1 (authMcs deps) .sysv := Option.some.inj (hsig.symm.trans rfl)
    subst hsig'
    exact fnSpecAt_of_abiCallOk_gpr
      (hStack := stackNeedU_bytes_le deps 0 5360 96 (by decide) (by decide))
      (hPre := fun rb => by
        simp only [aapcs64GprVals, subBytesMergeUnifiedSpec]
        ipm enter; ipm frame!)
      (hPost := fun rb rb' => by
        simp only [aapcs64GprVals, subBytesMergeUnifiedSpec]
        rcases mergeBytes wt_f rest with _ | ⟨newBs, rest'⟩
        · ipm enter; v5_ipm_unpack; ipm frame!
        · ipm enter; v5_ipm_unpack; ipm frame!)
      (sub_bytes_merge_u_ok deps fresh wt_f vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs rest pa sa hmax hcan)
  · -- sym 7: DecodeError::push
    subst hlin
    have hcc' : cc = ProofLib.Arm64.V4.aapcs64CallConv 5 0 0 0 false := Option.some.inj (hcc.symm.trans rfl)
    subst hcc'
    have hsig' : sig = AtomSep.ABI.V2.CallSig.c 5 0 (authMcs deps) .sysv := Option.some.inj (hsig.symm.trans rfl)
    subst hsig'
    exact fnSpecAt_of_abiCallOk_gpr
      (hStack := by
        dsimp only [prostErrPushWrapSpec, authMcs, SpqrProtoCodecDepsU.stackNeedU,
          SpqrProtoCodecDepsU.levelStackNeed]; omega)
      (hPre := fun rb => by
        simp only [aapcs64GprVals, prostErrPushWrapSpec]
        refine AtomSep.pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, h4, hp, hs⟩ => ?_
        ipm enter; ipm frame!)
      (hPost := fun rb rb' => by
        simp only [aapcs64GprVals, prostErrPushWrapSpec, AtomSep.ptsToU64, Nat.zero_add]
        refine AtomSep.sepExists_elim fun pa' => AtomSep.sepExists_elim fun sa' =>
          AtomSep.pure_sepConj_elim_left fun hpe => ?_
        ipm enter; ipm goal exists pa'; ipm goal exists sa'
        ipm goal split; · exact hpe
        · ipm frame!)
      (err_push_wrap_u_ok deps rfl selfPtr boxPtr entry 0 pa sa)

/-! ### Pure BitVec, Error-Kind, & Cursor Helpers -/

private theorem pull_exists {α : Sort _} {Φ : α → SepProp} {F Q : SepProp}
    (h : ∀ x, (Φ x ∗ F) ⊢ Q) : ((∃ₛ x, Φ x) ∗ F) ⊢ Q := by
  rw [AtomSep.sepExists_sepConj_left]; exact AtomSep.sepExists_elim h

private theorem pull_pure {P : Prop} {R Q : SepProp} (h : P → R ⊢ Q) : (⌜P⌝ ∗ R) ⊢ Q :=
  AtomSep.pure_sepConj_elim_left h

private theorem auth_errKind_ok (k : Nat) (hk : k < 11) (tailBs : List (BitVec 8))
    (ht : tailBs.length ≤ 40) :
    let init := leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k) ++ tailBs
    init.length = 8 + tailBs.length ∧ init.length ≤ 48 ∧ ProstKindNonOwning init := by
  refine ⟨by simp, by simp; omega, k, hk, ?_⟩
  rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]

private theorem err_ptr_ne_zero (block : BitVec 64 → Nat → SepProp) (errPtr : BitVec 64) (k : Nat) :
    ProstDecodeErrOwn block errPtr k ⊢ ⌜errPtr ≠ 0#64⌝ ∗ ProstDecodeErrOwn block errPtr k := by
  unfold ProstDecodeErrOwn
  ipm enter; v5_ipm_unpack
  rename_i kindBytes stackCap hne hkind hlen hcap
  ipm goal split; · exact hne
  · ipm goal exists kindBytes; ipm goal exists stackCap; ipm goal exists x
    ipm goal split; · exact ⟨hne, hkind, hlen, hcap⟩
    · ipm frame!

private theorem open_subCursor (bufPtrPtr slicePtr dataPtr : BitVec 64) (bs cur : List (BitVec 8)) :
    ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ⊢
      ⌜(cur.length ≤ bs.length ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧ cur = bs.drop (bs.length - cur.length)) ∧
        (bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
          (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)).toNat + cur.length ≤ 2 ^ 64)⌝ ∗
      (ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) ∗
        ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 cur.length)) := by
  unfold ProstSubCursorOwn ProstBufCursorOwn
  refine pull_pure fun h1 => pull_pure fun h2 => ?_
  ipm enter; ipm frame!

private theorem wt_masked_eq_two {wt : WireType} {wtVal : BitVec 64}
    (hwt : wtVal.truncate 8 = wt.toU32.truncate 8) :
    ((wtVal.truncate 32 &&& 255#32) == 2#32) = (wt == .lengthDelimited) := by
  have h1 : wtVal.truncate 32 &&& 255#32 = (wtVal.truncate 8).zeroExtend 32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have h255 : 255 % 2 ^ 32 = 2 ^ 8 - 1 := by decide
    rw [h255, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide)]
    exact (Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))).symm
  rw [h1, hwt]; cases wt <;> decide

private theorem keyVal_hi_eq_zero_iff (keyVal : BitVec 64) :
    keyVal >>> 32#64 = 0#64 ↔ keyVal.toNat < 2 ^ 32 := by
  constructor
  · intro h
    have h0 : (keyVal >>> 32#64).toNat = 0 := by rw [h]; rfl
    have hdiv : keyVal.toNat / 2 ^ 32 = 0 := by
      simpa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] using h0
    omega
  · intro hlt
    apply BitVec.eq_of_toNat_eq
    simpa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] using Nat.div_eq_of_lt hlt

private theorem keyVal_tag_eq {keyVal : BitVec 64} (hhi : keyVal >>> 32#64 = 0#64) :
    (keyVal >>> 3).truncate 32 = keyVal.truncate 32 >>> 3#32 := by
  have hlt := (keyVal_hi_eq_zero_iff keyVal).mp hhi
  apply BitVec.eq_of_toNat_eq
  rw [show (keyVal.truncate 32 >>> 3#32).toNat = (keyVal.truncate 32).toNat >>> (3#32).toNat from rfl]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hlt]
  simpa using Nat.mod_eq_of_lt (show keyVal.toNat / 2 ^ 3 < 2 ^ 32 by omega)

private theorem decodeKey_hi_err {cur rest : List (BitVec 8)} {keyVal : BitVec 64}
    (hdv : decodeVarint cur = .ok (keyVal, rest)) (hhi : keyVal >>> 32#64 ≠ 0#64) :
    (decodeKey cur).toOption = none := by
  have hge : 2 ^ 32 ≤ keyVal.toNat := by
    by_contra hlt; exact hhi ((keyVal_hi_eq_zero_iff keyVal).mpr (Nat.lt_of_not_le hlt))
  have hgt : keyVal > 0xffffffff#64 := by show (0xffffffff#64).toNat < keyVal.toNat; simp; omega
  simp [decodeKey, Bind.bind, Except.bind, hdv, hgt, Except.toOption]

private theorem decodeKey_wt_err {cur rest : List (BitVec 8)} {keyVal : BitVec 64}
    (hdv : decodeVarint cur = .ok (keyVal, rest)) (hhi : keyVal >>> 32#64 = 0#64)
    (hwt : ¬ (keyVal &&& 7#64) < 6#64) :
    (decodeKey cur).toOption = none := by
  have hlt := (keyVal_hi_eq_zero_iff keyVal).mp hhi
  have hle : ¬ (keyVal > 0xffffffff#64) := by
    intro h; have h1 : (0xffffffff#64).toNat < keyVal.toNat := h; simp at h1; omega
  have hge6 : 6 ≤ (keyVal &&& 7#64).toNat := by
    by_contra h
    exact hwt (show (keyVal &&& 7#64).toNat < (6#64).toNat by
      have : (6#64).toNat = 6 := rfl; omega)
  have hof : WireType.ofU64? (keyVal &&& 7#64) = none := by
    unfold WireType.ofU64?
    have hne : ∀ n < 6, ((keyVal &&& 7#64) == BitVec.ofNat 64 n) = false := fun n hn => by
      simp only [beq_eq_false_iff_ne]
      intro heq; have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at this
      have : n % 2 ^ 64 = n := Nat.mod_eq_of_lt (by omega); omega
    simp [hne 0 (by omega), hne 1 (by omega), hne 2 (by omega), hne 3 (by omega),
      hne 4 (by omega), hne 5 (by omega)]
  simp [decodeKey, Bind.bind, Except.bind, hdv, hle, hof, Except.toOption]

private theorem wireType_ofU64_of_lt6 {v : BitVec 64} (hlt : v < 6#64) :
    ∃ w : WireType, WireType.ofU64? v = some w ∧ w.toU32.truncate 8 = v.truncate 8 := by
  have hvn : v.toNat < 6 := by simpa [BitVec.lt_def] using hlt
  match h : v.toNat with
  | 0 => have hv : v = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h); subst hv; exact ⟨.varint, rfl, rfl⟩
  | 1 => have hv : v = 1#64 := BitVec.eq_of_toNat_eq (by simpa using h); subst hv; exact ⟨.SixtyFourBit, rfl, rfl⟩
  | 2 => have hv : v = 2#64 := BitVec.eq_of_toNat_eq (by simpa using h); subst hv; exact ⟨.lengthDelimited, rfl, rfl⟩
  | 3 => have hv : v = 3#64 := BitVec.eq_of_toNat_eq (by simpa using h); subst hv; exact ⟨.startGroup, rfl, rfl⟩
  | 4 => have hv : v = 4#64 := BitVec.eq_of_toNat_eq (by simpa using h); subst hv; exact ⟨.endGroup, rfl, rfl⟩
  | 5 => have hv : v = 5#64 := BitVec.eq_of_toNat_eq (by simpa using h); subst hv; exact ⟨.ThirtyTwoBit, rfl, rfl⟩
  | _ + 6 => omega

private theorem decodeKey_tag0_err {cur rest : List (BitVec 8)} {keyVal : BitVec 64}
    (hdv : decodeVarint cur = .ok (keyVal, rest)) (hhi : keyVal >>> 32#64 = 0#64)
    (hwt : (keyVal &&& 7#64) < 6#64) (htag : keyVal.truncate 32 >>> 3#32 = 0#32) :
    (decodeKey cur).toOption = none := by
  have hlt := (keyVal_hi_eq_zero_iff keyVal).mp hhi
  have hle : ¬ (keyVal > 0xffffffff#64) := by
    intro h; have h1 : (0xffffffff#64).toNat < keyVal.toNat := h; simp at h1; omega
  obtain ⟨w, hw, _⟩ := wireType_ofU64_of_lt6 hwt
  have ht0 : (keyVal >>> 3).truncate 32 = 0#32 := by rw [keyVal_tag_eq hhi, htag]
  simp [decodeKey, Bind.bind, Except.bind, hdv, hle, hw, ht0,
    CryptoVerification.LibsignalSpqrV1.Proto.MIN_TAG, Except.toOption]

private theorem decodeKey_ok_of_checks {cur rest : List (BitVec 8)} {keyVal : BitVec 64}
    (hdv : decodeVarint cur = .ok (keyVal, rest)) (hhi : keyVal >>> 32#64 = 0#64)
    (hwt : (keyVal &&& 7#64) < 6#64) (htag : keyVal.truncate 32 >>> 3#32 ≠ 0#32) :
    ∃ wt_f : WireType,
      wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8 ∧
      decodeKey cur = .ok ((keyVal.truncate 32 >>> 3#32, wt_f), rest) := by
  have hlt := (keyVal_hi_eq_zero_iff keyVal).mp hhi
  have hle : ¬ (keyVal > 0xffffffff#64) := by
    intro h; have h1 : (0xffffffff#64).toNat < keyVal.toNat := h; simp at h1; omega
  obtain ⟨w, hw, htr⟩ := wireType_ofU64_of_lt6 hwt
  have ht_eq := keyVal_tag_eq hhi
  have hnot_lt : ¬ (keyVal.truncate 32 >>> 3#32 < CryptoVerification.LibsignalSpqrV1.Proto.MIN_TAG) := by
    intro hlt1; apply htag; apply BitVec.eq_of_toNat_eq
    have h1 : (keyVal.truncate 32 >>> 3#32).toNat < (1#32).toNat := hlt1
    have : (1#32).toNat = 1 := rfl; have : (0#32).toNat = 0 := rfl; omega
  refine ⟨w, htr, ?_⟩
  simp only [decodeKey, Bind.bind, Except.bind, hdv, hle, ↓reduceIte, hw, ht_eq, hnot_lt]

/-! ### Clean-Room V5 Body Proofs (`AuthV5`) -/

section AuthV5

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} {mode : BudgetMode}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
  (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
  (dq : Dfrac) (fr0 : Bool × Bool) (msg : ProtoAuthenticator)
  (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
  (tp : BitVec 64) (ab : AllocaId → BitVec 64)

private abbrev authPhysNeed (wt : WireType) : Nat :=
  msgPhysNeedU mode ProtoAuthenticator.mergeField authStepCanon deps.stepPhys deps.errPhys 1 wt fr0 msg bs 97

private abbrev authSlotsNeed (wt : WireType) : Nat :=
  msgSlotsNeedU mode ProtoAuthenticator.mergeField authStepCanon deps.stepSlots deps.errSlots 1 wt fr0 msg bs 97

private abbrev authPost (wt : WireType) (rets : List Val) : SepProp :=
  |==> (midAllocaRes arm64V4Arch.logic spqrMergeAuth_l2.allocas ab ∗
    matchGprList 1 rets
      (authPostVal heap block wt msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
        physAvail slotsAvail (authPhysNeed deps fr0 msg bs wt) (authSlotsNeed deps fr0 msg bs wt)))

private abbrev AuthWp (wt : WireType) (bid : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (progArch arm64V4Arch .erased authProg (authExt deps) { tlsBase := tp } (fun o _ => onExit o))
    .erased (authExt deps) { tlsBase := tp } spqrMergeAuth_l2 ab
    (authPost deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab wt)
    (authPost deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail ab wt)
    (fun o _ => onExit o) bid args

private theorem wp_auth_20 (wt : WireType) (mOk : ProtoAuthenticator) (rem : List (BitVec 8))
    (pa sa : Nat) (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hmm : mergeMessage ProtoAuthenticator.mergeField wt msg bs 97 = .ok (mOk, rem))
    (hpa : physAvail - authPhysNeed deps fr0 msg bs wt ≤ pa)
    (hsa : slotsAvail - authSlotsNeed deps fr0 msg bs wt ≤ sa) :
    (ptsToUninit (ab 0) 48 ∗ ProtoAuthenticatorOwn block msgPtr .full mOk ∗
      ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - rem.length)) rem ∗
      ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    AuthWp deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail tp ab wt 20 [] := by
  prog_enter; prog_steps_block; dsimp only [authPost]; prog_reclaim
  ipm enter as [hm, hbuf, hd, hh]
  simp only [matchGprList, authPostVal, hmm]
  ipm goal exists pa; ipm goal exists sa
  ipm goal split; · exact ⟨trivial, hpa, hsa⟩
  · ipm frame!

private theorem wp_auth_6 (wt : WireType) (mErr : ProtoAuthenticator) (boxPtr : BitVec 64)
    (pa sa : Nat) (e : DecodeErr) (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hmm : mergeMessage ProtoAuthenticator.mergeField wt msg bs 97 = .error e)
    (hpa : physAvail - authPhysNeed deps fr0 msg bs wt ≤ pa)
    (hsa : slotsAvail - authSlotsNeed deps fr0 msg bs wt ≤ sa) :
    (ptsToUninit (ab 0) 48 ∗ ProtoAuthenticatorOwn block msgPtr .full mErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
      ProstDecodeErrOwn block boxPtr 1 ∗ heap pa sa) ⊢
    AuthWp deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail tp ab wt 6 [.int .w64 boxPtr] := by
  prog_enter; prog_steps_block; dsimp only [authPost]; prog_reclaim
  ipm enter as [hm, hb, hs, hd, herr, hh]
  simp only [matchGprList, authPostVal, hmm]
  ipm goal exists mErr; ipm goal exists pa; ipm goal exists sa
  ipm goal split; · exact ⟨hpa, hsa⟩
  · ipm frame!

private theorem wp_auth_5 (hlin : mode = .linear) (wt : WireType) (curF : Bool × Bool)
    (mErr : ProtoAuthenticator) (cur : List (BitVec 8))
    (k : Nat) (hk : k < 11) (tailBs : List (BitVec 8)) (ht : tailBs.length ≤ 40)
    (pa sa : Nat) (e : DecodeErr) (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hmm : mergeMessage ProtoAuthenticator.mergeField wt msg bs 97 = .error e)
    (hp_e : deps.errPhys ≤ pa) (hs_e : deps.errSlots ≤ sa)
    (hpa' : physAvail - authPhysNeed deps fr0 msg bs wt ≤ pa - deps.errPhys)
    (hsa' : slotsAvail - authSlotsNeed deps fr0 msg bs wt ≤ sa - deps.errSlots) :
    (ptsToUninit (ab 0) 8 ∗ ptsTo (ab 0 + 8#64) .full tailBs ∗
      ptsToUninit (ab 0 + BitVec.ofNat 64 (8 + tailBs.length)) (40 - tailBs.length) ∗
      AuthFlexOwn curF block msgPtr mErr ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    AuthWp deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail tp ab
      wt 5 [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 k)] := by
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  let tagW : BitVec 64 := 0x8000000000000000#64 + BitVec.ofNat 64 k
  let init : List (BitVec 8) := leBytes64 tagW ++ tailBs
  have hkt := auth_errKind_ok k hk tailBs ht
  have hcall : (authExt deps).calls 1 2 (errFromV4Spec heap block (ab 0) init pa sa) :=
    Or.inr (Or.inl ⟨rfl, rfl, hlin, ab 0, init, pa, sa, rfl⟩)
  prog_enter; prog_steps_block
  refine wpProgOps_call_ext_gpr1_bupd (xs := [ab 0]) (by rfl) hcall rfl rfl (F :=
      ProtoAuthenticatorOwn block msgPtr .full mErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs) ?_ ?_
  · have hcat : ptsTo (ab 0) .full init = (ptsTo (ab 0) .full (leBytes64 tagW) ∗ ptsTo (ab 0 + 8#64) .full tailBs) := by
      simpa [init] using AtomSep.ptsTo_append (addr := ab 0) (dq := .full)
        (bs1 := leBytes64 tagW) (bs2 := tailBs) (by simp; omega)
    dsimp only [errFromV4Spec, mkV4GprSpec]
    rw [hcat, hkt.1, show 48 - (8 + tailBs.length) = 40 - tailBs.length by omega]
    ipm enter as [htag, htail, hrem, hm, hcur, hd, hh]
    ipm have hm' consuming hm by authFlexOwn_to_own curF block msgPtr mErr
    ipm update [hb, hs] consuming hcur by prostSubCursorOwn_forget_slice bufPtrPtr slicePtr dataPtr bs cur
    ipm frame!
    exact ⟨by omega, by omega, hkt.2.2, by omega, by omega⟩
  · intro retFrom
    dsimp only [errFromV4Spec, mkV4GprSpec]
    prog_steps_block; prog_steps_block; dsimp only [authPost]; prog_reclaim
    ipm enter as [[herr, hh'], hm, hb, hs, hd]
    ipm have herr1 consuming herr by prostDecodeErrOwn_mono block retFrom (by decide : 0 ≤ 1)
    simp only [matchGprList, authPostVal, hmm]
    ipm goal exists mErr; ipm goal exists (pa - prostErrStepPhys); ipm goal exists (sa - prostErrStepSlots)
    ipm goal split; · exact ⟨by omega, by omega⟩
    · ipm frame!

private theorem wp_auth_5_empty (hlin : mode = .linear) (wt : WireType) (curF : Bool × Bool)
    (mErr : ProtoAuthenticator) (cur : List (BitVec 8))
    (k : Nat) (hk : k < 11) (pa sa : Nat) (e : DecodeErr) (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hmm : mergeMessage ProtoAuthenticator.mergeField wt msg bs 97 = .error e)
    (hp_e : deps.errPhys ≤ pa) (hs_e : deps.errSlots ≤ sa)
    (hpa' : physAvail - authPhysNeed deps fr0 msg bs wt ≤ pa - deps.errPhys)
    (hsa' : slotsAvail - authSlotsNeed deps fr0 msg bs wt ≤ sa - deps.errSlots) :
    (ptsToUninit (ab 0) 48 ∗ AuthFlexOwn curF block msgPtr mErr ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap pa sa) ⊢
    AuthWp deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail tp ab
      wt 5 [.int .w64 (0x8000000000000000#64 + BitVec.ofNat 64 k)] := by
  have h5 := wp_auth_5 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail tp ab
    hlin wt curF mErr cur k hk [] (by decide) pa sa e hab0 hmm hp_e hs_e hpa' hsa'
  have hsp : ptsToUninit (ab 0) 48 = (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 40) :=
    ptsToUninit_split (ab 0) 8 40 (by decide)
  rw [hsp]
  ipm enter as [[ha8, ha40], hm, hcur, hd, hh]
  v5_ipm_apply h5
  simp only [AtomSep.ptsTo_nil, emp_sepConj]; ipm frame!

private theorem wp_auth_27 (hlin : mode = .linear) (wt : WireType) (mErr : ProtoAuthenticator)
    (boxPtr msgStr msgLen fldStr fldLen : BitVec 64) (pa sa : Nat) (e : DecodeErr)
    (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64)
    (hmm : mergeMessage ProtoAuthenticator.mergeField wt msg bs 97 = .error e)
    (hp_s : prostErrStepPhys ≤ pa) (hs_s : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - authPhysNeed deps fr0 msg bs wt ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - authSlotsNeed deps fr0 msg bs wt ≤ sa - prostErrStepSlots) :
    (ptsTo (ab 0) .full (leBytes64 boxPtr) ∗ ptsToUninit (ab 0 + 8#64) 40 ∗
      ProtoAuthenticatorOwn block msgPtr .full mErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
      ProstDecodeErrOwn block boxPtr 0 ∗ heap pa sa) ⊢
    AuthWp deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail tp ab
      wt 27 [.int .w64 (ab 0), .int .w64 msgStr, .int .w64 msgLen, .int .w64 fldStr, .int .w64 fldLen] := by
  let entry : ProstStackEntry := ⟨msgStr, msgLen, fldStr, fldLen⟩
  have hcall : (authExt deps).calls 7 5 (errPushV4Spec heap block (ab 0) boxPtr entry pa sa) :=
    Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hlin, ab 0, boxPtr, entry, pa, sa, rfl⟩)))
  prog_enter
  refine wpProgOps_call_ext_gpr0 (xs := [ab 0, msgStr, msgLen, fldStr, fldLen]) (by rfl) hcall rfl rfl (F :=
      ptsToUninit (ab 0 + 8#64) 40 ∗ ProtoAuthenticatorOwn block msgPtr .full mErr ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs) ?_ ?_
  · dsimp only [errPushV4Spec, mkV4GprSpec]
    ipm enter as [hbox, ha40, hm, hb, hs, hd, herr, hh]
    ipm frame!
    exact ⟨rfl, rfl, rfl, rfl, hp_s, hs_s⟩
  · dsimp only [errPushV4Spec, mkV4GprSpec]
    refine pull_exists fun pa' => pull_exists fun sa' => ?_
    rw [sepConj_assoc]; refine pull_pure fun hpe => ?_
    prog_steps_block; dsimp only [authPost]; rw [midAllocaRes_arm64_eq]
    have ha : spqrMergeAuth_l2.allocas = [⟨48, 16⟩] := rfl
    rw [ha]; simp only [ProofLib.Arm64.V4.allocaRes, ProofLib.Arm64.V4.allocaResAux, sepConj_emp]
    rw [ptsToUninit_split (ab 0) 8 40 (by decide)]
    have hup : ((ptsTo (ab 0) .full (leBytes64 boxPtr) ∗ ProstDecodeErrOwn block boxPtr 1 ∗ heap pa' sa') ∗
        ptsToUninit (ab 0 + 8#64) 40 ∗ ProtoAuthenticatorOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs) ⊢
        |==> (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 40 ∗
          ProtoAuthenticatorOwn block msgPtr .full mErr ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
          ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block boxPtr 1 ∗ heap pa' sa') := by
      ipm enter as [[hbox, herr', hh'], ha40, hm, hb, hs, hd]
      ipm update ha8 consuming hbox by AtomSep.ptsToU64_to_uninit (ab 0) boxPtr
      ipm frame!
    have h1 : (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 40) ⊢
        (⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 40) := by
      ipm enter; ipm goal split; · omega
      · ipm frame!
    have h2 : (ProtoAuthenticatorOwn block msgPtr .full mErr ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block boxPtr 1 ∗ heap pa' sa') ⊢
        matchGprList 1 [.int .w64 boxPtr]
          (authPostVal heap block wt msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
            (authPhysNeed deps fr0 msg bs wt) (authSlotsNeed deps fr0 msg bs wt)) := by
      simp only [matchGprList, authPostVal, hmm]
      ipm enter; ipm goal exists mErr; ipm goal exists pa'; ipm goal exists sa'
      ipm goal split; · exact ⟨by omega, by omega⟩
      · ipm frame!
    refine AtomSep.Entails.trans hup
      (AtomSep.bupd_mono (AtomSep.Entails.trans (by ipm enter; ipm frame!) (AtomSep.sepConj_mono h1 h2)))

private theorem wp_auth_bytes_arm (rest0 : List (BitVec 8)) (len : BitVec 64)
    (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64) (hbs_max : bs.length ≤ deps.maxWireLen)
    (hdv0 : decodeVarint bs = .ok (len, rest0))
    (hr0_le : rest0.length ≤ bs.length) (hlen_le : len.toNat ≤ rest0.length)
    (isTag1 : Bool) (curF : Bool × Bool) (curM : ProtoAuthenticator)
    (cur rest : List (BitVec 8)) (keyVal : BitVec 64) (wt_f : WireType) (curPhys curSlots : Nat)
    (hcur_le : cur.length ≤ rest0.length) (hgt : rest0.length - len.toNat < cur.length)
    (hlt_dv : rest.length < cur.length) (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey cur = .ok (((if isTag1 then 1#32 else 2#32), wt_f), rest))
    (hloop_eq : mergeLoopBin ProtoAuthenticator.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 96 =
      mergeLoopBin ProtoAuthenticator.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 96)
    (hb : LoopBudgetU mode ProtoAuthenticator.mergeField authStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail fr0 msg bs 97 curF curM cur (rest0.length - len.toNat) 96 curPhys curSlots)
    (hih : ∀ (f' : Bool × Bool) (m' : ProtoAuthenticator) (c' : List (BitVec 8)) (p' s' : Nat),
      c'.length < cur.length → c'.length ≤ rest0.length →
      mergeLoopBin ProtoAuthenticator.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 96 =
        mergeLoopBin ProtoAuthenticator.mergeField (c'.length - (rest0.length - len.toNat)) m' c' (rest0.length - len.toNat) 96 →
      LoopBudgetU mode ProtoAuthenticator.mergeField authStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail fr0 msg bs 97 f' m' c' (rest0.length - len.toNat) 96 p' s' →
      (ptsToUninit (ab 0) 48 ∗ AuthFlexOwn f' block msgPtr m' ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs c' ∗ ptsTo dataPtr dq bs ∗ heap p' s') ⊢
      AuthWp deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail tp ab
        .lengthDelimited 8
        [.int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr,
          .int .w64 (BitVec.ofNat 64 (rest0.length - len.toNat))]) :
    (ptsToUninit (ab 0) 48 ∗ AuthFlexOwn curF block msgPtr curM ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
    AuthWp deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail tp ab
      .lengthDelimited (if isTag1 then 17 else 15)
      [.int .w64 (keyVal &&& 7#64), .int .w64 bufPtrPtr, .int .w64 msgPtr,
        .int .w64 slicePtr, .int .w64 (BitVec.ofNat 64 (rest0.length - len.toNat))] := by
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds; have hmax_lt := deps.h_maxWireLen_lt
  have ⟨hbm_p, hbm_s, hbm_can⟩ :
      bytesCostP mode deps.bytesPhys wt_f rest ≤ curPhys ∧
      bytesCostS mode deps.bytesSlots wt_f rest ≤ curSlots ∧
      (mode = .canon → (if isTag1 then curF.1 else curF.2) = true ∧
        ∃ newBs cur', mergeBytes wt_f rest = .ok (newBs, cur')) := by
    cases mode with
    | linear =>
      have ⟨hc_p, hc_s⟩ := loopBudgetU_has_step_lin hgt rfl hb
      dsimp only [bytesCostP, bytesCostS]; exact ⟨by omega, by omega, fun h => nomatch h⟩
    | canon =>
      obtain ⟨_, cp, cs, _, _, hsc, _, hcp, hcs⟩ := loopU_step_canon_info hgt hdk hb
      unfold authStepCanon at hsc
      cases isTag1 <;> simp only [↓reduceIte, beq_self_eq_true, show (2#32 == 1#32) = false from rfl, Bool.false_eq_true] at hsc ⊢
      · rcases hfr : curF.2 with _ | _
        · simp [hfr] at hsc
        · rcases hmb : mergeBytes wt_f rest with _ | ⟨newBs, cur'⟩
          · simp [hfr, hmb, Except.toOption] at hsc
          · simp only [hfr, hmb, Except.toOption, Option.isSome_some, Bool.and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsc
            rcases hsc with ⟨_, rfl, rfl⟩; exact ⟨hcp, hcs, fun _ => ⟨rfl, newBs, cur', rfl⟩⟩
      · rcases hfr : curF.1 with _ | _
        · simp [hfr] at hsc
        · rcases hmb : mergeBytes wt_f rest with _ | ⟨newBs, cur'⟩
          · simp [hfr, hmb, Except.toOption] at hsc
          · simp only [hfr, hmb, Except.toOption, Option.isSome_some, Bool.and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsc
            rcases hsc with ⟨_, rfl, rfl⟩; exact ⟨hcp, hcs, fun _ => ⟨rfl, newBs, cur', rfl⟩⟩
  unfold AuthFlexOwn
  rw [sepConj_comm (ptsToUninit (ab 0) 48), sepConj_assoc, sepConj_assoc]
  refine pull_pure fun hb48 => ?_
  cases isTag1
  · simp only [Bool.false_eq_true, ↓reduceIte] at hbm_can hdk ⊢
    have hcall : (authExt deps).calls 3 4 (bytesV4Spec heap block curF.2 wt_f (msgPtr + 24#64)
        bufPtrPtr slicePtr dataPtr dq curM.macKey bs rest curPhys curSlots
        (bytesCostP mode deps.bytesPhys wt_f rest) (bytesCostS mode deps.bytesSlots wt_f rest)) :=
      Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, curF.2, wt_f, msgPtr + 24#64, bufPtrPtr, slicePtr,
        dataPtr, dq, curM.macKey, bs, rest, curPhys, curSlots, by omega, hbm_can, rfl⟩)))
    prog_enter; prog_steps_block
    refine wpProgOps_call_ext_gpr1 (xs := [keyVal &&& 7#64, msgPtr + 24#64, bufPtrPtr]) (by rfl) hcall rfl rfl (F :=
        ptsToUninit (ab 0) 48 ∗ MaybeZeroCapByteVecOwn curF.1 block msgPtr curM.rootKey) ?_ ?_
    · dsimp only [bytesV4Spec, mkV4GprSpec]
      ipm enter; ipm frame!; exact ⟨by simpa using hwt_tr8.symm, by omega, hbm_p, hbm_s⟩
    · intro retBm
      dsimp only [bytesV4Spec, mkV4GprSpec]
      rcases hmb : mergeBytes wt_f rest with emb | ⟨newBs, rest'⟩
      · refine pull_exists fun pa' => pull_exists fun sa' => ?_
        rw [sepConj_assoc]; refine pull_pure fun hpe => ?_
        obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field protoPrefixStep_protoAuthenticator_mergeField
          hdv0 hlen_le hgt hdk (show ProtoAuthenticator.mergeField curM 2#32 wt_f rest 96 = .error emb by
            simp only [ProtoAuthenticator.mergeField, Bind.bind, Except.bind, hmb]; rfl) hloop_eq hb
        subst hlin; dsimp only [bytesCostP, bytesCostS] at hpe
        have hne_lem : (SpqrByteVecOwn block (msgPtr + 24#64) .full curM.macKey ∗
            ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
            ProstDecodeErrOwn block retBm 0 ∗ heap pa' sa') ∗
            (ptsToUninit (ab 0) 48 ∗ MaybeZeroCapByteVecOwn curF.1 block msgPtr curM.rootKey) ⊢
            ⌜retBm ≠ 0#64⌝ ∗ ((SpqrByteVecOwn block (msgPtr + 24#64) .full curM.macKey ∗
              ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
              ProstDecodeErrOwn block retBm 0 ∗ heap pa' sa') ∗
              (ptsToUninit (ab 0) 48 ∗ MaybeZeroCapByteVecOwn curF.1 block msgPtr curM.rootKey)) := by
          ipm enter as [[hv2', hb', hs', hd', herr, hh'], ha48, hv1]
          ipm have [hne, herr'] consuming herr by err_ptr_ne_zero block retBm 0
          ipm frame!
        refine AtomSep.Entails.trans hne_lem (pull_pure fun hne0 => ?_)
        prog_steps_block; prog_branch; prog_enter
        rw [ptsToUninit_split (ab 0) 8 40 (by decide)]
        prog_pure; prog_store; prog_pure_n 5
        dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, ProofLib.V4.envGet]
        ipm enter as [hbox, [hv2', hb', hs', hd', herr, hh'], ha40, hv1]
        ipm have hv1' consuming hv1 by maybeZeroCapByteVec_to_spqrByteVecOwn curF.1 block msgPtr curM.rootKey
        v5_ipm_apply (wp_auth_27 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail tp ab
          rfl .lengthDelimited curM retBm _ _ _ _ pa' sa' e hab0 hmm (by omega) (by omega)
          (by dsimp only [authPhysNeed]; omega) (by dsimp only [authSlotsNeed]; omega))
        unfold ProtoAuthenticatorOwn; dsimp only [ProofLib.V4.Val.encodeLE]; ipm frame!
      · refine pull_exists fun pa' => pull_exists fun sa' => ?_
        rw [sepConj_assoc]; refine pull_pure fun hpe => ?_
        have ⟨hlt_mb, _⟩ := mergeBytes_suffix hmb
        have ⟨hloop', hb'⟩ := loopU_ok_of_field protoPrefixStep_protoAuthenticator_mergeField hgt hdk
          (show ProtoAuthenticator.mergeField curM 2#32 wt_f rest 96 = .ok ({ curM with macKey := newBs }, rest') by
            simp only [ProtoAuthenticator.mergeField, Bind.bind, Except.bind, hmb]; rfl)
          (costP := bytesCostP mode deps.bytesPhys wt_f rest) (costS := bytesCostS mode deps.bytesSlots wt_f rest)
          (nextF := (curF.1, false))
          (fun hlin => by
            subst hlin
            have := Nat.mul_le_mul_left deps.stepPhys (show 1 ≤ cur.length - rest'.length by omega)
            have := Nat.mul_le_mul_left deps.stepSlots (show 1 ≤ cur.length - rest'.length by omega)
            exact ⟨by dsimp only [bytesCostP]; omega, by dsimp only [bytesCostS]; omega⟩)
          (fun hcan => by
            have ⟨hfr2, _⟩ := hbm_can hcan
            simp [authStepCanon, hmb, Except.toOption, bytesCostP, bytesCostS, hcan]; simpa using hfr2)
          hpe.2.1 hpe.2.2 hloop_eq hb
        prog_steps_block; prog_branch; prog_enter
        dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, ProofLib.V4.envGet]
        ipm enter as [[hv2', hcur', hd', hh'], ha48, hv1]
        v5_ipm_apply (hih (curF.1, false) { curM with macKey := newBs } rest' pa' sa' (by omega) (by omega) hloop' hb')
        unfold AuthFlexOwn; simp only [MaybeZeroCapByteVecOwn, Bool.false_eq_true, ↓reduceIte]; ipm frame!
  · simp only [↓reduceIte] at hbm_can hdk ⊢
    have hcall : (authExt deps).calls 3 4 (bytesV4Spec heap block curF.1 wt_f msgPtr
        bufPtrPtr slicePtr dataPtr dq curM.rootKey bs rest curPhys curSlots
        (bytesCostP mode deps.bytesPhys wt_f rest) (bytesCostS mode deps.bytesSlots wt_f rest)) :=
      Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, curF.1, wt_f, msgPtr, bufPtrPtr, slicePtr,
        dataPtr, dq, curM.rootKey, bs, rest, curPhys, curSlots, by omega, hbm_can, rfl⟩)))
    prog_enter; prog_steps_block
    refine wpProgOps_call_ext_gpr1 (xs := [keyVal &&& 7#64, msgPtr, bufPtrPtr]) (by rfl) hcall rfl rfl (F :=
        ptsToUninit (ab 0) 48 ∗ MaybeZeroCapByteVecOwn curF.2 block (msgPtr + 24#64) curM.macKey) ?_ ?_
    · dsimp only [bytesV4Spec, mkV4GprSpec]
      ipm enter; ipm frame!; exact ⟨by simpa using hwt_tr8.symm, by omega, hbm_p, hbm_s⟩
    · intro retBm
      dsimp only [bytesV4Spec, mkV4GprSpec]
      rcases hmb : mergeBytes wt_f rest with emb | ⟨newBs, rest'⟩
      · refine pull_exists fun pa' => pull_exists fun sa' => ?_
        rw [sepConj_assoc]; refine pull_pure fun hpe => ?_
        obtain ⟨hlin, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field protoPrefixStep_protoAuthenticator_mergeField
          hdv0 hlen_le hgt hdk (show ProtoAuthenticator.mergeField curM 1#32 wt_f rest 96 = .error emb by
            simp only [ProtoAuthenticator.mergeField, Bind.bind, Except.bind, hmb]; rfl) hloop_eq hb
        subst hlin; dsimp only [bytesCostP, bytesCostS] at hpe
        have hne_lem : (SpqrByteVecOwn block msgPtr .full curM.rootKey ∗
            ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
            ProstDecodeErrOwn block retBm 0 ∗ heap pa' sa') ∗
            (ptsToUninit (ab 0) 48 ∗ MaybeZeroCapByteVecOwn curF.2 block (msgPtr + 24#64) curM.macKey) ⊢
            ⌜retBm ≠ 0#64⌝ ∗ ((SpqrByteVecOwn block msgPtr .full curM.rootKey ∗
              ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
              ProstDecodeErrOwn block retBm 0 ∗ heap pa' sa') ∗
              (ptsToUninit (ab 0) 48 ∗ MaybeZeroCapByteVecOwn curF.2 block (msgPtr + 24#64) curM.macKey)) := by
          ipm enter as [[hv1', hb', hs', hd', herr, hh'], ha48, hv2]
          ipm have [hne, herr'] consuming herr by err_ptr_ne_zero block retBm 0
          ipm frame!
        refine AtomSep.Entails.trans hne_lem (pull_pure fun hne0 => ?_)
        prog_steps_block; prog_branch; prog_enter
        rw [ptsToUninit_split (ab 0) 8 40 (by decide)]
        prog_pure; prog_store; prog_pure_n 5
        dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, ProofLib.V4.envGet]
        ipm enter as [hbox, [hv1', hb', hs', hd', herr, hh'], ha40, hv2]
        ipm have hv2' consuming hv2 by maybeZeroCapByteVec_to_spqrByteVecOwn curF.2 block (msgPtr + 24#64) curM.macKey
        v5_ipm_apply (wp_auth_27 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail tp ab
          rfl .lengthDelimited curM retBm _ _ _ _ pa' sa' e hab0 hmm (by omega) (by omega)
          (by dsimp only [authPhysNeed]; omega) (by dsimp only [authSlotsNeed]; omega))
        unfold ProtoAuthenticatorOwn; dsimp only [ProofLib.V4.Val.encodeLE]; ipm frame!
      · refine pull_exists fun pa' => pull_exists fun sa' => ?_
        rw [sepConj_assoc]; refine pull_pure fun hpe => ?_
        have ⟨hlt_mb, _⟩ := mergeBytes_suffix hmb
        have ⟨hloop', hb'⟩ := loopU_ok_of_field protoPrefixStep_protoAuthenticator_mergeField hgt hdk
          (show ProtoAuthenticator.mergeField curM 1#32 wt_f rest 96 = .ok ({ curM with rootKey := newBs }, rest') by
            simp only [ProtoAuthenticator.mergeField, Bind.bind, Except.bind, hmb]; rfl)
          (costP := bytesCostP mode deps.bytesPhys wt_f rest) (costS := bytesCostS mode deps.bytesSlots wt_f rest)
          (nextF := (false, curF.2))
          (fun hlin => by
            subst hlin
            have := Nat.mul_le_mul_left deps.stepPhys (show 1 ≤ cur.length - rest'.length by omega)
            have := Nat.mul_le_mul_left deps.stepSlots (show 1 ≤ cur.length - rest'.length by omega)
            exact ⟨by dsimp only [bytesCostP]; omega, by dsimp only [bytesCostS]; omega⟩)
          (fun hcan => by
            have ⟨hfr1, _⟩ := hbm_can hcan
            simp [authStepCanon, hmb, Except.toOption, bytesCostP, bytesCostS, hcan]; simpa using hfr1)
          hpe.2.1 hpe.2.2 hloop_eq hb
        prog_steps_block; prog_branch; prog_enter
        dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, ProofLib.V4.envGet]
        ipm enter as [[hv1', hcur', hd', hh'], ha48, hv2]
        v5_ipm_apply (hih (false, curF.2) { curM with rootKey := newBs } rest' pa' sa' (by omega) (by omega) hloop' hb')
        unfold AuthFlexOwn; simp only [MaybeZeroCapByteVecOwn, Bool.false_eq_true, ↓reduceIte]; ipm frame!

private theorem wp_auth_skip_arm (rest0 : List (BitVec 8)) (len : BitVec 64)
    (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64) (hbs_max : bs.length ≤ deps.maxWireLen)
    (hdv0 : decodeVarint bs = .ok (len, rest0))
    (hr0_le : rest0.length ≤ bs.length) (hlen_le : len.toNat ≤ rest0.length)
    (curF : Bool × Bool) (curM : ProtoAuthenticator)
    (cur rest : List (BitVec 8)) (keyVal : BitVec 64) (wt_f : WireType) (curPhys curSlots : Nat)
    (hcur_le : cur.length ≤ rest0.length) (hgt : rest0.length - len.toNat < cur.length)
    (hlt_dv : rest.length < cur.length) (hwt_tr8 : wt_f.toU32.truncate 8 = (keyVal &&& 7#64).truncate 8)
    (hdk : decodeKey cur = .ok ((keyVal.truncate 32 >>> 3#32, wt_f), rest))
    (ht1_ne : keyVal.truncate 32 >>> 3#32 ≠ 1#32) (ht2_ne : keyVal.truncate 32 >>> 3#32 ≠ 2#32)
    (hloop_eq : mergeLoopBin ProtoAuthenticator.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 96 =
      mergeLoopBin ProtoAuthenticator.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 96)
    (hb : LoopBudgetU mode ProtoAuthenticator.mergeField authStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail fr0 msg bs 97 curF curM cur (rest0.length - len.toNat) 96 curPhys curSlots)
    (hih : ∀ (f' : Bool × Bool) (m' : ProtoAuthenticator) (c' : List (BitVec 8)) (p' s' : Nat),
      c'.length < cur.length → c'.length ≤ rest0.length →
      mergeLoopBin ProtoAuthenticator.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 96 =
        mergeLoopBin ProtoAuthenticator.mergeField (c'.length - (rest0.length - len.toNat)) m' c' (rest0.length - len.toNat) 96 →
      LoopBudgetU mode ProtoAuthenticator.mergeField authStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail fr0 msg bs 97 f' m' c' (rest0.length - len.toNat) 96 p' s' →
      (ptsToUninit (ab 0) 48 ∗ AuthFlexOwn f' block msgPtr m' ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs c' ∗ ptsTo dataPtr dq bs ∗ heap p' s') ⊢
      AuthWp deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail tp ab
        .lengthDelimited 8
        [.int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr,
          .int .w64 (BitVec.ofNat 64 (rest0.length - len.toNat))]) :
    (ptsToUninit (ab 0) 48 ∗ AuthFlexOwn curF block msgPtr curM ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
    AuthWp deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail tp ab
      .lengthDelimited 7
      [.int .w64 (keyVal &&& 7#64), .int .w64 (BitVec.zeroExtend 64 (keyVal.truncate 32 >>> 3#32)),
        .int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr,
        .int .w64 (BitVec.ofNat 64 (rest0.length - len.toNat))] := by
  let tag := keyVal.truncate 32 >>> 3#32
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  have hsp_b := deps.stepPhys_bounds; have hss_b := deps.stepSlots_bounds
  have hlin : mode = .linear := loopU_step_not_canon hgt hdk (by
    simp only [authStepCanon, beq_eq_false_iff_ne.mpr ht1_ne, beq_eq_false_iff_ne.mpr ht2_ne,
      Bool.false_eq_true, ↓reduceIte]) hb
  have ⟨hc_p, hc_s⟩ := loopBudgetU_has_step_lin hgt hlin hb
  have hcall : (authExt deps).calls 2 3 (skipV4Spec heap block wt_f tag bufPtrPtr slicePtr dataPtr
      dq bs rest curPhys curSlots deps.skipPhys deps.skipSlots) :=
    Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hlin, wt_f, tag, bufPtrPtr, slicePtr, dataPtr, dq, bs, rest,
      curPhys, curSlots, by omega, rfl⟩))
  prog_enter; prog_steps_block
  refine wpProgOps_call_ext_gpr1
    (xs := [keyVal &&& 7#64, BitVec.zeroExtend 64 tag, bufPtrPtr, 96#64]) (by rfl) hcall rfl rfl (F :=
      ptsToUninit (ab 0) 48 ∗ AuthFlexOwn curF block msgPtr curM) ?_ ?_
  · dsimp only [skipV4Spec, mkV4GprSpec]
    ipm enter; ipm frame!
    exact ⟨by simpa using hwt_tr8.symm, by omega, by omega⟩
  · intro retSk
    dsimp only [skipV4Spec, mkV4GprSpec]
    rcases hsk : skipField wt_f tag rest 96 with esk | rest'
    · refine pull_exists fun pa' => pull_exists fun sa' => ?_
      rw [sepConj_assoc]; refine pull_pure fun hpe => ?_
      obtain ⟨_, e, hmm, hbp_err, hbs_err⟩ := loopU_err_of_field protoPrefixStep_protoAuthenticator_mergeField
        hdv0 hlen_le hgt hdk (show ProtoAuthenticator.mergeField curM tag wt_f rest 96 = .error esk by
          dsimp only [tag] at hsk ⊢
          simp only [ProtoAuthenticator.mergeField, beq_eq_false_iff_ne.mpr ht1_ne,
            beq_eq_false_iff_ne.mpr ht2_ne, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, hsk])
        hloop_eq hb
      have hne_lem : (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
          ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block retSk 0 ∗ heap pa' sa') ∗
          (ptsToUninit (ab 0) 48 ∗ AuthFlexOwn curF block msgPtr curM) ⊢
          ⌜retSk ≠ 0#64⌝ ∗ ((ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
            ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block retSk 0 ∗ heap pa' sa') ∗
            (ptsToUninit (ab 0) 48 ∗ AuthFlexOwn curF block msgPtr curM)) := by
        ipm enter as [[hb', hs', hd', herr, hh'], ha48, hm]
        ipm have [hne, herr'] consuming herr by err_ptr_ne_zero block retSk 0
        ipm frame!
      refine AtomSep.Entails.trans hne_lem (pull_pure fun hne0 => ?_)
      prog_steps_block; prog_branch
      ipm enter as [[hb', hs', hd', herr, hh'], ha48, hm]
      ipm have hm' consuming hm by authFlexOwn_to_own curF block msgPtr curM
      ipm have herr1 consuming herr by prostDecodeErrOwn_mono block retSk (by decide : 0 ≤ 1)
      v5_ipm_apply (wp_auth_6 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail tp ab
        .lengthDelimited curM retSk pa' sa' e hab0 hmm
        (by dsimp only [authPhysNeed]; omega) (by dsimp only [authSlotsNeed]; omega))
    · rw [sepConj_assoc]; refine pull_pure fun hret0 => ?_
      subst hret0
      have ⟨hlt_sk, _⟩ := skipField_suffix hsk
      have ⟨hloop', hb'⟩ := loopU_ok_of_field protoPrefixStep_protoAuthenticator_mergeField hgt hdk
        (show ProtoAuthenticator.mergeField curM tag wt_f rest 96 = .ok (curM, rest') by
          dsimp only [tag] at hsk ⊢
          simp only [ProtoAuthenticator.mergeField, beq_eq_false_iff_ne.mpr ht1_ne,
            beq_eq_false_iff_ne.mpr ht2_ne, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, hsk])
        (costP := 0) (costS := 0) (nextF := curF) (nextPhys := curPhys) (nextSlots := curSlots)
        (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩) (fun hcan => by rw [hlin] at hcan; exact nomatch hcan)
        (by omega) (by omega) hloop_eq hb
      repeat prog_pure
      simp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, ProofLib.V4.envGet,
        List.map, List.getD_cons_zero, List.getD_cons_succ, Val.asBool,
        ProofLib.V4.V4Arch.emitLeak_erased, Bool.false_eq_true, ↓reduceIte]
      change _ ⊢ emp ∗ _
      rw [emp_sepConj]
      ipm enter as [[hcur', hd', hh'], ha48, hm]
      v5_ipm_apply (hih curF curM rest' curPhys curSlots (by omega) (by omega) hloop' hb')

private theorem wp_auth_loop (rest0 : List (BitVec 8)) (len : BitVec 64)
    (hab0 : (ab 0).toNat + 48 ≤ 2 ^ 64) (hbs_max : bs.length ≤ deps.maxWireLen)
    (hdv0 : decodeVarint bs = .ok (len, rest0))
    (hr0_sub : rest0 = bs.drop (bs.length - rest0.length))
    (hr0_le : rest0.length ≤ bs.length) (hlen_le : len.toNat ≤ rest0.length) :
    ∀ (fuel : Nat) (curF : Bool × Bool) (curM : ProtoAuthenticator)
      (cur : List (BitVec 8)) (curPhys curSlots : Nat),
      cur.length ≤ fuel → cur.length ≤ rest0.length →
      mergeLoopBin ProtoAuthenticator.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 96 =
        mergeLoopBin ProtoAuthenticator.mergeField (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) 96 →
      LoopBudgetU mode ProtoAuthenticator.mergeField authStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail fr0 msg bs 97 curF curM cur (rest0.length - len.toNat) 96 curPhys curSlots →
      (ptsToUninit (ab 0) 48 ∗ AuthFlexOwn curF block msgPtr curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
      AuthWp deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail tp ab
        .lengthDelimited 8
        [.int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr,
          .int .w64 (BitVec.ofNat 64 (rest0.length - len.toNat))] := by
  have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds; have hmax_lt := deps.h_maxWireLen_lt
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | ind fuel ih =>
  intro curF curM cur curPhys curSlots hfuel hcur_le hloop_eq hb
  have hcur_lt64 : cur.length < 2 ^ 64 := by omega
  have hlim_lt64 : rest0.length - len.toNat < 2 ^ 64 := by omega
  have hopen : (ptsToUninit (ab 0) 48 ∗ AuthFlexOwn curF block msgPtr curM ∗
      ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
      ⌜(cur.length ≤ bs.length ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧ cur = bs.drop (bs.length - cur.length)) ∧
        (bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
          (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)).toNat + cur.length ≤ 2 ^ 64)⌝ ∗
      (ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) ∗
        ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 cur.length) ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit (ab 0) 48 ∗
        AuthFlexOwn curF block msgPtr curM ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) := by
    ipm enter as [ha48, hm, hcur, hd, hh]
    ipm have hco consuming hcur by open_subCursor bufPtrPtr slicePtr dataPtr bs cur
    v5_ipm_unpack; ipm frame!
  refine AtomSep.Entails.trans hopen (pull_pure fun ⟨hc_sub, hc_bnd⟩ => ?_)
  have hrefold : (ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) ∗
      ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 cur.length) ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit (ab 0) 48 ∗
      AuthFlexOwn curF block msgPtr curM ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) ⊢
      (ptsToUninit (ab 0) 48 ∗ AuthFlexOwn curF block msgPtr curM ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs cur ∗ ptsTo dataPtr dq bs ∗ heap curPhys curSlots) := by
    unfold ProstSubCursorOwn ProstBufCursorOwn; ipm enter; ipm frame!
  prog_enter; prog_steps_block; prog_branch
  · -- Block 19: cur.length ≤ limit
    rename_i hle_bv
    have hcur_le_lim : cur.length ≤ rest0.length - len.toNat := by
      have h1 : (BitVec.ofNat 64 cur.length).toNat ≤ (BitVec.ofNat 64 (rest0.length - len.toNat)).toNat := by
        simpa [BitVec.ule_iff_toNat_le] using hle_bv
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur_lt64, Nat.mod_eq_of_lt hlim_lt64] at h1; exact h1
    prog_enter; prog_steps_block; prog_branch
    · -- Block 20: cur.length = limit → ok return
      rename_i heq_bv
      have heq_lim : cur.length = rest0.length - len.toNat := by
        have h1 := congrArg BitVec.toNat (show BitVec.ofNat 64 cur.length = BitVec.ofNat 64 (rest0.length - len.toNat) by simpa using heq_bv)
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur_lt64, Nat.mod_eq_of_lt hlim_lt64] at h1; exact h1
      obtain ⟨hmm, hpa, hsa⟩ := loopU_exit_ok protoPrefixStep_protoAuthenticator_mergeField
        hdv0 hlen_le heq_lim hloop_eq hb rfl
      refine AtomSep.Entails.trans hrefold ?_
      ipm enter as [ha48, hm, hcur, hd, hh]
      ipm have hm' consuming hm by authFlexOwn_to_own curF block msgPtr curM
      ipm have [_, hbuf'] consuming hcur by
        prostSubCursorOwn_finish_ok bufPtrPtr slicePtr dataPtr bs rest0 cur len.toNat hr0_sub hr0_le hlen_le heq_lim
      v5_ipm_apply (wp_auth_20 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail tp ab
        .lengthDelimited curM (rest0.drop len.toNat) curPhys curSlots hab0 hmm hpa hsa)
    · -- Block 24: cur.length < limit → Block 5 (k = 7, tailBs = [])
      rename_i hne_bv
      have hne_lim : cur.length ≠ rest0.length - len.toNat := fun heq => hne_bv (by simp [heq])
      obtain ⟨hlin, e, hmm, hp_e, hpa', hs_e, hsa'⟩ := loopU_err_of_eof protoPrefixStep_protoAuthenticator_mergeField
        hdv0 hlen_le hcur_le_lim hne_lim hloop_eq hb rfl
      refine AtomSep.Entails.trans hrefold ?_
      prog_enter
      repeat prog_pure
      dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map]
      exact wp_auth_5_empty deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail tp ab
        hlin .lengthDelimited curF curM cur 8 (by decide) curPhys curSlots e hab0 hmm hp_e hs_e hpa' hsa'
  · -- Block 9: limit < cur.length → call decodeVarint
    rename_i hgt_bv
    have hgt : rest0.length - len.toNat < cur.length := by
      have h1 : ¬ (BitVec.ofNat 64 cur.length).toNat ≤ (BitVec.ofNat 64 (rest0.length - len.toNat)).toNat := by
        simpa [BitVec.ule_iff_toNat_le] using hgt_bv
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur_lt64, Nat.mod_eq_of_lt hlim_lt64] at h1; omega
    refine AtomSep.Entails.trans hrefold ?_
    have ⟨hdv_p, hdv_s⟩ := loopBudgetU_varint_le deps hgt hb
    have hdv_ok := loopBudgetU_decode_varint_ok_or_lin hgt hb
    have hcall_dv : (authExt deps).calls 0 1 (dvV4Spec heap block bufPtrPtr slicePtr dataPtr dq bs cur
        curPhys curSlots deps.varintPhys deps.varintSlots) :=
      Or.inl ⟨rfl, rfl, bufPtrPtr, slicePtr, dataPtr, dq, bs, cur, curPhys, curSlots, by omega, hdv_ok, rfl⟩
    prog_enter; prog_steps_block
    refine wpProgOps_call_ext_gpr2 (xs := [bufPtrPtr]) (by rfl) hcall_dv rfl rfl (F :=
        ptsToUninit (ab 0) 48 ∗ AuthFlexOwn curF block msgPtr curM) ?_ ?_
    · dsimp only [dvV4Spec, mkV4GprSpec]; ipm enter; ipm frame!
    · intro r0 r1
      dsimp only [dvV4Spec, mkV4GprSpec]
      rcases hdv : decodeVarint cur with edv | ⟨keyVal, rest⟩
      · refine pull_exists fun pa' => pull_exists fun sa' => ?_
        rw [sepConj_assoc]; refine pull_pure fun hpe => ?_
        obtain ⟨_, e, hmm, _, hpa', _, hsa'⟩ := loopU_err_of_dk protoPrefixStep_protoAuthenticator_mergeField
          hdv0 hlen_le hgt (by simp [decodeKey, Bind.bind, Except.bind, hdv, Except.toOption]) hloop_eq hb rfl
        prog_steps_block; prog_branch
        ipm enter as [[hb', hs', hd', herr, hh'], ha48, hm]
        ipm have hm' consuming hm by authFlexOwn_to_own curF block msgPtr curM
        ipm have herr1 consuming herr by prostDecodeErrOwn_mono block r1 (by decide : 0 ≤ 1)
        v5_ipm_apply (wp_auth_6 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail tp ab
          .lengthDelimited curM r1 pa' sa' e hab0 hmm
          (by dsimp only [authPhysNeed]; omega) (by dsimp only [authSlotsNeed]; omega))
      · rw [sepConj_assoc]; refine pull_pure fun hr => ?_
        rcases hr with ⟨hr0, hr1⟩; subst hr0; subst r1
        have ⟨hlt_dv, _⟩ := decodeVarint_suffix hdv
        prog_steps_block; prog_steps_block; prog_branch
        · -- Block 21: keyVal >>> 32 ≠ 0 → Block 5 (k = 4, tailBs = leBytes64 keyVal)
          rename_i hhi_ne
          have hdk_none := decodeKey_hi_err hdv (by simpa using hhi_ne)
          obtain ⟨hlin, e, hmm, hp_e, hpa', hs_e, hsa'⟩ := loopU_err_of_dk protoPrefixStep_protoAuthenticator_mergeField
            hdv0 hlen_le hgt hdk_none hloop_eq hb rfl
          prog_enter
          have hsp : ptsToUninit (ab 0) 48 = (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 32) := by
            rw [ptsToUninit_split (ab 0) 8 40 (by decide), ptsToUninit_split (ab 0 + 8#64) 8 32 (by decide), BitVec.add_assoc]; rfl
          rw [hsp]; prog_pure_n 2; prog_store; prog_pure_n 2
          dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, ProofLib.V4.envGet]
          have h5 := wp_auth_5 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail tp ab
            hlin .lengthDelimited curF curM rest 4 (by decide) (leBytes64 keyVal) (by simp)
            curPhys curSlots e hab0 hmm hp_e hs_e hpa' hsa'
          simp only [show (leBytes64 keyVal).length = 8 by simp] at h5
          ipm enter; dsimp only [ProofLib.V4.Val.encodeLE]; v5_ipm_apply h5
        · -- Block 11: keyVal >>> 32 = 0
          rename_i hhi_eq
          have hhi : keyVal >>> 32#64 = 0#64 := by simpa using hhi_eq
          prog_enter; prog_steps_block; prog_branch
          · -- Block 22: (keyVal &&& 7) ≥ 6 → Block 5 (k = 3, tailBs = leBytes64 (keyVal &&& 7))
            rename_i hwt_ge
            have hwt_nlt : ¬ (keyVal &&& 7#64) < 6#64 := by
              intro hlt
              have h1 : (keyVal &&& 7#64).toNat < 6 := by simpa [BitVec.lt_def] using hlt
              have h2 : 6 ≤ (keyVal &&& 7#64).toNat := by simpa [BitVec.ule_iff_toNat_le] using hwt_ge
              omega
            have hdk_none := decodeKey_wt_err hdv hhi hwt_nlt
            obtain ⟨hlin, e, hmm, hp_e, hpa', hs_e, hsa'⟩ := loopU_err_of_dk protoPrefixStep_protoAuthenticator_mergeField
              hdv0 hlen_le hgt hdk_none hloop_eq hb rfl
            prog_enter
            have hsp : ptsToUninit (ab 0) 48 = (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 32) := by
              rw [ptsToUninit_split (ab 0) 8 40 (by decide), ptsToUninit_split (ab 0 + 8#64) 8 32 (by decide), BitVec.add_assoc]; rfl
            rw [hsp]; prog_pure_n 4; prog_store
            dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, ProofLib.V4.envGet]
            have h5 := wp_auth_5 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail tp ab
              hlin .lengthDelimited curF curM rest 3 (by decide) (leBytes64 (keyVal &&& 7#64)) (by simp)
              curPhys curSlots e hab0 hmm hp_e hs_e hpa' hsa'
            simp only [show (leBytes64 (keyVal &&& 7#64)).length = 8 by simp] at h5
            ipm enter; dsimp only [ProofLib.V4.Val.encodeLE]; v5_ipm_apply h5
          · -- Block 12: (keyVal &&& 7) < 6
            rename_i hwt_lt_bv
            have hwt_lt : (keyVal &&& 7#64) < 6#64 := by
              have h1 : ¬ 6 ≤ (keyVal &&& 7#64).toNat := by simpa [BitVec.ule_iff_toNat_le] using hwt_lt_bv
              show (keyVal &&& 7#64).toNat < (6#64).toNat; have : (6#64).toNat = 6 := rfl; omega
            prog_enter; prog_steps_block; prog_branch
            · -- Block 23: tag = 0 → Block 5 (k = 5, tailBs = [])
              rename_i htag0_bv
              have hdk_none := decodeKey_tag0_err hdv hhi hwt_lt (by simpa using htag0_bv)
              obtain ⟨hlin, e, hmm, hp_e, hpa', hs_e, hsa'⟩ := loopU_err_of_dk protoPrefixStep_protoAuthenticator_mergeField
                hdv0 hlen_le hgt hdk_none hloop_eq hb rfl
              prog_enter
              repeat prog_pure
              dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD]
              ipm enter
              v5_ipm_apply (wp_auth_5_empty deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail tp ab
                hlin .lengthDelimited curF curM rest 5 (by decide) curPhys curSlots e hab0 hmm hp_e hs_e hpa' hsa')
            · -- Block 13: tag ≠ 0
              rename_i htag_ne0_bv
              have htag_ne0 : keyVal.truncate 32 >>> 3#32 ≠ 0#32 := by simpa using htag_ne0_bv
              obtain ⟨wt_f, hwt_tr8, hdk⟩ := decodeKey_ok_of_checks hdv hhi hwt_lt htag_ne0
              have hih_next : ∀ (f' : Bool × Bool) (m' : ProtoAuthenticator) (c' : List (BitVec 8)) (p' s' : Nat),
                  c'.length < cur.length → c'.length ≤ rest0.length →
                  mergeLoopBin ProtoAuthenticator.mergeField (rest0.length - (rest0.length - len.toNat)) msg rest0 (rest0.length - len.toNat) 96 =
                    mergeLoopBin ProtoAuthenticator.mergeField (c'.length - (rest0.length - len.toNat)) m' c' (rest0.length - len.toNat) 96 →
                  LoopBudgetU mode ProtoAuthenticator.mergeField authStepCanon deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots 1 physAvail slotsAvail fr0 msg bs 97 f' m' c' (rest0.length - len.toNat) 96 p' s' →
                  (ptsToUninit (ab 0) 48 ∗ AuthFlexOwn f' block msgPtr m' ∗
                    ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs c' ∗ ptsTo dataPtr dq bs ∗ heap p' s') ⊢
                  AuthWp deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail tp ab
                    .lengthDelimited 8
                    [.int .w64 bufPtrPtr, .int .w64 msgPtr, .int .w64 slicePtr,
                      .int .w64 (BitVec.ofNat 64 (rest0.length - len.toNat))] :=
                fun f' m' c' p' s' hlt' hle' hleq' hb' =>
                  ih c'.length (by omega) f' m' c' p' s' (Nat.le_refl _) hle' hleq' hb'
              prog_enter; prog_steps_block; prog_branch
              · -- Block 17: tag = 1 → rootKey
                rename_i ht1_eq_bv
                have ht1_eq : keyVal.truncate 32 >>> 3#32 = 1#32 := by simpa using ht1_eq_bv
                ipm enter
                v5_ipm_apply (wp_auth_bytes_arm deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail tp ab
                  rest0 len hab0 hbs_max hdv0 hr0_le hlen_le true curF curM cur rest keyVal wt_f
                  curPhys curSlots hcur_le hgt hlt_dv hwt_tr8 (by rwa [← ht1_eq]) hloop_eq hb hih_next)
              · -- Block 14: tag ≠ 1
                rename_i ht1_ne_bv
                have ht1_ne : keyVal.truncate 32 >>> 3#32 ≠ 1#32 := by simpa using ht1_ne_bv
                prog_enter; prog_steps_block; prog_branch
                · -- Block 7: tag ≠ 2 → skipField
                  rename_i ht2_ne_bv
                  have ht2_ne : keyVal.truncate 32 >>> 3#32 ≠ 2#32 := by simpa using ht2_ne_bv
                  ipm enter
                  v5_ipm_apply (wp_auth_skip_arm deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail tp ab
                    rest0 len hab0 hbs_max hdv0 hr0_le hlen_le curF curM cur rest keyVal wt_f
                    curPhys curSlots hcur_le hgt hlt_dv hwt_tr8 hdk ht1_ne ht2_ne hloop_eq hb hih_next)
                · -- Block 15: tag = 2 → macKey
                  rename_i ht2_eq_bv
                  have ht2_eq : keyVal.truncate 32 >>> 3#32 = 2#32 := by simpa using ht2_eq_bv
                  ipm enter
                  v5_ipm_apply (wp_auth_bytes_arm deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail tp ab
                    rest0 len hab0 hbs_max hdv0 hr0_le hlen_le false curF curM cur rest keyVal wt_f
                    curPhys curSlots hcur_le hgt hlt_dv hwt_tr8 (by rwa [← ht2_eq]) hloop_eq hb hih_next)

private theorem wp_auth_entry (wt : WireType) (wtVal : BitVec 64)
    (hbs_max : bs.length ≤ deps.maxWireLen)
    (hcan : mode = .canon → (mergeMsgCanon ProtoAuthenticator.mergeField authStepCanon wt fr0 msg bs 97).isSome = true)
    (hwt_tr : wtVal.truncate 8 = wt.toU32.truncate 8)
    (hphys : authPhysNeed deps fr0 msg bs wt ≤ physAvail)
    (hslots : authSlotsNeed deps fr0 msg bs wt ≤ slotsAvail) :
    (AuthFlexOwn fr0 block msgPtr msg ∗
      ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ ptsTo dataPtr dq bs ∗
      heap physAvail slotsAvail) ⊢
    wpProgCall arm64V4Arch .erased authProg (authExt deps) { tlsBase := tp } (fun o _ => onExit o)
      authSymId 0 [.int .w64 wtVal, .int .w64 msgPtr, .int .w64 bufPtrPtr]
      (fun rets => matchGprList 1 rets
        (authPostVal heap block wt msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
          physAvail slotsAvail (authPhysNeed deps fr0 msg bs wt) (authSlotsNeed deps fr0 msg bs wt))) := by
  have hmax_lt := deps.h_maxWireLen_lt; have hep_b := deps.errPhys_bounds; have hes_b := deps.errSlots_bounds
  prog_inline; intro ab _hab_pred
  change _ ⊢ AuthWp deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail tp ab
    wt 0 [.int .w64 wtVal, .int .w64 msgPtr, .int .w64 bufPtrPtr]
  have halloca : midAllocaRes arm64V4Arch.logic spqrMergeAuth_l2.allocas ab ⊢
      ⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 48 := by
    rw [midAllocaRes_arm64_eq]
    have ha : spqrMergeAuth_l2.allocas = [⟨48, 16⟩] := rfl
    rw [ha]; simp only [ProofLib.Arm64.V4.allocaRes, ProofLib.Arm64.V4.allocaResAux, sepConj_emp]
    refine pull_pure fun h => ?_
    ipm enter; ipm goal split; · omega
    · ipm frame!
  have hprep : ((AuthFlexOwn fr0 block msgPtr msg ∗
      ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ ptsTo dataPtr dq bs ∗
      heap physAvail slotsAvail) ∗
      midAllocaRes arm64V4Arch.logic spqrMergeAuth_l2.allocas ab) ⊢
      ⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗
      (ptsToUninit (ab 0) 48 ∗ AuthFlexOwn fr0 block msgPtr msg ∗
        ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs bs ∗ ptsTo dataPtr dq bs ∗
        heap physAvail slotsAvail) := by
    ipm enter as [[hm, hbuf, hd, hh], ha]
    ipm have [hab0, ha48] consuming ha by halloca
    ipm have hcur consuming hbuf by prostSubCursorOwn_init bufPtrPtr slicePtr dataPtr bs
    ipm frame!
  refine AtomSep.Entails.trans hprep (pull_pure fun hab0 => ?_)
  prog_enter; prog_steps_block; prog_branch
  · -- Block 4: wt ≠ .lengthDelimited → store 2 bytes at ab 0 + 8 → Block 5 (k = 6)
    rename_i hwt_ne_bv
    have hwt_ne : wt ≠ .lengthDelimited := by
      intro heq; have h2 := wt_masked_eq_two hwt_tr; rw [heq] at h2
      simp only [beq_self_eq_true, beq_iff_eq] at h2; simp [h2] at hwt_ne_bv
    have hlin : mode = .linear := by
      cases mode with
      | linear => rfl
      | canon =>
        have hc := hcan rfl
        cases wt <;> simp_all [mergeMsgCanon]
    have hmm : mergeMessage ProtoAuthenticator.mergeField wt msg bs 97 =
        .error (.unexpectedWireType .lengthDelimited wt) := by
      cases wt
      · rfl
      · rfl
      · exact absurd rfl hwt_ne
      · rfl
      · rfl
      · rfl
    have hpn_ge : deps.errPhys ≤ authPhysNeed deps fr0 msg bs wt := by
      subst hlin; dsimp only [authPhysNeed, msgPhysNeedU, mergePhysNeed]; rw [hmm]; dsimp only []; omega
    have hsn_ge : deps.errSlots ≤ authSlotsNeed deps fr0 msg bs wt := by
      subst hlin; dsimp only [authSlotsNeed, msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed]; rw [hmm]; dsimp only []; omega
    prog_enter
    have hsp : ptsToUninit (ab 0) 48 =
        (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 2 ∗ ptsToUninit (ab 0 + 10#64) 38) := by
      rw [ptsToUninit_split (ab 0) 8 40 (by decide), ptsToUninit_split (ab 0 + 8#64) 2 38 (by decide), BitVec.add_assoc]; rfl
    rw [hsp]
    repeat prog_pure
    prog_store
    dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, ProofLib.V4.envGet]
    let tailW : List (BitVec 8) :=
      Val.encodeLE .w16 (.int .w16 (ProofLib.V4.bvInsertBits 8 8 (BitVec.zeroExtend 16 (BitVec.truncate 8 wtVal)) 2#16))
    have htl : tailW.length = 2 := rfl
    have h5 := wp_auth_5 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail tp ab
      hlin wt fr0 msg bs 6 (by decide) tailW (by omega) physAvail slotsAvail (.unexpectedWireType .lengthDelimited wt)
      hab0 hmm (by omega) (by omega) (by omega) (by omega)
    simp only [htl] at h5
    ipm enter; v5_ipm_apply h5
  · -- Block 1: wt = .lengthDelimited → call decodeVarint
    rename_i hwt_eq_bv
    have hwt_ld : wt = .lengthDelimited := by
      have h2 := wt_masked_eq_two hwt_tr
      have heq2 : (wtVal.truncate 32 &&& 255#32) = 2#32 := by simpa using hwt_eq_bv
      rw [heq2, beq_self_eq_true] at h2; simpa using h2.symm
    subst hwt_ld
    have ⟨hdv_p, hdv_s⟩ := need_ge_varint_u deps (k := 1) (depth := 97) (by decide) hphys hslots
    have hdv_ok := entry_dv_ok_or_lin hcan
    have hcall_dv : (authExt deps).calls 0 1 (dvV4Spec heap block bufPtrPtr slicePtr dataPtr dq bs bs
        physAvail slotsAvail deps.varintPhys deps.varintSlots) :=
      Or.inl ⟨rfl, rfl, bufPtrPtr, slicePtr, dataPtr, dq, bs, bs, physAvail, slotsAvail, hbs_max, hdv_ok, rfl⟩
    prog_enter; prog_steps_block
    refine wpProgOps_call_ext_gpr2 (xs := [bufPtrPtr]) (by rfl) hcall_dv rfl rfl (F :=
        ptsToUninit (ab 0) 48 ∗ AuthFlexOwn fr0 block msgPtr msg) ?_ ?_
    · dsimp only [dvV4Spec, mkV4GprSpec]; ipm enter; ipm frame!
    · intro r0 r1
      dsimp only [dvV4Spec, mkV4GprSpec]
      rcases hdv0 : decodeVarint bs with edv | ⟨len, rest0⟩
      · refine pull_exists fun pa' => pull_exists fun sa' => ?_
        rw [sepConj_assoc]; refine pull_pure fun hpe => ?_
        have hlin : mode = .linear := by
          cases hdv_ok with
          | inl h => exact h
          | inr h => rcases h with ⟨_, _, h'⟩; rw [hdv0] at h'; exact nomatch h'
        have hmm : mergeMessage ProtoAuthenticator.mergeField .lengthDelimited msg bs 97 = .error edv := by
          simp [mergeMessage, CryptoVerification.LibsignalSpqrV1.Proto.checkWireType, Bind.bind, Except.bind, hdv0]
        have hpn_ge : deps.errPhys ≤ authPhysNeed deps fr0 msg bs .lengthDelimited := by
          subst hlin; dsimp only [authPhysNeed, msgPhysNeedU, mergePhysNeed]; rw [hmm]; dsimp only []; omega
        have hsn_ge : deps.errSlots ≤ authSlotsNeed deps fr0 msg bs .lengthDelimited := by
          subst hlin; dsimp only [authSlotsNeed, msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed]; rw [hmm]; dsimp only []; omega
        prog_steps_block; prog_branch
        ipm enter as [[hb', hs', hd', herr, hh'], ha48, hm]
        ipm have hm' consuming hm by authFlexOwn_to_own fr0 block msgPtr msg
        ipm have herr1 consuming herr by prostDecodeErrOwn_mono block r1 (by decide : 0 ≤ 1)
        v5_ipm_apply (wp_auth_6 deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail tp ab
          .lengthDelimited msg r1 pa' sa' edv hab0 hmm (by omega) (by omega))
      · rw [sepConj_assoc]; refine pull_pure fun hr => ?_
        rcases hr with ⟨hr0, hr1⟩; subst hr0; subst r1
        have ⟨hlt0, hr0_sub⟩ := decodeVarint_suffix hdv0
        have hr0_lt64 : rest0.length < 2 ^ 64 := by omega
        have hopen2 : (ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest0 ∗ ptsTo dataPtr dq bs ∗
            heap physAvail slotsAvail) ∗ (ptsToUninit (ab 0) 48 ∗ AuthFlexOwn fr0 block msgPtr msg) ⊢
            ⌜(rest0.length ≤ bs.length ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧ rest0 = bs.drop (bs.length - rest0.length)) ∧
              (bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
                (dataPtr + BitVec.ofNat 64 (bs.length - rest0.length)).toNat + rest0.length ≤ 2 ^ 64)⌝ ∗
            (ptsToU64 bufPtrPtr .full slicePtr ∗
              ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - rest0.length)) ∗
              ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 rest0.length) ∗
              ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail ∗
              ptsToUninit (ab 0) 48 ∗ AuthFlexOwn fr0 block msgPtr msg) := by
          ipm enter as [[hcur, hd, hh], ha48, hm]
          ipm have hco consuming hcur by open_subCursor bufPtrPtr slicePtr dataPtr bs rest0
          v5_ipm_unpack; ipm frame!
        refine AtomSep.Entails.trans hopen2 (pull_pure fun ⟨hc_sub, hc_bnd⟩ => ?_)
        have hrefold2 : (ptsToU64 bufPtrPtr .full slicePtr ∗
            ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - rest0.length)) ∗
            ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 rest0.length) ∗
            ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail ∗
            ptsToUninit (ab 0) 48 ∗ AuthFlexOwn fr0 block msgPtr msg) ⊢
            (ptsToUninit (ab 0) 48 ∗ AuthFlexOwn fr0 block msgPtr msg ∗
              ProstSubCursorOwn bufPtrPtr slicePtr dataPtr bs rest0 ∗ ptsTo dataPtr dq bs ∗
              heap physAvail slotsAvail) := by
          unfold ProstSubCursorOwn ProstBufCursorOwn; ipm enter; ipm frame!
        prog_steps_block; prog_steps_block; prog_branch
        · -- len ≤ rest0.length → Block 8 (loop)
          rename_i hle_bv
          have hlen_le : len.toNat ≤ rest0.length := by
            have h1 : len.toNat ≤ (BitVec.ofNat 64 rest0.length).toNat := by
              simpa [BitVec.ule_iff_toNat_le] using hle_bv
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr0_lt64] at h1; exact h1
          have hsub_eq : BitVec.ofNat 64 rest0.length - len = BitVec.ofNat 64 (rest0.length - len.toNat) := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr0_lt64]
            rw [Nat.mod_eq_of_lt (show rest0.length - len.toNat < 2 ^ 64 by omega)]; omega
          rw [hsub_eq]
          refine AtomSep.Entails.trans hrefold2 ?_
          have hb0 := loopBudgetU_init protoPrefixStep_protoAuthenticator_mergeField hdv0 hlen_le hcan hphys hslots
          exact wp_auth_loop deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail tp ab
            rest0 len hab0 hbs_max hdv0 hr0_sub (Nat.le_of_lt hlt0) hlen_le
            rest0.length fr0 msg rest0 physAvail slotsAvail (Nat.le_refl _) (Nat.le_refl _) rfl hb0
        · -- rest0.length < len → Block 3 → Block 5 (k = 7)
          rename_i hgt_bv
          have hlen_gt : rest0.length < len.toNat := by
            have h1 : ¬ len.toNat ≤ (BitVec.ofNat 64 rest0.length).toNat := by
              simpa [BitVec.ule_iff_toNat_le] using hgt_bv
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr0_lt64] at h1; omega
          have hlin : mode = .linear := by
            cases mode with
            | linear => rfl
            | canon =>
              have hc := hcan rfl
              simp [mergeMsgCanon, hdv0, Except.toOption, hlen_gt] at hc
          have htake : CryptoVerification.LibsignalSpqrV1.Proto.takeExact len.toNat rest0 = .error .bufferUnderflow := by
            suffices ∀ (n : Nat) (xs : List (BitVec 8)), xs.length < n →
                CryptoVerification.LibsignalSpqrV1.Proto.takeExact n xs = .error .bufferUnderflow from
              this len.toNat rest0 hlen_gt
            intro n; induction n with
            | zero => intro xs h; omega
            | succ n ih =>
              intro xs h
              cases xs with
              | nil => rfl
              | cons b tl =>
                simp only [CryptoVerification.LibsignalSpqrV1.Proto.takeExact, Bind.bind, Except.bind]
                rw [ih tl (by simp at h; omega)]
          have hmm : mergeMessage ProtoAuthenticator.mergeField .lengthDelimited msg bs 97 = .error .bufferUnderflow := by
            simp [mergeMessage, CryptoVerification.LibsignalSpqrV1.Proto.checkWireType, Bind.bind, Except.bind, hdv0, htake]
          have hpn_ge : deps.errPhys ≤ authPhysNeed deps fr0 msg bs .lengthDelimited := by
            subst hlin; dsimp only [authPhysNeed, msgPhysNeedU, mergePhysNeed]; rw [hmm]; dsimp only []; omega
          have hsn_ge : deps.errSlots ≤ authSlotsNeed deps fr0 msg bs .lengthDelimited := by
            subst hlin; dsimp only [authSlotsNeed, msgSlotsNeedU, mergeSlotsNeed, mergePhysNeed]; rw [hmm]; dsimp only []; omega
          refine AtomSep.Entails.trans hrefold2 ?_
          prog_enter
          repeat prog_pure
          dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm, ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map]
          exact wp_auth_5_empty deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail tp ab
            hlin .lengthDelimited fr0 msg rest0 7 (by decide) physAvail slotsAvail .bufferUnderflow
            hab0 hmm (by omega) (by omega) (by omega) (by omega)

end AuthV5

/-- Unified `0-sorry` `AbiCallOk` contract for `prost::encoding::message::merge<Authenticator>`
(`depth = 97`, `maxStack = 1`) over both `.linear` (`MallocngIface`) and `.canon` (`DeserHeap0`). -/
public theorem merge_authenticator_unified_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (fr0 : Bool × Bool) (msg : ProtoAuthenticator)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (wt : WireType) (hbs_max : bs.length ≤ deps.maxWireLen)
    (hcan : mode = .canon → (mergeMsgCanon ProtoAuthenticator.mergeField authStepCanon wt fr0 msg bs 97).isSome = true)
    (hcode : ctx ⊢ CodeAtomLoaded mergeAuthenticatorAtom pl)
    (_h_ro_cst8_48 : ctx ⊢ RODataAtomLoaded cst8_off48Atom pl)
    (hven : AtomNoVeneers pl mergeAuthenticatorAtom.id authenticatorCallOffs) :
    AbiCallOk onExit (pl.atomAddr mergeAuthenticatorAtom.id) ctx
      (prostMessageMergeUnifiedSpec (fun b p _ m => AuthFlexOwn fr0 b p m) ProtoAuthenticatorOwn
        ProtoAuthenticator.mergeField heap block wt 97 1 msgPtr bufPtrPtr slicePtr dataPtr dq
        msg bs physAvail slotsAvail
        (msgPhysNeedU mode ProtoAuthenticator.mergeField authStepCanon deps.stepPhys deps.errPhys 1 wt fr0 msg bs 97)
        (msgSlotsNeedU mode ProtoAuthenticator.mergeField authStepCanon deps.stepSlots deps.errSlots 1 wt fr0 msg bs 97)
        (deps.stackNeedU 0 5360)) := by
  have hlinked := authProg_linked (ext := authExt deps) (mcs := authMcs deps) rfl rfl
    (authExtSound deps) hcode hven
  have hstack : (if authSymId == authSymId then 96 + authMcs deps else authMcs deps) ≤
      (prostMessageMergeUnifiedSpec (fun b p _ m => AuthFlexOwn fr0 b p m) ProtoAuthenticatorOwn
        ProtoAuthenticator.mergeField heap block wt 97 1 msgPtr bufPtrPtr slicePtr dataPtr dq
        msg bs physAvail slotsAvail
        (authPhysNeed deps fr0 msg bs wt) (authSlotsNeed deps fr0 msg bs wt)
        (deps.stackNeedU 0 5360)).stackNeed := by
    cases mode <;>
      dsimp only [authSymId, authMcs, prostMessageMergeUnifiedSpec, SpqrProtoCodecDepsU.stackNeedU,
        SpqrProtoCodecDepsU.levelStackNeed] <;>
      simp only [beq_self_eq_true, ↓reduceIte] <;> omega
  have hcall := abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := authSymId) (ccId := 0)
    (nArgs := 3) (nRets := 1) hlinked (by rfl) hstack
    (preFn := fun xs => match xs with
      | [x0, x1, x2] =>
        ⌜x0.truncate 8 = wt.toU32.truncate 8 ∧ x1 = msgPtr ∧ x2 = bufPtrPtr ∧
          authPhysNeed deps fr0 msg bs wt ≤ physAvail ∧
          authSlotsNeed deps fr0 msg bs wt ≤ slotsAvail⌝ ∗
        AuthFlexOwn fr0 block msgPtr msg ∗ ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
        ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (postFn := fun _ rs =>
      authPostVal heap block wt msgPtr bufPtrPtr slicePtr dataPtr dq msg bs
        physAvail slotsAvail (authPhysNeed deps fr0 msg bs wt) (authSlotsNeed deps fr0 msg bs wt) rs)
    (hPre := fun rb => by
      simp only [aapcs64GprVals, prostMessageMergeUnifiedSpec]
      refine AtomSep.pure_sepConj_elim_left fun ⟨h0, h1, h2, _, _, hp, hs⟩ => ?_
      ipm enter; ipm frame!)
    (hPost := fun rb rb' => by
      simp only [aapcs64GprVals, prostMessageMergeUnifiedSpec, authPostVal]
      rcases mergeMessage ProtoAuthenticator.mergeField wt msg bs 97 with _ | ⟨m', bs'⟩
      · ipm enter; v5_ipm_unpack; ipm frame!
      · ipm enter; v5_ipm_unpack; ipm frame!)
    (hWp := fun xs hlen => by
      match xs, hlen with
      | [wtVal, x1, x2], _ =>
        dsimp only []
        rw [sepConj_comm ctx, sepConj_assoc]
        refine pull_pure fun ⟨hwt_tr, hx1, hx2, hphys, hslots⟩ => ?_
        subst x1; subst x2
        refine AtomSep.Entails.trans (by ipm enter; ipm frame!)
          (wp_auth_entry deps msgPtr bufPtrPtr slicePtr dataPtr dq fr0 msg bs physAvail slotsAvail 0#64
            wt wtVal hbs_max hcan hwt_tr hphys hslots))
  simpa [authExt, authSymAddr, authSymId, authPhysNeed, authSlotsNeed] using hcall

/-- Verified `0-sorry` `AbiCallOk` contract for `prost::encoding::message::merge<Authenticator>`
(`depth = 97`, `maxStack = 1`). -/
public theorem merge_authenticator_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrProtoCodecDeps onExit pl ctx m) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (msg : ProtoAuthenticator) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (wt : WireType) (hbs_max : bs.length ≤ deps.maxWireLen)
    (hcode : ctx ⊢ CodeAtomLoaded mergeAuthenticatorAtom pl)
    (h_ro_cst8_48 : ctx ⊢ RODataAtomLoaded cst8_off48Atom pl)
    (hven : AtomNoVeneers pl mergeAuthenticatorAtom.id authenticatorCallOffs) :
    AbiCallOk onExit (pl.atomAddr mergeAuthenticatorAtom.id) ctx
      (prostMessageMergeSpec ProtoAuthenticatorOwn ProtoAuthenticator.mergeField
        m.Heap m.Block wt 97 1 msgPtr bufPtrPtr slicePtr dataPtr dq msg bs physAvail slotsAvail
        (mergePhysNeed ProtoAuthenticator.mergeField deps.stepPhys deps.errPhys 1 wt msg bs 97)
        (mergeSlotsNeed ProtoAuthenticator.mergeField deps.stepSlots deps.errSlots 1 wt msg bs 97)
        (deps.levelStackNeed 0)) :=
  merge_authenticator_unified_atom_ok (spqrProtoCodecDepsToU deps) msgPtr bufPtrPtr slicePtr dataPtr
    dq (false, false) msg bs physAvail slotsAvail wt hbs_max (fun h => nomatch h) hcode h_ro_cst8_48 hven

end LibsignalBinary.Proofs.Spqr.ProtoMergeAuthEpoch
