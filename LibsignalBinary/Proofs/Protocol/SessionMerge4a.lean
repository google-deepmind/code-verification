/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import

/-!
# `P029` (`SessionStructure::merge_field`) Spec, Frame, & Shared Epilogues (`SessionMerge4a`)

Defines `sessionStructureMergeFieldSpec` (`rfl`-identical to `SessionRecord1`), the `240`-byte
stack frame invariants, and shared epilogues (`+0x760`, `+0x758`, and tail `skip_field` at `+0x1f8`)
for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionMerge4a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk CalleeSavedPreserved StackBelow MachineRegs SepProp SepPersistent
  Dfrac Entails ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn Reaches
  pure_sepConj_intro_left pure_sepConj_elim_left sepExists_intro sepExists_mono sepExists_elim
  sepConj_mono_left sepConj_mono_right sepConj_assoc)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (WireType)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own VecProtoChainOwn OptProtoChainOwn
  OptPendingPreKeyOwn OptPendingKyberOwn ProtoSessionData SessionStructureOwn ProstStackEntry
  ProstKindNonOwning ProstDecodeErrorInnerOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (ProstPushBudgetOk prostPushPhysAfter
  prostPushSlotsAfter prostDecodeErrorPushCallSpec_frameX16 prostDecodeErrorPushCallSpec_frameX30)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn prostBytesMergeSubStack)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (PROTO_LEN_CAP skipUnknownAt
  mergeSessionStructureField ssMergeFieldPhys ssMergeFieldSlots)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (ssMaxVecLen ProstDecodeErrLeOwn
  prostDecodeErrLe_of_err0 prostPushBudget_of_errLe)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (ProtocolMergeExtDeps mergeAllocStack
  chainMergeSubStack chainMergeSubStack_bounds reaches_forget_any uninit_split
  prostDecodeErrLe_after_push)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (
  uSubSkipFieldSpec ProtoMergeEnv SsMergeUnifiedPost
  uSubSkipFieldSpec_frameX16 uSubSkipFieldSpec_frameX30)
open LibsignalBinary.Generated.Protocol (
  rINvXs1_NtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB6_16SessionStructureNtNtCslxaXlBbp2xk_5prost7message7Message11merge_fieldQRShEBaAtom
  libsignal_protocol_rINvXs1_NtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB6_16SessionStructureNtNtCslxaXlBbp2xk_5prost7message7Message11merge_fieldQRShEBaAtom)

abbrev sessionStructureMergeFieldAtom :=
  rINvXs1_NtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB6_16SessionStructureNtNtCslxaXlBbp2xk_5prost7message7Message11merge_fieldQRShEBaAtom
abbrev sessionStructureMergeFieldJtAtom :=
  libsignal_protocol_rINvXs1_NtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB6_16SessionStructureNtNtCslxaXlBbp2xk_5prost7message7Message11merge_fieldQRShEBaAtom

attribute [local simp]
  prostDecodeErrorPushCallSpec_frameX16 prostDecodeErrorPushCallSpec_frameX30
  uSubSkipFieldSpec_frameX16 uSubSkipFieldSpec_frameX30

/-! ## 1. `sessionStructureMergeFieldSpec` & `240`-Byte Frame Invariants -/

/-- `AbiSpec` for `<SessionStructure as Message>::merge_field::<&mut &[u8]>` (`P029`, `703i`). -/
@[expose] def sessionStructureMergeFieldSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (depth tag : Nat) (wt : WireType)
    (selfPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (sd : ProtoSessionData) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 512 + chainMergeSubStack depth m
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1.truncate 32 = BitVec.ofNat 32 tag ∧
      rb.x2.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ rb.x3 = bufPtrPtr ∧
      rb.x4.truncate 32 = BitVec.ofNat 32 depth ∧ 1 ≤ tag ∧ tag < 2 ^ 29 ∧
      2 ≤ depth ∧ depth < 2 ^ 32 ∧ bs.length ≤ PROTO_LEN_CAP ∧
      ssMaxVecLen sd + bs.length ≤ PROTO_LEN_CAP ∧
      ssMergeFieldPhys depth sd tag wt bs ≤ physAvail ∧
      ssMergeFieldSlots depth sd tag wt bs ≤ slotsAvail⌝ ∗
    SessionStructureOwn m.Block selfPtr .full sd ∗
    ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ ptsTo dataPtr dq bs ∗ m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    match mergeSessionStructureField depth sd tag wt bs with
    | some (sd', bs') =>
      ∃ₛ pa sa : Nat,
        ⌜rb'.x0 = 0#64 ∧ physAvail - ssMergeFieldPhys depth sd tag wt bs ≤ pa ∧
          slotsAvail - ssMergeFieldSlots depth sd tag wt bs ≤ sa⌝ ∗
        SessionStructureOwn m.Block selfPtr .full sd' ∗
        ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
        ptsTo dataPtr dq bs ∗ m.Heap pa sa
    | none =>
      ∃ₛ sdErr : ProtoSessionData, ∃ₛ pa sa : Nat,
        ⌜physAvail - ssMergeFieldPhys depth sd tag wt bs ≤ pa ∧
          slotsAvail - ssMergeFieldSlots depth sd tag wt bs ≤ sa⌝ ∗
        SessionStructureOwn m.Block selfPtr .full sdErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrLeOwn m.Block 3 rb'.x0 ∗ m.Heap pa sa

@[simp] theorem sessionStructureMergeFieldSpec_frameX16 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (depth tag : Nat) (wt : WireType)
    (sp bp sl dp : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (bs : List (BitVec 8)) (pa sa : Nat) :
    (sessionStructureMergeFieldSpec m depth tag wt sp bp sl dp dq sd bs pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases mergeSessionStructureField depth sd tag wt bs <;> rfl⟩

@[simp] theorem sessionStructureMergeFieldSpec_frameX30 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (depth tag : Nat) (wt : WireType)
    (sp bp sl dp : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (bs : List (BitVec 8)) (pa sa : Nat) :
    (sessionStructureMergeFieldSpec m depth tag wt sp bp sl dp dq sd bs pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases mergeSessionStructureField depth sd tag wt bs <;> rfl⟩

@[expose] def ssSubStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (depth : Nat) (m : MallocngIface onExit pl) : Nat := 272 + chainMergeSubStack depth m

theorem ssSubStack_bounds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (depth : Nat) (m : MallocngIface onExit pl) (hd2 : 2 ≤ depth) :
    256 + chainMergeSubStack depth m ≤ ssSubStack depth m ∧
    80 + 32 + m.mallocStackNeed ≤ ssSubStack depth m ∧ 96 + m.mallocStackNeed ≤ ssSubStack depth m ∧
    192 + m.mallocStackNeed ≤ ssSubStack depth m ∧ 224 + prostBytesMergeSubStack m ≤ ssSubStack depth m ∧
    96 * ((depth - 1) + 1) + 192 + m.mallocStackNeed ≤ ssSubStack depth m ∧
    112 + m.mallocStackNeed ≤ ssSubStack depth m ∧ 112 + Nat.max 64 m.reallocStackNeed ≤ ssSubStack depth m ∧
    32 + m.mallocStackNeed ≤ ssSubStack depth m ∧
    176 + Nat.max m.mallocStackNeed m.reallocStackNeed ≤ ssSubStack depth m ∧
    m.freeStackNeed ≤ ssSubStack depth m ∧ 48 + m.freeStackNeed ≤ ssSubStack depth m ∧
    96 * (depth + 1) + 192 + m.mallocStackNeed ≤ 512 + chainMergeSubStack depth m := by
  have hb := chainMergeSubStack_bounds depth m hd2
  have hm : m.mallocStackNeed ≤ mergeAllocStack m := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  unfold ssSubStack
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, ?_⟩; unfold chainMergeSubStack; omega

attribute [local irreducible] chainMergeSubStack ssSubStack

theorem mov_w_trunc8 (v : BitVec 64) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 v)))).truncate 8 = v.truncate 8 := by
  ext i; simp

theorem mov_w_trunc32 (v : BitVec 64) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 v)))).truncate 32 = v.truncate 32 := by
  ext i; simp

attribute [local simp] mov_w_trunc8 mov_w_trunc32

theorem ss_sub240_bound {n : Nat} {rb : MachineRegs} (hsp240 : 240 + n ≤ rb.sp.toNat) :
    (rb.sp - 240#64).toNat + 240 ≤ 2 ^ 64 := by
  have hle : (240#64 : BitVec 64) ≤ rb.sp := by rw [BitVec.le_def]; change 240 ≤ rb.sp.toNat; omega
  have hlt := rb.sp.isLt; rw [BitVec.toNat_sub_of_le hle]; change rb.sp.toNat - 240 + 240 ≤ 2 ^ 64; omega

theorem ss_sp0_aligned {n : Nat} {rb : MachineRegs} (hsp : rb.sp.toNat % 16 = 0) (hsp240 : 240 + n ≤ rb.sp.toNat) :
    (rb.sp - 240#64).toNat % 16 = 0 := by
  have hle : (240#64 : BitVec 64) ≤ rb.sp := by rw [BitVec.le_def]; change 240 ≤ rb.sp.toNat; omega
  rw [BitVec.toNat_sub_of_le hle]; change (rb.sp.toNat - 240) % 16 = 0; omega

@[expose] def SsSavedRegs (rb r : MachineRegs) : Prop :=
  r.sp = rb.sp - 240#64 ∧ r.x29 = (rb.sp - 240#64) + 176#64 ∧
  r.x25 = rb.x25 ∧ r.x26 = rb.x26 ∧ r.x27 = rb.x27 ∧ r.x28 = rb.x28 ∧
  r.simd.v9.truncate 64 = rb.simd.v9.truncate 64 ∧ r.simd.v10.truncate 64 = rb.simd.v10.truncate 64 ∧
  r.simd.v11.truncate 64 = rb.simd.v11.truncate 64 ∧ r.simd.v12.truncate 64 = rb.simd.v12.truncate 64 ∧
  r.simd.v13.truncate 64 = rb.simd.v13.truncate 64 ∧ r.simd.v14.truncate 64 = rb.simd.v14.truncate 64 ∧
  r.simd.v15.truncate 64 = rb.simd.v15.truncate 64

theorem ssSavedRegs_upd {rb r1 : MachineRegs} (r2 : MachineRegs) (hs : SsSavedRegs rb r1)
    (hsp : r2.sp = rb.sp - 240#64 := by rfl) (hx29 : r2.x29 = (rb.sp - 240#64) + 176#64 := by rfl)
    (hx25 : r2.x25 = r1.x25 := by rfl) (hx26 : r2.x26 = r1.x26 := by rfl)
    (hx27 : r2.x27 = r1.x27 := by rfl) (hx28 : r2.x28 = r1.x28 := by rfl)
    (hv9 : r2.simd.v9 = r1.simd.v9 := by rfl) (hv10 : r2.simd.v10 = r1.simd.v10 := by rfl)
    (hv11 : r2.simd.v11 = r1.simd.v11 := by rfl) (hv12 : r2.simd.v12 = r1.simd.v12 := by rfl)
    (hv13 : r2.simd.v13 = r1.simd.v13 := by rfl) (hv14 : r2.simd.v14 = r1.simd.v14 := by rfl)
    (hv15 : r2.simd.v15 = r1.simd.v15 := by rfl) : SsSavedRegs rb r2 := by
  rcases hs with ⟨_, _, h25, h26, h27, h28, d9, d10, d11, d12, d13, d14, d15⟩
  refine ⟨hsp, hx29, hx25.trans h25, hx26.trans h26, hx27.trans h27, hx28.trans h28, ?_⟩
  rw [hv9, hv10, hv11, hv12, hv13, hv14, hv15]; exact ⟨d9, d10, d11, d12, d13, d14, d15⟩

theorem ssSavedRegs_post_call {rb r1 rMid rbRet : MachineRegs} (rCur : MachineRegs)
    (hs : SsSavedRegs rb r1) (hcall : CalleeSavedPreserved rMid rbRet)
    (hsp : rCur.sp = rb.sp - 240#64 := by rfl) (hx29 : rCur.x29 = (rb.sp - 240#64) + 176#64 := by rfl)
    (hx25 : rCur.x25 = r1.x25 := by rfl) (hx26 : rCur.x26 = r1.x26 := by rfl)
    (hx27 : rCur.x27 = r1.x27 := by rfl) (hx28 : rCur.x28 = r1.x28 := by rfl)
    (hm9 : rMid.simd.v9 = r1.simd.v9 := by rfl) (hm10 : rMid.simd.v10 = r1.simd.v10 := by rfl)
    (hm11 : rMid.simd.v11 = r1.simd.v11 := by rfl) (hm12 : rMid.simd.v12 = r1.simd.v12 := by rfl)
    (hm13 : rMid.simd.v13 = r1.simd.v13 := by rfl) (hm14 : rMid.simd.v14 = r1.simd.v14 := by rfl)
    (hm15 : rMid.simd.v15 = r1.simd.v15 := by rfl)
    (hc9 : rCur.simd.v9 = rbRet.simd.v9 := by rfl) (hc10 : rCur.simd.v10 = rbRet.simd.v10 := by rfl)
    (hc11 : rCur.simd.v11 = rbRet.simd.v11 := by rfl) (hc12 : rCur.simd.v12 = rbRet.simd.v12 := by rfl)
    (hc13 : rCur.simd.v13 = rbRet.simd.v13 := by rfl) (hc14 : rCur.simd.v14 = rbRet.simd.v14 := by rfl)
    (hc15 : rCur.simd.v15 = rbRet.simd.v15 := by rfl) : SsSavedRegs rb rCur := by
  rcases hs with ⟨_, _, h25, h26, h27, h28, d9, d10, d11, d12, d13, d14, d15⟩
  refine ⟨hsp, hx29, hx25.trans h25, hx26.trans h26, hx27.trans h27, hx28.trans h28, ?_⟩
  rw [hc9, hc10, hc11, hc12, hc13, hc14, hc15]
  exact ⟨hcall.d9_eq.trans ((congrArg (·.truncate 64) hm9).trans d9), hcall.d10_eq.trans ((congrArg (·.truncate 64) hm10).trans d10),
    hcall.d11_eq.trans ((congrArg (·.truncate 64) hm11).trans d11), hcall.d12_eq.trans ((congrArg (·.truncate 64) hm12).trans d12),
    hcall.d13_eq.trans ((congrArg (·.truncate 64) hm13).trans d13), hcall.d14_eq.trans ((congrArg (·.truncate 64) hm14).trans d14),
    hcall.d15_eq.trans ((congrArg (·.truncate 64) hm15).trans d15)⟩

theorem ss_csp_of_epilogue {rb rMid rEnd : MachineRegs} (hs : SsSavedRegs rb rMid)
    (hx19 : rEnd.x19 = rb.x19 := by rfl) (hx20 : rEnd.x20 = rb.x20 := by rfl)
    (hx21 : rEnd.x21 = rb.x21 := by rfl) (hx22 : rEnd.x22 = rb.x22 := by rfl)
    (hx23 : rEnd.x23 = rb.x23 := by rfl) (hx24 : rEnd.x24 = rb.x24 := by rfl)
    (hx25 : rEnd.x25 = rMid.x25 := by rfl) (hx26 : rEnd.x26 = rMid.x26 := by rfl)
    (hx27 : rEnd.x27 = rMid.x27 := by rfl) (hx28 : rEnd.x28 = rMid.x28 := by rfl)
    (hx29 : rEnd.x29 = rb.x29 := by rfl) (hsp : rEnd.sp = rb.sp := by rfl)
    (hv8 : rEnd.simd.v8 = BitVec.zeroExtend 128 (BitVec.truncate 64 rb.simd.v8) := by rfl)
    (hv9 : rEnd.simd.v9 = rMid.simd.v9 := by rfl) (hv10 : rEnd.simd.v10 = rMid.simd.v10 := by rfl)
    (hv11 : rEnd.simd.v11 = rMid.simd.v11 := by rfl) (hv12 : rEnd.simd.v12 = rMid.simd.v12 := by rfl)
    (hv13 : rEnd.simd.v13 = rMid.simd.v13 := by rfl) (hv14 : rEnd.simd.v14 = rMid.simd.v14 := by rfl)
    (hv15 : rEnd.simd.v15 = rMid.simd.v15 := by rfl) : CalleeSavedPreserved rb rEnd := by
  rcases hs with ⟨_, _, h25, h26, h27, h28, d9, d10, d11, d12, d13, d14, d15⟩
  exact ⟨hx19, hx20, hx21, hx22, hx23, hx24, hx25.trans h25, hx26.trans h26, hx27.trans h27, hx28.trans h28, hx29, hsp,
    by rw [hv8]; ext i; simp, (congrArg (·.truncate 64) hv9).trans d9, (congrArg (·.truncate 64) hv10).trans d10,
    (congrArg (·.truncate 64) hv11).trans d11, (congrArg (·.truncate 64) hv12).trans d12,
    (congrArg (·.truncate 64) hv13).trans d13, (congrArg (·.truncate 64) hv14).trans d14,
    (congrArg (·.truncate 64) hv15).trans d15⟩

@[expose] def SsSavedArea (rb : MachineRegs) (subStack : Nat) : SepProp :=
  StackBelow (rb.sp - 240#64) subStack ∗
  ptsTo (rb.sp - 240#64 + 160#64) .full (leBytes64 (rb.simd.v8.truncate 64)) ∗
  ptsToUninit (rb.sp - 240#64 + 168#64) 8 ∗
  ptsTo (rb.sp - 240#64 + 176#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo (rb.sp - 240#64 + 192#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsTo (rb.sp - 240#64 + 208#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (rb.sp - 240#64 + 224#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

@[expose] def SsMergePost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (depth : Nat)
    (selfPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (res : Option (ProtoSessionData × List (BitVec 8)))
    (physOut slotsOut : Nat) (rb : MachineRegs) : BitVec 64 → SepProp :=
  fun pc' =>
    ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
      ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (512 + chainMergeSubStack depth m) ∗
      match res with
      | some (sd', bs') =>
        ∃ₛ pa sa : Nat, ⌜rb'.x0 = 0#64 ∧ physOut ≤ pa ∧ slotsOut ≤ sa⌝ ∗
          SessionStructureOwn m.Block selfPtr .full sd' ∗
          ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
          ptsTo dataPtr dq bs ∗ m.Heap pa sa
      | none =>
        ∃ₛ sdErr : ProtoSessionData, ∃ₛ pa sa : Nat, ⌜physOut ≤ pa ∧ slotsOut ≤ sa⌝ ∗
          SessionStructureOwn m.Block selfPtr .full sdErr ∗
          ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
          ProstDecodeErrLeOwn m.Block 3 rb'.x0 ∗ m.Heap pa sa

theorem pack_session_structure (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (sd : ProtoSessionData) (hbnd : ptr.toNat + 344 ≤ 2 ^ 64) :
    (RustVecU8Own block ptr .full sd.localIdentityPublic ∗
     RustVecU8Own block (ptr + 0x18#64) .full sd.remoteIdentityPublic ∗
     RustVecU8Own block (ptr + 0x30#64) .full sd.rootKey ∗
     VecProtoChainOwn block (ptr + 0x48#64) .full sd.receiverChains ∗
     RustVecU8Own block (ptr + 0x60#64) .full sd.aliceBaseKey ∗
     RustVecU8Own block (ptr + 0x78#64) .full sd.pqRatchetState ∗
     OptProtoChainOwn block (ptr + 0x90#64) .full sd.senderChain ∗
     OptPendingPreKeyOwn block (ptr + 0xf8#64) .full sd.pendingPreKey ∗
     OptPendingKyberOwn block (ptr + 0x128#64) .full sd.pendingKyberPreKey ∗
     ptsToU32 (ptr + 0x148#64) .full sd.sessionVersion ∗
     ptsToU32 (ptr + 0x14c#64) .full sd.previousCounter ∗
     ptsToU32 (ptr + 0x150#64) .full sd.remoteRegistrationId ∗
     ptsToU32 (ptr + 0x154#64) .full sd.localRegistrationId) ⊢
    SessionStructureOwn block ptr .full sd := pure_sepConj_intro_left hbnd (by sep_frame)

theorem ss_stackNeed_eq {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (depth : Nat) (m : MallocngIface onExit pl) : ssSubStack depth m + 240 = 512 + chainMergeSubStack depth m := by
  unfold ssSubStack; omega

theorem ss_uninit160_8_8_144 (sp0 : BitVec 64) (hsp0_bd : sp0.toNat + 240 ≤ 2 ^ 64) :
    ptsToUninit sp0 160 = (ptsToUninit sp0 8 ∗ ptsToUninit (sp0 + 8#64) 8 ∗ ptsToUninit (sp0 + 16#64) 144) := by
  have h0 : ptsToUninit sp0 160 = ptsToUninit (sp0 + 0#64) (160 - 0) := by rw [BitVec.add_zero]
  rw [h0, uninit_split sp0 0 8 160 (by omega) (by omega), uninit_split sp0 8 8 160 (by omega) (by omega), BitVec.add_zero]

theorem add_off_bound {ptr : BitVec 64} {off sz : Nat} (h344 : ptr.toNat + 344 ≤ 2 ^ 64) (hle : off + sz ≤ 344) :
    (ptr + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  have hoff : (BitVec.ofNat 64 off).toNat = off := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have := Nat.mod_le (ptr.toNat + off) (2 ^ 64); rw [BitVec.toNat_add, hoff]; omega

/-- Unified `AbiSpec` for `<SessionStructure as Message>::merge_field::<&mut &[u8]>` (`P029`, `703i`). -/
@[expose] def uSessionStructureMergeFieldSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx) (depth tag : Nat) (wt : WireType)
    (selfPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 512 + E.chainSubStack depth
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1.truncate 32 = BitVec.ofNat 32 tag ∧
      rb.x2.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ rb.x3 = bufPtrPtr ∧
      rb.x4.truncate 32 = BitVec.ofNat 32 depth ∧ 1 ≤ tag ∧ tag < 2 ^ 29 ∧
      2 ≤ depth ∧ depth < 2 ^ 32 ∧ bs.length ≤ E.lenCap ∧
      ssMaxVecLen sd + bs.length ≤ E.lenCap ∧
      E.ssFieldP depth sd tag wt bs ≤ physAvail ∧ E.ssFieldS depth sd tag wt bs ≤ slotsAvail⌝ ∗
    SessionStructureOwn E.Block selfPtr .full sd ∗
    ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ ptsTo dataPtr dq bs ∗ E.Heap physAvail slotsAvail
  post := fun _ rb' =>
    match mergeSessionStructureField depth sd tag wt bs with
    | some (sd', bs') =>
      ⌜rb'.x0 = 0#64⌝ ∗ SessionStructureOwn E.Block selfPtr .full sd' ∗
      ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
      ptsTo dataPtr dq bs ∗ E.Heap (physAvail - E.ssFieldP depth sd tag wt bs) (slotsAvail - E.ssFieldS depth sd tag wt bs)
    | none =>
      ∃ₛ sdErr : ProtoSessionData, SessionStructureOwn E.Block selfPtr .full sdErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrLeOwn E.Block 3 rb'.x0 ∗
        E.ErrHeap 2 (physAvail - E.ssFieldP depth sd tag wt bs) (slotsAvail - E.ssFieldS depth sd tag wt bs)

@[simp] theorem uSessionStructureMergeFieldSpec_frameX16 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx)
    (depth tag : Nat) (wt : WireType) (sp bp sl dp : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData)
    (bs : List (BitVec 8)) (pa sa : Nat) :
    (uSessionStructureMergeFieldSpec E depth tag wt sp bp sl dp dq sd bs pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases mergeSessionStructureField depth sd tag wt bs <;> rfl⟩

@[simp] theorem uSessionStructureMergeFieldSpec_frameX30 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx)
    (depth tag : Nat) (wt : WireType) (sp bp sl dp : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData)
    (bs : List (BitVec 8)) (pa sa : Nat) :
    (uSessionStructureMergeFieldSpec E depth tag wt sp bp sl dp dq sd bs pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases mergeSessionStructureField depth sd tag wt bs <;> rfl⟩

theorem ssSubStack_eq_of_stacks {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx) (m : MallocngIface onExit pl) (depth : Nat)
    (hm : m.mallocStackNeed = E.mallocStackNeed) (hr : m.reallocStackNeed = E.reallocStackNeed)
    (hf : m.freeStackNeed = E.freeStackNeed) : ssSubStack depth m = E.ssSubStack depth := by
  unfold ssSubStack ProtoMergeEnv.ssSubStack; rw [E.chainSubStack_eq_of_stacks m depth hm hr hf]

/-! ## 2. Unified `P029` Error-Bridge Combinators & Shared Epilogues (`+0x760`, `+0x758`, `+0x1f8`) -/

private theorem ssMergePost_to_unified_none {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx) (mErr : MallocngIface onExit pl)
    (depth : Nat) (selfPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (paFloorE saFloorE physOut slotsOut : Nat) (rb : MachineRegs)
    (hBlk : mErr.Block = E.Block) (hm : mErr.mallocStackNeed = E.mallocStackNeed)
    (hr : mErr.reallocStackNeed = E.reallocStackNeed) (hf : mErr.freeStackNeed = E.freeStackNeed)
    (hHeap : ∀ pa' sa', paFloorE ≤ pa' → saFloorE ≤ sa' → mErr.Heap pa' sa' ⊢ E.ErrHeap 2 physOut slotsOut)
    (pc' : BitVec 64) :
    SsMergePost mErr depth selfPtr bufPtrPtr slicePtr dataPtr dq bs none paFloorE saFloorE rb pc' ⊢
      SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs none physOut slotsOut rb pc' := by
  unfold SsMergePost SsMergeUnifiedPost; rw [E.chainSubStack_eq_of_stacks mErr depth hm hr hf, hBlk]
  refine sepConj_mono_right _ (sepExists_mono fun _ => sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepExists_mono fun _ => sepExists_elim fun pa' => sepExists_elim fun sa' =>
      pure_sepConj_elim_left fun ⟨hp', hs'⟩ => ?_))))
  sep_rw [hHeap pa' sa' hp' hs']; sep_perm

theorem reaches_ss_err_from_heap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {pc : BitVec 64} {Pre P : SepProp}
    (E : ProtoMergeEnv onExit pl ctx) (depth : Nat)
    (selfPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (res : Option (ProtoSessionData × List (BitVec 8))) (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hres : res = none) (hp : physOut + E.errP ≤ paCur) (hs : slotsOut + E.errS ≤ saCur)
    (hextract : Pre ⊢ E.Heap paCur saCur ∗ P)
    (hk : ∀ (mErr : MallocngIface onExit pl) (paE saE paFloorE saFloorE : Nat),
      mErr.Block = E.Block → chainMergeSubStack depth mErr = E.chainSubStack depth →
      ssSubStack depth mErr = E.ssSubStack depth → ProtocolMergeExtDeps onExit pl ctx mErr → (ctx ⊢ mErr.Ctx) →
      paFloorE + mallocPhysCost 72 + mallocPhysCost 128 ≤ paE →
      saFloorE + mallocSlotsCost 72 + mallocSlotsCost 128 ≤ saE →
      Reaches onExit pc (P ∗ mErr.Heap paE saE)
        (SsMergePost mErr depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res paFloorE saFloorE rb)) :
    Reaches onExit pc Pre
      (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  subst hres
  exact E.enter_err_from_heap (targetTier := 2) (by decide) hp hs hextract
    fun mErr paE saE paFloorE saFloorE hBlk hm hr hf hext hmErr hpaE hsaE hHeap =>
      Reaches.mono_post
        (ssMergePost_to_unified_none E mErr depth selfPtr bufPtrPtr slicePtr dataPtr dq bs paFloorE saFloorE physOut slotsOut rb hBlk hm hr hf hHeap)
        (hk mErr paE saE paFloorE saFloorE hBlk (E.chainSubStack_eq_of_stacks mErr depth hm hr hf)
          (ssSubStack_eq_of_stacks E mErr depth hm hr hf) hext hmErr hpaE hsaE)

theorem reaches_ss_err_from_tier {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {pc : BitVec 64} {Pre P : SepProp}
    (E : ProtoMergeEnv onExit pl ctx) (srcTier depth : Nat)
    (selfPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (res : Option (ProtoSessionData × List (BitVec 8))) (errPIn errSIn physOut slotsOut : Nat) (rb : MachineRegs)
    (hsrc : srcTier < 2) (hres : res = none)
    (hp : physOut + E.errPushP ≤ errPIn) (hs : slotsOut + E.errPushS ≤ errSIn)
    (hextract : Pre ⊢ E.ErrHeap srcTier errPIn errSIn ∗ P)
    (hk : ∀ (mErr : MallocngIface onExit pl) (paE saE paFloorE saFloorE : Nat),
      mErr.Block = E.Block → chainMergeSubStack depth mErr = E.chainSubStack depth →
      ssSubStack depth mErr = E.ssSubStack depth → ProtocolMergeExtDeps onExit pl ctx mErr → (ctx ⊢ mErr.Ctx) →
      paFloorE + mallocPhysCost 128 ≤ paE → saFloorE + mallocSlotsCost 128 ≤ saE →
      Reaches onExit pc (P ∗ mErr.Heap paE saE)
        (SsMergePost mErr depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res paFloorE saFloorE rb)) :
    Reaches onExit pc Pre
      (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  subst hres
  exact E.enter_err_from_tier (srcTier := srcTier) (targetTier := 2) hsrc (by decide) hp hs hextract
    fun mErr paE saE paFloorE saFloorE hBlk hm hr hf hext hmErr hpaE hsaE hHeap =>
      Reaches.mono_post
        (ssMergePost_to_unified_none E mErr depth selfPtr bufPtrPtr slicePtr dataPtr dq bs paFloorE saFloorE physOut slotsOut rb hBlk hm hr hf hHeap)
        (hk mErr paE saE paFloorE saFloorE hBlk (E.chainSubStack_eq_of_stacks mErr depth hm hr hf)
          (ssSubStack_eq_of_stacks E mErr depth hm hr hf) hext hmErr hpaE hsaE)

/-- `+0x760..+0x778`: unified `Ok` return epilogue (`r.x0 = 0#64`). -/
theorem ss_ok_ret_at_760 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (depth : Nat)
    (selfPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (sdCur : ProtoSessionData)
    (bs cur : List (BitVec 8)) (res : Option (ProtoSessionData × List (BitVec 8)))
    (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp512 : 512 + E.chainSubStack depth ≤ rb.sp.toNat)
    (hres : res = some (sdCur, cur)) (hpa : physOut ≤ paCur) (hsa : slotsOut ≤ saCur)
    (hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl)
    (hs : SsSavedRegs rb r) (hx0 : r.x0 = 0#64) :
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x760#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (E.ssSubStack depth) ∗ ptsToUninit (rb.sp - 240#64) 160 ∗
        SessionStructureOwn E.Block selfPtr .full sdCur ∗
        ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) cur ∗
        ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
      (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  subst hres
  have hsp240 : 240 + E.ssSubStack depth ≤ rb.sp.toNat := by rw [Nat.add_comm, E.ss_stackNeed_eq]; exact hsp512
  have hsp0_bd := ss_sub240_bound hsp240; have hsp_al := ss_sp0_aligned hsp hsp240
  dsimp only [SsSavedArea, SsMergeUnifiedPost]
  have h1 := hs.1; have h2 := hs.2.1
  have hr_eq : r = { r with x0 := 0#64, x29 := (rb.sp - 240#64) + 176#64, sp := rb.sp - 240#64 } := by
    cases r; dsimp at h1 h2 hx0; subst h1 h2 hx0; rfl
  rw [hr_eq]; sym_steps; sym_stack_free; rw [E.ss_stackNeed_eq]; sym_bind_regs rEnd
  refine Carbon.Reaches.ret (rb0 := rb) (Q := fun rb' => StackBelow rb.sp (512 + E.chainSubStack depth) ∗
    ⌜rb'.x0 = 0#64⌝ ∗ SessionStructureOwn E.Block selfPtr .full sdCur ∗
    ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) cur ∗
    ptsTo dataPtr dq bs ∗ E.Heap physOut slotsOut) rfl (ss_csp_of_epilogue (rEnd := rEnd) hs) ?_
  refine Entails.trans ?_ (Carbon.bupd_intro _)
  sep_rw [E.Heap_mono hpa hsa]
  have hp : (SessionStructureOwn E.Block selfPtr .full sdCur ∗
      ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) cur ∗
      ptsTo dataPtr dq bs ∗ E.Heap physOut slotsOut) ⊢ (⌜rEnd.x0 = 0#64⌝ ∗
      SessionStructureOwn E.Block selfPtr .full sdCur ∗
      ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) cur ∗
      ptsTo dataPtr dq bs ∗ E.Heap physOut slotsOut) := pure_sepConj_intro_left rfl Entails.rfl
  sep_rw [hp]; sep_frame

/-- `+0x760..+0x778`: shared `Err` return epilogue (`r.x0 = errPtr`, `ProstDecodeErrLeOwn 3`). -/
theorem ss_err_ret_at_760 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (depth : Nat)
    (selfPtr bufPtrPtr slicePtr dataPtr errPtr : BitVec 64) (dq : Dfrac)
    (sdCur : ProtoSessionData) (bs : List (BitVec 8))
    (res : Option (ProtoSessionData × List (BitVec 8)))
    (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp512 : 512 + chainMergeSubStack depth m ≤ rb.sp.toNat)
    (hres : res = none) (hpa : physOut ≤ paCur) (hsa : slotsOut ≤ saCur)
    (hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl)
    (hs : SsSavedRegs rb r) (hx0 : r.x0 = errPtr) :
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x760#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (ssSubStack depth m) ∗ ptsToUninit (rb.sp - 240#64) 160 ∗
        SessionStructureOwn m.Block selfPtr .full sdCur ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ ProstDecodeErrLeOwn m.Block 3 errPtr ∗ m.Heap paCur saCur)
      (SsMergePost m depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  subst hres
  have hsp240 : 240 + ssSubStack depth m ≤ rb.sp.toNat := by rw [Nat.add_comm, ss_stackNeed_eq]; exact hsp512
  have hsp0_bd := ss_sub240_bound hsp240; have hsp_al := ss_sp0_aligned hsp hsp240
  dsimp only [SsSavedArea, SsMergePost]
  have h1 := hs.1; have h2 := hs.2.1
  have hr_eq : r = { r with x0 := errPtr, x29 := (rb.sp - 240#64) + 176#64, sp := rb.sp - 240#64 } := by
    cases r; dsimp at h1 h2 hx0; subst h1 h2 hx0; rfl
  rw [hr_eq]; sym_steps; sym_stack_free; rw [ss_stackNeed_eq]; sym_bind_regs rEnd
  refine Carbon.Reaches.ret (rb0 := rb) (Q := fun rb' => StackBelow rb.sp (512 + chainMergeSubStack depth m) ∗
    (∃ₛ sdErr : ProtoSessionData, ∃ₛ pa sa : Nat, ⌜physOut ≤ pa ∧ slotsOut ≤ sa⌝ ∗
      SessionStructureOwn m.Block selfPtr .full sdErr ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
      ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ ProstDecodeErrLeOwn m.Block 3 rb'.x0 ∗ m.Heap pa sa))
    rfl (ss_csp_of_epilogue (rEnd := rEnd) hs) ?_
  refine Entails.trans ?_ (Carbon.bupd_intro _)
  have hpack : (SessionStructureOwn m.Block selfPtr .full sdCur ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
      ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ ProstDecodeErrLeOwn m.Block 3 errPtr ∗ m.Heap paCur saCur) ⊢
      ∃ₛ sdE, ∃ₛ pa, ∃ₛ sa, ⌜physOut ≤ pa ∧ slotsOut ≤ sa⌝ ∗
        SessionStructureOwn m.Block selfPtr .full sdE ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ ProstDecodeErrLeOwn m.Block 3 rEnd.x0 ∗ m.Heap pa sa := by
    refine Entails.trans ?_ (sepExists_intro _ sdCur)
    refine Entails.trans ?_ (sepExists_intro _ paCur)
    refine Entails.trans ?_ (sepExists_intro _ saCur)
    exact pure_sepConj_intro_left ⟨hpa, hsa⟩ Entails.rfl
  sep_rw [hpack]; sep_frame

private theorem ss_err_push_inner_at_758 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (depth : Nat)
    (selfPtr bufPtrPtr slicePtr dataPtr errPtr msgPtr msgLen fieldPtr fieldLen : BitVec 64)
    (dq : Dfrac) (kindBytes : List (BitVec 8)) (cap : Nat) (es : List ProstStackEntry)
    (sdCur : ProtoSessionData) (bs : List (BitVec 8))
    (res : Option (ProtoSessionData × List (BitVec 8))) (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp512 : 512 + chainMergeSubStack depth m ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hres : res = none)
    (hno : ProstKindNonOwning kindBytes) (hes_le2 : es.length ≤ 2)
    (hbud : ProstPushBudgetOk cap es.length paCur saCur)
    (hcap4 : DefsSpecsWire.prostPushCapAfter cap es.length = 4)
    (hpa_p : physOut ≤ prostPushPhysAfter cap es.length paCur)
    (hsa_p : slotsOut ≤ prostPushSlotsAfter cap es.length saCur)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl)
    (hext : ProtocolMergeExtDeps onExit pl ctx m) (hs : SsSavedRegs rb r)
    (hx0 : r.x0 = rb.sp - 240#64 + 8#64) (hx1 : r.x1 = msgPtr) (hx2 : r.x2 = msgLen)
    (hx3 : r.x3 = fieldPtr) (hx4 : r.x4 = fieldLen) :
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x758#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (ssSubStack depth m) ∗ ptsToUninit (rb.sp - 240#64) 8 ∗
        ptsToU64 (rb.sp - 240#64 + 8#64) .full errPtr ∗ ptsToUninit (rb.sp - 240#64 + 16#64) 144 ∗
        SessionStructureOwn m.Block selfPtr .full sdCur ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrorInnerOwn m.Block errPtr kindBytes cap es ∗ m.Heap paCur saCur)
      (SsMergePost m depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hsp240 : 240 + ssSubStack depth m ≤ rb.sp.toNat := by rw [Nat.add_comm, ss_stackNeed_eq]; exact hsp512
  have hsp0_bd := ss_sub240_bound hsp240; have hsp_al := ss_sp0_aligned hsp hsp240
  have hpush_st := (ssSubStack_bounds depth m hd2).2.2.2.2.2.2.2.2.2.1
  have hv758 := hpl.no_veneers sessionStructureMergeFieldAtom.id 0x758
  dsimp only [SsSavedArea]
  have h1 := hs.1; have h2 := hs.2.1
  have hr_eq : r = { r with
      x0 := rb.sp - 240#64 + 8#64, x1 := msgPtr, x2 := msgLen, x3 := fieldPtr, x4 := fieldLen,
      x29 := (rb.sp - 240#64) + 176#64, sp := rb.sp - 240#64 } := by
    cases r; dsimp at h1 h2 hx0 hx1 hx2 hx3 hx4; subst h1 h2 hx0 hx1 hx2 hx3 hx4; rfl
  rw [hr_eq]
  let entry : ProstStackEntry := ⟨msgPtr, msgLen, fieldPtr, fieldLen⟩
  have hpure : rb.sp - 240#64 + 8#64 = rb.sp - 240#64 + 8#64 ∧ msgPtr = entry.msgPtr ∧
      msgLen = entry.msgLen ∧ fieldPtr = entry.fieldPtr ∧ fieldLen = entry.fieldLen ∧
      ProstPushBudgetOk cap es.length paCur saCur := ⟨rfl, rfl, rfl, rfl, rfl, hbud⟩
  sym_call (hext.prost_err_push_ok (rb.sp - 240#64 + 8#64) .full errPtr kindBytes cap es entry paCur saCur)
  have hcall_cs : CalleeSavedPreserved _ _ := ‹_›
  sym_steps to 0x760; sym_bind_regs rCur
  sep_rw [prostDecodeErrLe_after_push m.Block 3 errPtr kindBytes cap es entry hno (by omega) hcap4]
  refine reaches_forget_any (rb.sp - 240#64 + 8#64) (leBytes64 errPtr) 8 (by simp [leBytes64])
    (by dsimp [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (by dsimp only [SsSavedArea]; rw [ss_uninit160_8_8_144 (rb.sp - 240#64) hsp0_bd]; sep_frame)
    (ss_err_ret_at_760 (r := rCur) m depth selfPtr bufPtrPtr slicePtr dataPtr errPtr dq sdCur bs res
      (prostPushPhysAfter cap es.length paCur) (prostPushSlotsAfter cap es.length saCur)
      physOut slotsOut rb hsp hsp512 hres hpa_p hsa_p hcode (ssSavedRegs_post_call rCur hs hcall_cs) rfl)

/-- `+0x758..+0x778`: pushes `("SessionStructure", field)` onto `ProstDecodeErrLeOwn m.Block 2`
(spending at most `malloc 128`) and returns `ProstDecodeErrLeOwn m.Block 3`. -/
theorem ss_err_push_le2_at_758 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (depth : Nat)
    (selfPtr bufPtrPtr slicePtr dataPtr errPtr msgPtr msgLen fieldPtr fieldLen : BitVec 64)
    (dq : Dfrac) (sdCur : ProtoSessionData) (bs : List (BitVec 8))
    (res : Option (ProtoSessionData × List (BitVec 8))) (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp512 : 512 + chainMergeSubStack depth m ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hres : res = none)
    (hpa128 : mallocPhysCost 128 ≤ paCur) (hsa128 : mallocSlotsCost 128 ≤ saCur)
    (hpa : physOut ≤ paCur - mallocPhysCost 128) (hsa : slotsOut ≤ saCur - mallocSlotsCost 128)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl)
    (hext : ProtocolMergeExtDeps onExit pl ctx m) (hs : SsSavedRegs rb r)
    (hx0 : r.x0 = rb.sp - 240#64 + 8#64) (hx1 : r.x1 = msgPtr) (hx2 : r.x2 = msgLen)
    (hx3 : r.x3 = fieldPtr) (hx4 : r.x4 = fieldLen) :
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x758#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (ssSubStack depth m) ∗ ptsToUninit (rb.sp - 240#64) 8 ∗
        ptsToU64 (rb.sp - 240#64 + 8#64) .full errPtr ∗ ptsToUninit (rb.sp - 240#64 + 16#64) 144 ∗
        SessionStructureOwn m.Block selfPtr .full sdCur ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ ProstDecodeErrLeOwn m.Block 2 errPtr ∗ m.Heap paCur saCur)
      (SsMergePost m depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  sym_open_inv [ProstDecodeErrLeOwn] as ⟨kindBytes, cap, es, hno, hlen2, hc0, hc4⟩
  obtain ⟨hbud, hcap4, hpa_post, hsa_post⟩ := prostPushBudget_of_errLe (by omega : es.length ≤ 3)
    (fun hz => hc0 (List.eq_nil_of_length_eq_zero hz)) (fun hnz => hc4 (fun hnil => hnz (by simp [hnil])))
    (by split <;> omega) (by split <;> omega)
  exact Reaches.mono_pre (by sep_frame)
    (ss_err_push_inner_at_758 m depth selfPtr bufPtrPtr slicePtr dataPtr errPtr msgPtr msgLen fieldPtr fieldLen
      dq kindBytes cap es sdCur bs res paCur saCur physOut slotsOut rb hsp hsp512 hd2 hres hno hlen2 hbud hcap4
      (by split at hpa_post <;> omega) (by split at hsa_post <;> omega) hpl hcode hext hs hx0 hx1 hx2 hx3 hx4)

/-- `+0x758..+0x778` when `cap = 4` (`1 ≤ es.length ≤ 2`): pushes `"SessionStructure"` with `0` heap cost! -/
theorem ss_err_push_cap4_at_758 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (depth : Nat)
    (selfPtr bufPtrPtr slicePtr dataPtr errPtr msgPtr msgLen fieldPtr fieldLen : BitVec 64)
    (dq : Dfrac) (kindBytes : List (BitVec 8)) (es : List ProstStackEntry)
    (sdCur : ProtoSessionData) (bs : List (BitVec 8))
    (res : Option (ProtoSessionData × List (BitVec 8))) (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp512 : 512 + chainMergeSubStack depth m ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hres : res = none)
    (hno : ProstKindNonOwning kindBytes) (hes_pos : 1 ≤ es.length) (hes_le2 : es.length ≤ 2)
    (hpa : physOut ≤ paCur) (hsa : slotsOut ≤ saCur)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl)
    (hext : ProtocolMergeExtDeps onExit pl ctx m) (hs : SsSavedRegs rb r)
    (hx0 : r.x0 = rb.sp - 240#64 + 8#64) (hx1 : r.x1 = msgPtr) (hx2 : r.x2 = msgLen)
    (hx3 : r.x3 = fieldPtr) (hx4 : r.x4 = fieldLen) :
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x758#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (ssSubStack depth m) ∗ ptsToUninit (rb.sp - 240#64) 8 ∗
        ptsToU64 (rb.sp - 240#64 + 8#64) .full errPtr ∗ ptsToUninit (rb.sp - 240#64 + 16#64) 144 ∗
        SessionStructureOwn m.Block selfPtr .full sdCur ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
        ProstDecodeErrorInnerOwn m.Block errPtr kindBytes 4 es ∗ m.Heap paCur saCur)
      (SsMergePost m depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hnz : es.length ≠ 0 := by omega
  obtain ⟨hbud, hcap4, hpa_post, hsa_post⟩ := prostPushBudget_of_errLe (cap := 4) (len := es.length)
    (physAvail := paCur) (slotsAvail := saCur) (by omega) (by omega) (fun _ => rfl) (by simp [hnz]) (by simp [hnz])
  exact ss_err_push_inner_at_758 m depth selfPtr bufPtrPtr slicePtr dataPtr errPtr msgPtr msgLen fieldPtr fieldLen
    dq kindBytes 4 es sdCur bs res paCur saCur physOut slotsOut rb hsp hsp512 hd2 hres hno hes_le2 hbud hcap4
    (by simp only [hnz, ↓reduceIte, Nat.sub_zero] at hpa_post; omega)
    (by simp only [hnz, ↓reduceIte, Nat.sub_zero] at hsa_post; omega) hpl hcode hext hs hx0 hx1 hx2 hx3 hx4

/-- `+0x1f8..+0x21c`: restores frame and tail-calls `prostSkipFieldAtom` at `subDepth = depth`. -/
theorem ss_tail_skip_at_1f8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (E : ProtoMergeEnv onExit pl ctx) (depth tag : Nat) (wt : WireType)
    (selfPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData)
    (bs : List (BitVec 8)) (res : Option (ProtoSessionData × List (BitVec 8)))
    (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp512 : 512 + E.chainSubStack depth ≤ rb.sp.toNat)
    (htag29 : tag < 2 ^ 29) (hd2 : 2 ≤ depth) (hd32 : depth < 2 ^ 32)
    (hbs_cap : bs.length ≤ PROTO_LEN_CAP) (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hpa_ve : E.errP ≤ paCur) (hsa_ve : E.errS ≤ saCur)
    (hres : res = (skipUnknownAt depth tag wt bs).map fun r' => (sd, r'))
    (hpa_out : physOut ≤ paCur - E.errP) (hsa_out : slotsOut ≤ saCur - E.errS)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl)
    (hs : SsSavedRegs rb r) (hx1 : r.x1.truncate 32 = BitVec.ofNat 32 tag)
    (hx2 : r.x2.truncate 8 = BitVec.ofNat 8 wt.toNat) (hx3 : r.x3 = bufPtrPtr)
    (hx4 : r.x4.truncate 32 = BitVec.ofNat 32 depth) :
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x1f8#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (E.ssSubStack depth) ∗ ptsToUninit (rb.sp - 240#64) 160 ∗
        SessionStructureOwn E.Block selfPtr .full sd ∗ ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
        ptsTo dataPtr dq bs ∗ E.Heap paCur saCur)
      (SsMergeUnifiedPost E depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hsp240 : 240 + E.ssSubStack depth ≤ rb.sp.toNat := by rw [Nat.add_comm, E.ss_stackNeed_eq]; exact hsp512
  have hsp0_bd := ss_sub240_bound hsp240; have hsp_al := ss_sp0_aligned hsp hsp240
  have hcap := (E.ssSubStack_bounds depth hd2).2.2.2.2.2.2.2.2.2.2.2.2
  have hv21c := hpl.no_veneers sessionStructureMergeFieldAtom.id 0x21c; have hsum := E.err_sum_eq
  dsimp only [SsSavedArea]
  have h1 := hs.1; have h2 := hs.2.1
  have hr_eq : r = { r with x3 := bufPtrPtr, x29 := (rb.sp - 240#64) + 176#64, sp := rb.sp - 240#64 } := by
    cases r; dsimp at h1 h2 hx3; subst h1 h2 hx3; rfl
  rw [hr_eq]; sym_steps to 0x21c; sym_stack_free; rw [E.ss_stackNeed_eq]; sym_step; sym_bind_regs rTail
  have hcs_tail := ss_csp_of_epilogue (rEnd := rTail) hs
  have hcall := (E.sub_skip_field_ok wt tag depth bufPtrPtr slicePtr dataPtr dq bs bs paCur saCur).frame
    (SessionStructureOwn E.Block selfPtr .full sd) rTail (512 + E.chainSubStack depth) (hcs_tail.sp_eq ▸ hsp) hcap
  dsimp only [AbiSpec.frame, uSubSkipFieldSpec] at hcall; rw [hcs_tail.sp_eq] at hcall
  have hpure_pre : rTail.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ rTail.x1.truncate 32 = BitVec.ofNat 32 tag ∧
      rTail.x2 = bufPtrPtr ∧ rTail.x3.truncate 32 = BitVec.ofNat 32 depth ∧
      tag < 2 ^ 29 ∧ depth < 2 ^ 32 ∧ bs.length ≤ bs.length ∧ bs = bs.drop (bs.length - bs.length) ∧
      bs.length ≤ PROTO_LEN_CAP ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧ E.errP ≤ paCur ∧ E.errS ≤ saCur :=
    ⟨by dsimp only [rTail]; rw [mov_w_trunc8]; exact hx2, hx1, rfl, by dsimp only [rTail]; rw [mov_w_trunc32]; exact hx4,
     htag29, hd32, Nat.le_refl _, by simp, hbs_cap, hbnd, hpa_ve, hsa_ve⟩
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcall)
  · rw [show ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs =
        ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs.length)) bs by simp]
    have hp : (ctx ∗ regsOwn rTail ∗ StackBelow rb.sp (512 + E.chainSubStack depth) ∗
        SessionStructureOwn E.Block selfPtr .full sd ∗
        ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs.length)) bs ∗
        ptsTo dataPtr dq bs ∗ E.Heap paCur saCur) =
        (ctx ∗ regsOwn rTail ∗ StackBelow rb.sp (512 + E.chainSubStack depth) ∗
         ((ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs.length)) bs ∗
           ptsTo dataPtr dq bs ∗ E.Heap paCur saCur) ∗ SessionStructureOwn E.Block selfPtr .full sd)) := by sep_perm
    rw [hp]; exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_left _ (pure_sepConj_intro_left hpure_pre Entails.rfl))))
  · intro pc'; subst hres; unfold SsMergeUnifiedPost
    refine sepConj_mono_right _ (sepExists_mono fun rb2 => pure_sepConj_elim_left fun hcs2 =>
      pure_sepConj_intro_left (CalleeSavedPreserved.trans hcs_tail hcs2)
        (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    cases skipUnknownAt depth tag wt bs with
    | some _ =>
      dsimp only [Option.map]; simp only [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hx0_2, _, _⟩ => ?_
      sep_rw [E.Heap_mono (by omega : physOut ≤ paCur) (by omega : slotsOut ≤ saCur)]
      exact pure_sepConj_intro_left hx0_2 (by sep_frame)
    | none =>
      dsimp only [Option.map]; simp only [sepConj_assoc]
      refine pure_sepConj_elim_left fun _ => Entails.trans ?_ (sepExists_intro _ sd)
      sep_rw [prostDecodeErrLe_of_err0 E.Block 3 rb2.x0]
      sep_rw [E.ErrHeap_mono (by decide : 0 ≤ 2) (by omega : physOut ≤ paCur - E.err72P) (by omega : slotsOut ≤ saCur - E.err72S)]
      sep_frame

end LibsignalBinary.Proofs.Protocol.SessionMerge4a
