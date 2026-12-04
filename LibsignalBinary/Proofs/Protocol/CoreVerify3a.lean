/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DropGlue -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey2 -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms
import LibsignalBinary.Proofs.Runtime.AllocShims

/-!
# `P002` `IdentityKeyPair::try_from` Specs & Epilogue Tails (`Protocol.CoreVerify3a`)

Defines `identityKeyPairTryFromSpec` (`[EXTDEPS-CONTRACT-SYNC-2+3]` budget-parameterized and
concrete `IDKP_TRY_FROM_*` instantiation, `rfl`-aligned with `Cli.StoresSpecs` and `Cli.StoresDefs`)
and proves stack-frame invariants, epilogue (`+0x2f8..+0x338`), and the `SignalProtocolError` copy
tail (`+0x2ec`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CoreVerify3a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  StackBelow regsOwn emp ptsTo ptsToU8 ptsToU64 ptsToUninit Reaches
  ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
  sepConj_mono_left sepConj_mono_right
  sepExists_intro pure_sepConj_intro_left
  bupd_intro bupd_mono bupd_frame_l bupd_frame_r
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoGames.LibsignalSession (SignalProtocolError IdentityKey PrivateKey)
open CryptoVerification.RecordCodecs (IdentityKeyPairStructure)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolCoreCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  speTagBaseWord isSpeCopyTag RustVecU8Own IdentityKeyPairAt
  SpeMatchesModel SignalProtocolErrorValOwn SignalProtocolErrorOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (decodeIdentityKey)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  freeBlockNoRefundSpec freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey1 (FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey2 (
  prostDecodeSubStack prostDecodeSubStack_bounds ptsToU64_pair_eq
)
open LibsignalBinary.Generated.Protocol (
  rNvXs1_NtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB5_15IdentityKeyPairINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom
)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

attribute [local irreducible] prostDecodeSubStack

abbrev identityKeyPairTryFromAtom :=
  rNvXs1_NtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB5_15IdentityKeyPairINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom

/-! ## 1. Symbol, Pure Models, Concrete Budgets, & `AbiSpec` (`rfl`-Aligned with `Cli`) -/

@[expose] def identityKeyPairTryFromSym : String :=
  "_RNvXs1_NtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB5_15IdentityKeyPairINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_from"

@[expose] def IDKP_TRY_FROM_PHYS : Nat := (2 * FILE_CAP + 8) * IO_STEP_PHYS
@[expose] def IDKP_TRY_FROM_SLOTS : Nat := (2 * FILE_CAP + 8) * IO_STEP_SLOTS

@[expose] def IDKP_TRY_FROM_STACK {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  32768 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))

@[expose] def deserializePrivateKey (bs : List (BitVec 8)) : Except SignalProtocolError PrivateKey :=
  if h : bs.length = 32 then .ok ⟨CryptoGames.Ratchet.clampScalar ⟨bs, h⟩⟩
  else .error (.badKeyLength bs.length)

@[expose] def tryFromIdentityKeyPair (bs : List (BitVec 8)) :
    Except SignalProtocolError (IdentityKey × PrivateKey) :=
  match IdentityKeyPairStructure.decode bs with
  | none => .error .invalidProtobufEncoding
  | some s => do
    let ik ← decodeIdentityKey s.publicKey
    let sk ← deserializePrivateKey s.privateKey
    pure (ik, sk)

@[expose] def IdentityKeyPairResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (res : Except SignalProtocolError (IdentityKey × PrivateKey)) : SepProp :=
  match res with
  | .ok (ik, sk) =>
    ∃ₛ pad7 : List (BitVec 8),
      ⌜sretPtr.toNat + 72 ≤ 2 ^ 64 ∧ pad7.length = 7⌝ ∗
      ptsToU8 sretPtr .full 0#8 ∗
      IdentityKeyPairAt (sretPtr + 1#64) .full ik sk ∗
      ptsTo (sretPtr + 65#64) .full pad7
  | .error err =>
    ∃ₛ pad7 tail16 : List (BitVec 8),
      ⌜sretPtr.toNat + 72 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail16.length = 16⌝ ∗
      ptsToU8 sretPtr .full 1#8 ∗
      ptsTo (sretPtr + 1#64) .full pad7 ∗
      SignalProtocolErrorOwn block (sretPtr + 8#64) .full err ∗
      ptsTo (sretPtr + 56#64) .full tail16

@[expose] def identityKeyPairTryFromSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      sretPtr.toNat + 72 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
      bs.length ≤ FILE_CAP ∧ physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 72 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      IdentityKeyPairResultOwn m.Block sretPtr (tryFromIdentityKeyPair bs) ∗
      ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa

abbrev identityKeyPairTryFromFixedSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec :=
  identityKeyPairTryFromSpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail
    IDKP_TRY_FROM_PHYS IDKP_TRY_FROM_SLOTS (IDKP_TRY_FROM_STACK m)

@[simp] theorem identityKeyPairTryFromSpec_frameX16 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (identityKeyPairTryFromSpec m sretPtr slicePtr dq bs pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem identityKeyPairTryFromSpec_frameX30 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (identityKeyPairTryFromSpec m sretPtr slicePtr dq bs pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 2. Stack-Frame Predicates, Saved-Register Tracking, & Spatial Helpers -/

@[expose] def IdkpSavedRegsBase (rb r : MachineRegs) : Prop :=
  r.sp = rb.sp - 224#64 ∧ r.x29 = (rb.sp - 224#64) + 144#64 ∧ r.x19 = rb.x8 ∧
  CalleeSavedPreserved rb
    { r with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
             x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x29 := rb.x29, sp := rb.sp }

@[expose] def IdkpSavedRegsX24 (rb r : MachineRegs) : Prop :=
  r.x24 = speTagBaseWord + 9#64 ∧ IdkpSavedRegsBase rb r

@[expose] def IdkpSavedRegsLoop (rb r : MachineRegs) : Prop :=
  r.x21 = (rb.sp - 224#64) + 48#64 ∧ IdkpSavedRegsX24 rb r

theorem idkpSavedRegsBase_step {rb r1 r2 : MachineRegs} (hs : IdkpSavedRegsBase rb r1)
    (hsp : r2.sp = rb.sp - 224#64 := by rfl) (hx29 : r2.x29 = (rb.sp - 224#64) + 144#64 := by rfl)
    (hx19 : r2.x19 = rb.x8 := by rfl)
    (hnext : CalleeSavedPreserved
      { r1 with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
                x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x29 := rb.x29, sp := rb.sp }
      { r2 with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
                x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x29 := rb.x29, sp := rb.sp } := by exact {}) :
    IdkpSavedRegsBase rb r2 :=
  ⟨hsp, hx29, hx19, CalleeSavedPreserved.trans hs.2.2.2 hnext⟩

theorem idkpSavedRegsX24_step {rb r1 r2 : MachineRegs} (hs : IdkpSavedRegsX24 rb r1)
    (hx24 : r2.x24 = speTagBaseWord + 9#64 := by rfl) (hsp : r2.sp = rb.sp - 224#64 := by rfl)
    (hx29 : r2.x29 = (rb.sp - 224#64) + 144#64 := by rfl) (hx19 : r2.x19 = rb.x8 := by rfl)
    (hnext : CalleeSavedPreserved
      { r1 with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
                x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x29 := rb.x29, sp := rb.sp }
      { r2 with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
                x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x29 := rb.x29, sp := rb.sp } := by exact {}) :
    IdkpSavedRegsX24 rb r2 :=
  ⟨hx24, idkpSavedRegsBase_step hs.2 hsp hx29 hx19 hnext⟩

theorem idkpSavedRegsLoop_step {rb r1 r2 : MachineRegs} (hs : IdkpSavedRegsLoop rb r1)
    (hx21 : r2.x21 = (rb.sp - 224#64) + 48#64 := by rfl) (hx24 : r2.x24 = speTagBaseWord + 9#64 := by rfl)
    (hsp : r2.sp = rb.sp - 224#64 := by rfl) (hx29 : r2.x29 = (rb.sp - 224#64) + 144#64 := by rfl)
    (hx19 : r2.x19 = rb.x8 := by rfl)
    (hnext : CalleeSavedPreserved
      { r1 with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
                x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x29 := rb.x29, sp := rb.sp }
      { r2 with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
                x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x29 := rb.x29, sp := rb.sp } := by exact {}) :
    IdkpSavedRegsLoop rb r2 :=
  ⟨hx21, idkpSavedRegsX24_step hs.2 hx24 hsp hx29 hx19 hnext⟩

theorem idkpSavedRegsBase_after_call {rb rCur rMid rbRet : MachineRegs}
    (hs : IdkpSavedRegsBase rb rCur) (hcall : CalleeSavedPreserved rMid rbRet)
    (hsp : rMid.sp = rb.sp - 224#64 := by rfl) (hx29 : rMid.x29 = (rb.sp - 224#64) + 144#64 := by rfl)
    (hx19 : rMid.x19 = rb.x8 := by rfl)
    (hmid : CalleeSavedPreserved
      { rCur with x19 := rMid.x19, x20 := rMid.x20, x21 := rMid.x21, x22 := rMid.x22,
                  x23 := rMid.x23, x24 := rMid.x24, x25 := rMid.x25,
                  x29 := rMid.x29, sp := rMid.sp } rMid := by exact {}) :
    IdkpSavedRegsBase rb
      { rbRet with x19 := rMid.x19, x20 := rMid.x20, x21 := rMid.x21, x22 := rMid.x22,
                   x23 := rMid.x23, x24 := rMid.x24, x25 := rMid.x25, x26 := rMid.x26,
                   x27 := rMid.x27, x28 := rMid.x28, x29 := rMid.x29, sp := rMid.sp } := by
  rcases hs with ⟨_, _, _, hcs⟩
  refine ⟨hsp, hx29, hx19, {
    x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
    x23_eq := rfl, x24_eq := rfl, x25_eq := rfl,
    x26_eq := hmid.x26_eq.trans hcs.x26_eq, x27_eq := hmid.x27_eq.trans hcs.x27_eq,
    x28_eq := hmid.x28_eq.trans hcs.x28_eq, x29_eq := rfl, sp_eq := rfl,
    d8_eq := hcall.d8_eq.trans (hmid.d8_eq.trans hcs.d8_eq),
    d9_eq := hcall.d9_eq.trans (hmid.d9_eq.trans hcs.d9_eq),
    d10_eq := hcall.d10_eq.trans (hmid.d10_eq.trans hcs.d10_eq),
    d11_eq := hcall.d11_eq.trans (hmid.d11_eq.trans hcs.d11_eq),
    d12_eq := hcall.d12_eq.trans (hmid.d12_eq.trans hcs.d12_eq),
    d13_eq := hcall.d13_eq.trans (hmid.d13_eq.trans hcs.d13_eq),
    d14_eq := hcall.d14_eq.trans (hmid.d14_eq.trans hcs.d14_eq),
    d15_eq := hcall.d15_eq.trans (hmid.d15_eq.trans hcs.d15_eq) }⟩

theorem idkpSavedRegsX24_after_call {rb rCur rMid rbRet : MachineRegs}
    (hs : IdkpSavedRegsX24 rb rCur) (hcall : CalleeSavedPreserved rMid rbRet)
    (hx24 : rMid.x24 = speTagBaseWord + 9#64 := by rfl) (hsp : rMid.sp = rb.sp - 224#64 := by rfl)
    (hx29 : rMid.x29 = (rb.sp - 224#64) + 144#64 := by rfl) (hx19 : rMid.x19 = rb.x8 := by rfl)
    (hmid : CalleeSavedPreserved
      { rCur with x19 := rMid.x19, x20 := rMid.x20, x21 := rMid.x21, x22 := rMid.x22,
                  x23 := rMid.x23, x24 := rMid.x24, x25 := rMid.x25,
                  x29 := rMid.x29, sp := rMid.sp } rMid := by exact {}) :
    IdkpSavedRegsX24 rb
      { rbRet with x19 := rMid.x19, x20 := rMid.x20, x21 := rMid.x21, x22 := rMid.x22,
                   x23 := rMid.x23, x24 := rMid.x24, x25 := rMid.x25, x26 := rMid.x26,
                   x27 := rMid.x27, x28 := rMid.x28, x29 := rMid.x29, sp := rMid.sp } :=
  ⟨hx24, idkpSavedRegsBase_after_call hs.2 hcall hsp hx29 hx19 hmid⟩

theorem idkpSavedRegsLoop_after_call {rb rCur rMid rbRet : MachineRegs}
    (hs : IdkpSavedRegsLoop rb rCur) (hcall : CalleeSavedPreserved rMid rbRet)
    (hx21 : rMid.x21 = (rb.sp - 224#64) + 48#64 := by rfl)
    (hx24 : rMid.x24 = speTagBaseWord + 9#64 := by rfl) (hsp : rMid.sp = rb.sp - 224#64 := by rfl)
    (hx29 : rMid.x29 = (rb.sp - 224#64) + 144#64 := by rfl) (hx19 : rMid.x19 = rb.x8 := by rfl)
    (hmid : CalleeSavedPreserved
      { rCur with x19 := rMid.x19, x20 := rMid.x20, x21 := rMid.x21, x22 := rMid.x22,
                  x23 := rMid.x23, x24 := rMid.x24, x25 := rMid.x25,
                  x29 := rMid.x29, sp := rMid.sp } rMid := by exact {}) :
    IdkpSavedRegsLoop rb
      { rbRet with x19 := rMid.x19, x20 := rMid.x20, x21 := rMid.x21, x22 := rMid.x22,
                   x23 := rMid.x23, x24 := rMid.x24, x25 := rMid.x25, x26 := rMid.x26,
                   x27 := rMid.x27, x28 := rMid.x28, x29 := rMid.x29, sp := rMid.sp } :=
  ⟨hx21, idkpSavedRegsX24_after_call hs.2 hcall hx24 hsp hx29 hx19 hmid⟩

theorem idkp_csp_of_epilogue {rb rMid rEnd : MachineRegs} (hs : IdkpSavedRegsBase rb rMid)
    (hx19 : rEnd.x19 = rb.x19 := by rfl) (hx20 : rEnd.x20 = rb.x20 := by rfl)
    (hx21 : rEnd.x21 = rb.x21 := by rfl) (hx22 : rEnd.x22 = rb.x22 := by rfl)
    (hx23 : rEnd.x23 = rb.x23 := by rfl) (hx24 : rEnd.x24 = rb.x24 := by rfl)
    (hx25 : rEnd.x25 = rb.x25 := by rfl) (hx26 : rEnd.x26 = rMid.x26 := by rfl)
    (hx27 : rEnd.x27 = rMid.x27 := by rfl) (hx28 : rEnd.x28 = rMid.x28 := by rfl)
    (hx29 : rEnd.x29 = rb.x29 := by rfl) (hsp : rEnd.sp = rb.sp := by rfl)
    (hsimd : rEnd.simd.v8.truncate 64 = rMid.simd.v8.truncate 64 ∧
      rEnd.simd.v9.truncate 64 = rMid.simd.v9.truncate 64 ∧
      rEnd.simd.v10.truncate 64 = rMid.simd.v10.truncate 64 ∧
      rEnd.simd.v11.truncate 64 = rMid.simd.v11.truncate 64 ∧
      rEnd.simd.v12.truncate 64 = rMid.simd.v12.truncate 64 ∧
      rEnd.simd.v13.truncate 64 = rMid.simd.v13.truncate 64 ∧
      rEnd.simd.v14.truncate 64 = rMid.simd.v14.truncate 64 ∧
      rEnd.simd.v15.truncate 64 = rMid.simd.v15.truncate 64 := by
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) :
    CalleeSavedPreserved rb rEnd := by
  rcases hs with ⟨_, _, _, hcs⟩; rcases hsimd with ⟨s8, s9, s10, s11, s12, s13, s14, s15⟩
  exact {
    x19_eq := hx19, x20_eq := hx20, x21_eq := hx21, x22_eq := hx22,
    x23_eq := hx23, x24_eq := hx24, x25_eq := hx25,
    x26_eq := hx26.trans hcs.x26_eq, x27_eq := hx27.trans hcs.x27_eq,
    x28_eq := hx28.trans hcs.x28_eq, x29_eq := hx29, sp_eq := hsp,
    d8_eq := s8.trans hcs.d8_eq, d9_eq := s9.trans hcs.d9_eq,
    d10_eq := s10.trans hcs.d10_eq, d11_eq := s11.trans hcs.d11_eq,
    d12_eq := s12.trans hcs.d12_eq, d13_eq := s13.trans hcs.d13_eq,
    d14_eq := s14.trans hcs.d14_eq, d15_eq := s15.trans hcs.d15_eq }

@[expose] def IdkpSavedArea (rb : MachineRegs) (subStack : Nat) : SepProp :=
  StackBelow (rb.sp - 224#64) subStack ∗
  ptsTo (rb.sp - 224#64 + 144#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo (rb.sp - 224#64 + 160#64) .full (leBytes64 rb.x25) ∗
  ptsTo (rb.sp - 224#64 + 176#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsTo (rb.sp - 224#64 + 192#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (rb.sp - 224#64 + 208#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

@[expose] def IdkpFieldsStackOwn (block : BitVec 64 → Nat → SepProp)
    (sp0 : BitVec 64) (st : IdentityKeyPairStructure) : SepProp :=
  RustVecU8Own block (sp0 + 48#64) .full st.publicKey ∗
  RustVecU8Own block (sp0 + 72#64) .full st.privateKey

@[expose] def IdkpPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (res : Except SignalProtocolError (IdentityKey × PrivateKey))
    (physMin slotsMin stackCap : Nat) (rb : MachineRegs) : BitVec 64 → SepProp :=
  fun pc' =>
    ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
      ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp stackCap ∗
      (∃ₛ pa sa : Nat,
        ⌜physMin ≤ pa ∧ slotsMin ≤ sa⌝ ∗
        IdentityKeyPairResultOwn m.Block sretPtr res ∗
        ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa)

theorem idkp_sub224_bound (rb : MachineRegs) (n : Nat) (hsp224 : 224 + n ≤ rb.sp.toNat) :
    (rb.sp - 224#64).toNat + 224 ≤ 2 ^ 64 := by
  have hle : (224#64 : BitVec 64) ≤ rb.sp := by rw [BitVec.le_def]; change 224 ≤ rb.sp.toNat; omega
  have hlt := rb.sp.isLt; rw [BitVec.toNat_sub_of_le hle]; change rb.sp.toNat - 224 + 224 ≤ 2 ^ 64; omega

theorem idkp_sub224_align16 (rb : MachineRegs) (n : Nat)
    (hal : rb.sp.toNat % 16 = 0) (hsp224 : 224 + n ≤ rb.sp.toNat) :
    (rb.sp - 224#64).toNat % 16 = 0 := by
  have hle : (224#64 : BitVec 64) ≤ rb.sp := by rw [BitVec.le_def]; change 224 ≤ rb.sp.toNat; omega
  rw [BitVec.toNat_sub_of_le hle]; change (rb.sp.toNat - 224) % 16 = 0; omega

theorem idkp_off_eq (sp0 : BitVec 64) :
    (sp0 + 144#64) - 48#64 = sp0 + 96#64 ∧ (sp0 + 144#64) - 40#64 = sp0 + 104#64 ∧
    (sp0 + 144#64) - 32#64 = sp0 + 112#64 ∧ (sp0 + 144#64) + 24#64 = sp0 + 168#64 ∧
    (sp0 + 48#64) + 24#64 = sp0 + 72#64 ∧ (sp0 + 48#64) + 8#64 = sp0 + 56#64 ∧
    (sp0 + 48#64) + 16#64 = sp0 + 64#64 ∧ (sp0 + 72#64) + 8#64 = sp0 + 80#64 ∧
    (sp0 + 72#64) + 16#64 = sp0 + 88#64 ∧ (sp0 + 32#64) + 8#64 = sp0 + 40#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega

theorem idkp_uninit_split (base : BitVec 64) (a b total : Nat)
    (hle : a + b ≤ total) (hbd : base.toNat + total ≤ 2 ^ 64) :
    ptsToUninit (base + BitVec.ofNat 64 a) (total - a) =
      (ptsToUninit (base + BitVec.ofNat 64 a) b ∗
       ptsToUninit (base + BitVec.ofNat 64 (a + b)) (total - (a + b))) := by
  have h1 : total - a = b + (total - (a + b)) := by omega
  have h2 : (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [h1, ptsToUninit_add (by omega), h2]

theorem reaches_perm_from_2nd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest Q_rest : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ regsOwn r ∗ Q_rest) post) (hperm : rest ⊢ Q_rest) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post :=
  Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hperm)) h

theorem idkp_reaches_mat {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx rest R : SepProp} {r : MachineRegs} (addr : BitVec 64) (len : Nat)
    {post : BitVec 64 → SepProp} (hperm : rest ⊢ ptsToUninit addr len ∗ R)
    (hk : ∀ bs : List (BitVec 8), bs.length = len →
      Reaches onExit pc (ctx ∗ regsOwn r ∗ (ptsTo addr .full bs ∗ R)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post := by
  have h1 : (ctx ∗ regsOwn r ∗ rest) ⊢ ptsToUninit addr len ∗ (ctx ∗ regsOwn r ∗ R) :=
    Entails.trans (sepConj_mono_right ctx (sepConj_mono_right (regsOwn r) hperm)) (by sep_perm)
  exact Reaches.mono_pre h1 (Reaches.materialize_uninit addr len fun bs hbs =>
    Reaches.mono_pre (by sep_perm) (hk bs hbs))

theorem idkp_reaches_forget {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx rest R : SepProp} {r : MachineRegs} (addr : BitVec 64) (bs : List (BitVec 8)) (len : Nat)
    {post : BitVec 64 → SepProp} (hlen : bs.length = len) (hperm : rest ⊢ ptsTo addr .full bs ∗ R)
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ (ptsToUninit addr len ∗ R)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post := by
  subst hlen; refine Reaches.mono_pre (sepConj_mono_right ctx (sepConj_mono_right (regsOwn r) hperm)) ?_
  have hb := Entails.trans (sepConj_mono_left R (ptsTo_uninit_of_full addr bs)) (bupd_frame_r _ R)
  exact Reaches.bupd_left
    (Entails.trans (sepConj_mono_right ctx (Entails.trans (sepConj_mono_right (regsOwn r) hb)
      (bupd_frame_l (regsOwn r) _))) (bupd_frame_l ctx _)) hk

private theorem idkp_vec_buf_clear (block : BitVec 64 → Nat → SepProp)
    (bufPtr : BitVec 64) (cap : Nat) (v : List (BitVec 8))
    (hle : v.length ≤ cap) (hbd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (if cap = 0 then emp else ptsTo bufPtr .full v ∗
      (if (Dfrac.full : Dfrac) = .full then
         ptsToUninit (bufPtr + BitVec.ofNat 64 v.length) (cap - v.length) ∗ block bufPtr cap else emp)) ⊢
      |==> (if cap = 0 then emp else ptsToUninit bufPtr cap ∗ block bufPtr cap) := by
  by_cases hc : cap = 0
  · simp only [hc, ↓reduceIte]; exact bupd_intro _
  · simp only [hc, ↓reduceIte]
    have hm : (ptsToUninit bufPtr v.length ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 v.length) (cap - v.length)) ⊢ ptsToUninit bufPtr cap := by
      have hu := ptsToUninit_add (addr := bufPtr) (m := v.length) (n := cap - v.length) (by omega)
      rw [show v.length + (cap - v.length) = cap by omega] at hu; exact Entails.of_eq hu.symm
    refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full bufPtr v))
      (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
    exact Entails.trans (by sep_perm) (sepConj_mono_left (block bufPtr cap) hm)

theorem idkp_reaches_clear_vec_buf {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx rest F : SepProp} {r : MachineRegs} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (bufPtr : BitVec 64) (cap : Nat) (v : List (BitVec 8))
    (hle : v.length ≤ cap) (hbd : bufPtr.toNat + cap ≤ 2 ^ 64)
    (hextract : rest ⊢ (if cap = 0 then emp else ptsTo bufPtr .full v ∗
      (if (Dfrac.full : Dfrac) = .full then
         ptsToUninit (bufPtr + BitVec.ofNat 64 v.length) (cap - v.length) ∗ block bufPtr cap else emp)) ∗ F)
    (hk : Reaches onExit pc
      (ctx ∗ regsOwn r ∗ ((if cap = 0 then emp else ptsToUninit bufPtr cap ∗ block bufPtr cap) ∗ F)) post) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post := by
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hextract)) ?_
  have hb := Entails.trans (sepConj_mono_left F (idkp_vec_buf_clear block bufPtr cap v hle hbd))
    (bupd_frame_r _ F)
  exact Reaches.bupd_left
    (Entails.trans (sepConj_mono_right ctx (Entails.trans (sepConj_mono_right (regsOwn r) hb)
      (bupd_frame_l (regsOwn r) _))) (bupd_frame_l ctx _)) hk

theorem dealloc_no_refund_in_runtime_ctx {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (req pa sa : Nat)
    (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed) := by
  refine AbiCallOk.conseq (spec := freeBlockBudgetSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (rust_dealloc_block_in_runtime_ctx m ptr req pa sa hpl.runtime hrt hm)
  dsimp only [freeBlockBudgetSpec, freeBlockNoRefundSpec]
  exact m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)

theorem ofNat64_eq_zero_iff {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n == 0#64) = true ↔ n = 0 := by
  simp only [beq_iff_eq]; refine ⟨fun heq => ?_, fun h0 => h0 ▸ rfl⟩
  have ht := congrArg BitVec.toNat heq; rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at ht

theorem idkp_spe_copy_pack {block : BitVec 64 → Nat → SepProp}
    (sretPtr w2 : BitVec 64) (tag : Nat) (err : SignalProtocolError)
    (pad7 mid32 tail16 : List (BitVec 8)) (hsret_bd : sretPtr.toNat + 72 ≤ 2 ^ 64)
    (hpad7 : pad7.length = 7) (hmid32 : mid32.length = 32) (htail16 : tail16.length = 16)
    (htag : isSpeCopyTag tag = true) (hne23 : tag ≠ 23)
    (hm : ∀ rv, (∀ pl40, rv ≠ .copy 23 pl40) → SpeMatchesModel rv err) :
    (ptsTo sretPtr .full [1#8] ∗ ptsTo (sretPtr + 1#64) .full pad7 ∗
     ptsTo (sretPtr + 8#64) .full (leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag) ++ leBytes64 w2) ∗
     ptsTo (sretPtr + 24#64) .full mid32 ∗ ptsTo (sretPtr + 56#64) .full tail16) ⊢
    IdentityKeyPairResultOwn block sretPtr (.error err) := by
  rw [ptsToU64_pair_eq (sretPtr + 8#64) (speTagBaseWord + BitVec.ofNat 64 tag) w2]
  have h40 : (ptsToU64 ((sretPtr + 8#64) + 8#64) .full w2 ∗ ptsTo (sretPtr + 24#64) .full mid32) =
      ptsTo ((sretPtr + 8#64) + 8#64) .full (leBytes64 w2 ++ mid32) := by
    dsimp only [ptsToU64]
    have h := ptsTo_append (addr := (sretPtr + 8#64) + 8#64) (dq := .full)
      (bs1 := leBytes64 w2) (bs2 := mid32) (by rw [Carbon.Pure.leBytes64_length, hmid32]; bv_omega)
    rw [Carbon.Pure.leBytes64_length,
        show ((sretPtr + 8#64) + 8#64) + 8#64 = sretPtr + 24#64 by bv_omega] at h
    exact h.symm
  unfold IdentityKeyPairResultOwn SignalProtocolErrorOwn
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  refine Entails.trans ?_ (sepExists_intro _ tail16)
  refine pure_sepConj_intro_left ⟨hsret_bd, hpad7, htail16⟩ ?_
  dsimp only [ptsToU8]; sep_rw [Entails.of_eq h40]; sep_cancel
  refine Entails.trans ?_ (sepExists_intro _ (.copy tag (leBytes64 w2 ++ mid32)))
  refine pure_sepConj_intro_left (hm _ (fun _ h => by injection h with h'; exact hne23 h')) ?_
  dsimp only [SignalProtocolErrorValOwn]
  exact pure_sepConj_intro_left
    ⟨by bv_omega, htag, by rw [List.length_append, Carbon.Pure.leBytes64_length, hmid32]⟩
    (by sep_cancel)

theorem sret72_split_err (p : BitVec 64) (hbd : p.toNat + 72 ≤ 2 ^ 64) :
    ptsToUninit p 72 =
      (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 7 ∗ ptsToUninit (p + 8#64) 16 ∗
       ptsToUninit (p + 24#64) 32 ∗ ptsToUninit (p + 56#64) 16) := by
  have h0 : ptsToUninit p 72 = ptsToUninit (p + 0#64) (72 - 0) := by rw [BitVec.add_zero]
  rw [h0, idkp_uninit_split p 0 1 72 (by omega) hbd, idkp_uninit_split p 1 7 72 (by omega) hbd,
    idkp_uninit_split p 8 16 72 (by omega) hbd, idkp_uninit_split p 24 32 72 (by omega) hbd,
    BitVec.add_zero]

/-! ## 3. Shared Epilogue, Deallocation Tails, & `SignalProtocolError` Copy Tail (`+0x2ec..+0x338`) -/

section Epilogue

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (m : MallocngIface onExit pl) (slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
  (physMin slotsMin stackCap : Nat) (rb : MachineRegs)

theorem idkp_ret_at_320 {r : MachineRegs}
    (res : Except SignalProtocolError (IdentityKey × PrivateKey)) (paCur saCur : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_cap : stackCap ≤ rb.sp.toNat)
    (hstack_sub : 224 + prostDecodeSubStack m ≤ stackCap)
    (hpa_min : physMin ≤ paCur) (hsa_min : slotsMin ≤ saCur)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hs : IdkpSavedRegsBase rb r) :
    Reaches onExit (pl.atomAddr identityKeyPairTryFromAtom.id + 0x320#64)
      (ctx ∗ regsOwn r ∗ IdkpSavedArea rb (stackCap - 224) ∗
        ptsToUninit (rb.sp - 224#64) 144 ∗ ptsToUninit (rb.sp - 224#64 + 168#64) 8 ∗
        IdentityKeyPairResultOwn m.Block rb.x8 res ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur)
      (IdkpPost m rb.x8 slicePtr dqSlice bs res physMin slotsMin stackCap rb) := by
  have hcode : ctx ⊢ CodeAtomLoaded identityKeyPairTryFromAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hsp224_al := idkp_sub224_align16 rb (stackCap - 224) hsp (by omega)
  have hsp224_bd := idkp_sub224_bound rb (stackCap - 224) (by omega)
  dsimp only [IdkpSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x19 := rb.x8, x29 := (rb.sp - 224#64) + 144#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hsp_r hx29_r hx19_r; subst hsp_r hx29_r hx19_r; rfl]
  sym_steps
  sym_stack_free
  sym_bind_regs rbEnd
  refine Carbon.Reaches.ret (rb := rbEnd) (Q := fun _ =>
    StackBelow rb.sp stackCap ∗
    (∃ₛ pa sa : Nat, ⌜physMin ≤ pa ∧ slotsMin ≤ sa⌝ ∗
      IdentityKeyPairResultOwn m.Block rb.x8 res ∗
      ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa)) rfl (idkp_csp_of_epilogue hs) ?_
  refine Entails.trans ?_ (bupd_intro _); sep_cancel
  refine Entails.trans ?_ (sepExists_intro (fun pa => ∃ₛ sa, ⌜physMin ≤ pa ∧ slotsMin ≤ sa⌝ ∗
    IdentityKeyPairResultOwn m.Block rb.x8 res ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) paCur)
  refine Entails.trans ?_ (sepExists_intro _ saCur)
  refine pure_sepConj_intro_left ⟨hpa_min, hsa_min⟩ ?_; sep_cancel

theorem idkp_free_priv_at_30c {r : MachineRegs} (privPtr : BitVec 64) (privCap : Nat)
    (res : Except SignalProtocolError (IdentityKey × PrivateKey)) (paCur saCur : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_cap : stackCap ≤ rb.sp.toNat)
    (hstack_sub : 224 + prostDecodeSubStack m ≤ stackCap)
    (hc_63 : privCap < 2 ^ 63) (hp_ne : privPtr ≠ 0#64)
    (hpa_min : physMin ≤ paCur) (hsa_min : slotsMin ≤ saCur)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hs : IdkpSavedRegsBase rb r)
    (hx21 : r.x21 = BitVec.ofNat 64 privCap) (hx23 : r.x23 = privPtr) :
    Reaches onExit (pl.atomAddr identityKeyPairTryFromAtom.id + 0x30c#64)
      (ctx ∗ regsOwn r ∗ IdkpSavedArea rb (stackCap - 224) ∗
        ptsToUninit (rb.sp - 224#64) 144 ∗ ptsToUninit (rb.sp - 224#64 + 168#64) 8 ∗
        (if privCap = 0 then emp else ptsToUninit privPtr privCap ∗ m.Block privPtr privCap) ∗
        IdentityKeyPairResultOwn m.Block rb.x8 res ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur)
      (IdkpPost m rb.x8 slicePtr dqSlice bs res physMin slotsMin stackCap rb) := by
  have hcode : ctx ⊢ CodeAtomLoaded identityKeyPairTryFromAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hv31c := hpl.no_veneers identityKeyPairTryFromAtom.id 0x31c
  have hsp224_al := idkp_sub224_align16 rb (stackCap - 224) hsp (by omega)
  have hfree_st : m.freeStackNeed ≤ stackCap - 224 := by
    have hb := (prostDecodeSubStack_bounds m).2.2.2.2.2.2.2.2.1; omega
  dsimp only [IdkpSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x19 := rb.x8, x21 := BitVec.ofNat 64 privCap, x23 := privPtr,
      x29 := (rb.sp - 224#64) + 144#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hx21 hx23 hsp_r hx29_r hx19_r; subst hx21 hx23 hsp_r hx29_r hx19_r; rfl]
  by_cases hc : privCap = 0
  · subst hc; simp only [↓reduceIte]; sym_branch hcbz
    apply reaches_perm_from_2nd
    · exact idkp_ret_at_320 m slicePtr dqSlice bs physMin slotsMin stackCap rb
        res paCur saCur hsp hsp_cap hstack_sub hpa_min hsa_min hcore (idkpSavedRegsBase_step hs)
    · dsimp only [IdkpSavedArea]; sep_frame
  · simp only [hc, ↓reduceIte]
    have h63 : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
    have hc_ne0 : (BitVec.ofNat 64 privCap == 0#64) = false := by
      rw [Bool.eq_false_iff]; intro hz; exact hc ((ofNat64_eq_zero_iff (by omega)).mp hz)
    sym_branch hcbz; sym_steps
    sym_call (dealloc_no_refund_in_runtime_ctx m privPtr privCap paCur saCur hpl hrt hm)
    have hcs_c : CalleeSavedPreserved _ _ := ‹_›
    apply reaches_perm_from_2nd
    · exact idkp_ret_at_320 m slicePtr dqSlice bs physMin slotsMin stackCap rb
        res paCur saCur hsp hsp_cap hstack_sub hpa_min hsa_min hcore
        (idkpSavedRegsBase_after_call hs hcs_c)
    · dsimp only [IdkpSavedArea]; sep_frame

theorem idkp_free_pub_at_2fc {r : MachineRegs} (pubPtr privPtr : BitVec 64)
    (pubCap privCap : Nat) (res : Except SignalProtocolError (IdentityKey × PrivateKey))
    (paCur saCur : Nat) (hsp : rb.sp.toNat % 16 = 0) (hsp_cap : stackCap ≤ rb.sp.toNat)
    (hstack_sub : 224 + prostDecodeSubStack m ≤ stackCap)
    (hcPub_nz : pubCap ≠ 0) (hpPub_ne : pubPtr ≠ 0#64)
    (hcPriv_63 : privCap < 2 ^ 63) (hpPriv_ne : privPtr ≠ 0#64)
    (hpa_min : physMin ≤ paCur) (hsa_min : slotsMin ≤ saCur)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hs : IdkpSavedRegsBase rb r)
    (hx20 : r.x20 = pubPtr) (hx22 : r.x22 = BitVec.ofNat 64 pubCap)
    (hx21 : r.x21 = BitVec.ofNat 64 privCap) (hx23 : r.x23 = privPtr) :
    Reaches onExit (pl.atomAddr identityKeyPairTryFromAtom.id + 0x2fc#64)
      (ctx ∗ regsOwn r ∗ IdkpSavedArea rb (stackCap - 224) ∗
        ptsToUninit (rb.sp - 224#64) 144 ∗ ptsToUninit (rb.sp - 224#64 + 168#64) 8 ∗
        ptsToUninit pubPtr pubCap ∗ m.Block pubPtr pubCap ∗
        (if privCap = 0 then emp else ptsToUninit privPtr privCap ∗ m.Block privPtr privCap) ∗
        IdentityKeyPairResultOwn m.Block rb.x8 res ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur)
      (IdkpPost m rb.x8 slicePtr dqSlice bs res physMin slotsMin stackCap rb) := by
  have hcode : ctx ⊢ CodeAtomLoaded identityKeyPairTryFromAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hv308 := hpl.no_veneers identityKeyPairTryFromAtom.id 0x308
  have hsp224_al := idkp_sub224_align16 rb (stackCap - 224) hsp (by omega)
  have hfree_st : m.freeStackNeed ≤ stackCap - 224 := by
    have hb := (prostDecodeSubStack_bounds m).2.2.2.2.2.2.2.2.1; omega
  have hcPub_pos : 0 < pubCap := Nat.pos_of_ne_zero hcPub_nz
  dsimp only [IdkpSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x19 := rb.x8, x20 := pubPtr, x21 := BitVec.ofNat 64 privCap,
      x22 := BitVec.ofNat 64 pubCap, x23 := privPtr,
      x29 := (rb.sp - 224#64) + 144#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hx20 hx21 hx22 hx23 hsp_r hx29_r hx19_r
    subst hx20 hx21 hx22 hx23 hsp_r hx29_r hx19_r; rfl]
  sym_steps
  sym_call (dealloc_no_refund_in_runtime_ctx m pubPtr pubCap paCur saCur hpl hrt hm)
  have hcs_c : CalleeSavedPreserved _ _ := ‹_›
  apply reaches_perm_from_2nd
  · exact idkp_free_priv_at_30c m slicePtr dqSlice bs physMin slotsMin stackCap rb
      privPtr privCap res paCur saCur hsp hsp_cap hstack_sub hcPriv_63 hpPriv_ne hpa_min hsa_min
      hpl hcore hrt hm (idkpSavedRegsBase_after_call hs hcs_c) rfl rfl
  · dsimp only [IdkpSavedArea]; sep_frame

theorem idkp_free_both_at_2f8 {r : MachineRegs} (pubPtr privPtr : BitVec 64)
    (pubCap privCap : Nat) (res : Except SignalProtocolError (IdentityKey × PrivateKey))
    (paCur saCur : Nat) (hsp : rb.sp.toNat % 16 = 0) (hsp_cap : stackCap ≤ rb.sp.toNat)
    (hstack_sub : 224 + prostDecodeSubStack m ≤ stackCap)
    (hcPub_63 : pubCap < 2 ^ 63) (hpPub_ne : pubPtr ≠ 0#64)
    (hcPriv_63 : privCap < 2 ^ 63) (hpPriv_ne : privPtr ≠ 0#64)
    (hpa_min : physMin ≤ paCur) (hsa_min : slotsMin ≤ saCur)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hs : IdkpSavedRegsBase rb r)
    (hx20 : r.x20 = pubPtr) (hx22 : r.x22 = BitVec.ofNat 64 pubCap)
    (hx21 : r.x21 = BitVec.ofNat 64 privCap) (hx23 : r.x23 = privPtr) :
    Reaches onExit (pl.atomAddr identityKeyPairTryFromAtom.id + 0x2f8#64)
      (ctx ∗ regsOwn r ∗ IdkpSavedArea rb (stackCap - 224) ∗
        ptsToUninit (rb.sp - 224#64) 144 ∗ ptsToUninit (rb.sp - 224#64 + 168#64) 8 ∗
        (if pubCap = 0 then emp else ptsToUninit pubPtr pubCap ∗ m.Block pubPtr pubCap) ∗
        (if privCap = 0 then emp else ptsToUninit privPtr privCap ∗ m.Block privPtr privCap) ∗
        IdentityKeyPairResultOwn m.Block rb.x8 res ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur)
      (IdkpPost m rb.x8 slicePtr dqSlice bs res physMin slotsMin stackCap rb) := by
  have hcode : ctx ⊢ CodeAtomLoaded identityKeyPairTryFromAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x19 := rb.x8, x20 := pubPtr, x21 := BitVec.ofNat 64 privCap,
      x22 := BitVec.ofNat 64 pubCap, x23 := privPtr,
      x29 := (rb.sp - 224#64) + 144#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hx20 hx21 hx22 hx23 hsp_r hx29_r hx19_r
    subst hx20 hx21 hx22 hx23 hsp_r hx29_r hx19_r; rfl]
  by_cases hc : pubCap = 0
  · subst hc; simp only [↓reduceIte]; sym_branch hcbz
    apply reaches_perm_from_2nd
    · exact idkp_free_priv_at_30c m slicePtr dqSlice bs physMin slotsMin stackCap rb
        privPtr privCap res paCur saCur hsp hsp_cap hstack_sub hcPriv_63 hpPriv_ne
        hpa_min hsa_min hpl hcore hrt hm (idkpSavedRegsBase_step hs) rfl rfl
    · sep_frame
  · simp only [hc, ↓reduceIte]
    have h63 : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
    have hc_ne0 : (BitVec.ofNat 64 pubCap == 0#64) = false := by
      rw [Bool.eq_false_iff]; intro hz; exact hc ((ofNat64_eq_zero_iff (by omega)).mp hz)
    sym_branch hcbz
    apply reaches_perm_from_2nd
    · exact idkp_free_pub_at_2fc m slicePtr dqSlice bs physMin slotsMin stackCap rb
        pubPtr privPtr pubCap privCap res paCur saCur hsp hsp_cap hstack_sub
        hc hpPub_ne hcPriv_63 hpPriv_ne hpa_min hsa_min hpl hcore hrt hm
        (idkpSavedRegsBase_step hs) rfl rfl rfl rfl
    · sep_frame

theorem idkp_spe_err_at_2ec {r : MachineRegs} (pubPtr privPtr : BitVec 64)
    (pubCap privCap tag : Nat) (err : SignalProtocolError) (paCur saCur : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_cap : stackCap ≤ rb.sp.toNat)
    (hstack_sub : 224 + prostDecodeSubStack m ≤ stackCap) (hsret_bd : rb.x8.toNat + 72 ≤ 2 ^ 64)
    (hcPub_63 : pubCap < 2 ^ 63) (hpPub_ne : pubPtr ≠ 0#64)
    (hcPriv_63 : privCap < 2 ^ 63) (hpPriv_ne : privPtr ≠ 0#64)
    (htag : isSpeCopyTag tag = true) (hne23 : tag ≠ 23)
    (hm_err : ∀ rv, (∀ pl40, rv ≠ .copy 23 pl40) → SpeMatchesModel rv err)
    (hpa_min : physMin ≤ paCur) (hsa_min : slotsMin ≤ saCur)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hs : IdkpSavedRegsBase rb r)
    (hx24 : r.x24 = speTagBaseWord + BitVec.ofNat 64 tag)
    (hx20 : r.x20 = pubPtr) (hx22 : r.x22 = BitVec.ofNat 64 pubCap)
    (hx21 : r.x21 = BitVec.ofNat 64 privCap) (hx23 : r.x23 = privPtr) :
    Reaches onExit (pl.atomAddr identityKeyPairTryFromAtom.id + 0x2ec#64)
      (ctx ∗ regsOwn r ∗ IdkpSavedArea rb (stackCap - 224) ∗
        ptsToUninit (rb.sp - 224#64) 144 ∗ ptsToUninit (rb.sp - 224#64 + 168#64) 8 ∗
        (if pubCap = 0 then emp else ptsToUninit pubPtr pubCap ∗ m.Block pubPtr pubCap) ∗
        (if privCap = 0 then emp else ptsToUninit privPtr privCap ∗ m.Block privPtr privCap) ∗
        ptsToUninit rb.x8 72 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur)
      (IdkpPost m rb.x8 slicePtr dqSlice bs (.error err) physMin slotsMin stackCap rb) := by
  have hcode : ctx ⊢ CodeAtomLoaded identityKeyPairTryFromAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx19_r := hs.2.2.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      x19 := rb.x8, x20 := pubPtr, x21 := BitVec.ofNat 64 privCap,
      x22 := BitVec.ofNat 64 pubCap, x23 := privPtr,
      x24 := speTagBaseWord + BitVec.ofNat 64 tag,
      x29 := (rb.sp - 224#64) + 144#64, sp := rb.sp - 224#64 } by
    cases r; dsimp at hx24 hx20 hx21 hx22 hx23 hsp_r hx29_r hx19_r
    subst hx24 hx20 hx21 hx22 hx23 hsp_r hx29_r hx19_r; rfl]
  rw [sret72_split_err rb.x8 hsret_bd]
  refine idkp_reaches_mat (rb.x8 + 1#64) 7 (by sep_frame; exact Entails.rfl) fun pad7 hpad7 => ?_
  refine idkp_reaches_mat (rb.x8 + 24#64) 32 (by sep_frame; exact Entails.rfl) fun mid32 hmid32 => ?_
  refine idkp_reaches_mat (rb.x8 + 56#64) 16 (by sep_frame; exact Entails.rfl) fun tail16 htail16 => ?_
  sym_steps
  have h1b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8 := rfl
  rw [h1b]
  have hpack := idkp_spe_copy_pack (block := m.Block) rb.x8 r.x25 tag err pad7 mid32 tail16
    hsret_bd hpad7 hmid32 htail16 htag hne23 hm_err
  apply reaches_perm_from_2nd
  · exact idkp_free_both_at_2f8 m slicePtr dqSlice bs physMin slotsMin stackCap rb
      pubPtr privPtr pubCap privCap (.error err) paCur saCur hsp hsp_cap hstack_sub
      hcPub_63 hpPub_ne hcPriv_63 hpPriv_ne hpa_min hsa_min hpl hcore hrt hm
      (idkpSavedRegsBase_step hs) rfl rfl rfl rfl
  · sep_rw [hpack]; sep_frame

end Epilogue

end LibsignalBinary.Proofs.Protocol.CoreVerify3a
