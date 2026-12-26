/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import

/-!
# `P029` (`SessionStructure::merge_field`) Specifications (`SessionMerge4a`)

Defines `sessionStructureMergeFieldSpec` (`rfl`-identical to `SessionRecord1`),
`uSessionStructureMergeFieldSpec` (parameterized by `ProtoMergeEnv`), and layout helpers for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionMerge4a

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec SepProp SepPersistent Dfrac Entails ptsTo ptsToU32 ptsToU64 ptsToUninit
  pure_sepConj_intro_left)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalProtoCodec (WireType)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own VecProtoChainOwn OptProtoChainOwn
  OptPendingPreKeyOwn OptPendingKyberOwn ProtoSessionData SessionStructureOwn)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (PROTO_LEN_CAP mergeSessionStructureField
  ssMergeFieldPhys ssMergeFieldSlots)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (ssMaxVecLen ProstDecodeErrLeOwn)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (chainMergeSubStack)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (ProtoMergeEnv)
open LibsignalBinary.Generated.Protocol (
  rINvXs1_NtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB6_16SessionStructureNtNtCslxaXlBbp2xk_5prost7message7Message11merge_fieldQRShEBaAtom
  libsignal_protocol_rINvXs1_NtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB6_16SessionStructureNtNtCslxaXlBbp2xk_5prost7message7Message11merge_fieldQRShEBaAtom)

abbrev sessionStructureMergeFieldAtom :=
  rINvXs1_NtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB6_16SessionStructureNtNtCslxaXlBbp2xk_5prost7message7Message11merge_fieldQRShEBaAtom
abbrev sessionStructureMergeFieldJtAtom :=
  libsignal_protocol_rINvXs1_NtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB6_16SessionStructureNtNtCslxaXlBbp2xk_5prost7message7Message11merge_fieldQRShEBaAtom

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

#derive_abi_frames sessionStructureMergeFieldSpec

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

#derive_abi_frames uSessionStructureMergeFieldSpec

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

theorem add_off_bound {ptr : BitVec 64} {off sz : Nat} (h344 : ptr.toNat + 344 ≤ 2 ^ 64) (hle : off + sz ≤ 344) :
    (ptr + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  have hoff : (BitVec.ofNat 64 off).toNat = off := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have := Nat.mod_le (ptr.toNat + off) (2 ^ 64); rw [BitVec.toNat_add, hoff]; omega

end LibsignalBinary.Proofs.Protocol.SessionMerge4a
