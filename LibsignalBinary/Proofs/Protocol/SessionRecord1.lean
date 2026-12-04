/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Runtime.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode1 -- proof-setup: allow-public-import

/-!
# `SessionRecord` Pure Models, Codec Interfaces, & `Vec<Vec<u8>>` Helpers (`Protocol.SessionRecord1`)

Defines the pure state-transition and protobuf-decode models (`clearPending`, `promotePrev`,
`promoteOldPrev`, `promoteMatch`, `sessDec`), `rfl`-aligned caller result envelopes
(`PromoteMatchingResultOwn`, `SessionRecordDeserResultOwn`), assumed `P029`/`P030` `AbiSpec`
contracts (`sessionStructureMergeFieldSpec`, `sessionStructureEncodeRawSpec`), direct zero-length
`P030` contract (`encode_raw_zero_atom_ok`), and `RustVecU8SliceOwn` / `SessionRecordRawOwn`
relocation and `memmove` slice-shift lemmas for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionRecord1

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit CodeAtomLoaded
  emp_sepConj sepConj_emp sepConj_assoc sepConj_mono_right
  sepExists_intro sepExists_mono sepImp_intro sepImp_mp
  pure_sepConj_elim_left ptsTo_nil
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost
)
open CryptoVerification.LibsignalProtoCodec (WireType mergeBytes)
open LibsignalBinary.Proofs.Runtime.Defs (rawVecGrowOne24Cap)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolSessionCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord
  RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own
  VecProtoChainOwn OptProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn
  ProtoChainData ProtoChainKeyData ProtoMessageKeyData
  ProtoPendingPreKeyData ProtoPendingKyberData
  ProtoSessionData SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn
  SignalProtocolErrorAnyOwn
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  ProstBufCursorOwn VecU8CapOwn
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  u32Proto3FieldLen i32Proto3FieldLen u64Proto3FieldLen
  bytesProto3FieldLen optU32FieldLen nestedMsgFieldLen
  protoMessageKeyEncodedLen
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen (
  protoChainKeyEncodedLen optChainKeyFieldLen
  protoMessageKeyListEncodedLen protoChainEncodedLen
  optChainFieldLen protoChainListEncodedLen
  protoPendingPreKeyEncodedLen optPendingPreKeyFieldLen
  protoPendingKyberEncodedLen optPendingKyberFieldLen
  sessionStructureEncodedLen
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  RelocAt reloc_ptsTo reloc_pure reloc_pair reloc_congr reloc_exists
  reloc_vecU8 reloc_niche reloc_sessionStructure
  pure_eq_emp reaches_pure_4th ofNat64_eq_zero_iff ofNat64_add_one_ne_zero
)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (
  PROTO_LEN_CAP emptySessionData
  skipUnknownAt decodeSubmessageLoop mergeLengthDelimited
  mergeSessionStructureField decodeSessionStructureAt
  varintErrPhys varintErrSlots bytesFieldPhys bytesFieldSlots
  submessageLoopPhys submessageLoopSlots lengthDelimitedPhys lengthDelimitedSlots
  ssMergeFieldPhys ssMergeFieldSlots
)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (
  ProstDecodeErrLeOwn ssMaxVecLen mergeSessionStructureField_some_drop
)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (
  ProtocolMergeExtDeps mergeAllocStack chainMergeSubStack
)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (
  encodeProto3U32 encodeProto3I32 encodeProto3U64 encodeProto3Bytes
  encodeOptU32 encodeDelimited
  encodeChainKey encodeOptChainKey encodeMessageKeyList encodeChainRaw
  encodeOptChain encodeChainList
  encodePendingPreKey encodeOptPendingPreKey
  encodePendingKyber encodeOptPendingKyber
  encodeSessionStructure
)
open LibsignalBinary.Generated.Protocol (
  rNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord27archive_current_state_innerAtom
  rNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord13promote_stateAtom
  rNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord19promote_old_sessionAtom
  rNvXs0_NtNtNtCs2kXltWtc1W_4core4iter8adapters3mapINtB5_3MapINtNtNtBb_5slice4iter4IterINtNtCshlmZ2E5RoO1_5alloc3vec3VechEENCNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB23_13SessionRecord23previous_session_states0ENtNtNtB9_6traits8iterator8Iterator4nextB27Atom
  rNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord24promote_matching_sessionAtom
  rNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord11deserializeAtom
  rINvXs1_NtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB6_16SessionStructureNtNtCslxaXlBbp2xk_5prost7message7Message11merge_fieldQRShEBaAtom
  rINvXs1_NtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB6_16SessionStructureNtNtCslxaXlBbp2xk_5prost7message7Message10encode_rawINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEBaAtom
)

/-! ## 1. Mangled Symbols, Atom Abbreviations, & `rfl`-Aligned Envelopes -/

@[expose] def sessionRecordPromoteStateSym : String :=
  "_RNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord13promote_state"

@[expose] def sessionRecordPromoteOldSessionSym : String :=
  "_RNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord19promote_old_session"

@[expose] def sessionRecordPromoteMatchingSym : String :=
  "_RNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord24promote_matching_session"

@[expose] def sessionRecordDeserializeSym : String :=
  "_RNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord11deserialize"

abbrev archiveCurrentStateInnerAtom :=
  rNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord27archive_current_state_innerAtom

abbrev promoteStateAtom :=
  rNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord13promote_stateAtom

abbrev promoteOldSessionAtom :=
  rNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord19promote_old_sessionAtom

abbrev prevSessionStatesNextAtom :=
  rNvXs0_NtNtNtCs2kXltWtc1W_4core4iter8adapters3mapINtB5_3MapINtNtNtBb_5slice4iter4IterINtNtCshlmZ2E5RoO1_5alloc3vec3VechEENCNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB23_13SessionRecord23previous_session_states0ENtNtNtB9_6traits8iterator8Iterator4nextB27Atom

abbrev promoteMatchingSessionAtom :=
  rNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord24promote_matching_sessionAtom

abbrev sessionRecordDeserializeAtom :=
  rNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord11deserializeAtom

abbrev sessionStructureMergeFieldAtom :=
  rINvXs1_NtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB6_16SessionStructureNtNtCslxaXlBbp2xk_5prost7message7Message11merge_fieldQRShEBaAtom

abbrev sessionStructureEncodeRawAtom :=
  rINvXs1_NtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB6_16SessionStructureNtNtCslxaXlBbp2xk_5prost7message7Message10encode_rawINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEBaAtom

/-- `FILE_CAP = 2 ^ 21 = 2,097,152` B (`rfl`-identical to `Cli.IoDefs.FILE_CAP`). -/
@[expose] def FILE_CAP : Nat := 2097152

/-- `16`-byte `Result<bool, InvalidSessionError>` (`rfl`-identical to
`Cli.ExtDepsProtocolLayout.PromoteMatchingResultOwn`). -/
@[expose] def PromoteMatchingResultOwn (sretPtr : BitVec 64) (res : Option Bool) : SepProp :=
  match res with
  | some b =>
    ∃ₛ pad7 : List (BitVec 8),
      ⌜sretPtr.toNat + 16 ≤ 2 ^ 64 ∧ pad7.length = 7⌝ ∗
      ptsToU64 sretPtr .full 0#64 ∗
      ptsToU8 (sretPtr + 8#64) .full (if b then 1#8 else 0#8) ∗
      ptsTo (sretPtr + 9#64) .full pad7
  | none =>
    ∃ₛ sPtr : BitVec 64, ∃ₛ sBs : List (BitVec 8),
      ⌜sretPtr.toNat + 16 ≤ 2 ^ 64 ∧ sPtr ≠ 0#64 ∧ sBs.length < 2 ^ 63 ∧
        sPtr.toNat + sBs.length ≤ 2 ^ 64⌝ ∗
      ptsToU64 sretPtr .full sPtr ∗
      ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 sBs.length) ∗
      ptsTo sPtr .discarded sBs

/-- `368`-byte `Result<SessionRecord, SPE>` (`rfl`-identical to
`Cli.StoresDefs.SessionRecordDeserResultOwn`). -/
@[expose] def SessionRecordDeserResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64)
    (opt : Option (List (List (BitVec 8)) × Option ProtoSessionData)) : SepProp :=
  match opt with
  | some (prev, curr) => SessionRecordRawOwn block sretPtr .full prev curr
  | none =>
    ∃ₛ tail312 : List (BitVec 8),
      ⌜sretPtr.toNat + 368 ≤ 2 ^ 64 ∧ tail312.length = 312⌝ ∗
      ptsToU64 sretPtr .full vecNoneNicheWord ∗
      SignalProtocolErrorAnyOwn block (sretPtr + 8#64) .full ∗
      ptsTo (sretPtr + 56#64) .full tail312

/-! ## 2. Pure `SessionRecord` Models, Encoded-Length Bridge, & Heap Cost Bounds -/

/-- Clears `pendingPreKey` and `pendingKyberPreKey` (`clear_unacknowledged_pre_key_message`). -/
@[expose] def clearPending (sd : ProtoSessionData) : ProtoSessionData :=
  { sd with pendingPreKey := none, pendingKyberPreKey := none }

/-- Pure `SessionRecord::archive_current_state_inner` effect on `previous_sessions`: pops the
oldest archived entry when `40 ≤ prev.length`, clears pending pre-key fields, encodes the cleared
`SessionStructure`, and inserts the encoded bytes at the front of `previous_sessions`. -/
@[expose] def promotePrev (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) :
    List (List (BitVec 8)) :=
  match curr with
  | none => prev
  | some sd =>
    encodeSessionStructure (clearPending sd) ::
      (if 40 ≤ prev.length then prev.dropLast else prev)

/-- Pure `SessionRecord::promote_old_session` effect on `previous_sessions`: removes `prev[idx]`
first, then archives `curr`. -/
@[expose] def promoteOldPrev (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (idx : Nat) : List (List (BitVec 8)) :=
  promotePrev (prev.eraseIdx idx) curr

/-- `SessionState::session_version(&self)`: `0` defaults to `2`. -/
@[expose] def effectiveSessionVersion (sd : ProtoSessionData) : BitVec 32 :=
  if sd.sessionVersion = 0#32 then 2#32 else sd.sessionVersion

/-- Session-matching predicate in `SessionRecord::promote_matching_session`. -/
@[expose] def sessionMatches (ver : Nat) (bkBs : List (BitVec 8)) (sd : ProtoSessionData) : Bool :=
  (effectiveSessionVersion sd == BitVec.ofNat 32 ver) && (sd.aliceBaseKey == bkBs)

/-- Loop over `previous_session_states` in `SessionRecord::promote_matching_session`. -/
@[expose] def promoteMatchingLoop (origPrev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) (ver : Nat) (bkBs : List (BitVec 8))
    (idx : Nat) : List (List (BitVec 8)) →
    Option (Bool × List (List (BitVec 8)) × Option ProtoSessionData)
  | [] => some (false, origPrev, curr)
  | raw :: rest =>
    match decodeSessionStructureAt 100 raw with
    | none => none
    | some sd =>
      if sessionMatches ver bkBs sd then
        some (true, promoteOldPrev origPrev curr idx, some sd)
      else
        promoteMatchingLoop origPrev curr ver bkBs (idx + 1) rest

/-- Pure model of `SessionRecord::promote_matching_session`. -/
@[expose] def promoteMatch (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (ver : Nat) (bkBs : List (BitVec 8)) :
    Option (Bool × List (List (BitVec 8)) × Option ProtoSessionData) :=
  match curr with
  | some sd =>
    if sessionMatches ver bkBs sd then some (true, prev, some sd)
    else promoteMatchingLoop prev (some sd) ver bkBs 0 prev
  | none =>
    promoteMatchingLoop prev none ver bkBs 0 prev

/-- Derived `RecordStructure::merge_field` (`tag 1` = `current_session`, `tag 2` = `previous_sessions`). -/
@[expose] def mergeRecordField (st : List (List (BitVec 8)) × Option ProtoSessionData)
    (tag : Nat) (wt : WireType) (bs : List (BitVec 8)) :
    Option ((List (List (BitVec 8)) × Option ProtoSessionData) × List (BitVec 8)) :=
  match tag with
  | 1 =>
    (mergeLengthDelimited (mergeSessionStructureField 99) wt
      (st.2.getD emptySessionData) bs).map fun (sd', r) => ((st.1, some sd'), r)
  | 2 =>
    (mergeBytes wt bs).map fun (v, r) => ((st.1 ++ [v], st.2), r)
  | _ =>
    (skipUnknownAt 100 tag wt bs).map fun r => (st, r)

/-- Concrete `sessDec` pure model for `SessionRecord::deserialize` (`P055`). -/
@[expose] def sessDec (bs : List (BitVec 8)) :
    Option (List (List (BitVec 8)) × Option ProtoSessionData) :=
  (decodeSubmessageLoop mergeRecordField 0 (bs.length + 1) ([], none) bs).map Prod.fst

@[simp] theorem encodeChainKey_length (ck : ProtoChainKeyData) :
    (encodeChainKey ck).length = protoChainKeyEncodedLen ck := by
  simp [encodeChainKey, protoChainKeyEncodedLen]

@[simp] theorem encodeOptChainKey_length (opt : Option ProtoChainKeyData) :
    (encodeOptChainKey opt).length = optChainKeyFieldLen opt := by
  cases opt <;> simp [encodeOptChainKey, optChainKeyFieldLen]

@[simp] theorem encodeMessageKeyList_length (mks : List ProtoMessageKeyData) :
    (encodeMessageKeyList mks).length = protoMessageKeyListEncodedLen mks := by
  induction mks with
  | nil => rfl
  | cons mk rest ih =>
    simp [encodeMessageKeyList, protoMessageKeyListEncodedLen, ih]

@[simp] theorem encodeChainRaw_length (ch : ProtoChainData) :
    (encodeChainRaw ch).length = protoChainEncodedLen ch := by
  simp [encodeChainRaw, protoChainEncodedLen, Nat.add_assoc]

@[simp] theorem encodeOptChain_length (opt : Option ProtoChainData) :
    (encodeOptChain opt).length = optChainFieldLen opt := by
  cases opt <;> simp [encodeOptChain, optChainFieldLen]

@[simp] theorem encodeChainList_length (chs : List ProtoChainData) :
    (encodeChainList chs).length = protoChainListEncodedLen chs := by
  induction chs with
  | nil => rfl
  | cons ch rest ih =>
    simp [encodeChainList, protoChainListEncodedLen, ih]

@[simp] theorem encodePendingPreKey_length (p : ProtoPendingPreKeyData) :
    (encodePendingPreKey p).length = protoPendingPreKeyEncodedLen p := by
  simp [encodePendingPreKey, protoPendingPreKeyEncodedLen, Nat.add_assoc]

@[simp] theorem encodeOptPendingPreKey_length (opt : Option ProtoPendingPreKeyData) :
    (encodeOptPendingPreKey opt).length = optPendingPreKeyFieldLen opt := by
  cases opt <;> simp [encodeOptPendingPreKey, optPendingPreKeyFieldLen]

@[simp] theorem encodePendingKyber_length (p : ProtoPendingKyberData) :
    (encodePendingKyber p).length = protoPendingKyberEncodedLen p := by
  simp [encodePendingKyber, protoPendingKyberEncodedLen]

@[simp] theorem encodeOptPendingKyber_length (opt : Option ProtoPendingKyberData) :
    (encodeOptPendingKyber opt).length = optPendingKyberFieldLen opt := by
  cases opt <;> simp [encodeOptPendingKyber, optPendingKyberFieldLen]

@[simp] theorem encodeSessionStructure_length (sd : ProtoSessionData) :
    (encodeSessionStructure sd).length = sessionStructureEncodedLen sd := by
  simp [encodeSessionStructure, sessionStructureEncodedLen, Nat.add_assoc]

/-- Allocation-size non-OOM bounds for `archive_current_state_inner`. -/
@[expose] def ArchiveBoundsOk (prevLen : Nat) : Option ProtoSessionData → Prop
  | none => True
  | some sd =>
    let prevLen' := if 40 ≤ prevLen then prevLen - 1 else prevLen
    sessionStructureEncodedLen (clearPending sd) ≤ MAX_MALLOC_REQ ∧
    24 * rawVecGrowOne24Cap prevLen' ≤ MAX_MALLOC_REQ

/-- Physical-memory ceiling for `archive_current_state_inner`. -/
@[expose] def archivePhysNeed (prevLen : Nat) : Option ProtoSessionData → Nat
  | none => 0
  | some sd =>
    let encLen := sessionStructureEncodedLen (clearPending sd)
    let prevLen' := if 40 ≤ prevLen then prevLen - 1 else prevLen
    mallocPhysCost (Nat.max 1 encLen) +
      Nat.max (mallocPhysCost 96) (reallocPhysCost (24 * rawVecGrowOne24Cap prevLen'))

/-- `vaSlots` ceiling for `archive_current_state_inner`. -/
@[expose] def archiveSlotsNeed (prevLen : Nat) : Option ProtoSessionData → Nat
  | none => 0
  | some sd =>
    let encLen := sessionStructureEncodedLen (clearPending sd)
    let prevLen' := if 40 ≤ prevLen then prevLen - 1 else prevLen
    mallocSlotsCost (Nat.max 1 encLen) +
      Nat.max (mallocSlotsCost 96) (reallocSlotsCost (24 * rawVecGrowOne24Cap prevLen'))

/-- Per-growth cost of `RawVec<Vec<u8>>::grow_one` (`24` B stride). -/
@[expose] def grow24Phys (curLen : Nat) : Nat :=
  Nat.max (mallocPhysCost 96) (reallocPhysCost (24 * rawVecGrowOne24Cap curLen)) + varintErrPhys

@[expose] def grow24Slots (curLen : Nat) : Nat :=
  Nat.max (mallocSlotsCost 96) (reallocSlotsCost (24 * rawVecGrowOne24Cap curLen)) + varintErrSlots

/-- Per-field physical cost for `RecordStructure::merge_field`. -/
@[expose] def recordFieldPhys (st : List (List (BitVec 8)) × Option ProtoSessionData)
    (tag : Nat) (wt : WireType) (bs : List (BitVec 8)) : Nat :=
  match tag with
  | 1 =>
    lengthDelimitedPhys (mergeSessionStructureField 99) (ssMergeFieldPhys 99) wt
      (st.2.getD emptySessionData) bs + mallocPhysCost 128
  | 2 => bytesFieldPhys bs.length + grow24Phys st.1.length + mallocPhysCost 128
  | _ => varintErrPhys

/-- Per-field slot cost for `RecordStructure::merge_field`. -/
@[expose] def recordFieldSlots (st : List (List (BitVec 8)) × Option ProtoSessionData)
    (tag : Nat) (wt : WireType) (bs : List (BitVec 8)) : Nat :=
  match tag with
  | 1 =>
    lengthDelimitedSlots (mergeSessionStructureField 99) (ssMergeFieldSlots 99) wt
      (st.2.getD emptySessionData) bs + mallocSlotsCost 128
  | 2 => bytesFieldSlots + grow24Slots st.1.length + mallocSlotsCost 128
  | _ => varintErrSlots

/-- Exact recursive physical-memory budget for `SessionRecord::deserialize(bs)`. -/
@[expose] def recordDecodePhys (bs : List (BitVec 8)) : Nat :=
  submessageLoopPhys mergeRecordField recordFieldPhys 0 (bs.length + 1) ([], none) bs

/-- Exact recursive slot budget for `SessionRecord::deserialize(bs)`. -/
@[expose] def recordDecodeSlots (bs : List (BitVec 8)) : Nat :=
  submessageLoopSlots mergeRecordField recordFieldSlots 0 (bs.length + 1) ([], none) bs

/-- Exact recursive physical-memory budget for `PreviousSessionStates::next` on `bs`. -/
@[expose] def prevSessionDecodePhys (bs : List (BitVec 8)) : Nat :=
  submessageLoopPhys (mergeSessionStructureField 100) (ssMergeFieldPhys 100) 0
    (bs.length + 1) emptySessionData bs

/-- Exact recursive slot budget for `PreviousSessionStates::next` on `bs`. -/
@[expose] def prevSessionDecodeSlots (bs : List (BitVec 8)) : Nat :=
  submessageLoopSlots (mergeSessionStructureField 100) (ssMergeFieldSlots 100) 0
    (bs.length + 1) emptySessionData bs

/-! ## 3. Assumed `P029`/`P030` Codec Interfaces & Zero-Length `P030` Direct Proof -/

/-- `AbiSpec` for `P029` `SessionStructure::merge_field` (`0x2630c0`), aligned with
`SessionMerge2a.chainMergeSpec` and `SessionMerge1a.mergeSessionStructureField`. -/
@[expose] def sessionStructureMergeFieldSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (depth tag : Nat) (wt : WireType)
    (selfPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (sd : ProtoSessionData) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 512 + chainMergeSubStack depth m
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧
      rb.x1.truncate 32 = BitVec.ofNat 32 tag ∧
      rb.x2.truncate 8 = BitVec.ofNat 8 wt.toNat ∧
      rb.x3 = bufPtrPtr ∧
      rb.x4.truncate 32 = BitVec.ofNat 32 depth ∧
      1 ≤ tag ∧ tag < 2 ^ 29 ∧
      2 ≤ depth ∧ depth < 2 ^ 32 ∧
      bs.length ≤ PROTO_LEN_CAP ∧
      ssMaxVecLen sd + bs.length ≤ PROTO_LEN_CAP ∧
      ssMergeFieldPhys depth sd tag wt bs ≤ physAvail ∧
      ssMergeFieldSlots depth sd tag wt bs ≤ slotsAvail⌝ ∗
    SessionStructureOwn m.Block selfPtr .full sd ∗
    ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
    ptsTo dataPtr dq bs ∗
    m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    match mergeSessionStructureField depth sd tag wt bs with
    | some (sd', bs') =>
      ∃ₛ pa sa : Nat,
        ⌜rb'.x0 = 0#64 ∧
          physAvail - ssMergeFieldPhys depth sd tag wt bs ≤ pa ∧
          slotsAvail - ssMergeFieldSlots depth sd tag wt bs ≤ sa⌝ ∗
        SessionStructureOwn m.Block selfPtr .full sd' ∗
        ProstBufCursorOwn bufPtrPtr slicePtr
          (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
        ptsTo dataPtr dq bs ∗
        m.Heap pa sa
    | none =>
      ∃ₛ sdErr : ProtoSessionData, ∃ₛ pa sa : Nat,
        ⌜physAvail - ssMergeFieldPhys depth sd tag wt bs ≤ pa ∧
          slotsAvail - ssMergeFieldSlots depth sd tag wt bs ≤ sa⌝ ∗
        SessionStructureOwn m.Block selfPtr .full sdErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗
        ProstDecodeErrLeOwn m.Block 3 rb'.x0 ∗
        m.Heap pa sa

@[simp] theorem sessionStructureMergeFieldSpec_frameX16 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (depth tag : Nat) (wt : WireType)
    (selfPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (sd : ProtoSessionData) (bs : List (BitVec 8)) (pa sa : Nat) :
    (sessionStructureMergeFieldSpec m depth tag wt selfPtr bufPtrPtr slicePtr dataPtr
      dq sd bs pa sa).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases mergeSessionStructureField depth sd tag wt bs <;> rfl⟩

@[simp] theorem sessionStructureMergeFieldSpec_frameX30 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (depth tag : Nat) (wt : WireType)
    (selfPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (sd : ProtoSessionData) (bs : List (BitVec 8)) (pa sa : Nat) :
    (sessionStructureMergeFieldSpec m depth tag wt selfPtr bufPtrPtr slicePtr dataPtr
      dq sd bs pa sa).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => by cases mergeSessionStructureField depth sd tag wt bs <;> rfl⟩

/-- `AbiSpec` for `P030` `SessionStructure::encode_raw::<Vec<u8>>` (`0x2625dc`), appending
`encodeSessionStructure sd` into pre-reserved `VecU8CapOwn vecPtr bufPtr cap bs`. -/
@[expose] def sessionStructureEncodeRawSpec (block : BitVec 64 → Nat → SepProp)
    (selfPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac) (cap : Nat)
    (sd : ProtoSessionData) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 320
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = vecPtr ∧
      bs.length + (encodeSessionStructure sd).length ≤ cap ∧
      (∀ p, sd.pendingPreKey = some p → p.preKeyId = none)⌝ ∗
    SessionStructureOwn block selfPtr dq sd ∗
    VecU8CapOwn vecPtr bufPtr cap bs
  post := fun _ _ =>
    SessionStructureOwn block selfPtr dq sd ∗
    VecU8CapOwn vecPtr bufPtr cap (bs ++ encodeSessionStructure sd)

@[simp] theorem sessionStructureEncodeRawSpec_frameX16 (block : BitVec 64 → Nat → SepProp)
    (selfPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac) (cap : Nat)
    (sd : ProtoSessionData) (bs : List (BitVec 8)) :
    (sessionStructureEncodeRawSpec block selfPtr vecPtr bufPtr dq cap sd bs).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem sessionStructureEncodeRawSpec_frameX30 (block : BitVec 64 → Nat → SepProp)
    (selfPtr vecPtr bufPtr : BitVec 64) (dq : Dfrac) (cap : Nat)
    (sd : ProtoSessionData) (bs : List (BitVec 8)) :
    (sessionStructureEncodeRawSpec block selfPtr vecPtr bufPtr dq cap sd bs).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Combined codec dependency bundle (`ProtocolProstPrimitives` + `Wire`/`Spqr` decode helpers +
`P029` `SessionStructure::merge_field` + `P030` `SessionStructure::encode_raw`). -/
structure ProtocolSessionRecordCodecs (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl) : Prop where
  mergeExt : ProtocolMergeExtDeps onExit pl ctx m
  merge_field_ok : ∀ depth tag wt selfPtr bufPtrPtr slicePtr dataPtr dq sd bs pa sa,
    AbiCallOk onExit (pl.atomAddr sessionStructureMergeFieldAtom.id) ctx
      (sessionStructureMergeFieldSpec m depth tag wt selfPtr bufPtrPtr slicePtr dataPtr
        dq sd bs pa sa)
  encode_raw_ok : ∀ selfPtr vecPtr bufPtr dq cap sd bs,
    AbiCallOk onExit (pl.atomAddr sessionStructureEncodeRawAtom.id) ctx
      (sessionStructureEncodeRawSpec m.Block selfPtr vecPtr bufPtr dq cap sd bs)

/-- Zero-length `P030` `AbiSpec` (`sessionStructureEncodedLen sd = 0`), touching zero `vecPtr`
cells so `archive_current_state_inner` works even when `cap = 0` (`sd = emptySessionData`). -/
@[expose] def sessionStructureEncodeRawZeroSpec (block : BitVec 64 → Nat → SepProp)
    (selfPtr vecPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) : AbiSpec where
  stackNeed := 80
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = vecPtr ∧ sessionStructureEncodedLen sd = 0⌝ ∗
    SessionStructureOwn block selfPtr dq sd
  post := fun _ _ =>
    SessionStructureOwn block selfPtr dq sd

@[simp] theorem sessionStructureEncodeRawZeroSpec_frameX16 (block : BitVec 64 → Nat → SepProp)
    (selfPtr vecPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) :
    (sessionStructureEncodeRawZeroSpec block selfPtr vecPtr dq sd).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem sessionStructureEncodeRawZeroSpec_frameX30 (block : BitVec 64 → Nat → SepProp)
    (selfPtr vecPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) :
    (sessionStructureEncodeRawZeroSpec block selfPtr vecPtr dq sd).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem encoded_len_zero_fields {sd : ProtoSessionData}
    (hz : sessionStructureEncodedLen sd = 0) :
    sd.sessionVersion = 0#32 ∧
    sd.localIdentityPublic = [] ∧
    sd.remoteIdentityPublic = [] ∧
    sd.rootKey = [] ∧
    sd.previousCounter = 0#32 ∧
    sd.senderChain = none ∧
    sd.receiverChains = [] ∧
    sd.pendingPreKey = none ∧
    sd.remoteRegistrationId = 0#32 ∧
    sd.localRegistrationId = 0#32 ∧
    sd.aliceBaseKey = [] ∧
    sd.pendingKyberPreKey = none ∧
    sd.pqRatchetState = [] := by
  unfold sessionStructureEncodedLen at hz
  have hu32 : ∀ v : BitVec 32, u32Proto3FieldLen v = 0 → v = 0#32 := by
    intro v hv; unfold u32Proto3FieldLen at hv
    split at hv
    · assumption
    · have := SessionEncode1.encodeVarint_length_bounds (v.zeroExtend 64)
      rw [SessionEncode1.encodeVarint_length] at this; omega
  have hbs : ∀ l : List (BitVec 8), bytesProto3FieldLen l.length = 0 → l = [] := by
    intro l hl; unfold bytesProto3FieldLen at hl
    cases l with
    | nil => rfl
    | cons _ _ => simp at hl
  have hsc : optChainFieldLen sd.senderChain = 0 → sd.senderChain = none := by
    cases sd.senderChain with
    | none => intro _; rfl
    | some ch =>
      intro h0; dsimp only [optChainFieldLen, nestedMsgFieldLen] at h0
      have := SessionEncode1.encodeVarint_length_bounds (BitVec.ofNat 64 (protoChainEncodedLen ch))
      rw [SessionEncode1.encodeVarint_length] at this; omega
  have hrc : protoChainListEncodedLen sd.receiverChains = 0 → sd.receiverChains = [] := by
    cases sd.receiverChains with
    | nil => intro _; rfl
    | cons ch _ =>
      intro h0; dsimp only [protoChainListEncodedLen, nestedMsgFieldLen] at h0
      have := SessionEncode1.encodeVarint_length_bounds (BitVec.ofNat 64 (protoChainEncodedLen ch))
      rw [SessionEncode1.encodeVarint_length] at this; omega
  have hppk : optPendingPreKeyFieldLen sd.pendingPreKey = 0 → sd.pendingPreKey = none := by
    cases sd.pendingPreKey with
    | none => intro _; rfl
    | some p =>
      intro h0; dsimp only [optPendingPreKeyFieldLen, nestedMsgFieldLen] at h0
      have := SessionEncode1.encodeVarint_length_bounds (BitVec.ofNat 64 (protoPendingPreKeyEncodedLen p))
      rw [SessionEncode1.encodeVarint_length] at this; omega
  have hpkb : optPendingKyberFieldLen sd.pendingKyberPreKey = 0 → sd.pendingKyberPreKey = none := by
    cases sd.pendingKyberPreKey with
    | none => intro _; rfl
    | some p =>
      intro h0; dsimp only [optPendingKyberFieldLen, nestedMsgFieldLen] at h0
      have := SessionEncode1.encodeVarint_length_bounds (BitVec.ofNat 64 (protoPendingKyberEncodedLen p))
      rw [SessionEncode1.encodeVarint_length] at this; omega
  exact ⟨hu32 _ (by omega), hbs _ (by omega), hbs _ (by omega), hbs _ (by omega),
    hu32 _ (by omega), hsc (by omega), hrc (by omega), hppk (by omega),
    hu32 _ (by omega), hu32 _ (by omega), hbs _ (by omega), hpkb (by omega), hbs _ (by omega)⟩

private theorem pack_empty_vecU8 {block : BitVec 64 → Nat → SepProp}
    (ptr p8 p16 : BitVec 64) {bufPtr : BitVec 64} {dq : Dfrac} {cap : Nat}
    (h8 : ptr + 8#64 = p8) (h16 : ptr + 16#64 = p16)
    (h1 : ptr.toNat + 24 ≤ 2 ^ 64) (h3 : cap < 2 ^ 63)
    (h4 : bufPtr ≠ 0#64) (h5 : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 ptr dq (BitVec.ofNat 64 cap) ∗ ptsToU64 p8 dq bufPtr ∗ ptsToU64 p16 dq 0#64 ∗
      if cap = 0 then emp
      else ptsTo bufPtr dq [] ∗
        if dq = .full then ptsToUninit (bufPtr + 0#64) (cap - 0) ∗ block bufPtr cap else emp) ⊢
    RustVecU8Own block ptr dq [] := by
  subst h8 h16
  exact SessionClone0.pack_rustVecU8Src (bs := []) ⟨h1, by simp, h3, h4, h5⟩

private theorem pack_empty_vecChain {block : BitVec 64 → Nat → SepProp}
    (ptr p8 p16 : BitVec 64) {bufPtr : BitVec 64} {dq : Dfrac} {cap : Nat}
    (h8 : ptr + 8#64 = p8) (h16 : ptr + 16#64 = p16)
    (h1 : ptr.toNat + 24 ≤ 2 ^ 64) (h3 : cap < 2 ^ 63) (h4 : 104 * cap < 2 ^ 63)
    (h5 : bufPtr ≠ 0#64) (h6 : bufPtr.toNat % 8 = 0) (h7 : bufPtr.toNat + 104 * cap ≤ 2 ^ 64) :
    (ptsToU64 ptr dq (BitVec.ofNat 64 cap) ∗ ptsToU64 p8 dq bufPtr ∗ ptsToU64 p16 dq 0#64 ∗
      if cap = 0 then emp
      else DefsLayout.ProtoChainSliceOwn block bufPtr dq [] ∗
        if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * 0)) (104 * (cap - 0)) ∗
          block bufPtr (104 * cap) else emp) ⊢
    VecProtoChainOwn block ptr dq [] := by
  subst h8 h16; dsimp only [VecProtoChainOwn]
  refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  rw [pure_eq_emp ⟨h1, by simp, h3, h4, h5, h6, h7⟩, emp_sepConj]; sep_frame

set_option maxHeartbeats 300000 in
private theorem encode_raw_zero_code_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp)
    (selfPtr vecPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData)
    (hcode : ctx ⊢ CodeAtomLoaded sessionStructureEncodeRawAtom pl) :
    AbiCallOk onExit (pl.atomAddr sessionStructureEncodeRawAtom.id) ctx
      (sessionStructureEncodeRawZeroSpec block selfPtr vecPtr dq sd) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [sessionStructureEncodeRawZeroSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hz⟩ => ?_
  subst hx0 hx1
  obtain ⟨hver, hlik, hrik, hrk, hpctr, hsc, hrc, hppk, hrreg, hlreg, habk, hpkb, hpq⟩ :=
    encoded_len_zero_fields hz
  dsimp only [SessionStructureOwn]
  rw [hver, hlik, hrik, hrk, hpctr, hsc, hrc, hppk, hrreg, hlreg, habk, hpkb, hpq]
  dsimp only [OptProtoChainOwn, OptPendingPreKeyOwn, OptPendingKyberOwn]
  sym_open_inv [RustVecU8Own, VecProtoChainOwn]
  simp only [List.length_nil]
  sym_stack_alloc 80
  sym_steps to 0x6c8
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_stack_free
  sym_ret
  sep_rw [pack_empty_vecU8 rb0.x0 (rb0.x0 + 8#64) (rb0.x0 + 16#64) rfl rfl hinv_1 hinv_3 hinv_4 hinv_5]
  sep_rw [pack_empty_vecU8 (rb0.x0 + 24#64) (rb0.x0 + 32#64) (rb0.x0 + 40#64)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd])
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]) hinv_6 hinv_8 hinv_9 hinv_10]
  sep_rw [pack_empty_vecU8 (rb0.x0 + 48#64) (rb0.x0 + 56#64) (rb0.x0 + 64#64)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd])
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]) hinv_11 hinv_13 hinv_14 hinv_15]
  sep_rw [pack_empty_vecChain (rb0.x0 + 72#64) (rb0.x0 + 80#64) (rb0.x0 + 88#64)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd])
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]) hinv_16 hinv_18 hinv_19 hinv_20 hinv_21 hinv_22]
  sep_rw [pack_empty_vecU8 (rb0.x0 + 96#64) (rb0.x0 + 104#64) (rb0.x0 + 112#64)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd])
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]) hinv_23 hinv_25 hinv_26 hinv_27]
  sep_rw [pack_empty_vecU8 (rb0.x0 + 120#64) (rb0.x0 + 128#64) (rb0.x0 + 136#64)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd])
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]) hinv_28 hinv_30 hinv_31 hinv_32]
  sym_pack_post [tail, tail_1, tail_2]

/-- Direct `0-sorry` proof of `P030` when `sessionStructureEncodedLen sd = 0` (`35` instructions,
`0` calls, `0` writes to `vecPtr`). -/
theorem encode_raw_zero_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp)
    (selfPtr vecPtr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData)
    (hsess : ctx ⊢ ProtocolSessionCtx pl) :
    AbiCallOk onExit (pl.atomAddr sessionStructureEncodeRawAtom.id) ctx
      (sessionStructureEncodeRawZeroSpec block selfPtr vecPtr dq sd) :=
  encode_raw_zero_code_ok block selfPtr vecPtr dq sd
    (Entails.trans hsess (by unfold ProtocolSessionCtx; sep_cancel))

/-! ## 4. `RustVecU8SliceOwn` & `SessionRecordRawOwn` Relocation, Split, & Shift Lemmas -/

theorem reloc_vecU8Slice (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    ∀ vs : List (List (BitVec 8)), RelocAt (fun p => RustVecU8SliceOwn block p dq vs) dq (24 * vs.length)
  | [] => by
    intro src dst _
    dsimp only [RustVecU8SliceOwn, List.length_nil, Nat.mul_zero]
    refine Entails.trans ?_ (sepExists_intro _ [])
    refine Carbon.pure_sepConj_intro_left rfl ?_
    rw [← ptsTo_nil src dq]
    conv_lhs => rw [← sepConj_emp (ptsTo src dq [])]
    exact sepConj_mono_right _ (sepImp_intro (by simp [ptsTo_nil]; exact Entails.rfl))
  | v :: vs => by
    have hp := reloc_pair (reloc_vecU8 block dq v) (reloc_vecU8Slice block dq vs)
    refine reloc_congr (fun p => rfl) ?_
    rwa [show 24 + 24 * vs.length = 24 * (v :: vs).length by simp; omega] at hp

theorem reloc_rustVecVecU8 (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (vs : List (List (BitVec 8))) :
    RelocAt (fun p => RustVecVecU8Own block p dq vs) dq 24 := by
  unfold RustVecVecU8Own
  refine reloc_exists fun cap => reloc_exists fun bufPtr => ?_
  intro src dst hdst; dsimp only
  refine pure_sepConj_elim_left fun ⟨_, hle, hc63, h24c, hne, hal, hbnd⟩ => ?_
  have hh := SessionClone0.reloc_hdr24 dq (BitVec.ofNat 64 cap) bufPtr (BitVec.ofNat 64 vs.length)
  have hfr := SessionClone0.reloc_frame_r
    (if cap = 0 then emp
     else RustVecU8SliceOwn block bufPtr dq vs ∗
       if dq = .full then
         ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * vs.length)) (24 * (cap - vs.length)) ∗
         block bufPtr (24 * cap)
       else emp) hh src dst hdst
  dsimp only at hfr
  refine Entails.trans (by sep_perm) (Entails.trans hfr (sepExists_mono fun raw => ?_))
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
  refine Entails.trans (sepImp_mp _ _) ?_
  rw [pure_eq_emp ⟨hdst, hle, hc63, h24c, hne, hal, hbnd⟩, emp_sepConj]
  sep_perm

theorem reloc_optSessionStructure (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (opt : Option ProtoSessionData) :
    RelocAt (fun p => OptSessionStructureOwn block p dq opt) dq 344 := by
  cases opt with
  | none => exact reloc_niche dq 336
  | some sd => exact reloc_sessionStructure block dq sd

theorem reloc_sessionRecordRaw (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) :
    RelocAt (fun p => SessionRecordRawOwn block p dq prev curr) dq 368 :=
  reloc_pure (reloc_pair (reloc_rustVecVecU8 block dq prev) (reloc_optSessionStructure block dq curr))

theorem rustVecU8SliceOwn_append (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    ∀ (vs1 vs2 : List (List (BitVec 8))) (base : BitVec 64),
      24 * vs1.length < 2 ^ 64 →
      RustVecU8SliceOwn block base dq (vs1 ++ vs2) =
        (RustVecU8SliceOwn block base dq vs1 ∗
         RustVecU8SliceOwn block (base + BitVec.ofNat 64 (24 * vs1.length)) dq vs2)
  | [], vs2, base, _ => by
    simp [RustVecU8SliceOwn, emp_sepConj]
  | v :: rest, vs2, base, hlt => by
    have hlt' : 24 * rest.length < 2 ^ 64 := by simp at hlt; omega
    have hadd : (base + 24#64) + BitVec.ofNat 64 (24 * rest.length) =
        base + BitVec.ofNat 64 (24 * (v :: rest).length) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [List.length_cons, BitVec.toNat_add, BitVec.toNat_ofNat]
      have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
      simp at hlt; omega
    simp only [List.cons_append, RustVecU8SliceOwn,
      rustVecU8SliceOwn_append block dq rest vs2 (base + 24#64) hlt', hadd, sepConj_assoc]

theorem rustVecU8SliceOwn_split_at (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (vs : List (List (BitVec 8))) {idx : Nat} (hidx : idx < vs.length)
    (base : BitVec 64) (hlt : 24 * vs.length < 2 ^ 64) :
    RustVecU8SliceOwn block base dq vs =
      (RustVecU8SliceOwn block base dq (vs.take idx) ∗
       RustVecU8Own block (base + BitVec.ofNat 64 (24 * idx)) dq vs[idx] ∗
       RustVecU8SliceOwn block (base + BitVec.ofNat 64 (24 * (idx + 1))) dq (vs.drop (idx + 1))) := by
  have hvs : vs = vs.take idx ++ vs[idx] :: vs.drop (idx + 1) := by
    conv_lhs => rw [← List.take_append_drop idx vs]
    congr 1
    exact (List.cons_getElem_drop_succ (h := hidx)).symm
  have hlen_t : (vs.take idx).length = idx := List.length_take_of_le (Nat.le_of_lt hidx)
  conv_lhs => rw [hvs]
  rw [rustVecU8SliceOwn_append block dq (vs.take idx) (vs[idx] :: vs.drop (idx + 1)) base
    (by rw [hlen_t]; omega)]
  rw [hlen_t]
  dsimp only [RustVecU8SliceOwn]
  have hadd : (base + BitVec.ofNat 64 (24 * idx)) + 24#64 =
      base + BitVec.ofNat 64 (24 * (idx + 1)) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
    omega
  rw [hadd]

/-- `memmove(base + 24, base, raw.length)` on `raw ++ u24` (`24 ≤ raw.length`, `u24.length = 24`)
shifts `raw` forward by `24` bytes, leaving `raw.take 24` in the front slot. -/
theorem writeSlice_prepend_24 {raw u24 : List (BitVec 8)}
    (hge : 24 ≤ raw.length) (hu24 : u24.length = 24) :
    Carbon.Pure.writeSlice (raw ++ u24) 24
      (Carbon.Pure.readSlice (raw ++ u24) 0 raw.length) =
    raw.take 24 ++ raw ∧ (raw.take 24).length = 24 := by
  have hr : Carbon.Pure.readSlice (raw ++ u24) 0 raw.length = raw := by
    simp [Carbon.Pure.readSlice]
  rw [hr]
  unfold Carbon.Pure.writeSlice
  have ht : (raw ++ u24).take 24 = raw.take 24 := List.take_append_of_le_length hge
  have hd : (raw ++ u24).drop (24 + raw.length) = [] := by
    apply List.drop_eq_nil_of_le; simp [hu24]; omega
  rw [ht, hd, List.append_nil]
  exact ⟨rfl, List.length_take_of_le hge⟩

/-- `memmove(p, p + 24, tailRaw.length)` on `hdr24 ++ tailRaw` (`hdr24.length = 24`) shifts
`tailRaw` left by `24` bytes, leaving a `24`-byte trailing remainder. -/
theorem writeSlice_erase_24 {hdr24 tailRaw : List (BitVec 8)} (hhdr : hdr24.length = 24) :
    ∃ rem24 : List (BitVec 8), rem24.length = 24 ∧
      Carbon.Pure.writeSlice (hdr24 ++ tailRaw) 0
        (Carbon.Pure.readSlice (hdr24 ++ tailRaw) 24 tailRaw.length) =
      tailRaw ++ rem24 := by
  have hr : Carbon.Pure.readSlice (hdr24 ++ tailRaw) 24 tailRaw.length = tailRaw := by
    unfold Carbon.Pure.readSlice
    rw [← hhdr, List.drop_left, List.take_length]
  rw [hr]
  refine ⟨(hdr24 ++ tailRaw).drop tailRaw.length, ?_, ?_⟩
  · simp [hhdr]
  · unfold Carbon.Pure.writeSlice
    simp

end LibsignalBinary.Proofs.Protocol.SessionRecord1
