/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionEncode1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import

/-!
# Protobuf Length Bridges & Framing Helpers (`Protocol.SessionEncode2`)

Proves exact byte-length bridges between `SessionEncode1`'s pure encoders and
`CodecsEncodedLen`, plus reusable `VecU8CapOwn` / `RustVecU8Own` framing helpers for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionEncode2

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec AbiCallOk Reaches
  CalleeSavedPreserved StackBelow CodeAtomLoaded
  regsOwn emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  sepExists sepExists_intro sepExists_elim sepExists_mono
  sepExists_sepConj_left sepExists_sepConj_right
  sepConj_assoc sepConj_comm emp_sepConj sepConj_emp
  sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own ProtoMessageKeyData ProtoMessageKeyOwn
  ProtoChainKeyData ProtoChainData ProtoPendingPreKeyData ProtoPendingKyberData
  ProtoSessionData
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  VecU8CapOwn ProtocolProstPrimitives
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  varintLen nestedMsgFieldLen protoMessageKeyEncodedLen
  bv_ofNat_add ofNat64_eq_zero_iff
  encLenMessageKeyAtom message_key_encoded_len_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen (
  protoChainKeyEncodedLen optChainKeyFieldLen protoMessageKeyListEncodedLen
  protoChainEncodedLen optChainFieldLen protoChainListEncodedLen
  protoPendingPreKeyEncodedLen optPendingPreKeyFieldLen
  protoPendingKyberEncodedLen optPendingKyberFieldLen sessionStructureEncodedLen
)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (
  encodeProto3U32 encodeProto3Bytes
  encodeMessageKey encodeMessageKey_length
  encodeChainKey encodeOptChainKey encodeMessageKeyList
  encodeChainRaw encodeChainField encodeOptChain encodeChainList
  encodePendingPreKey encodeOptPendingPreKey encodePendingKyber encodeOptPendingKyber
  encodeSessionStructure encodePrevSessions encodeRecordStructure
  cap_ne_len_of_lt cap_sub_len_not_lt
  vecU8CapOwn_open_push1 vecU8CapOwn_close_push1
  vecU8CapOwn_open_copy vecU8CapOwn_close_copy
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  SimdCsEq simdCsEq_upd simdCsEq_step memcpy_in_rt
)
open LibsignalBinary.Generated.Protocol (
  rINvNtNtCslxaXlBbp2xk_5prost8encoding7message6encodeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEBWAtom
)

abbrev prostEncodeChainAtom :=
  rINvNtNtCslxaXlBbp2xk_5prost8encoding7message6encodeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEBWAtom

/-! ## 1. Pure Protobuf Encoded-Length Bridges -/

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

@[simp] theorem encodeChainField_length (tag : BitVec 32) (ch : ProtoChainData) :
    (encodeChainField tag ch).length =
      varintLen (((tag <<< 3) ||| 2#32).zeroExtend 64) +
      varintLen (BitVec.ofNat 64 (protoChainEncodedLen ch)) +
      protoChainEncodedLen ch := by
  simp [encodeChainField, Nat.add_assoc]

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

/-- Sum of `(bs.length + varintLen bs.length)` across `previous_sessions` (`P060`). -/
@[expose] def prevSessionsBodySum : List (List (BitVec 8)) → Nat
  | [] => 0
  | bs :: rest => (bs.length + varintLen (BitVec.ofNat 64 bs.length)) + prevSessionsBodySum rest

/-- Total encoded byte length of `previous_sessions` (`tag 2` = `0x12#8` per entry). -/
@[expose] def prevSessionsEncodedLen : List (List (BitVec 8)) → Nat
  | [] => 0
  | bs :: rest => nestedMsgFieldLen bs.length + prevSessionsEncodedLen rest

theorem prevSessionsBodySum_add_length (prev : List (List (BitVec 8))) :
    prevSessionsBodySum prev + prev.length = prevSessionsEncodedLen prev := by
  induction prev with
  | nil => rfl
  | cons bs rest ih =>
    simp only [prevSessionsBodySum, prevSessionsEncodedLen, nestedMsgFieldLen, List.length_cons]
    omega

@[simp] theorem encodePrevSessions_length (prev : List (List (BitVec 8))) :
    (encodePrevSessions prev).length = prevSessionsEncodedLen prev := by
  induction prev with
  | nil => rfl
  | cons bs rest ih =>
    simp [encodePrevSessions, prevSessionsEncodedLen, ih]

/-- Total encoded byte length of `RecordStructure` (`P060`). -/
@[expose] def recordStructureEncodedLen (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) : Nat :=
  (match curr with
   | none => 0
   | some sd => nestedMsgFieldLen (sessionStructureEncodedLen sd)) +
  prevSessionsEncodedLen prev

@[simp] theorem encodeRecordStructure_length (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) :
    (encodeRecordStructure prev curr).length = recordStructureEncodedLen prev curr := by
  cases curr <;> simp [encodeRecordStructure, recordStructureEncodedLen]

/-! ## 2. Shared `VecU8CapOwn`, `RustVecU8Own`, & Arithmetic Helpers -/

/-- Pure bounds carried by `VecU8CapOwn vecPtr bufPtr cap bs`. -/
@[expose] def VecCapFacts (vecPtr bufPtr : BitVec 64) (cap : Nat) : Prop :=
  vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ 0 < cap ∧ cap < 2 ^ 63 ∧
  bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64

theorem vecU8CapOwn_drop_pure {vecPtr bufPtr : BitVec 64} {cap : Nat}
    (bs : List (BitVec 8)) (hle : bs.length + 1 ≤ cap) :
    VecU8CapOwn vecPtr bufPtr cap bs ⊢
      ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr .full bs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) 1 ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) := by
  refine Entails.trans (vecU8CapOwn_open_push1 vecPtr bufPtr cap bs hle) ?_
  exact pure_sepConj_elim_left fun _ => Entails.rfl

theorem vecU8CapOwn_close_byte {vecPtr bufPtr : BitVec 64} {cap : Nat}
    (bs : List (BitVec 8)) (b : BitVec 8)
    (hv : VecCapFacts vecPtr bufPtr cap) (hle : bs.length + 1 ≤ cap) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
     ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length + 1#64) ∗
     ptsTo bufPtr .full bs ∗
     ptsTo (bufPtr + BitVec.ofNat 64 bs.length) .full [b] ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) ⊢
    VecU8CapOwn vecPtr bufPtr cap (bs ++ [b]) := by
  have hc63 := hv.2.2.1
  change (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
     ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length + BitVec.ofNat 64 1) ∗ _) ⊢ _
  rw [bv_ofNat_add (by omega : bs.length + 1 < 2 ^ 64)]
  exact vecU8CapOwn_close_push1 vecPtr bufPtr cap bs b hv.1 hle hc63 hv.2.2.2.1 hv.2.2.2.2

theorem vecU8CapOwn_drop_copy {vecPtr bufPtr : BitVec 64} {cap n : Nat}
    (bs : List (BitVec 8)) (hle : bs.length + n ≤ cap) :
    VecU8CapOwn vecPtr bufPtr cap bs ⊢
      ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr .full bs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) n ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + n)) (cap - (bs.length + n)) := by
  refine Entails.trans (vecU8CapOwn_open_copy vecPtr bufPtr cap n bs hle) ?_
  exact pure_sepConj_elim_left fun _ => Entails.rfl

theorem vecU8CapOwn_close_slice {vecPtr bufPtr : BitVec 64} {cap : Nat}
    (bs src : List (BitVec 8))
    (hv : VecCapFacts vecPtr bufPtr cap) (hle : bs.length + src.length ≤ cap) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
     ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length + BitVec.ofNat 64 src.length) ∗
     ptsTo bufPtr .full bs ∗
     ptsTo (bufPtr + BitVec.ofNat 64 bs.length) .full src ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + src.length)) (cap - (bs.length + src.length))) ⊢
    VecU8CapOwn vecPtr bufPtr cap (bs ++ src) := by
  have hc63 := hv.2.2.1
  rw [bv_ofNat_add (by omega : bs.length + src.length < 2 ^ 64)]
  exact vecU8CapOwn_close_copy vecPtr bufPtr cap bs src hv.1 hle hv.2.1 hc63 hv.2.2.2.1 hv.2.2.2.2

theorem bv64_dst_bound {bufPtr : BitVec 64} {used n cap : Nat}
    (hn : 1 ≤ n) (hle : used + n ≤ cap)
    (hbbd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (bufPtr + BitVec.ofNat 64 used).toNat + n ≤ 2 ^ 64 := by
  have hu : (BitVec.ofNat 64 used).toNat = used := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, hu, Nat.mod_eq_of_lt (by omega)]
  omega

theorem bv64_len_toNat {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem memcpy_cap_pure {vecPtr bufPtr srcPtr : BitVec 64} {used cap srcCap : Nat}
    {src : List (BitVec 8)} (hn : 1 ≤ src.length)
    (hfit : used + src.length ≤ cap) (hsle : src.length ≤ srcCap)
    (hs63 : srcCap < 2 ^ 63) (hsbnd : srcPtr.toNat + srcCap ≤ 2 ^ 64)
    (hv : VecCapFacts vecPtr bufPtr cap) :
    src.length = (BitVec.ofNat 64 src.length).toNat ∧
    (bufPtr + BitVec.ofNat 64 used).toNat + (BitVec.ofNat 64 src.length).toNat ≤ 2 ^ 64 ∧
    srcPtr.toNat + (BitVec.ofNat 64 src.length).toNat ≤ 2 ^ 64 := by
  have htn := bv64_len_toNat (by omega : src.length < 2 ^ 64)
  rw [htn]
  exact ⟨rfl, bv64_dst_bound hn hfit hv.2.2.2.2, by omega⟩

/-- Exposed heap-buffer tail of `RustVecU8Own`. -/
@[expose] def VecDataRest (block : BitVec 64 → Nat → SepProp)
    (bufPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (bs : List (BitVec 8)) : SepProp :=
  if cap = 0 then emp
  else ptsTo bufPtr dq bs ∗
    (if dq = .full then
       ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
     else emp)

theorem vecDataRest_of_pos (block : BitVec 64 → Nat → SepProp) (bufPtr : BitVec 64)
    (dq : Dfrac) (cap : Nat) (bs : List (BitVec 8)) (hpos : 1 ≤ bs.length) (hle : bs.length ≤ cap) :
    VecDataRest block bufPtr dq cap bs =
      (ptsTo bufPtr dq bs ∗
       (if dq = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
        else emp)) := by
  have hc : cap ≠ 0 := by omega
  simp [VecDataRest, hc]

theorem rustVecU8Own_eq_dataRest (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    RustVecU8Own block hdrPtr dq bs = ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
      ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
        bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
      ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗
      ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
      VecDataRest block bufPtr dq cap bs := rfl

theorem madd_104_eq (basePtr : BitVec 64) {n : Nat} (hn : 104 * n < 2 ^ 64) :
    BitVec.ofNat 64 n * (BitVec.zeroExtend 64 (BitVec.truncate 32 104#64)) + basePtr =
      basePtr + BitVec.ofNat 64 (104 * n) := by
  have hn64 : n < 2 ^ 64 := by omega
  have h104 : (BitVec.zeroExtend 64 (BitVec.truncate 32 104#64)) = BitVec.ofNat 64 104 := rfl
  rw [h104, BitVec.add_comm]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hn64, Nat.mod_eq_of_lt (by omega : 104 < 2 ^ 64),
      Nat.mul_comm, Nat.mod_eq_of_lt hn]

theorem cap_eq_absurd {len cap : Nat} (hle : len + 1 ≤ cap) (hc : cap < 2 ^ 64)
    (heq : (BitVec.ofNat 64 cap == BitVec.ofNat 64 len) = true) : False := by
  rw [cap_ne_len_of_lt hle hc] at heq; cases heq

private theorem bv64_add_left_cancel {p a b : BitVec 64} (h : p + a = p + b) : a = b := by
  bv_omega

theorem step_ptr_104_ne_end {curPtr : BitVec 64} {restLen : Nat}
    (hpos : 1 ≤ restLen) (hr : 104 * (restLen + 1) < 2 ^ 64) :
    ((curPtr + 104#64) == (curPtr + BitVec.ofNat 64 (104 * (restLen + 1)))) = false := by
  rw [Bool.eq_false_iff]
  intro heq
  rw [beq_iff_eq] at heq
  have hsub := bv64_add_left_cancel heq
  have ht := congrArg BitVec.toNat hsub
  rw [show (104#64 : BitVec 64).toNat = 104 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hr] at ht
  omega

theorem step_ptr_104_end_eq (curPtr : BitVec 64) {restLen : Nat} :
    curPtr + BitVec.ofNat 64 (104 * (restLen + 1)) =
      (curPtr + 104#64) + BitVec.ofNat 64 (104 * restLen) := by
  rw [BitVec.add_assoc]
  congr 1
  rw [show 104 * (restLen + 1) = 104 + 104 * restLen by omega, BitVec.ofNat_add]

theorem step_ptr_104_bnd {curPtr : BitVec 64} {restLen : Nat}
    (hpos : 1 ≤ restLen) (hbnd : curPtr.toNat + 104 * (restLen + 1) ≤ 2 ^ 64) :
    (curPtr + 104#64).toNat + 104 * restLen ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add, show (104#64 : BitVec 64).toNat = 104 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  omega

end LibsignalBinary.Proofs.Protocol.SessionEncode2
