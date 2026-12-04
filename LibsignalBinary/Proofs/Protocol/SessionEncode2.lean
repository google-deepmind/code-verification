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
# Protobuf Length Bridges, Framing Helpers, & `MessageKey` Prefix (`Protocol.SessionEncode2`)

Proves exact byte-length bridges between `SessionEncode1`'s pure encoders and
`CodecsEncodedLen`, reusable `VecU8CapOwn` / `RustVecU8Own` framing helpers, and the first half
(`+0x2a8..+0x3d8`, `mk_iter_part1`) of `P034`'s `message_keys` loop for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionEncode2

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec AbiCallOk Reaches
  CalleeSavedPreserved StackBelow CodeAtomLoaded
  regsOwn emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  sepExists sepExists_intro sepExists_elim sepExists_mono
  sepExists_sepConj_left sepExists_sepConj_right
  sepConj_assoc sepConj_comm emp_sepConj sepConj_emp
  sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open Carbon.ObjLink (LinkPlacement)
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

theorem pull_pure_left (P : Prop) (A B : SepProp) :
    ((⌜P⌝ ∗ A) ∗ B) = (⌜P⌝ ∗ (A ∗ B)) := by sep_perm

theorem pull_pure_right (P : Prop) (A B : SepProp) :
    (A ∗ (⌜P⌝ ∗ B)) = (⌜P⌝ ∗ (A ∗ B)) := by sep_perm

macro "open_vec_ro " blk:term ", " ptr:term ", " dq:term ", " bs:term
    " as " "⟨" fCap:ident ", " fBuf:ident ", " h24:ident ", " hLe:ident ", "
    h63:ident ", " hNe:ident ", " hBnd:ident ", " hRep:ident "⟩" : tactic => `(tactic|
  (rw [rustVecU8Own_eq_dataRest $blk $ptr $dq $bs]
   simp only [Carbon.sepExists_sepConj_left, Carbon.sepExists_sepConj_right]
   refine Reaches.exists_left fun $fCap => Reaches.exists_left fun $fBuf => ?_
   simp only [LibsignalBinary.Proofs.Protocol.SessionEncode2.pull_pure_left,
     LibsignalBinary.Proofs.Protocol.SessionEncode2.pull_pure_right]
   refine Reaches.pure_left fun ⟨$h24, $hLe, $h63, $hNe, $hBnd⟩ => ?_
   have $hRep :
       (ptsToU64 $ptr $dq (BitVec.ofNat 64 $fCap) ∗
        ptsToU64 ($ptr + 8#64) $dq $fBuf ∗
        ptsToU64 ($ptr + 16#64) $dq (BitVec.ofNat 64 ($bs).length) ∗
        VecDataRest $blk $fBuf $dq $fCap $bs) ⊢
       RustVecU8Own $blk $ptr $dq $bs := by
     rw [rustVecU8Own_eq_dataRest]
     refine Entails.trans ?_ (sepExists_intro (fun c => ∃ₛ b, _) $fCap)
     refine Entails.trans ?_ (sepExists_intro _ $fBuf)
     exact pure_sepConj_intro_left ⟨$h24, $hLe, $h63, $hNe, $hBnd⟩ Entails.rfl))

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

theorem orr_tag_wire2 {x0 : BitVec 64} {tag : BitVec 32} (ht : x0.truncate 32 = tag) :
    BitVec.zeroExtend 64
      ((BitVec.zeroExtend 64 (BitVec.truncate 32 2#64)).truncate 32 ||| (x0.truncate 32 <<< 3)) =
    (((tag <<< 3) ||| 2#32).zeroExtend 64) := by
  rw [ht, show (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64)).truncate 32 = 2#32 from rfl,
      BitVec.or_comm]

theorem u32_bne_zero_of_beq_false {v : BitVec 32}
    (h : ((v.zeroExtend 64).truncate 32 == 0#32) = false) : v ≠ 0#32 := by
  intro hz; subst hz; simp at h

theorem u32_eq_zero_of_beq_true {v : BitVec 32}
    (h : ((v.zeroExtend 64).truncate 32 == 0#32) = true) : v = 0#32 := by
  simpa [beq_iff_eq] using h

/-! ## 3. First Half of `P034` `MessageKey` Iteration (`mk_iter_part1`, `+0x2a8..+0x3d8`) -/

/-- Emits `0x22#8` + `MessageKey::encoded_len` varint + `index` (`tag 1`) in `P034`
(`+0x2a8 .. +0x308`). -/
theorem mk_iter_hdr_idx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded prostEncodeChainAtom pl)
    (hmkCode : ctx ⊢ CodeAtomLoaded encLenMessageKeyAtom pl)
    (hext : ProtocolProstPrimitives onExit pl ctx m)
    (spFrame vecPtr bufPtr curPtr endPtr : BitVec 64) (cap : Nat) (rb0 : MachineRegs)
    (hv : VecCapFacts vecPtr bufPtr cap) (hsp_al : spFrame.toNat % 16 = 0)
    (mk : ProtoMessageKeyData) (curBs : List (BitVec 8)) (remBytes : Nat)
    (hfit : curBs.length + (nestedMsgFieldLen (protoMessageKeyEncodedLen mk) + remBytes) ≤ cap)
    (rb : MachineRegs) (Frame : SepProp) (finalPost : BitVec 64 → SepProp)
    (hsp : rb.sp = spFrame) (h29 : rb.x29 = spFrame)
    (h19 : rb.x19 = vecPtr) (h20 : rb.x20 = curPtr) (h24 : rb.x24 = endPtr)
    (h25 : rb.x25 = 0x22#64) (h26 : rb.x26 = 0x08#64)
    (h27 : rb.x27 = 0x1a#64) (h28 : rb.x28 = 0x12#64) (hsimd : SimdCsEq rb0 rb)
    (hk : ∀ rb1 : MachineRegs,
      rb1.sp = spFrame → rb1.x29 = spFrame →
      rb1.x19 = vecPtr → rb1.x20 = curPtr → rb1.x24 = endPtr →
      rb1.x25 = 0x22#64 → rb1.x26 = 0x08#64 → rb1.x27 = 0x1a#64 → rb1.x28 = 0x12#64 →
      SimdCsEq rb0 rb1 →
      Reaches onExit (pl.atomAddr prostEncodeChainAtom.id + 0x308#64)
        (ctx ∗ regsOwn rb1 ∗ StackBelow spFrame 80 ∗
         ProtoMessageKeyOwn block curPtr dq mk ∗
         VecU8CapOwn vecPtr bufPtr cap
           (curBs ++ [0x22#8] ++ encodeVarint (BitVec.ofNat 64 (encodeMessageKey mk).length) ++
            encodeProto3U32 0x08#8 mk.index) ∗
         Frame) finalPost) :
    Reaches onExit (pl.atomAddr prostEncodeChainAtom.id + 0x2a8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spFrame 80 ∗
       ProtoMessageKeyOwn block curPtr dq mk ∗
       VecU8CapOwn vecPtr bufPtr cap curBs ∗
       Frame) finalPost := by
  have hv_mklen := hpl.no_veneers prostEncodeChainAtom.id 0x2cc
  have hv_v0 := hpl.no_veneers prostEncodeChainAtom.id 0x2d4
  have hv_v1 := hpl.no_veneers prostEncodeChainAtom.id 0x304
  have hc63 := hv.2.2.1
  have hc64 : cap < 2 ^ 64 := by omega
  have hmk_len_eq : (encodeMessageKey mk).length = protoMessageKeyEncodedLen mk :=
    encodeMessageKey_length mk
  have hmk_lt64 : protoMessageKeyEncodedLen mk < 2 ^ 64 := by
    dsimp only [nestedMsgFieldLen] at hfit; omega
  have hsp_cur : rb.sp.toNat % 16 = 0 := hsp ▸ hsp_al
  have hrb : rb =
      { rb with
        sp := spFrame, x29 := spFrame, x19 := vecPtr, x20 := curPtr,
        x24 := endPtr, x25 := 0x22#64, x26 := 0x08#64, x27 := 0x1a#64, x28 := 0x12#64 } := by
    cases rb; dsimp only at *; rw [hsp, h29, h19, h20, h24, h25, h26, h27, h28]
  rw [hrb]
  have hfit_p0 : curBs.length + 1 ≤ cap := by
    dsimp only [nestedMsgFieldLen] at hfit; omega
  sep_rw [vecU8CapOwn_drop_pure curBs hfit_p0]
  sym_steps
  sym_branch hcap0
  · exact False.elim (cap_eq_absurd hfit_p0 hc64 hcap0)
  · sym_steps
    rw [show (0x22#64 : BitVec 64).truncate 8 = 0x22#8 from rfl]
    sep_rw [vecU8CapOwn_close_byte curBs 0x22#8 hv hfit_p0]
    sym_call (message_key_encoded_len_atom_ok block curPtr dq mk hmkCode)
    have hsimd1 := simdCsEq_step hsimd ‹CalleeSavedPreserved _ _›
    sym_open_inv as ⟨hx0_mk⟩
    sym_steps
    rw [hx0_mk, ← hmk_len_eq]
    have hfit_v0 : curBs.length + 1 +
        (encodeVarint (BitVec.ofNat 64 (encodeMessageKey mk).length)).length ≤ cap := by
      rw [SessionEncode1.encodeVarint_length, hmk_len_eq]
      dsimp only [nestedMsgFieldLen] at hfit; omega
    sym_call (hext.encode_varint_cap_ok (BitVec.ofNat 64 (encodeMessageKey mk).length)
      vecPtr bufPtr cap (curBs ++ [0x22#8]))
    have hsimd2 := simdCsEq_step hsimd1 ‹CalleeSavedPreserved _ _›
    let bs0 := curBs ++ [0x22#8] ++ encodeVarint (BitVec.ofNat 64 (encodeMessageKey mk).length)
    have hbs0_eq :
        ((curBs ++ [0x22#8]) ++ encodeVarint (BitVec.ofNat 64 (encodeMessageKey mk).length)) = bs0 := by
      simp [bs0, List.append_assoc]
    rw [hbs0_eq]
    dsimp only [ProtoMessageKeyOwn]
    sym_bind_regs rbAfterHdr
    refine Reaches.mono_pre
      (P' := (∃ₛ pad : List (BitVec 8),
        ⌜curPtr.toNat + 104 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
        RustVecU8Own block curPtr dq mk.cipherKey ∗
        RustVecU8Own block (curPtr + 24#64) dq mk.macKey ∗
        RustVecU8Own block (curPtr + 48#64) dq mk.iv ∗
        RustVecU8Own block (curPtr + 72#64) dq mk.seed ∗
        ptsToU32 (curPtr + 96#64) dq mk.index ∗
        ptsTo (curPtr + 100#64) dq pad) ∗
        (ctx ∗ regsOwn rbAfterHdr ∗ StackBelow spFrame 80 ∗
         VecU8CapOwn vecPtr bufPtr cap bs0 ∗ Frame))
      (by sep_perm) ?_
    rw [sepExists_sepConj_left]
    refine Reaches.exists_left fun mkPad => ?_
    refine Reaches.mono_pre
      (P' := ⌜curPtr.toNat + 104 ≤ 2 ^ 64 ∧ mkPad.length = 4⌝ ∗
        (ctx ∗ regsOwn rbAfterHdr ∗ StackBelow spFrame 80 ∗
         RustVecU8Own block curPtr dq mk.cipherKey ∗
         RustVecU8Own block (curPtr + 24#64) dq mk.macKey ∗
         RustVecU8Own block (curPtr + 48#64) dq mk.iv ∗
         RustVecU8Own block (curPtr + 72#64) dq mk.seed ∗
         ptsToU32 (curPtr + 96#64) dq mk.index ∗
         ptsTo (curPtr + 100#64) dq mkPad ∗
         VecU8CapOwn vecPtr bufPtr cap bs0 ∗ Frame))
      (by sep_perm) (Reaches.pure_left fun ⟨hcur104, hmkPad4⟩ => ?_)
    have hpackMk :
        (RustVecU8Own block curPtr dq mk.cipherKey ∗
         RustVecU8Own block (curPtr + 24#64) dq mk.macKey ∗
         RustVecU8Own block (curPtr + 48#64) dq mk.iv ∗
         RustVecU8Own block (curPtr + 72#64) dq mk.seed ∗
         ptsToU32 (curPtr + 96#64) dq mk.index ∗
         ptsTo (curPtr + 100#64) dq mkPad) ⊢
        ProtoMessageKeyOwn block curPtr dq mk := by
      dsimp only [ProtoMessageKeyOwn]
      refine Entails.trans ?_ (sepExists_intro _ mkPad)
      exact pure_sepConj_intro_left ⟨hcur104, hmkPad4⟩ (by sep_perm)
    have hfit_body : bs0.length + (protoMessageKeyEncodedLen mk + remBytes) ≤ cap := by
      simp only [bs0, List.length_append, List.length_singleton,
        SessionEncode1.encodeVarint_length, hmk_len_eq]
      dsimp only [nestedMsgFieldLen] at hfit; omega
    let bs1 := bs0 ++ encodeProto3U32 0x08#8 mk.index
    sym_steps
    sym_branch hidx0
    · have hz : mk.index = 0#32 := by simpa [beq_iff_eq] using hidx0
      have hbs1 : bs1 = bs0 := by simp [bs1, encodeProto3U32, hz]
      sym_bind_regs rbI
      refine Reaches.mono_pre (by
        rw [← hbs1]; sep_rw [hpackMk]; dsimp only [bs1, bs0]; sep_frame)
        (hk rbI rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hsimd2 rfl))
    · have hnz : mk.index ≠ 0#32 := by simpa [beq_eq_false_iff_ne] using hidx0
      have hfit_i1 : bs0.length + 1 ≤ cap := by
        dsimp only [protoMessageKeyEncodedLen] at hfit_body
        have hfl := SessionEncode1.encodeProto3U32_length 0x08#8 mk.index
        have hvb := SessionEncode1.encodeVarint_length_bounds (mk.index.zeroExtend 64)
        simp only [encodeProto3U32, hnz, ↓reduceIte, List.length_append,
          List.length_singleton] at hfl
        omega
      sep_rw [vecU8CapOwn_drop_pure bs0 hfit_i1]
      sym_steps
      sym_branch hcap1
      · exact False.elim (cap_eq_absurd hfit_i1 hc64 hcap1)
      · sym_steps
        rw [show (0x08#64 : BitVec 64).truncate 8 = 0x08#8 from rfl]
        sep_rw [vecU8CapOwn_close_byte bs0 0x08#8 hv hfit_i1]
        have hfit_iv : bs0.length + 1 +
            (encodeVarint (mk.index.zeroExtend 64)).length ≤ cap := by
          dsimp only [protoMessageKeyEncodedLen] at hfit_body
          have hfl := SessionEncode1.encodeProto3U32_length 0x08#8 mk.index
          simp only [encodeProto3U32, hnz, ↓reduceIte, List.length_append,
            List.length_singleton] at hfl
          omega
        sym_call (hext.encode_varint_cap_ok (mk.index.zeroExtend 64) vecPtr bufPtr cap
          (bs0 ++ [0x08#8]))
        have hsimd3 := simdCsEq_step hsimd2 ‹CalleeSavedPreserved _ _›
        have hbs1_eq : (bs0 ++ [0x08#8]) ++ encodeVarint (mk.index.zeroExtend 64) = bs1 := by
          simp [bs1, encodeProto3U32, hnz, List.append_assoc]
        sym_bind_regs rbI
        refine Reaches.mono_pre (by
          rw [hbs1_eq]; sep_rw [hpackMk]; dsimp only [bs1, bs0]; sep_frame)
          (hk rbI rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_upd hsimd3 rfl))

end LibsignalBinary.Proofs.Protocol.SessionEncode2
